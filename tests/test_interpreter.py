"""Tests for the abstract interpreter.

Usage: python -m unittest discover tests
"""
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from abstract_interpreter import (
    AbstractInterpreter, AbstractState, Add, And, Assign, Bool, Div, Eq, If,
    Interval, Leq, Mul, Not, Num, Or, ParseError, Parser, Seq, Skip, Sub, Var, While,
)

INF = float("inf")


class Stopped(Exception):
    """Division by zero, or too many steps: the program has no final state."""


def evaluate(exp, env):
    if isinstance(exp, Num):
        return exp.value
    if isinstance(exp, Var):
        return env[exp.name]
    if isinstance(exp, Bool):
        return exp.value
    if isinstance(exp, Not):
        return not evaluate(exp.exp, env)
    left, right = evaluate(exp.left, env), evaluate(exp.right, env)
    if isinstance(exp, Div):
        if right == 0:
            raise Stopped
        return left // right
    return {
        Add: lambda: left + right, Sub: lambda: left - right, Mul: lambda: left * right,
        Eq: lambda: left == right, Leq: lambda: left <= right,
        And: lambda: left and right, Or: lambda: left or right,
    }[type(exp)]()


def execute(stmt, env, budget=None):
    """Really run a program. Modifies env."""
    budget = budget if budget is not None else [2000]
    budget[0] -= 1
    if budget[0] < 0:
        raise Stopped
    if isinstance(stmt, Assign):
        env[stmt.var] = evaluate(stmt.exp, env)
        if abs(env[stmt.var]) > 10 ** 12:
            raise Stopped
    elif isinstance(stmt, Seq):
        execute(stmt.first, env, budget)
        execute(stmt.second, env, budget)
    elif isinstance(stmt, If):
        execute(stmt.then_branch if evaluate(stmt.cond, env) else stmt.else_branch, env, budget)
    elif isinstance(stmt, While):
        while evaluate(stmt.cond, env):
            execute(stmt.body, env, budget)
    return env


def analyze(program, start, m=-INF, n=INF, widening=True):
    interpreter = AbstractInterpreter(Interval, m=m, n=n, use_widening=widening)
    state = AbstractState(Interval, m, n)
    for var, value in start.items():
        state.set_var(var, Interval(value, value, m, n))
    return interpreter.analyze(program, state)["exit"], interpreter


def expression(rng, depth=2):
    if depth == 0 or rng.random() < 0.3:
        return rng.choice([str(rng.randint(-6, 6)), "x", "y"])
    return f"({expression(rng, depth - 1)} {rng.choice('+-*/')} {expression(rng, depth - 1)})"


def statement(rng, depth=2):
    kind = rng.random()
    if depth == 0 or kind < 0.45:
        return f"{rng.choice('xy')} := {expression(rng)}"
    condition = f"{expression(rng, 1)} {rng.choice(['<=', '<', '=', '>=', '>'])} {expression(rng, 1)}"
    if kind < 0.65:
        return f"if {condition} then {statement(rng, depth - 1)} else {statement(rng, depth - 1)}"
    if kind < 0.8:
        return f"while {condition} do {statement(rng, depth - 1)}"
    return f"({statement(rng, depth - 1)}; {statement(rng, depth - 1)})"


class ParserTest(unittest.TestCase):
    def test_comparisons(self):
        for operator, expected in (("<=", True), ("≤", True), ("=", True), ("<", False), (">=", True), (">", False)):
            cond = Parser.parse_program(f"while 5 {operator} 5 do skip").cond
            self.assertEqual(evaluate(cond, {}), expected, operator)

    def test_arithmetic(self):
        for code, expected in (("10 - 3 - 2", 5), ("2 + 3 * 4", 14), ("(2 + 3) * 4", 20), ("20 / 2 / 5", 2), ("-3 + 1", -2)):
            self.assertEqual(execute(Parser.parse_program(f"x := {code}"), {})["x"], expected, code)

    def test_block_in_loop(self):
        program = Parser.parse_program("x := 0; y := 0; while x < 3 do (x := x + 1; y := y + 2)")
        self.assertEqual(execute(program, {}), {"x": 3, "y": 6})

    def test_invalid_programs_are_refused(self):
        for code in ("x := ", "x := 1 +", "while x do skip", "x = 1", "(x := 1", "x := 1 $", ""):
            with self.assertRaises(ParseError, msg=code):
                Parser.parse_program(code)


class AnalysisTest(unittest.TestCase):
    def test_example_4_contains_the_real_result(self):
        program = Parser.parse_program("x := 0; while x <= 100 do (x := x + 7)")
        self.assertEqual(execute(program, {})["x"], 105)
        interval = analyze(program, {"x": 0})[0].get_var("x")
        self.assertTrue(interval.lower <= 105 <= interval.upper)

    def test_value_beyond_the_bounds_is_not_impossible(self):
        interval = analyze(Parser.parse_program("x := 50"), {"x": 0}, m=-10, n=10)[0].get_var("x")
        self.assertFalse(interval.is_bottom())
        self.assertEqual((interval.lower, interval.upper), (10, INF))

    def test_division_by_zero_alarm(self):
        self.assertTrue(analyze(Parser.parse_program("y := 0; x := 5 / y"), {"x": 0, "y": 0})[1].alarms)
        self.assertFalse(analyze(Parser.parse_program("y := 2; x := 5 / y"), {"x": 0, "y": 0})[1].alarms)

    def test_division_by_an_unbounded_interval(self):
        result = Interval(-5, -5).div(Interval(1, INF))
        self.assertEqual((result.lower, result.upper), (-5, -1))

    def test_soundness_on_random_programs(self):
        """The final state of a real execution is always inside the computed intervals."""
        rng = random.Random(2026)
        finished = 0
        for _ in range(3000):
            code = "; ".join(statement(rng) for _ in range(rng.randint(1, 3)))
            program = Parser.parse_program(code)
            start = {"x": rng.randint(-5, 5), "y": rng.randint(-5, 5)}
            try:
                final = execute(program, dict(start))
            except Stopped:
                continue
            finished += 1
            for m, n in ((-INF, INF), (-10, 10)):
                state, _ = analyze(program, start, m, n)
                for var, value in final.items():
                    interval = state.get_var(var)
                    self.assertTrue(
                        not interval.is_bottom() and interval.lower <= value <= interval.upper,
                        f"{code} from {start}: {var} = {value}, computed {interval}",
                    )
        self.assertGreater(finished, 1000)


if __name__ == "__main__":
    unittest.main()
