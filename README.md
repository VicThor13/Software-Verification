# Abstract Interpreter for the While Language

Static analyzer in Python, written for the Software Verification course (2025-2026). It runs a small program on **intervals** instead of numbers, to find the values each variable can take and the possible divisions by zero, without running the program.

No dependency: Python 3 only.

## Usage
```bash
python abstract_interpreter.py            # four examples
python -m unittest discover tests         # tests
```

## Example
```
x := 0; while x <= 100 do (x := x + 7)
```
A real run ends with `x = 105`. The analyzer answers `[0, +∞]`: correct, but imprecise (see the limits below).

## What is inside
- Parser for the While language: `:=`, `skip`, `if`, `while`, blocks between parentheses, usual operator precedence. An invalid program is refused with an error.
- Interval domain, with optional bounds `m` and `n`.
- Control flow graph and fixpoint computation, with widening and thresholds.
- Alarms for possible divisions by zero.

## Tests
The main test checks **soundness**: it generates 3000 random programs, really runs them, and checks that each final value is inside the interval computed by the analyzer, with and without bounds.

## Limits
- Loop and branch conditions do not refine the intervals. This is why the example gives `[0, +∞]` and not `[101, +∞]` at the exit.
- The narrowing option currently has no effect on the result.
- Without widening and without bounds, the analysis stops after 100 steps and prints a warning: the result is then not reliable.
