"""
Abstract Interpreter for While Language with Interval Analysis
Victor BREMENT - Software Verification Course 2025-2026
"""

from abc import ABC, abstractmethod
from enum import Enum
from typing import Dict, List, Optional, Set, Tuple, Union, Any
from dataclasses import dataclass
import re
import sys

# ============================================================================
# 1. SYNTAX TREE FOR WHILE LANGUAGE
# ============================================================================

@dataclass
class AExp:
    """Base class for arithmetic expressions"""
    pass

@dataclass
class Num(AExp):
    value: int
    
    def __str__(self):
        return str(self.value)

@dataclass
class Var(AExp):
    name: str
    
    def __str__(self):
        return self.name

@dataclass
class Add(AExp):
    left: AExp
    right: AExp
    
    def __str__(self):
        return f"({self.left} + {self.right})"

@dataclass
class Sub(AExp):
    left: AExp
    right: AExp
    
    def __str__(self):
        return f"({self.left} - {self.right})"

@dataclass
class Mul(AExp):
    left: AExp
    right: AExp
    
    def __str__(self):
        return f"({self.left} * {self.right})"

@dataclass
class Div(AExp):
    left: AExp
    right: AExp
    
    def __str__(self):
        return f"({self.left} ÷ {self.right})"

@dataclass
class BExp:
    """Base class for boolean expressions"""
    pass

@dataclass
class Bool(BExp):
    value: bool
    
    def __str__(self):
        return "true" if self.value else "false"

@dataclass
class Eq(BExp):
    left: AExp
    right: AExp
    
    def __str__(self):
        return f"({self.left} = {self.right})"

@dataclass
class Leq(BExp):
    left: AExp
    right: AExp
    
    def __str__(self):
        return f"({self.left} ≤ {self.right})"

@dataclass
class Not(BExp):
    exp: BExp
    
    def __str__(self):
        return f"¬{self.exp}"

@dataclass
class And(BExp):
    left: BExp
    right: BExp
    
    def __str__(self):
        return f"({self.left} ∧ {self.right})"

@dataclass
class Or(BExp):
    left: BExp
    right: BExp
    
    def __str__(self):
        return f"({self.left} ∨ {self.right})"

@dataclass
class Stmt:
    """Base class for statements"""
    pass

@dataclass
class Assign(Stmt):
    var: str
    exp: AExp
    
    def __str__(self):
        return f"{self.var} := {self.exp}"

@dataclass
class Skip(Stmt):
    
    def __str__(self):
        return "skip"

@dataclass
class Seq(Stmt):
    first: Stmt
    second: Stmt
    
    def __str__(self):
        return f"{self.first}; {self.second}"

def block(stmt: Stmt) -> str:
    """Show a sequence between parentheses inside a loop or a branch"""
    return f"({stmt})" if isinstance(stmt, Seq) else str(stmt)

@dataclass
class If(Stmt):
    cond: BExp
    then_branch: Stmt
    else_branch: Stmt
    
    def __str__(self):
        return f"if {self.cond} then {block(self.then_branch)} else {block(self.else_branch)}"

@dataclass
class While(Stmt):
    cond: BExp
    body: Stmt
    
    def __str__(self):
        return f"while {self.cond} do {block(self.body)}"

# ============================================================================
# 2. ABSTRACT DOMAIN INTERFACE
# ============================================================================

class AbstractDomain(ABC):
    """Complete lattice abstract domain interface"""
    
    @abstractmethod
    def bottom(self) -> 'AbstractDomain':
        """Return bottom element ⊥"""
        pass
    
    @abstractmethod
    def top(self) -> 'AbstractDomain':
        """Return top element ⊤"""
        pass
    
    @abstractmethod
    def leq(self, other: 'AbstractDomain') -> bool:
        """Partial order ≤"""
        pass
    
    @abstractmethod
    def join(self, other: 'AbstractDomain') -> 'AbstractDomain':
        """Least upper bound ∨"""
        pass
    
    @abstractmethod
    def meet(self, other: 'AbstractDomain') -> 'AbstractDomain':
        """Greatest lower bound ∧"""
        pass
    
    @abstractmethod
    def widen(self, other: 'AbstractDomain') -> 'AbstractDomain':
        """Widening operator ∇"""
        pass
    
    @abstractmethod
    def narrow(self, other: 'AbstractDomain') -> 'AbstractDomain':
        """Narrowing operator (default: meet)"""
        pass
    
    @abstractmethod
    def is_bottom(self) -> bool:
        """Check if element is ⊥"""
        pass
    
    @abstractmethod
    def is_top(self) -> bool:
        """Check if element is ⊤"""
        pass
    
    @abstractmethod
    def __str__(self) -> str:
        pass

# ============================================================================
# 3. INTERVAL DOMAIN Int_m,n
# ============================================================================

class Interval(AbstractDomain):
    """Interval abstract domain Int_m,n"""
    
    def __init__(self, lower: Union[int, float], upper: Union[int, float], 
                 m: Union[int, float] = float('-inf'), 
                 n: Union[int, float] = float('inf')):
        """
        Initialize interval [lower, upper] with bounds m,n
        Use float('inf') for +∞ and float('-inf') for -∞
        """
        self.m = m
        self.n = n
        
        # Validate bounds
        if lower > upper:
            # Empty interval = bottom
            self._is_bottom = True
            self.lower = float('inf')
            self.upper = float('-inf')
        else:
            self._is_bottom = False
            # A bound outside [m, n] is approximated outwards, to stay sound:
            # with n = 10, the value 11 becomes [10, +∞], never ⊥
            if lower < m:
                lower = float('-inf')
            elif lower > n:
                lower = n
            if upper > n:
                upper = float('inf')
            elif upper < m:
                upper = m
            self.lower = lower
            self.upper = upper
    
    def bottom(self) -> 'Interval':
        return Interval(1, 0, self.m, self.n)  # Empty interval
    
    def top(self) -> 'Interval':
        return Interval(float('-inf'), float('inf'), self.m, self.n)
    
    def leq(self, other: 'Interval') -> bool:
        if self.is_bottom():
            return True
        if other.is_bottom():
            return False
        return (self.lower >= other.lower and self.upper <= other.upper)
    
    def join(self, other: 'Interval') -> 'Interval':
        if self.is_bottom():
            return other
        if other.is_bottom():
            return self
        lower = min(self.lower, other.lower)
        upper = max(self.upper, other.upper)
        return Interval(lower, upper, self.m, self.n)
    
    def meet(self, other: 'Interval') -> 'Interval':
        if self.is_bottom() or other.is_bottom():
            return self.bottom()
        lower = max(self.lower, other.lower)
        upper = min(self.upper, other.upper)
        return Interval(lower, upper, self.m, self.n)
    
    def widen(self, other: 'Interval') -> 'Interval':
        """Standard interval widening"""
        if self.is_bottom():
            return other
        if other.is_bottom():
            return self
        
        lower = self.lower
        upper = self.upper
        
        # Widen lower bound if decreasing
        if other.lower < self.lower:
            lower = float('-inf')
        
        # Widen upper bound if increasing
        if other.upper > self.upper:
            upper = float('inf')
            
        return Interval(lower, upper, self.m, self.n)
    
    def widen_thresholds(self, other: 'Interval', thresholds: Set[int]) -> 'Interval':
        """Widening with thresholds"""
        if self.is_bottom():
            return other
        if other.is_bottom():
            return self
        
        lower = self.lower
        upper = self.upper
        
        # Find appropriate threshold for lower bound
        if other.lower < self.lower:
            # Find largest threshold ≤ other.lower
            candidate_thresholds = [t for t in thresholds if t <= other.lower]
            lower = max(candidate_thresholds) if candidate_thresholds else float('-inf')
        
        # Find appropriate threshold for upper bound
        if other.upper > self.upper:
            # Find smallest threshold ≥ other.upper
            candidate_thresholds = [t for t in thresholds if t >= other.upper]
            upper = min(candidate_thresholds) if candidate_thresholds else float('inf')
            
        return Interval(lower, upper, self.m, self.n)
    
    def narrow(self, other: 'Interval') -> 'Interval':
        """Default narrowing: meet operator"""
        return self.meet(other)
    
    def is_bottom(self) -> bool:
        return self._is_bottom or self.lower > self.upper
    
    def is_top(self) -> bool:
        return (self.lower == float('-inf') and self.upper == float('inf'))
    
    def add(self, other: 'Interval') -> 'Interval':
        """Abstract addition"""
        if self.is_bottom() or other.is_bottom():
            return self.bottom()
        lower = self.lower + other.lower
        upper = self.upper + other.upper
        return Interval(lower, upper, self.m, self.n)
    
    def sub(self, other: 'Interval') -> 'Interval':
        """Abstract subtraction"""
        if self.is_bottom() or other.is_bottom():
            return self.bottom()
        lower = self.lower - other.upper
        upper = self.upper - other.lower
        return Interval(lower, upper, self.m, self.n)
    
    def mul(self, other: 'Interval') -> 'Interval':
        """Abstract multiplication"""
        if self.is_bottom() or other.is_bottom():
            return self.bottom()
        
        # Compute all corner products (0 * ∞ counts as 0)
        products = [
            0 if a == 0 or b == 0 else a * b
            for a in (self.lower, self.upper)
            for b in (other.lower, other.upper)
        ]
        lower = min(products)
        upper = max(products)
        return Interval(lower, upper, self.m, self.n)
    
    def contains_zero(self) -> bool:
        return not self.is_bottom() and self.lower <= 0 <= self.upper
    
    def div(self, other: 'Interval') -> 'Interval':
        """
        Abstract integer division (rounded down)
        Executions that divide by zero stop, so 0 is removed from the denominator.
        The result is ⊥ only if the denominator can be nothing but 0.
        """
        if self.is_bottom() or other.is_bottom():
            return self.bottom()
        
        result = self.bottom()
        # Negative part, then positive part of the denominator
        for low, high in ((other.lower, min(other.upper, -1)), (max(other.lower, 1), other.upper)):
            if low > high:
                continue
            corners = [
                self._div_bound(num, den)
                for num in (self.lower, self.upper)
                for den in (low, high)
            ]
            result = result.join(Interval(min(corners), max(corners), self.m, self.n))
        return result
    
    @staticmethod
    def _div_bound(num, den):
        """num // den, extended to infinite bounds"""
        if num == 0:
            return 0
        same_sign = (num > 0) == (den > 0)
        if abs(den) == float('inf'):
            return 0 if same_sign else -1
        if abs(num) == float('inf'):
            return float('inf') if same_sign else float('-inf')
        return num // den
    
    def __str__(self) -> str:
        if self.is_bottom():
            return "⊥"
        if self.is_top():
            return "⊤"
        
        lower_str = str(int(self.lower)) if self.lower != float('-inf') else "-∞"
        upper_str = str(int(self.upper)) if self.upper != float('inf') else "+∞"
        return f"[{lower_str}, {upper_str}]"
    
    def __repr__(self) -> str:
        return str(self)

# ============================================================================
# 4. ABSTRACT STATE DOMAIN (NON-RELATIONAL)
# ============================================================================

class AbstractState:
    """Non-relational abstract state: vector of abstract values"""
    
    def __init__(self, domain_class, m: int = -float('inf'), n: int = float('inf')):
        self.domain_class = domain_class
        self.m = m
        self.n = n
        self.vars: Dict[str, AbstractDomain] = {}
    
    def set_var(self, var: str, value: AbstractDomain):
        self.vars[var] = value
    
    def get_var(self, var: str) -> AbstractDomain:
        return self.vars.get(var, self.domain_class(0, 0, self.m, self.n).top())
    
    def bottom(self) -> 'AbstractState':
        """Smashed bottom: all variables are bottom"""
        state = AbstractState(self.domain_class, self.m, self.n)
        for var in self.vars:
            state.set_var(var, self.domain_class(1, 0, self.m, self.n).bottom())
        return state
    
    def is_bottom(self) -> bool:
        """Check if any variable is bottom"""
        return any(val.is_bottom() for val in self.vars.values())
    
    def leq(self, other: 'AbstractState') -> bool:
        """Partial order component-wise"""
        all_vars = set(self.vars.keys()) | set(other.vars.keys())
        for var in all_vars:
            if not self.get_var(var).leq(other.get_var(var)):
                return False
        return True
    
    def join(self, other: 'AbstractState') -> 'AbstractState':
        """Component-wise join"""
        result = AbstractState(self.domain_class, self.m, self.n)
        all_vars = set(self.vars.keys()) | set(other.vars.keys())
        for var in all_vars:
            result.set_var(var, self.get_var(var).join(other.get_var(var)))
        return result
    
    def meet(self, other: 'AbstractState') -> 'AbstractState':
        """Component-wise meet"""
        result = AbstractState(self.domain_class, self.m, self.n)
        all_vars = set(self.vars.keys()) | set(other.vars.keys())
        for var in all_vars:
            result.set_var(var, self.get_var(var).meet(other.get_var(var)))
        return result
    
    def widen(self, other: 'AbstractState') -> 'AbstractState':
        """Component-wise widening"""
        result = AbstractState(self.domain_class, self.m, self.n)
        all_vars = set(self.vars.keys()) | set(other.vars.keys())
        for var in all_vars:
            result.set_var(var, self.get_var(var).widen(other.get_var(var)))
        return result
    
    def narrow(self, other: 'AbstractState') -> 'AbstractState':
        """Component-wise narrowing"""
        result = AbstractState(self.domain_class, self.m, self.n)
        all_vars = set(self.vars.keys()) | set(other.vars.keys())
        for var in all_vars:
            result.set_var(var, self.get_var(var).narrow(other.get_var(var)))
        return result
    
    def copy(self) -> 'AbstractState':
        """Create a deep copy"""
        new_state = AbstractState(self.domain_class, self.m, self.n)
        new_state.vars = {var: val for var, val in self.vars.items()}
        return new_state
    
    def __str__(self) -> str:
        if not self.vars:
            return "{}"
        items = [f"{var}: {val}" for var, val in sorted(self.vars.items())]
        return "{" + ", ".join(items) + "}"

# ============================================================================
# 5. CONTROL FLOW GRAPH (CFG)
# ============================================================================

class CFGNode:
    """Node in Control Flow Graph"""
    
    def __init__(self, stmt: Optional[Stmt] = None, label: str = ""):
        self.stmt = stmt
        self.label = label or "?"  # CFG gives each statement a unique label
        self.successors: List['CFGNode'] = []
        self.predecessors: List['CFGNode'] = []
    
    def add_successor(self, node: 'CFGNode'):
        if node not in self.successors:
            self.successors.append(node)
            node.predecessors.append(self)
    
    def __str__(self):
        stmt_str = str(self.stmt) if self.stmt else "ENTRY/EXIT"
        return f"{self.label}: {stmt_str}"

class CFG:
    """Control Flow Graph for While programs"""
    
    def __init__(self, program: Stmt):
        self.program = program
        self.nodes: List[CFGNode] = []
        self.entry: Optional[CFGNode] = None
        self.exit: Optional[CFGNode] = None
        self._label_count = 0
        self.build_cfg()
    
    def _new_label(self) -> str:
        self._label_count += 1
        return f"L{self._label_count}"
    
    def build_cfg(self):
        """Build CFG from program"""
        entry_node = CFGNode(None, "entry")
        exit_node = CFGNode(None, "exit")
        
        self.nodes.append(entry_node)
        self.entry = entry_node
        
        # Recursively build CFG
        last_nodes = self._build_cfg_stmt(self.program, [entry_node])
        
        # Connect last nodes to exit
        for node in last_nodes:
            node.add_successor(exit_node)
        
        self.nodes.append(exit_node)
        self.exit = exit_node
    
    def _build_cfg_stmt(self, stmt: Stmt, incoming: List[CFGNode]) -> List[CFGNode]:
        """Build CFG for a statement, return outgoing nodes"""
        
        if isinstance(stmt, Assign) or isinstance(stmt, Skip):
            node = CFGNode(stmt, self._new_label())
            self.nodes.append(node)
            for inc in incoming:
                inc.add_successor(node)
            return [node]
        
        elif isinstance(stmt, Seq):
            # Process first statement
            mid_nodes = self._build_cfg_stmt(stmt.first, incoming)
            # Process second statement
            return self._build_cfg_stmt(stmt.second, mid_nodes)
        
        elif isinstance(stmt, If):
            node = CFGNode(stmt, self._new_label())
            self.nodes.append(node)
            for inc in incoming:
                inc.add_successor(node)
            
            # Then branch
            then_nodes = self._build_cfg_stmt(stmt.then_branch, [node])
            # Else branch
            else_nodes = self._build_cfg_stmt(stmt.else_branch, [node])
            
            return then_nodes + else_nodes
        
        elif isinstance(stmt, While):
            # Create loop header node
            header = CFGNode(stmt, self._new_label())
            self.nodes.append(header)
            
            # Connect incoming nodes to header
            for inc in incoming:
                inc.add_successor(header)
            
            # Process loop body
            body_nodes = self._build_cfg_stmt(stmt.body, [header])
            
            # Connect body back to header (loop)
            for body_node in body_nodes:
                body_node.add_successor(header)
            
            # Create exit node for when condition is false
            exit_node = CFGNode(None, f"exit_{header.label}")
            self.nodes.append(exit_node)
            header.add_successor(exit_node)
            
            return [exit_node]
        
        return incoming
    
    def get_nodes(self) -> List[CFGNode]:
        return self.nodes
    
    def display(self):
        """Display the CFG"""
        print("=" * 60)
        print("CONTROL FLOW GRAPH")
        print("=" * 60)
        for node in self.nodes:
            preds = ", ".join(p.label for p in node.predecessors)
            succs = ", ".join(s.label for s in node.successors)
            print(f"{node.label:10} | Pred: [{preds:20}] | Succ: [{succs:20}] | {node}")

# ============================================================================
# 6. ABSTRACT INTERPRETER
# ============================================================================

class AbstractInterpreter:
    """Main abstract interpreter"""
    
    def __init__(self, domain_class, m: int = -float('inf'), n: int = float('inf'),
                 use_widening: bool = True, use_narrowing: bool = False,
                 max_iterations: int = 100):
        self.domain_class = domain_class
        self.m = m
        self.n = n
        self.use_widening = use_widening
        self.use_narrowing = use_narrowing
        self.max_iterations = max_iterations
        
        # For threshold widening
        self.thresholds: Set[int] = set()
        
        # Statements where a division by zero is possible: label -> statement
        self.alarms: Dict[str, Stmt] = {}
        self._current_node: Optional[CFGNode] = None
    
    def extract_constants(self, program: Stmt) -> Set[int]:
        """Extract all integer constants from program for threshold widening"""
        constants = set()
        
        def visit_exp(exp):
            if isinstance(exp, Num):
                constants.add(exp.value)
            elif isinstance(exp, (Add, Sub, Mul, Div)):
                visit_exp(exp.left)
                visit_exp(exp.right)
            elif isinstance(exp, Var):
                pass
        
        def visit_bexp(bexp):
            if isinstance(bexp, (Eq, Leq)):
                visit_exp(bexp.left)
                visit_exp(bexp.right)
            elif isinstance(bexp, (Not, And, Or)):
                visit_bexp(bexp.exp if isinstance(bexp, Not) else bexp.left)
                if not isinstance(bexp, Not):
                    visit_bexp(bexp.right)
        
        def visit_stmt(stmt):
            if isinstance(stmt, Assign):
                visit_exp(stmt.exp)
            elif isinstance(stmt, Seq):
                visit_stmt(stmt.first)
                visit_stmt(stmt.second)
            elif isinstance(stmt, If):
                visit_bexp(stmt.cond)
                visit_stmt(stmt.then_branch)
                visit_stmt(stmt.else_branch)
            elif isinstance(stmt, While):
                visit_bexp(stmt.cond)
                visit_stmt(stmt.body)
        
        visit_stmt(program)
        return constants
    
    def analyze(self, program: Stmt, init_state: AbstractState) -> Dict[str, AbstractState]:
        """
        Main analysis function
        Returns mapping from node labels to abstract states
        """
        # Extract constants for threshold widening
        self.thresholds = self.extract_constants(program)
        self.alarms = {}
        
        # Build CFG
        cfg = CFG(program)
        nodes = cfg.get_nodes()
        
        # Initialize worklist and results
        worklist = [cfg.entry]
        results: Dict[str, AbstractState] = {}
        
        # Initialize entry node with initial state
        if cfg.entry:
            results[cfg.entry.label] = init_state
        
        # Initialize other nodes with bottom
        for node in nodes:
            if node.label not in results:
                results[node.label] = init_state.bottom()
        
        iteration = 0
        changed = True
        
        # Main fixpoint iteration loop
        while worklist and iteration < self.max_iterations:
            iteration += 1
            node = worklist.pop(0)
            current_state = results[node.label].copy()
            
            # Apply transfer function for this node
            new_state = self.transfer(node, current_state)
            
            # Propagate to successors
            for succ in node.successors:
                old_succ_state = results[succ.label]
                
                # Join with existing state
                joined = old_succ_state.join(new_state)
                
                # Apply widening if needed
                if self.use_widening and node in succ.predecessors:  # Back edge
                    if self.thresholds:
                        # Apply threshold widening component-wise
                        widened_state = AbstractState(self.domain_class, self.m, self.n)
                        all_vars = set(old_succ_state.vars.keys()) | set(joined.vars.keys())
                        for var in all_vars:
                            old_val = old_succ_state.get_var(var)
                            new_val = joined.get_var(var)
                            if isinstance(old_val, Interval) and isinstance(new_val, Interval):
                                widened_val = old_val.widen_thresholds(new_val, self.thresholds)
                                widened_state.set_var(var, widened_val)
                            else:
                                widened_state.set_var(var, new_val)
                        joined = widened_state
                    else:
                        joined = old_succ_state.widen(joined)
                
                # Check if state changed
                if not joined.leq(old_succ_state):
                    results[succ.label] = joined
                    if succ not in worklist:
                        worklist.append(succ)
            
            if iteration >= self.max_iterations:
                print(f"Warning: Maximum iterations ({self.max_iterations}) reached")
                break
        
        # Optional narrowing phase
        if self.use_narrowing:
            results = self.narrowing_phase(cfg, results)
        
        return results
    
    def transfer(self, node: CFGNode, state: AbstractState) -> AbstractState:
        """Abstract transfer function for a CFG node"""
        self._current_node = node
        if not node.stmt:
            return state  # Entry/exit node
        
        stmt = node.stmt
        
        if isinstance(stmt, Assign):
            # Evaluate RHS abstractly
            rhs_val = self.eval_aexp(stmt.exp, state)
            new_state = state.copy()
            new_state.set_var(stmt.var, rhs_val)
            return new_state
        
        elif isinstance(stmt, Skip):
            return state
        
        elif isinstance(stmt, If):
            # Evaluate condition
            cond_val = self.eval_bexp(stmt.cond, state)
            
            if cond_val == "true":
                # Take then branch
                return state
            elif cond_val == "false":
                # Take else branch  
                return state
            else:
                # Unknown - keep both possibilities
                return state
        
        elif isinstance(stmt, While):
            # The condition is evaluated for its divisions, not used to refine the state
            self.eval_bexp(stmt.cond, state)
            return state
        
        return state
    
    def eval_aexp(self, exp: AExp, state: AbstractState) -> AbstractDomain:
        """Evaluate arithmetic expression abstractly"""
        if isinstance(exp, Num):
            return self.domain_class(exp.value, exp.value, self.m, self.n)
        
        elif isinstance(exp, Var):
            return state.get_var(exp.name)
        
        elif isinstance(exp, Add):
            left = self.eval_aexp(exp.left, state)
            right = self.eval_aexp(exp.right, state)
            if isinstance(left, Interval) and isinstance(right, Interval):
                return left.add(right)
            return left.join(right)  # Fallback
        
        elif isinstance(exp, Sub):
            left = self.eval_aexp(exp.left, state)
            right = self.eval_aexp(exp.right, state)
            if isinstance(left, Interval) and isinstance(right, Interval):
                return left.sub(right)
            return left.join(right)
        
        elif isinstance(exp, Mul):
            left = self.eval_aexp(exp.left, state)
            right = self.eval_aexp(exp.right, state)
            if isinstance(left, Interval) and isinstance(right, Interval):
                return left.mul(right)
            return left.join(right)
        
        elif isinstance(exp, Div):
            left = self.eval_aexp(exp.left, state)
            right = self.eval_aexp(exp.right, state)
            if isinstance(left, Interval) and isinstance(right, Interval):
                if right.contains_zero() and not left.is_bottom() and self._current_node:
                    self.alarms[self._current_node.label] = self._current_node.stmt
                return left.div(right)
            return left.join(right)
        
        # Default: return top
        return self.domain_class(0, 0, self.m, self.n).top()
    
    def eval_bexp(self, exp: BExp, state: AbstractState) -> str:
        """
        Evaluate boolean expression abstractly
        Returns: "true", "false", or "unknown"
        """
        if isinstance(exp, Bool):
            return "true" if exp.value else "false"
        
        elif isinstance(exp, Eq):
            left = self.eval_aexp(exp.left, state)
            right = self.eval_aexp(exp.right, state)
            
            # If intervals don't overlap, definitely false
            if isinstance(left, Interval) and isinstance(right, Interval):
                if left.is_bottom() or right.is_bottom():
                    return "false"
                if left.lower == left.upper == right.lower == right.upper:
                    if left.lower == right.lower:
                        return "true"
                if left.upper < right.lower or right.upper < left.lower:
                    return "false"
            
            return "unknown"
        
        elif isinstance(exp, Leq):
            left = self.eval_aexp(exp.left, state)
            right = self.eval_aexp(exp.right, state)
            
            if isinstance(left, Interval) and isinstance(right, Interval):
                if left.is_bottom() or right.is_bottom():
                    return "false"
                if left.upper <= right.lower:
                    return "true"
                if left.lower > right.upper:
                    return "false"
            
            return "unknown"
        
        elif isinstance(exp, Not):
            inner = self.eval_bexp(exp.exp, state)
            if inner == "true":
                return "false"
            elif inner == "false":
                return "true"
            else:
                return "unknown"
        
        elif isinstance(exp, And):
            left = self.eval_bexp(exp.left, state)
            right = self.eval_bexp(exp.right, state)
            
            if left == "false" or right == "false":
                return "false"
            elif left == "true" and right == "true":
                return "true"
            else:
                return "unknown"
        
        elif isinstance(exp, Or):
            left = self.eval_bexp(exp.left, state)
            right = self.eval_bexp(exp.right, state)
            
            if left == "true" or right == "true":
                return "true"
            elif left == "false" and right == "false":
                return "false"
            else:
                return "unknown"
        
        return "unknown"
    
    def narrowing_phase(self, cfg: CFG, results: Dict[str, AbstractState]) -> Dict[str, AbstractState]:
        """Apply narrowing operator to improve precision"""
        print("Applying narrowing phase...")
        for _ in range(3):  # Fixed number of narrowing iterations
            for node in cfg.get_nodes():
                if node.stmt and isinstance(node.stmt, While):
                    # Improve precision at loop heads
                    if node.label in results:
                        # Meet with previous iteration
                        for pred in node.predecessors:
                            if pred.label in results:
                                old_state = results[node.label]
                                pred_state = results[pred.label]
                                narrowed = old_state.narrow(pred_state)
                                if not narrowed.leq(old_state):
                                    results[node.label] = narrowed
        return results
    
    def display_results(self, results: Dict[str, AbstractState], cfg: CFG):
        """Display analysis results"""
        print("\n" + "=" * 60)
        print("ABSTRACT INTERPRETATION RESULTS")
        print("=" * 60)
        print(f"Domain: Interval_{self.m},{self.n}")
        print(f"Widening: {'Enabled' if self.use_widening else 'Disabled'}")
        print(f"Thresholds: {sorted(self.thresholds)}")
        print()
        
        for node in cfg.get_nodes():
            if node.label in results:
                state = results[node.label]
                if not state.is_bottom():
                    print(f"{node.label:10}: {state}")

# ============================================================================
# 7. PARSER (SIMPLIFIED)
# ============================================================================

class ParseError(ValueError):
    """The program does not follow the While syntax"""

class Parser:
    """
    Recursive descent parser for the While language
    
    stmts  ::= stmt (';' stmt)* [';']
    stmt   ::= VAR ':=' aexp | skip | '(' stmts ')'
             | if bexp then stmt else stmt | while bexp do stmt
    bexp   ::= band (('∨' | '||') band)*
    band   ::= bnot (('∧' | '&&') bnot)*
    bnot   ::= ('¬' | '!') bnot | true | false | '(' bexp ')' | aexp CMP aexp
    aexp   ::= term (('+' | '-') term)*
    term   ::= factor (('*' | '÷' | '/') factor)*
    factor ::= NUM | VAR | '-' factor | '(' aexp ')'
    CMP    ::= '=' | '≤' | '<=' | '<' | '≥' | '>=' | '>'
    """
    
    TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_]\w*)|(:=|<=|>=|&&|\|\||[-+*/÷=≤≥<>¬!∧∨();]))")
    KEYWORDS = {"while", "do", "if", "then", "else", "skip", "true", "false"}
    
    def __init__(self, code: str):
        self.tokens: List[str] = []
        self.pos = 0
        code = code.rstrip()
        index = 0
        while index < len(code):
            match = self.TOKEN.match(code, index)
            if not match:
                raise ParseError(f"Unexpected character: {code[index:].strip()[0]!r}")
            self.tokens.append(match.group().strip())
            index = match.end()
    
    @staticmethod
    def parse_program(code: str) -> Stmt:
        """Parse a While program from string"""
        parser = Parser(code)
        program = parser._stmts()
        if parser._peek() is not None:
            raise ParseError(f"Unexpected token: {parser._peek()!r}")
        return program
    
    def _peek(self) -> Optional[str]:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None
    
    def _accept(self, *expected: str) -> Optional[str]:
        """Consume and return the next token if it is one of those expected"""
        token = self._peek()
        if token in expected:
            self.pos += 1
            return token
        return None
    
    def _expect(self, expected: str):
        if not self._accept(expected):
            raise ParseError(f"Expected {expected!r}, found {self._peek()!r}")
    
    def _stmts(self) -> Stmt:
        result = self._stmt()
        while self._accept(";"):
            if self._peek() in (None, ")"):
                break
            result = Seq(result, self._stmt())
        return result
    
    def _stmt(self) -> Stmt:
        if self._accept("("):
            body = self._stmts()
            self._expect(")")
            return body
        if self._accept("skip"):
            return Skip()
        if self._accept("while"):
            cond = self._bexp()
            self._expect("do")
            return While(cond, self._stmt())
        if self._accept("if"):
            cond = self._bexp()
            self._expect("then")
            then_branch = self._stmt()
            self._expect("else")
            return If(cond, then_branch, self._stmt())
        var = self._variable()
        self._expect(":=")
        return Assign(var, self._aexp())
    
    def _variable(self) -> str:
        token = self._peek()
        if token is None or token in self.KEYWORDS or not (token[0].isalpha() or token[0] == "_"):
            raise ParseError(f"Expected a variable, found {token!r}")
        self.pos += 1
        return token
    
    def _bexp(self) -> BExp:
        left = self._band()
        while self._accept("∨", "||"):
            left = Or(left, self._band())
        return left
    
    def _band(self) -> BExp:
        left = self._bnot()
        while self._accept("∧", "&&"):
            left = And(left, self._bnot())
        return left
    
    def _bnot(self) -> BExp:
        if self._accept("¬", "!"):
            return Not(self._bnot())
        if self._accept("true"):
            return Bool(True)
        if self._accept("false"):
            return Bool(False)
        if self._peek() == "(":
            # '(' opens either a condition or an arithmetic expression: try both
            start = self.pos
            try:
                return self._comparison()
            except ParseError:
                self.pos = start
            self._expect("(")
            inner = self._bexp()
            self._expect(")")
            return inner
        return self._comparison()
    
    def _comparison(self) -> BExp:
        left = self._aexp()
        operator = self._accept("=", "≤", "<=", "<", "≥", ">=", ">")
        if not operator:
            raise ParseError(f"Expected a comparison, found {self._peek()!r}")
        right = self._aexp()
        if operator == "=":
            return Eq(left, right)
        if operator in ("≤", "<="):
            return Leq(left, right)
        if operator in ("≥", ">="):
            return Leq(right, left)
        if operator == "<":
            return Not(Leq(right, left))
        return Not(Leq(left, right))
    
    def _aexp(self) -> AExp:
        left = self._term()
        while True:
            operator = self._accept("+", "-")
            if not operator:
                return left
            left = (Add if operator == "+" else Sub)(left, self._term())
    
    def _term(self) -> AExp:
        left = self._factor()
        while True:
            operator = self._accept("*", "÷", "/")
            if not operator:
                return left
            left = (Mul if operator == "*" else Div)(left, self._factor())
    
    def _factor(self) -> AExp:
        if self._accept("-"):
            inner = self._factor()
            return Num(-inner.value) if isinstance(inner, Num) else Sub(Num(0), inner)
        if self._accept("("):
            inner = self._aexp()
            self._expect(")")
            return inner
        token = self._peek()
        if token is not None and token.isdigit():
            self.pos += 1
            return Num(int(token))
        return Var(self._variable())

# ============================================================================
# 8. EXAMPLE PROGRAMS AND TESTING
# ============================================================================

def example1():
    """Example 1: Simple loop"""
    print("=" * 60)
    print("EXAMPLE 1: x := 0; while x < 10 do x := x + 1")
    print("=" * 60)
    
    # Parse program
    code = "x := 0; while x < 10 do x := x + 1"
    program = Parser.parse_program(code)
    print(f"Program: {program}")
    
    # Create abstract interpreter with intervals [-∞, +∞]
    ai = AbstractInterpreter(Interval, use_widening=True, use_narrowing=True)
    
    # Initial state: x is unknown
    init_state = AbstractState(Interval)
    init_state.set_var("x", Interval(-float('inf'), float('inf'), -float('inf'), float('inf')).top())
    
    # Build CFG
    cfg = CFG(program)
    cfg.display()
    
    # Run analysis
    results = ai.analyze(program, init_state)
    
    # Display results
    ai.display_results(results, cfg)
    
    print("\nFinal state at exit:")
    if cfg.exit and cfg.exit.label in results:
        print(results[cfg.exit.label])

def example2():
    """Example 2: Division by zero detection"""
    print("\n" + "=" * 60)
    print("EXAMPLE 2: Division by zero detection")
    print("=" * 60)
    
    code = """
    x := 5;
    y := 0;
    z := x ÷ y
    """
    program = Parser.parse_program(code)
    print(f"Program: {program}")
    
    # Use bounded intervals [-100, 100]
    ai = AbstractInterpreter(Interval, m=-100, n=100, use_widening=False)
    
    init_state = AbstractState(Interval, -100, 100)
    init_state.set_var("x", Interval(-100, 100, -100, 100).top())
    init_state.set_var("y", Interval(-100, 100, -100, 100).top())
    init_state.set_var("z", Interval(-100, 100, -100, 100).top())
    
    cfg = CFG(program)
    results = ai.analyze(program, init_state)
    
    ai.display_results(results, cfg)
    
    # Check for division by zero
    print("\nDivision-by-zero analysis:")
    for label, stmt in ai.alarms.items():
        print(f"⚠️  Possible division by zero at {label}: {stmt}")

def example3():
    """Example 3: Bounded intervals without widening"""
    print("\n" + "=" * 60)
    print("EXAMPLE 3: Bounded intervals Int_{-10,10} (no widening needed)")
    print("=" * 60)
    
    code = "x := 0; while x ≤ 5 do x := x + 1"
    program = Parser.parse_program(code)
    
    # Use bounded domain where m,n ∈ Z
    ai = AbstractInterpreter(Interval, m=-10, n=10, use_widening=False)
    
    init_state = AbstractState(Interval, -10, 10)
    init_state.set_var("x", Interval(0, 0, -10, 10))
    
    cfg = CFG(program)
    results = ai.analyze(program, init_state)
    
    ai.display_results(results, cfg)

def example4():
    """Example 4: Widening with thresholds"""
    print("\n" + "=" * 60)
    print("EXAMPLE 4: Widening with thresholds")
    print("=" * 60)
    
    code = """
    x := 0;
    while x ≤ 100 do (
        x := x + 7
    )
    """
    program = Parser.parse_program(code)
    
    ai = AbstractInterpreter(Interval, use_widening=True)
    
    init_state = AbstractState(Interval)
    init_state.set_var("x", Interval(0, 0, -float('inf'), float('inf')))
    
    cfg = CFG(program)
    results = ai.analyze(program, init_state)
    
    ai.display_results(results, cfg)

# ============================================================================
# 9. MAIN EXECUTION
# ============================================================================

if __name__ == "__main__":
    print("ABSTRACT INTERPRETER FOR WHILE LANGUAGE")
    print("Victor Brement - Software Verification Course 2025-2026")
    print()
    
    # Run examples
    example1()
    example2()
    example3()
    example4()
    
    print("\n" + "=" * 60)
    print("ANALYSIS COMPLETE")
    print("=" * 60)