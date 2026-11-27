import Std

/-! Binder-free proof skeletons isolate the cost of textual duplication.
    This is not a substitution theorem for dependent terms. -/
namespace DPT

inductive Tree where
  | leaf : Tree
  | hole : Tree
  | node : Tree → Tree → Tree
  deriving Repr, DecidableEq

def Tree.size : Tree → Nat
  | .leaf => 1
  | .hole => 1
  | .node l r => l.size + r.size + 1

def Tree.holes : Tree → Nat
  | .leaf => 0
  | .hole => 1
  | .node l r => l.holes + r.holes

def Tree.plug (t : Tree) (u : Tree) : Tree :=
  match t with
  | .leaf => .leaf
  | .hole => u
  | .node l r => .node (l.plug u) (r.plug u)

/-- Exact replacement accounting, with no truncated subtraction. -/
theorem Tree.size_plug (t u : Tree) :
    (t.plug u).size + t.holes = t.size + t.holes * u.size := by
  induction t with
  | leaf => simp [Tree.plug, Tree.size, Tree.holes]
  | hole => simp [Tree.plug, Tree.size, Tree.holes] <;> omega
  | node l r ihl ihr =>
    simp only [Tree.plug, Tree.size, Tree.holes, Nat.add_mul]
    omega

/-- Expansion of a chain of shared definitions x_{n+1} = node x_n x_n. -/
def duplicate : Nat → Tree
  | 0 => .leaf
  | n + 1 => .node (duplicate n) (duplicate n)

theorem duplicate_size (n : Nat) : (duplicate n).size + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (duplicate n).size + (duplicate n).size + 1 + 1 = 2 ^ ((n + 1) + 1)
    rw [Nat.pow_succ]
    omega

end DPT
