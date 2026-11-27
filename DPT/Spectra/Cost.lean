import DPT.Core
import DPT.Spectra.Profile

/-! # Rule-weighted vector costs

A cost model is an assignment of a profile `w r : Profile k` to every inference
rule `r`. The cost of a derivation is the sum of the weights of its nodes. This
is the paper's `C(d) = κ_{r(d)} ⊕ ⨁ C(premises)` for the resource algebra ℕ^k.

The v0.2 scalar theory is the special case `k = 1` with every weight `1`
(`vcost_unit`), and more generally any coordinate whose weights are all `1`
(`vcost_coord_unit`). The existing `Derivation.cost` is unchanged. -/
namespace DPT

/-- Inference rules of the propositional calculus in `DPT.Core`. -/
inductive Rule where
  | hyp | impI | impE | andI | andL | andR | botE
  deriving DecidableEq, Repr

/-- A cost model: one overhead profile per rule. -/
def Weights (k : Nat) := Rule → Profile k

/-- The scalar unit-charge model of v0.2. -/
def unitWeights : Weights 1 := fun _ => Profile.const 1

/-- Rule-weighted vector cost of a derivation. -/
def Derivation.vcost (w : Weights k) : Derivation Γ A → Profile k
  | .hyp _ => w .hyp
  | .impI p => p.vcost w + w .impI
  | .impE p q => p.vcost w + q.vcost w + w .impE
  | .andI p q => p.vcost w + q.vcost w + w .andI
  | .andL p => p.vcost w + w .andL
  | .andR p => p.vcost w + w .andR
  | .botE p => p.vcost w + w .botE

/-- Any coordinate in which every rule costs one is the v0.2 node count. -/
theorem Derivation.vcost_coord_unit (w : Weights k) (i : Fin k) (hw : ∀ r, w r i = 1)
    (p : Derivation Γ A) : p.vcost w i = p.cost := by
  induction p with
  | hyp _ => simp [vcost, cost, hw]
  | impI _ ih => simp [vcost, cost, hw, ih]
  | impE _ _ ihp ihq => simp [vcost, cost, hw, ihp, ihq]
  | andI _ _ ihp ihq => simp [vcost, cost, hw, ihp, ihq]
  | andL _ ih => simp [vcost, cost, hw, ih]
  | andR _ ih => simp [vcost, cost, hw, ih]
  | botE _ ih => simp [vcost, cost, hw, ih]

/-- Scalar recovery: the one-dimensional unit model is the original cost. -/
theorem Derivation.vcost_unit (p : Derivation Γ A) : p.vcost unitWeights 0 = p.cost :=
  p.vcost_coord_unit unitWeights 0 (fun _ => rfl)

end DPT
