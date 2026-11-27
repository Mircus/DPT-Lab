import DPT.Examples
import DPT.Spectra.Basis

/-! Concrete checks for the v0.4 feasibility-spectra layer. -/
namespace DPT.SpectraExamples

open DPT Profile

/-- Two-coordinate profile `(a, b)`. -/
def pr (a b : Nat) : Profile 2 := fun i => if i.val = 0 then a else b

/-! ## Scalar recovery on the v0.2 example -/

example : mpProof.vcost unitWeights 0 = 3 := rfl
example : FeasibleV unitWeights ctx b (const 3) := feasibleV_unit_iff.mpr (good.accept_sound 3 (by decide))

/-! ## Two incomparable routes (the paper's (2,10) / (7,3) example)

`Q` follows from `[P → Q, P, Q ∧ Q]` by modus ponens or by projection. Under the
cost model below (hypotheses free, `→E` costs (2,10), `∧E₁` costs (7,3)) the two
routes have incomparable profiles. -/

def P : Formula := .atom 0
def Q : Formula := .atom 1
def Γ₂ : List Formula := [.impl P Q, P, .conj Q Q]

def w₂ : Weights 2
  | .hyp => zero
  | .impE => pr 2 10
  | .andL => pr 7 3
  | _ => pr 1 1

def viaMP : Derivation Γ₂ Q := .impE (A := P) (.hyp (by simp [Γ₂])) (.hyp (by simp [Γ₂]))
def viaProj : Derivation Γ₂ Q := .andL (B := Q) (.hyp (by simp [Γ₂]))

example : viaMP.vcost w₂ 0 = 2 ∧ viaMP.vcost w₂ 1 = 10 := ⟨rfl, rfl⟩
example : viaProj.vcost w₂ 0 = 7 ∧ viaProj.vcost w₂ 1 = 3 := ⟨rfl, rfl⟩
/-- Incomparable. -/
example : ¬ viaMP.vcost w₂ ≤ viaProj.vcost w₂ ∧ ¬ viaProj.vcost w₂ ≤ viaMP.vcost w₂ := by decide
/-- Budget (5,5) admits neither route; (8,5) admits the projection route. -/
example : ¬ viaMP.vcost w₂ ≤ pr 5 5 ∧ ¬ viaProj.vcost w₂ ≤ pr 5 5 := by decide
example : FeasibleV w₂ Γ₂ Q (pr 8 5) := ⟨viaProj, by decide⟩
/-- Monotone scalarizations disagree: ℓ¹ prefers the projection route (10 < 12),
    the first coordinate alone prefers the MP route (2 < 7). A scalar score is a
    policy-dependent view of the frontier. -/
example : total (viaProj.vcost w₂) = 10 ∧ total (viaMP.vcost w₂) = 12 := ⟨rfl, rfl⟩
example : viaMP.vcost w₂ 0 < viaProj.vcost w₂ 0 := by decide

/-! ## The conjunction upper bound can be far from tight

From `[A ∧ B]`, `m(A ∧ B) = 1` while `m(A) + m(B) + 1 = 5`. -/

def A₀ : Formula := .atom 0
def B₀ : Formula := .atom 1
def Γ₃ : List Formula := [.conj A₀ B₀]

theorem cost_pos (p : Derivation Γ A) : 1 ≤ p.cost := by
  cases p <;> simp [Derivation.cost]

theorem min_conj : IsMinCost Γ₃ (.conj A₀ B₀) 1 :=
  ⟨⟨.hyp (by simp [Γ₃]), rfl⟩, cost_pos⟩

/-- A one-node derivation is a hypothesis, and `A₀ ∉ Γ₃`. -/
theorem two_le_of_not_mem {X : Formula} (hX : X ∉ Γ₃) (p : Derivation Γ₃ X) : 2 ≤ p.cost := by
  cases p with
  | hyp h => exact absurd h hX
  | impI q => have := cost_pos q; simp [Derivation.cost]; omega
  | impE f a => have := cost_pos f; simp [Derivation.cost]; omega
  | andI f a => have := cost_pos f; simp [Derivation.cost]; omega
  | andL q => have := cost_pos q; simp [Derivation.cost]; omega
  | andR q => have := cost_pos q; simp [Derivation.cost]; omega
  | botE q => have := cost_pos q; simp [Derivation.cost]; omega

theorem min_A : IsMinCost Γ₃ A₀ 2 :=
  ⟨⟨.andL (B := B₀) (.hyp (by simp [Γ₃])), rfl⟩, two_le_of_not_mem (by simp [Γ₃, A₀, B₀])⟩
theorem min_B : IsMinCost Γ₃ B₀ 2 :=
  ⟨⟨.andR (A := A₀) (.hyp (by simp [Γ₃])), rfl⟩, two_le_of_not_mem (by simp [Γ₃, A₀, B₀])⟩

/-- Here `max(m_A, m_B) ≤ m_{A∧B} + 1` is tight (2 ≤ 2) and
    `m_{A∧B} ≤ m_A + m_B + 1` is slack (1 ≤ 5). -/
theorem conj_gap : IsMinCost Γ₃ (.conj A₀ B₀) 1 ∧ IsMinCost Γ₃ A₀ 2 ∧ IsMinCost Γ₃ B₀ 2 :=
  ⟨min_conj, min_A, min_B⟩

/-! ## A finite basis, computed

Minimization removes the dominated profile (8,12); the result is the basis of
the upward closure of the two routes of Example 5.4. -/

example : minimize [pr 2 10, pr 7 3, pr 8 12] = [pr 2 10, pr 7 3] := rfl

def twoRoutes (x : Profile 2) : Prop := pr 2 10 ≤ x ∨ pr 7 3 ≤ x

theorem twoRoutes_basis : IsBasis twoRoutes [pr 2 10, pr 7 3] := by
  have h : minimize [pr 2 10, pr 7 3, pr 8 12] = [pr 2 10, pr 7 3] := rfl
  rw [← h]
  refine isBasis_minimize ⟨fun g hg => ?_, fun s hs => ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl (le_refl _)
    · exact Or.inr (le_refl _)
    · exact Or.inl (by decide)
  · rcases hs with h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩

/-- The empty spectrum has the empty basis. -/
example : IsBasis (fun _ : Profile 2 => False) [] :=
  isBasis_minimize (G := []) ⟨fun _ h => by simp at h, fun _ h => h.elim⟩

end DPT.SpectraExamples
