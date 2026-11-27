import DPT.Policy
import DPT.Spectra.Cost

/-! # Feasibility regions, dominance and composition

Fix a cost model `w : Weights k`. For a sequent `Γ ⊢ A`:

* `Attainable w Γ A c` says that some derivation has cost exactly `c`;
* `FeasibleV w Γ A b` says that some derivation has cost `≤ b` (componentwise).

The feasibility region `{b | FeasibleV w Γ A b}` is the upward closure of the
attainable set. All results here are constructive. -/
namespace DPT

open Profile

def Attainable (w : Weights k) (Γ : List Formula) (A : Formula) (c : Profile k) : Prop :=
  ∃ p : Derivation Γ A, p.vcost w = c

def FeasibleV (w : Weights k) (Γ : List Formula) (A : Formula) (b : Profile k) : Prop :=
  ∃ p : Derivation Γ A, p.vcost w ≤ b

/-! ## Upward-closed regions -/

theorem feasibleV_upward (h : FeasibleV w Γ A b) (hb : b ≤ b') : FeasibleV w Γ A b' := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, le_trans hp hb⟩

/-- The feasible region is exactly the upward closure of the attainable set. -/
theorem feasibleV_iff_upClosure :
    FeasibleV w Γ A b ↔ ∃ c, Attainable w Γ A c ∧ c ≤ b := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, ⟨p, rfl⟩, hp⟩
  · rintro ⟨c, ⟨p, rfl⟩, hc⟩
    exact ⟨p, hc⟩

/-- Feasibility under any cost model implies semantic validity (Budget law (2)). -/
theorem feasibleV_sound (h : FeasibleV w Γ A b) (v : Nat → Prop) (hs : Satisfies v Γ) :
    A.eval v := by
  obtain ⟨p, _⟩ := h
  exact p.sound v hs

/-- Every derivation lies in the region of its own cost (Budget law (4)). -/
theorem feasibleV_self (p : Derivation Γ A) : FeasibleV w Γ A (p.vcost w) :=
  ⟨p, le_refl _⟩

/-- Scalar recovery: with the unit model in dimension one, vector feasibility is the
    v0.2 `Feasible`. -/
theorem feasibleV_unit_iff : FeasibleV unitWeights Γ A (const n) ↔ Feasible Γ A n := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, by have := hp 0; rwa [Derivation.vcost_unit] at this⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, fun i => ?_⟩
    have hi : i = 0 := Fin.eq_of_val_eq (by omega)
    subst hi
    rw [Derivation.vcost_unit]
    exact hp

/-! ## Resource-sensitive composition (exact and in regions)

Costs compose additively with the rule overhead. These are the vector forms of
Budget law (3) and its analogues for conjunction. -/

theorem attainable_mp (hf : Attainable w Γ (.impl A B) c) (ha : Attainable w Γ A c') :
    Attainable w Γ B (c + c' + w .impE) := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨a, rfl⟩ := ha
  exact ⟨.impE f a, rfl⟩

theorem attainable_andI (ha : Attainable w Γ A c) (hb : Attainable w Γ B c') :
    Attainable w Γ (.conj A B) (c + c' + w .andI) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨.andI a b, rfl⟩

theorem attainable_andL (h : Attainable w Γ (.conj A B) c) : Attainable w Γ A (c + w .andL) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨.andL p, rfl⟩

theorem attainable_andR (h : Attainable w Γ (.conj A B) c) : Attainable w Γ B (c + w .andR) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨.andR p, rfl⟩

theorem feasibleV_mp (hf : FeasibleV w Γ (.impl A B) b) (ha : FeasibleV w Γ A b') :
    FeasibleV w Γ B (b + b' + w .impE) := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨a, ha⟩ := ha
  exact ⟨.impE f a, add_le_add (add_le_add hf ha) (le_refl _)⟩

theorem feasibleV_andI (ha : FeasibleV w Γ A b) (hb : FeasibleV w Γ B b') :
    FeasibleV w Γ (.conj A B) (b + b' + w .andI) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨c, hc⟩ := hb
  exact ⟨.andI a c, add_le_add (add_le_add ha hc) (le_refl _)⟩

theorem feasibleV_andL (h : FeasibleV w Γ (.conj A B) b) : FeasibleV w Γ A (b + w .andL) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.andL p, add_le_add hp (le_refl _)⟩

theorem feasibleV_andR (h : FeasibleV w Γ (.conj A B) b) : FeasibleV w Γ B (b + w .andR) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.andR p, add_le_add hp (le_refl _)⟩

/-! ## Structural policies and dominance -/

/-- An antitone, bounded integer score on profiles (a structural TTP on ℕ^k). -/
structure VPolicy (k : Nat) where
  cap : Nat
  score : Profile k → Nat
  bounded : ∀ c, score c ≤ cap
  antitone : ∀ {c c' : Profile k}, c ≤ c' → score c' ≤ score c

/-- A scalar policy composed with a scalarization that is monotone for the product
    order is a structural policy. Monotonicity of `σ` is exactly what is needed. -/
def VPolicy.ofScalar (δ : Policy) (σ : Profile k → Nat)
    (hσ : ∀ {c c' : Profile k}, c ≤ c' → σ c ≤ σ c') : VPolicy k where
  cap := δ.cap
  score c := δ.score (σ c)
  bounded _ := δ.bounded _
  antitone h := δ.antitone (hσ h)

/-- The ℓ¹ scalarization `total` is monotone, so it always yields a structural policy. -/
def VPolicy.ofTotal (δ : Policy) : VPolicy k := VPolicy.ofScalar δ total total_mono

/-- Threshold evidence `E_{b,t}` for vector budgets. -/
def AttainsV (δ : VPolicy k) (w : Weights k) (Γ : List Formula) (A : Formula)
    (b : Profile k) (t : Nat) : Prop :=
  ∃ p : Derivation Γ A, p.vcost w ≤ b ∧ t ≤ δ.score (p.vcost w)

/-- Dominance (paper, Proposition "Dominance and feasible evidence", first part):
    if `e`'s profile is below `d`'s, every budget admitting `d` admits `e`, and
    `e` scores at least as well. -/
theorem dominance (δ : VPolicy k) {d e : Derivation Γ A} (hed : e.vcost w ≤ d.vcost w)
    (hd : d.vcost w ≤ b) : e.vcost w ≤ b ∧ δ.score (d.vcost w) ≤ δ.score (e.vcost w) :=
  ⟨le_trans hed hd, δ.antitone hed⟩

theorem attainsV_budget_mono (h : AttainsV δ w Γ A b t) (hb : b ≤ b') : AttainsV δ w Γ A b' t := by
  obtain ⟨p, hp, ht⟩ := h
  exact ⟨p, le_trans hp hb, ht⟩

theorem attainsV_threshold_anti (h : AttainsV δ w Γ A b t) (ht : t' ≤ t) :
    AttainsV δ w Γ A b t' := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, hp, Nat.le_trans ht hs⟩

theorem attainsV_zero_iff : AttainsV δ w Γ A b 0 ↔ FeasibleV w Γ A b := by
  constructor
  · rintro ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp, Nat.zero_le _⟩

/-- Discarding dominated evidence never changes threshold evidence: if every
    derivation is dominated by one in a set `S`, then evidence from `S` suffices. -/
theorem attainsV_of_dominating (S : Derivation Γ A → Prop)
    (hS : ∀ d : Derivation Γ A, ∃ e, S e ∧ e.vcost w ≤ d.vcost w)
    (h : AttainsV δ w Γ A b t) :
    ∃ e, S e ∧ e.vcost w ≤ b ∧ t ≤ δ.score (e.vcost w) := by
  obtain ⟨d, hd, ht⟩ := h
  obtain ⟨e, he, hed⟩ := hS d
  obtain ⟨heb, hsc⟩ := dominance δ hed hd
  exact ⟨e, he, heb, Nat.le_trans ht hsc⟩

/-- Scalar recovery for threshold evidence. -/
theorem attainsV_unit_iff (δ : Policy) :
    AttainsV (VPolicy.ofScalar δ (fun c => c 0) (fun h => h 0)) unitWeights Γ A (const n) t
      ↔ Attains δ Γ A n t := by
  constructor
  · rintro ⟨p, hp, ht⟩
    refine ⟨p, ?_, ?_⟩
    · have := hp 0; rwa [Derivation.vcost_unit] at this
    · have : t ≤ δ.score (p.vcost unitWeights 0) := ht
      rwa [Derivation.vcost_unit] at this
  · rintro ⟨p, hp, ht⟩
    refine ⟨p, fun i => ?_, ?_⟩
    · have hi : i = 0 := Fin.eq_of_val_eq (by omega)
      subst hi
      rw [Derivation.vcost_unit]; exact hp
    · show t ≤ δ.score (p.vcost unitWeights 0)
      rw [Derivation.vcost_unit]; exact ht

end DPT
