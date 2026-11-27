import DPT.Spectra.Basis

/-! # Classical consequences for feasibility spectra

This is the only module of the v0.4 extension that uses classical logic. Its
single classical ingredient is excluded middle for "is this set of profiles
inhabited?" (`existsDecidable`), which discharges the explicit hypotheses of the
constructive modules. The semantic axiom audit permits `Classical.choice` here
because the module path has a `Classical` component, and forbids it in every
other `DPT` module.

Results:
* Dickson's lemma for every finite dimension (`dickson`).
* Finite basis theorem for every `S ⊆ ℕ^k` (`finite_basis`), and for every
  feasibility spectrum (`spectrum_basis`), with uniqueness and the empty case.
* Existence of Pareto-minimal profiles and of the scalar minimum cost.

All statements are existence statements. They do not provide an algorithm for
computing a basis: see docs/FEASIBILITY_SPECTRA.md, §6. -/
namespace DPT.Classical

open DPT Profile

/-- Excluded middle for inhabitation of sets of profiles. -/
theorem existsDecidable : ExistsDecidable := fun _ _ => Classical.em _

theorem strictBelowDecidable (P : Profile k → Prop) : StrictBelowDecidable P :=
  fun _ => Classical.em _

/-! ## Dickson's lemma and the finite basis theorem -/

/-- **Dickson's lemma** for ℕ^k, every `k`. -/
theorem dickson (k : Nat) : Dickson k := dickson_of existsDecidable

/-- **Finite basis theorem**: every `S ⊆ ℕ^k` has a finite basis, i.e. a finite
    list whose entries are exactly the Pareto-minimal elements of `S` and whose
    upward closure equals that of `S`. -/
theorem finite_basis (S : Profile k → Prop) : ∃ M, IsBasis S M := exists_basis existsDecidable S

/-- Every sequence of Pareto-minimal elements repeats a value (no Dickson hypothesis). -/
theorem paretoMin_seq_repeats' {P : Profile k → Prop} (f : Nat → Profile k)
    (hf : ∀ n, ParetoMin P (f n)) : ∃ i j, i < j ∧ f i = f j :=
  paretoMin_seq_repeats (dickson k) f hf

/-! ## Feasibility spectra -/

/-- **Finite antichain representation of a feasibility spectrum.** For every
    cost model `w : Rule → ℕ^k` and sequent `Γ ⊢ A` there is a finite list `M`
    such that
    1. the entries of `M` are exactly the Pareto-minimal attainable profiles;
    2. a budget `b` is feasible iff it dominates some entry of `M`;
    3. `M` is an antichain;
    4. `M` is empty iff `Γ ⊢ A` has no derivation;
    5. any antichain with property 2 has the same entries as `M`. -/
theorem spectrum_basis (w : Weights k) (Γ : List Formula) (A : Formula) :
    ∃ M : List (Profile k),
      (∀ m, ParetoMin (Attainable w Γ A) m ↔ m ∈ M) ∧
      (∀ b, FeasibleV w Γ A b ↔ ∃ m ∈ M, m ≤ b) ∧
      (∀ m ∈ M, ∀ m' ∈ M, m ≤ m' → m = m') ∧
      (M = [] ↔ ¬ Nonempty (Derivation Γ A)) ∧
      (∀ M' : List (Profile k), (∀ m ∈ M', ∀ m' ∈ M', m ≤ m' → m = m') →
        (∀ b, FeasibleV w Γ A b ↔ ∃ m ∈ M', m ≤ b) → ∀ x, x ∈ M ↔ x ∈ M') := by
  obtain ⟨M, hM⟩ := finite_basis (Attainable w Γ A)
  have hreg : ∀ b, FeasibleV w Γ A b ↔ ∃ m ∈ M, m ≤ b := fun b =>
    feasibleV_iff_upClosure.trans (hM.2 b)
  refine ⟨M, hM.1, hreg, fun _ hm _ hm' h => hM.antichain hm hm' h, ?_, ?_⟩
  · refine hM.eq_nil_iff.trans ⟨fun hn ⟨p⟩ => hn ⟨_, p, rfl⟩, fun hn ⟨_, p, _⟩ => hn ⟨p⟩⟩
  · intro M' hM' hgen x
    rw [← hM.1 x]
    exact hM.unique hM' (fun b => (feasibleV_iff_upClosure.symm.trans (hgen b))) x

theorem exists_paretoMin_attainable (h : Attainable w Γ A c) :
    ∃ m, ParetoMin (Attainable w Γ A) m ∧ m ≤ c :=
  exists_paretoMin_below (strictBelowDecidable _) c h

/-- Minimal profiles under `∧I`: the sum of minimal profiles of the conjuncts plus
    the overhead dominates a minimal profile of the conjunction. -/
theorem paretoMin_andI_dominates (hm : ParetoMin (Attainable w Γ A) m)
    (hn : ParetoMin (Attainable w Γ B) n) :
    ∃ r, ParetoMin (Attainable w Γ (.conj A B)) r ∧ r ≤ m + n + w .andI :=
  exists_paretoMin_attainable (attainable_andI hm.1 hn.1)

/-- Minimal profiles under `→E`. -/
theorem paretoMin_mp_dominates (hm : ParetoMin (Attainable w Γ (.impl A B)) m)
    (hn : ParetoMin (Attainable w Γ A) n) :
    ∃ r, ParetoMin (Attainable w Γ B) r ∧ r ≤ m + n + w .impE :=
  exists_paretoMin_attainable (attainable_mp hm.1 hn.1)

/-- `m_Γ(A)` exists for every derivable sequent (not effectively, in general). -/
theorem exists_minCost (p : Derivation Γ A) : ∃ n, IsMinCost Γ A n := by
  obtain ⟨m, ⟨⟨q, hq⟩, hmin⟩, _⟩ :=
    exists_paretoMin_attainable (w := unitWeights) (c := p.vcost unitWeights) ⟨p, rfl⟩
  refine ⟨q.cost, ⟨q, rfl⟩, fun r => ?_⟩
  refine Nat.le_of_not_lt fun hlt => ?_
  -- r would be strictly below the minimal profile m = q.vcost
  have hle : r.vcost unitWeights ≤ m := fun i => by
    have hi : i = 0 := Fin.eq_of_val_eq (by omega)
    subst hi
    rw [← hq, Derivation.vcost_unit, Derivation.vcost_unit]
    exact Nat.le_of_lt hlt
  have := hmin _ ⟨r, rfl⟩ hle 0
  rw [← hq, Derivation.vcost_unit, Derivation.vcost_unit] at this
  omega

end DPT.Classical
