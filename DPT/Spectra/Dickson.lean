import DPT.Spectra.Minimal

/-! # Dickson's lemma: statement, small cases, and its use

`Dickson k` is the sequence form of Dickson's lemma for ℕ^k: every infinite
sequence of profiles contains an index pair `i < j` with `f i ≤ f j` (a
"good pair"). Here it is a definition plus the constructive cases `k = 0, 1`.
The general case is `DPT.Classical.dickson`, derived from the geometric finite
basis theorem in `DPT.Spectra.Basis`; that derivation uses one classical
principle (deciding inhabitation), so it lives in `DPT.Classical`.

`paretoMin_seq_repeats` shows how Dickson's lemma yields finiteness of the set of
Pareto-minimal elements; the unconditional form is in `DPT.Classical`. -/
namespace DPT

open Profile

/-- Dickson's lemma for ℕ^k, sequence form. -/
def Dickson (k : Nat) : Prop := ∀ f : Nat → Profile k, ∃ i j, i < j ∧ f i ≤ f j

theorem dickson_zero : Dickson 0 :=
  fun _ => ⟨0, 1, by decide, fun i => i.elim0⟩

/-- In ℕ a sequence starting at or below `n` has a good pair among its first
    `n + 2` terms. A bounded search: constructive. -/
theorem nat_goodPair_aux : ∀ (n : Nat) (f : Nat → Nat), f 0 ≤ n → ∃ i j, i < j ∧ f i ≤ f j
  | 0, f, h => ⟨0, 1, by decide, by omega⟩
  | n + 1, f, h =>
    if h01 : f 0 ≤ f 1 then ⟨0, 1, by decide, h01⟩
    else
      have ⟨i, j, hij, hf⟩ := nat_goodPair_aux n (fun m => f (m + 1)) (by show f 1 ≤ n; omega)
      ⟨i + 1, j + 1, by omega, hf⟩

theorem nat_goodPair (f : Nat → Nat) : ∃ i j, i < j ∧ f i ≤ f j :=
  nat_goodPair_aux (f 0) f (Nat.le_refl _)

theorem dickson_one : Dickson 1 := fun f => by
  obtain ⟨i, j, hij, h⟩ := nat_goodPair (fun n => f n 0)
  refine ⟨i, j, hij, fun x => ?_⟩
  have hx : x = 0 := Fin.eq_of_val_eq (by omega)
  subst hx
  exact h

/-- Finite basis theorem, sequence form, conditional on Dickson's lemma:
    every sequence of Pareto-minimal elements of any `P ⊆ ℕ^k` repeats a value. -/
theorem paretoMin_seq_repeats {P : Profile k → Prop} (hD : Dickson k)
    (f : Nat → Profile k) (hf : ∀ n, ParetoMin P (f n)) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, hij, hle⟩ := hD f
  exact ⟨i, j, hij, (hf i).eq_of_le (hf j) hle⟩

/-- Equivalently: there is no injective sequence of Pareto-minimal elements. -/
theorem no_injective_paretoMin_seq {P : Profile k → Prop} (hD : Dickson k)
    (f : Nat → Profile k) (hf : ∀ n, ParetoMin P (f n)) (hinj : ∀ i j, f i = f j → i = j) :
    False := by
  obtain ⟨i, j, hij, heq⟩ := paretoMin_seq_repeats hD f hf
  have := hinj i j heq
  omega

/-- In dimension one the conclusion is unconditional (and constructive). -/
theorem paretoMin_seq_repeats_one {P : Profile 1 → Prop} (f : Nat → Profile 1)
    (hf : ∀ n, ParetoMin P (f n)) : ∃ i j, i < j ∧ f i = f j :=
  paretoMin_seq_repeats dickson_one f hf

end DPT
