import Std

/-! # Finite-dimensional natural-valued resource profiles

`Profile k` is `ℕ^k`, with pointwise addition, zero, and the componentwise
(product) order. It is a commutative monoid with a monotone addition and a
partial order in which zero is least, i.e. a resource algebra in the sense of
the paper (Section "Resource Algebras"), with antisymmetry as an extra.

Everything here is constructive. -/
namespace DPT

/-- A resource profile with `k` natural-valued coordinates. -/
def Profile (k : Nat) := Fin k → Nat

namespace Profile

def zero : Profile k := fun _ => 0
def add (p q : Profile k) : Profile k := fun i => p i + q i
/-- The constant profile with every coordinate equal to `n`. -/
def const (n : Nat) : Profile k := fun _ => n

instance : Add (Profile k) := ⟨add⟩
/-- Componentwise order. -/
instance : LE (Profile k) := ⟨fun p q => ∀ i, p i ≤ q i⟩

@[simp] theorem add_apply (p q : Profile k) (i : Fin k) : (p + q) i = p i + q i := rfl
@[simp] theorem zero_apply (i : Fin k) : (zero : Profile k) i = 0 := rfl
@[simp] theorem const_apply (n : Nat) (i : Fin k) : (const n : Profile k) i = n := rfl
theorem le_def {p q : Profile k} : p ≤ q ↔ ∀ i, p i ≤ q i := Iff.rfl

/-! ## Commutative monoid -/

theorem ext {p q : Profile k} (h : ∀ i, p i = q i) : p = q := funext h

theorem add_comm (p q : Profile k) : p + q = q + p := ext fun _ => Nat.add_comm _ _
theorem add_assoc (p q r : Profile k) : p + q + r = p + (q + r) :=
  ext fun _ => Nat.add_assoc _ _ _
theorem zero_add (p : Profile k) : zero + p = p := ext fun _ => Nat.zero_add _
theorem add_zero (p : Profile k) : p + zero = p := ext fun _ => Nat.add_zero _

/-! ## Partial order, zero least, monotone addition -/

theorem le_refl (p : Profile k) : p ≤ p := fun _ => Nat.le_refl _
theorem le_trans {p q r : Profile k} (h₁ : p ≤ q) (h₂ : q ≤ r) : p ≤ r :=
  fun i => Nat.le_trans (h₁ i) (h₂ i)
theorem le_antisymm {p q : Profile k} (h₁ : p ≤ q) (h₂ : q ≤ p) : p = q :=
  ext fun i => Nat.le_antisymm (h₁ i) (h₂ i)
theorem zero_le (p : Profile k) : zero ≤ p := fun _ => Nat.zero_le _
theorem add_le_add {p p' q q' : Profile k} (hp : p ≤ p') (hq : q ≤ q') : p + q ≤ p' + q' :=
  fun i => Nat.add_le_add (hp i) (hq i)
theorem le_add_right (p q : Profile k) : p ≤ p + q := fun _ => Nat.le_add_right _ _
theorem le_add_left (p q : Profile k) : q ≤ p + q := fun _ => Nat.le_add_left _ _

/-- Drop the first coordinate. -/
def tail (p : Profile (k + 1)) : Profile k := fun i => p i.succ

@[simp] theorem tail_apply (p : Profile (k + 1)) (i : Fin k) : tail p i = p i.succ := rfl
theorem tail_le {p q : Profile (k + 1)} (h : p ≤ q) : tail p ≤ tail q := fun j => h j.succ
theorem le_of_head_tail {p q : Profile (k + 1)} (h0 : p 0 ≤ q 0) (ht : tail p ≤ tail q) :
    p ≤ q := by
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ j => exact ht j
theorem tail_add (p q : Profile (k + 1)) : tail (p + q) = tail p + tail q := rfl

/-! ## Decidability of the order (by recursion on the dimension) -/

def leb : {k : Nat} → Profile k → Profile k → Bool
  | 0, _, _ => true
  | _ + 1, p, q => decide (p 0 ≤ q 0) && leb (tail p) (tail q)

theorem leb_iff : {k : Nat} → (p q : Profile k) → (leb p q = true ↔ p ≤ q)
  | 0, p, q => by
    simp only [leb, true_iff]
    exact fun i => i.elim0
  | _ + 1, p, q => by
    simp only [leb, Bool.and_eq_true, decide_eq_true_eq, leb_iff]
    exact ⟨fun ⟨h0, ht⟩ => le_of_head_tail h0 ht, fun h => ⟨h 0, tail_le h⟩⟩

instance decLe (p q : Profile k) : Decidable (p ≤ q) :=
  decidable_of_iff _ (leb_iff p q)

/-! ## Total: the unweighted ℓ¹ scalarization -/

/-- Sum of the coordinates. -/
def total : {k : Nat} → Profile k → Nat
  | 0, _ => 0
  | _ + 1, p => p 0 + total (tail p)

theorem total_mono : {k : Nat} → {p q : Profile k} → p ≤ q → total p ≤ total q
  | 0, _, _, _ => Nat.le_refl _
  | _ + 1, _, _, h => Nat.add_le_add (h 0) (total_mono (tail_le h))

/-- Strict componentwise domination strictly decreases the total. This is the
    well-founded measure behind the existence of Pareto-minimal profiles. -/
theorem total_lt : {k : Nat} → {p q : Profile k} → p ≤ q → ¬ q ≤ p → total p < total q
  | 0, _, _, _, hn => absurd (fun i => i.elim0) hn
  | _ + 1, p, q, h, hn => by
    show p 0 + total (tail p) < q 0 + total (tail q)
    have hmono := total_mono (tail_le h)
    rcases Nat.lt_or_eq_of_le (h 0) with hlt | heq
    · omega
    · have htail : ¬ tail q ≤ tail p := fun ht =>
        hn (le_of_head_tail (Nat.le_of_eq heq.symm) ht)
      have := total_lt (tail_le h) htail
      omega

theorem total_add : {k : Nat} → (p q : Profile k) → total (p + q) = total p + total q
  | 0, _, _ => rfl
  | _ + 1, p, q => by
    have ih := total_add (tail p) (tail q)
    show p 0 + q 0 + total (tail (p + q)) = (p 0 + total (tail p)) + (q 0 + total (tail q))
    rw [tail_add]
    omega

theorem total_const : {k : Nat} → (n : Nat) → total (const n : Profile k) = k * n
  | 0, n => by simp [total]
  | k + 1, n => by
    show n + total (tail (const n)) = (k + 1) * n
    have : tail (const n : Profile (k + 1)) = const n := rfl
    rw [this, total_const, Nat.succ_mul]
    omega

end Profile
end DPT
