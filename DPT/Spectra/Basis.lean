import DPT.Spectra.Dickson

/-! # Finite basis theorem for subsets of ℕ^k (geometric proof)

**Theorem.** For every `S ⊆ ℕ^k` there is a finite list `G ⊆ S` such that every
element of `S` dominates an element of `G`. Removing dominated elements of `G`
gives the set of Pareto-minimal elements of `S`, which is therefore finite,
generates the upward closure of `S`, and is the unique antichain doing so.

**Proof (induction on k).** For `k = 0`, `ℕ^0` is a single point. For `k + 1`, if
`S` is empty take `G = []`. Otherwise pick `a ∈ S`. Every `s ∈ S` either
dominates `a`, or has `s_i < a_i` for some coordinate `i`, i.e. lies in one of
the finitely many slices `S_{i,j} = {s ∈ S | s_i = j}` with `j < a_i`. Deleting
coordinate `i` identifies `S_{i,j}` with a subset of `ℕ^k`; by induction it has a
finite generating list, which we lift back by inserting `j` at position `i`.
The union of these lists together with `a` generates `S`.

**Where classical logic enters.** The only non-constructive step is deciding
whether `S` (and each slice) is empty. All theorems here take that decision as
an explicit hypothesis `ExistsDecidable`; `DPT.Classical.Spectra` discharges it
with excluded middle. Everything else, including the passage from generators
to the minimal antichain, is constructive.

**Existence vs. computability.** Even with this hypothesis the results are
`Prop`-level existence statements. Computing the basis of a concrete `S` would
require an algorithm deciding inhabitation of `S` and of its slices *and*
producing witnesses; for `S` merely decidable this is impossible in general,
since it would decide emptiness of `S`. See docs/FEASIBILITY_SPECTRA.md §6. -/
namespace DPT

namespace Profile

/-! ## Coordinate deletion and insertion -/

/-- Delete coordinate `i`. -/
def deleteAt (i : Fin (k + 1)) (p : Profile (k + 1)) : Profile k := fun j =>
  if j.val < i.val then p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else p ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Insert value `x` at coordinate `i`. -/
def insertAt (i : Fin (k + 1)) (x : Nat) (p : Profile k) : Profile (k + 1) := fun j =>
  if h : j.val < i.val then p ⟨j.val, by have := i.isLt; omega⟩
  else if h' : j.val = i.val then x
  else p ⟨j.val - 1, by have := j.isLt; omega⟩

theorem insertAt_deleteAt (i : Fin (k + 1)) (q : Profile (k + 1)) :
    insertAt i (q i) (deleteAt i q) = q := by
  funext j
  by_cases h : j.val < i.val
  · simp only [insertAt, h, dite_true]
    simp only [deleteAt, h, ite_true]
  · by_cases h' : j.val = i.val
    · unfold insertAt
      rw [dif_neg h, dif_pos h']
      exact congrArg q (Fin.ext h'.symm)
    · have h1 : ¬ (j.val - 1 < i.val) := by omega
      simp only [insertAt, h, h', dite_false]
      simp only [deleteAt, h1, ite_false]
      exact congrArg q (Fin.ext (by simp only; omega))

theorem insertAt_le (i : Fin (k + 1)) (x : Nat) {p p' : Profile k} (h : p ≤ p') :
    insertAt i x p ≤ insertAt i x p' := by
  intro j
  unfold insertAt
  split
  · exact h _
  · split
    · exact Nat.le_refl _
    · exact h _

/-- If `a ≰ s` then `s` is strictly below `a` in some coordinate (finite search). -/
theorem exists_lt_of_not_le : {k : Nat} → {a s : Profile k} → ¬ a ≤ s → ∃ i, s i < a i
  | 0, _, _, hn => absurd (fun i => i.elim0) hn
  | _ + 1, a, s, hn => by
    by_cases h0 : a 0 ≤ s 0
    · have ht : ¬ tail a ≤ tail s := fun ht => hn (le_of_head_tail h0 ht)
      obtain ⟨j, hj⟩ := exists_lt_of_not_le ht
      exact ⟨j.succ, hj⟩
    · exact ⟨0, by omega⟩

/-- `ℕ^0` is a single point. -/
theorem eq_of_dim_zero (p q : Profile 0) : p = q := funext fun i => i.elim0

end Profile

open Profile

/-! ## Generating lists -/

/-- `G` is a finite generating list for `S`: `G ⊆ S` and `S ⊆ ↑G`. -/
def Generates (S : Profile k → Prop) (G : List (Profile k)) : Prop :=
  (∀ g ∈ G, S g) ∧ ∀ s, S s → ∃ g ∈ G, g ≤ s

/-- The decision "is this set of profiles inhabited?" — the only
    non-constructive ingredient of the finite basis theorem. -/
def ExistsDecidable : Prop := ∀ (n : Nat) (Q : Profile n → Prop), (∃ x, Q x) ∨ ¬ ∃ x, Q x

theorem generates_nil {S : Profile k → Prop} (hn : ¬ ∃ s, S s) : Generates S [] :=
  ⟨fun _ h => by simp at h, fun s hs => absurd ⟨s, hs⟩ hn⟩

/-- Finite union of partial generating lists, indexed by a list of cases `C x`. -/
theorem generates_union {α : Type} (S : Profile k → Prop) (C : α → Profile k → Prop) :
    ∀ L : List α,
    (∀ x ∈ L, ∃ G : List (Profile k), (∀ g ∈ G, S g) ∧ ∀ s, S s → C x s → ∃ g ∈ G, g ≤ s) →
    ∃ G : List (Profile k), (∀ g ∈ G, S g) ∧ ∀ s, S s → (∃ x ∈ L, C x s) → ∃ g ∈ G, g ≤ s
  | [], _ => ⟨[], fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  | x :: L, h => by
    obtain ⟨G₁, h₁S, h₁⟩ := h x List.mem_cons_self
    obtain ⟨G₂, h₂S, h₂⟩ := generates_union S C L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨G₁ ++ G₂, fun g hg => ?_, ?_⟩
    · rcases List.mem_append.mp hg with hg | hg
      · exact h₁S g hg
      · exact h₂S g hg
    · rintro s hs ⟨y, hy, hc⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨g, hg, hle⟩ := h₁ s hs hc
        exact ⟨g, List.mem_append.mpr (Or.inl hg), hle⟩
      · obtain ⟨g, hg, hle⟩ := h₂ s hs ⟨y, hy, hc⟩
        exact ⟨g, List.mem_append.mpr (Or.inr hg), hle⟩

/-- Generators of one slice `{s ∈ S | s_i = j}`, from generators in dimension `k`. -/
theorem slice_generators (i : Fin (k + 1)) (j : Nat) (S : Profile (k + 1) → Prop)
    (ih : ∃ H, Generates (fun p => S (insertAt i j p)) H) :
    ∃ G : List (Profile (k + 1)), (∀ g ∈ G, S g) ∧ ∀ s, S s → s i = j → ∃ g ∈ G, g ≤ s := by
  obtain ⟨H, hHS, hH⟩ := ih
  refine ⟨H.map (insertAt i j), fun g hg => ?_, fun s hs hsi => ?_⟩
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    exact hHS h hh
  · have e : insertAt i j (deleteAt i s) = s := by rw [← hsi]; exact insertAt_deleteAt i s
    obtain ⟨h, hh, hle⟩ := hH (deleteAt i s) (by show S _; rw [e]; exact hs)
    have hle' := insertAt_le i j hle
    rw [e] at hle'
    exact ⟨insertAt i j h, List.mem_map.mpr ⟨h, hh, rfl⟩, hle'⟩

/-- **Finite generation** (geometric proof), relative to deciding inhabitation. -/
theorem exists_generates (hE : ExistsDecidable) :
    ∀ (k : Nat) (S : Profile k → Prop), ∃ G, Generates S G
  | 0, S => by
    rcases hE 0 S with ⟨x, hx⟩ | hn
    · exact ⟨[x], fun g hg => by rw [List.mem_singleton.mp hg]; exact hx,
        fun _ _ => ⟨x, List.mem_singleton.mpr rfl, fun i => i.elim0⟩⟩
    · exact ⟨[], generates_nil hn⟩
  | k + 1, S => by
    rcases hE (k + 1) S with ⟨a, ha⟩ | hn
    · -- Slices `s_i = j` with `j < a_i`, for every coordinate `i`.
      have hcoord : ∀ n ∈ List.range (k + 1), ∃ G : List (Profile (k + 1)), (∀ g ∈ G, S g) ∧
          ∀ s, S s → (∃ h : n < k + 1, s ⟨n, h⟩ < a ⟨n, h⟩) → ∃ g ∈ G, g ≤ s := by
        intro n hn'
        have hlt : n < k + 1 := List.mem_range.mp hn'
        obtain ⟨G, hGS, hG⟩ := generates_union S (fun j s => s ⟨n, hlt⟩ = j)
          (List.range (a ⟨n, hlt⟩))
          (fun j _ => slice_generators ⟨n, hlt⟩ j S (exists_generates hE k _))
        exact ⟨G, hGS, fun s hs ⟨_, hsa⟩ => hG s hs ⟨_, List.mem_range.mpr hsa, rfl⟩⟩
      obtain ⟨G, hGS, hG⟩ := generates_union S _ (List.range (k + 1)) hcoord
      refine ⟨a :: G, fun g hg => ?_, fun s hs => ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact ha
        · exact hGS g hg
      · by_cases hle : a ≤ s
        · exact ⟨a, List.mem_cons_self, hle⟩
        · obtain ⟨i, hi⟩ := exists_lt_of_not_le hle
          obtain ⟨g, hg, hgs⟩ := hG s hs ⟨i.val, List.mem_range.mpr i.isLt, i.isLt, hi⟩
          exact ⟨g, List.mem_cons_of_mem _ hg, hgs⟩
    · exact ⟨[], generates_nil hn⟩

/-! ## From generators to the minimal antichain (constructive) -/

/-- `m` is minimal among the entries of `G`. -/
def IsMinIn (G : List (Profile k)) (m : Profile k) : Prop := ∀ h ∈ G, h ≤ m → m ≤ h

instance (G : List (Profile k)) (m : Profile k) : Decidable (IsMinIn G m) :=
  inferInstanceAs (Decidable (∀ h ∈ G, h ≤ m → m ≤ h))

/-- Remove dominated entries. -/
def minimize (G : List (Profile k)) : List (Profile k) := G.filter fun m => decide (IsMinIn G m)

theorem mem_minimize {G : List (Profile k)} : m ∈ minimize G ↔ m ∈ G ∧ IsMinIn G m := by
  simp only [minimize, List.mem_filter, decide_eq_true_eq]

/-- Every entry dominates a minimal entry (finite descent on `total`). -/
theorem exists_minimize_le (G : List (Profile k)) (g : Profile k) (hg : g ∈ G) :
    ∃ m ∈ minimize G, m ≤ g := by
  by_cases hmin : IsMinIn G g
  · exact ⟨g, mem_minimize.mpr ⟨hg, hmin⟩, le_refl _⟩
  · have : ∃ h ∈ G, h ≤ g ∧ ¬ g ≤ h := Decidable.byContradiction fun hno =>
      hmin fun h hh hle => Decidable.byContradiction fun hn => hno ⟨h, hh, hle, hn⟩
    obtain ⟨h, hh, hle, hn⟩ := this
    have : total h < total g := total_lt hle hn
    obtain ⟨m, hm, hmh⟩ := exists_minimize_le G h hh
    exact ⟨m, hm, le_trans hmh hle⟩
termination_by total g

/-- A list is a *basis* of `S` if its entries are exactly the Pareto-minimal
    elements of `S` and its upward closure is that of `S`. -/
def IsBasis (S : Profile k → Prop) (M : List (Profile k)) : Prop :=
  (∀ m, ParetoMin S m ↔ m ∈ M) ∧ ∀ b, (∃ s, S s ∧ s ≤ b) ↔ ∃ m ∈ M, m ≤ b

/-- Minimizing a generating list yields a basis. -/
theorem isBasis_minimize {S : Profile k → Prop} {G : List (Profile k)} (hG : Generates S G) :
    IsBasis S (minimize G) := by
  obtain ⟨hGS, hgen⟩ := hG
  refine ⟨fun m => ⟨fun hm => ?_, fun hm => ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · obtain ⟨g, hg, hgm⟩ := hgen m hm.1
    obtain ⟨m', hm', hm'g⟩ := exists_minimize_le G g hg
    have hm'm : m' ≤ m := le_trans hm'g hgm
    have : m = m' := le_antisymm (hm.2 m' (hGS m' (mem_minimize.mp hm').1) hm'm) hm'm
    exact this ▸ hm'
  · obtain ⟨hmG, hmin⟩ := mem_minimize.mp hm
    refine ⟨hGS m hmG, fun s hs hsm => ?_⟩
    obtain ⟨g, hg, hgs⟩ := hgen s hs
    exact le_trans (hmin g hg (le_trans hgs hsm)) hgs
  · rintro ⟨s, hs, hsb⟩
    obtain ⟨g, hg, hgs⟩ := hgen s hs
    obtain ⟨m, hm, hmg⟩ := exists_minimize_le G g hg
    exact ⟨m, hm, le_trans hmg (le_trans hgs hsb)⟩
  · rintro ⟨m, hm, hmb⟩
    exact ⟨m, hGS m (mem_minimize.mp hm).1, hmb⟩

/-- **Finite basis theorem** for `ℕ^k`, relative to deciding inhabitation. -/
theorem exists_basis (hE : ExistsDecidable) (S : Profile k → Prop) : ∃ M, IsBasis S M :=
  let ⟨_, hG⟩ := exists_generates hE k S
  ⟨_, isBasis_minimize hG⟩

/-! ## Properties of bases (constructive) -/

variable {k : Nat} {S : Profile k → Prop} {M : List (Profile k)}

/-- A basis is an antichain. -/
theorem IsBasis.antichain (hM : IsBasis S M) {m m' : Profile k} (hm : m ∈ M) (hm' : m' ∈ M)
    (h : m ≤ m') : m = m' :=
  ((hM.1 m).mpr hm).eq_of_le ((hM.1 m').mpr hm') h

/-- Uniqueness: two antichains with the same upward closure have the same entries. -/
theorem antichain_unique {M M' : List (Profile k)}
    (hM : ∀ m ∈ M, ∀ m' ∈ M, m ≤ m' → m = m')
    (hM' : ∀ m ∈ M', ∀ m' ∈ M', m ≤ m' → m = m')
    (hgen : ∀ b, (∃ m ∈ M, m ≤ b) ↔ ∃ m ∈ M', m ≤ b) : ∀ x, x ∈ M ↔ x ∈ M' := by
  have key : ∀ {N N' : List (Profile k)}, (∀ m ∈ N, ∀ m' ∈ N, m ≤ m' → m = m') →
      (∀ b, (∃ m ∈ N, m ≤ b) → ∃ m ∈ N', m ≤ b) → (∀ b, (∃ m ∈ N', m ≤ b) → ∃ m ∈ N, m ≤ b) →
      ∀ x ∈ N, x ∈ N' := by
    intro N N' hN h₁ h₂ x hx
    obtain ⟨y, hy, hyx⟩ := h₁ x ⟨x, hx, le_refl _⟩
    obtain ⟨z, hz, hzy⟩ := h₂ y ⟨y, hy, le_refl _⟩
    have hzx : z = x := hN z hz x hx (le_trans hzy hyx)
    have : x = y := le_antisymm (hzx ▸ hzy) hyx
    exact this ▸ hy
  intro x
  exact ⟨key hM (fun b => (hgen b).mp) (fun b => (hgen b).mpr) x,
    key hM' (fun b => (hgen b).mpr) (fun b => (hgen b).mp) x⟩

/-- Any antichain generating the upward closure of `S` consists exactly of the
    Pareto-minimal elements of `S`: the basis is unique. -/
theorem IsBasis.unique (hM : IsBasis S M) {M' : List (Profile k)}
    (hM' : ∀ m ∈ M', ∀ m' ∈ M', m ≤ m' → m = m')
    (hgen : ∀ b, (∃ s, S s ∧ s ≤ b) ↔ ∃ m ∈ M', m ≤ b) : ∀ x, ParetoMin S x ↔ x ∈ M' := by
  intro x
  rw [hM.1 x]
  exact antichain_unique (fun _ hm _ hm' h => hM.antichain hm hm' h) hM'
    (fun b => (hM.2 b).symm.trans (hgen b)) x

/-- Empty spectrum: the basis is empty iff `S` is. -/
theorem IsBasis.eq_nil_iff (hM : IsBasis S M) : M = [] ↔ ¬ ∃ s, S s := by
  constructor
  · rintro rfl ⟨s, hs⟩
    obtain ⟨m, hm, _⟩ := (hM.2 s).mp ⟨s, hs, le_refl _⟩
    simp at hm
  · intro hn
    cases M with
    | nil => rfl
    | cons m M => exact absurd ⟨m, ((hM.1 m).mpr List.mem_cons_self).1⟩ hn

/-- Dimension zero: a basis has at most one distinct entry. -/
theorem IsBasis.dim_zero {S : Profile 0 → Prop} {M : List (Profile 0)} (_ : IsBasis S M) :
    ∀ m ∈ M, ∀ m' ∈ M, m = m' := fun m _ m' _ => eq_of_dim_zero m m'

/-! ## Dickson's lemma as a corollary -/

theorem exists_index_bound (f : Nat → Profile k) :
    ∀ G : List (Profile k), (∀ g ∈ G, ∃ n, f n = g) → ∃ N, ∀ g ∈ G, ∃ n, n < N ∧ f n = g
  | [], _ => ⟨0, fun _ h => by simp at h⟩
  | g :: G, h => by
    obtain ⟨n, hn⟩ := h g List.mem_cons_self
    obtain ⟨N, hN⟩ := exists_index_bound f G (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    refine ⟨n + 1 + N, fun g' hg' => ?_⟩
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨m, hm, hfm⟩ := hN g' hg'
      exact ⟨m, by omega, hfm⟩

/-- Dickson's lemma (sequence form) follows from finite generation of the range. -/
theorem dickson_of (hE : ExistsDecidable) : Dickson k := fun f => by
  obtain ⟨G, hGS, hG⟩ := exists_generates hE k (fun x => ∃ n, f n = x)
  obtain ⟨N, hN⟩ := exists_index_bound f G hGS
  obtain ⟨g, hg, hgN⟩ := hG (f N) ⟨N, rfl⟩
  obtain ⟨n, hn, rfl⟩ := hN g hg
  exact ⟨n, N, hn, hgN⟩

end DPT
