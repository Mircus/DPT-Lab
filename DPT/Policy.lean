import DPT.Core

namespace DPT

/-- Integer scores model a finite credibility scale, not probabilities. -/
structure Policy where
  cap : Nat
  score : Nat → Nat
  bounded : ∀ n, score n ≤ cap
  antitone : ∀ {m n}, m ≤ n → score n ≤ score m

def linearPolicy (cap : Nat) : Policy where
  cap := cap
  score := fun n => cap - n
  bounded := by intro n; omega
  antitone := by intro m n h; omega


def hardPolicy (budget : Nat) : Policy where
  cap := 1
  score := fun n => if n ≤ budget then 1 else 0
  bounded := by
    intro n
    split <;> omega
  antitone := by
    intro m n h
    change (if n ≤ budget then 1 else 0) ≤
      (if m ≤ budget then 1 else 0)
    by_cases hn : n ≤ budget
    · have hm : m ≤ budget := Nat.le_trans h hn
      simp [hn, hm]
    · simp [hn]

/-- Evidence meeting both a hard budget and a soft score threshold. -/
def Attains (δ : Policy) (Γ : List Formula) (A : Formula)
    (budget threshold : Nat) : Prop :=
  ∃ p : Derivation Γ A, p.cost ≤ budget ∧ threshold ≤ δ.score p.cost

theorem attains_budget_mono (h : Attains δ Γ A b k) (hb : b ≤ b') :
    Attains δ Γ A b' k := by
  obtain ⟨p, hp, hk⟩ := h
  exact ⟨p, Nat.le_trans hp hb, hk⟩

theorem attains_threshold_anti (h : Attains δ Γ A b k) (hk : k' ≤ k) :
    Attains δ Γ A b k' := by
  obtain ⟨p, hp, hscore⟩ := h
  exact ⟨p, hp, Nat.le_trans hk hscore⟩

theorem attains_zero_iff : Attains δ Γ A b 0 ↔ Feasible Γ A b := by
  constructor
  · rintro ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp, Nat.zero_le _⟩

end DPT
