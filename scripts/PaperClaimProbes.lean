import DPT
/-! Validation probes for claims made in Paper/main.tex that the DPT library does
    not state directly. This file is a verification script, NOT part of the `DPT`
    library: nothing here is imported by DPT or counted as a formalized result in
    docs/ROADMAP.md. See docs/VALIDATION.md, section "Paper-claim probes".
    Run with: lake env lean scripts/PaperClaimProbes.lean -/
namespace DPT.Probe
open DPT

-- (1) Certificate checker: "accepts exactly when C(d) ≤ c ≤ B" (paper §Lean)
theorem accept_iff (c : Certificate Γ A) (B : Nat) :
    c.accept B = true ↔ c.proof.cost ≤ c.claimed ∧ c.claimed ≤ B := by
  unfold Certificate.accept; simp

-- (2) Budget law (4): every derivation is feasible at its own cost
theorem feasible_of_derivation (p : Derivation Γ A) : Feasible Γ A p.cost := ⟨p, Nat.le_refl _⟩

-- (3) Paper §uf: from [P, P→⊥], ⊥ has a derivation of cost 3 and none of cost ≤ 2
def P : Formula := .atom 0
def T : List Formula := [P, .impl P .bot]
example : Feasible T .bot 3 :=
  ⟨.impE (A := P) (.hyp (by simp [T, P])) (.hyp (by simp [T])), by decide⟩

theorem cost_pos (p : Derivation Γ A) : 1 ≤ p.cost := by
  cases p <;> simp [Derivation.cost]

theorem no_hyp_bot : ¬ (Formula.bot ∈ T) := by simp [T, P]
theorem no_conj (X Y : Formula) : ¬ (Formula.conj X Y ∈ T) := by simp [T, P]

theorem not_feasible_bot_2 : ¬ Feasible T .bot 2 := by
  rintro ⟨p, hp⟩
  cases p with
  | hyp h => exact no_hyp_bot h
  | impE f a => have := cost_pos f; have := cost_pos a; simp [Derivation.cost] at hp; omega
  | andL q =>
    cases q with
    | hyp h => exact no_conj _ _ h
    | _ => simp [Derivation.cost] at hp; first | omega | (rename_i x y; have := cost_pos x; have := cost_pos y; omega) | (rename_i x; have := cost_pos x; omega)
  | andR q =>
    cases q with
    | hyp h => exact no_conj _ _ h
    | _ => simp [Derivation.cost] at hp; first | omega | (rename_i x y; have := cost_pos x; have := cost_pos y; omega) | (rename_i x; have := cost_pos x; omega)
  | botE q =>
    cases q with
    | hyp h => exact no_hyp_bot h
    | _ => simp [Derivation.cost] at hp; first | omega | (rename_i x y; have := cost_pos x; have := cost_pos y; omega) | (rename_i x; have := cost_pos x; omega)

-- (4) Prop. "Exponential exposure" at the Derivation level (Lean proves it only for Tree)
def Pn : Nat → Formula | 0 => .atom 0 | n+1 => .conj (Pn n) (Pn n)
def pn : (n : Nat) → Derivation [.atom 0] (Pn n)
  | 0 => .hyp (by simp [Pn])
  | n+1 => .andI (pn n) (pn n)
theorem pn_cost (n : Nat) : (pn n).cost + 1 = 2 ^ (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pn, Derivation.cost, Nat.pow_succ] at *; omega

#print axioms DPT.Probe.not_feasible_bot_2
#print axioms DPT.Probe.pn_cost
#print axioms DPT.Probe.accept_iff
end DPT.Probe
