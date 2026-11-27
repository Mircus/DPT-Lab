import Std

/-! A deep embedding of a small intuitionistic natural-deduction calculus.
    Costs are unit-weight derivation-tree nodes, not Lean kernel runtimes. -/
namespace DPT

inductive Formula where
  | atom : Nat → Formula
  | bot : Formula
  | conj : Formula → Formula → Formula
  | impl : Formula → Formula → Formula
  deriving DecidableEq, Repr

def Formula.eval (v : Nat → Prop) : Formula → Prop
  | .atom n => v n
  | .bot => False
  | .conj a b => a.eval v ∧ b.eval v
  | .impl a b => a.eval v → b.eval v

inductive Derivation : List Formula → Formula → Type where
  | hyp {Γ A} : A ∈ Γ → Derivation Γ A
  | impI {Γ A B} : Derivation (A :: Γ) B → Derivation Γ (.impl A B)
  | impE {Γ A B} : Derivation Γ (.impl A B) → Derivation Γ A → Derivation Γ B
  | andI {Γ A B} : Derivation Γ A → Derivation Γ B → Derivation Γ (.conj A B)
  | andL {Γ A B} : Derivation Γ (.conj A B) → Derivation Γ A
  | andR {Γ A B} : Derivation Γ (.conj A B) → Derivation Γ B
  | botE {Γ A} : Derivation Γ .bot → Derivation Γ A

def Derivation.cost : Derivation Γ A → Nat
  | .hyp _ => 1
  | .impI p => p.cost + 1
  | .impE p q => p.cost + q.cost + 1
  | .andI p q => p.cost + q.cost + 1
  | .andL p => p.cost + 1
  | .andR p => p.cost + 1
  | .botE p => p.cost + 1

def Satisfies (v : Nat → Prop) (Γ : List Formula) : Prop :=
  ∀ A, A ∈ Γ → A.eval v

theorem Derivation.sound (v : Nat → Prop) (p : Derivation Γ A) :
    Satisfies v Γ → A.eval v := by
  induction p with
  | hyp h =>
    intro hs
    exact hs _ h
  | impI p ih =>
    intro hs ha
    apply ih
    intro C hc
    rcases List.mem_cons.mp hc with he | ht
    · subst C
      exact ha
    · exact hs C ht
  | impE p q ihp ihq =>
    intro hs
    exact (ihp hs) (ihq hs)
  | andI p q ihp ihq =>
    intro hs
    exact ⟨ihp hs, ihq hs⟩
  | andL p ih =>
    intro hs
    exact (ih hs).1
  | andR p ih =>
    intro hs
    exact (ih hs).2
  | botE p ih =>
    intro hs
    exact False.elim (ih hs)

def Feasible (Γ : List Formula) (A : Formula) (budget : Nat) : Prop :=
  ∃ p : Derivation Γ A, p.cost ≤ budget

theorem feasible_mono (h : Feasible Γ A m) (hmn : m ≤ n) : Feasible Γ A n := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, Nat.le_trans hp hmn⟩

theorem feasible_mp (hf : Feasible Γ (.impl A B) m) (ha : Feasible Γ A n) :
    Feasible Γ B (m + n + 1) := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨a, ha⟩ := ha
  refine ⟨.impE f a, ?_⟩
  change f.cost + a.cost + 1 ≤ m + n + 1
  omega

theorem feasible_sound (h : Feasible Γ A budget) (v : Nat → Prop)
    (hs : Satisfies v Γ) : A.eval v := by
  obtain ⟨p, _⟩ := h
  exact p.sound v hs

/-- A finite certificate with a typed proof and claimed upper bound. -/
structure Certificate (Γ : List Formula) (A : Formula) where
  proof : Derivation Γ A
  claimed : Nat

def Certificate.accept (c : Certificate Γ A) (budget : Nat) : Bool :=
  decide (c.proof.cost ≤ c.claimed ∧ c.claimed ≤ budget)

theorem Certificate.accept_sound (c : Certificate Γ A) (budget : Nat)
    (h : c.accept budget = true) : Feasible Γ A budget := by
  have hh : c.proof.cost ≤ c.claimed ∧ c.claimed ≤ budget := of_decide_eq_true h
  exact ⟨c.proof, Nat.le_trans hh.1 hh.2⟩

theorem Certificate.accept_complete (c : Certificate Γ A) (budget : Nat)
    (hc : c.proof.cost ≤ c.claimed) (hb : c.claimed ≤ budget) :
    c.accept budget = true := by
  unfold Certificate.accept
  simp [hc, hb]

end DPT
