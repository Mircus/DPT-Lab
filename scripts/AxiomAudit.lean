import DPT

/-! Axiom audit for every named theorem and definition listed in docs/ROADMAP.md.
    Run with: lake env lean scripts/AxiomAudit.lean
    Expected: each declaration depends on no axioms, or only on the standard
    `propext` / `Quot.sound` / `Classical.choice`; never on `sorryAx`. -/

#print axioms DPT.Derivation.sound
#print axioms DPT.Derivation.cost
#print axioms DPT.feasible_mono
#print axioms DPT.feasible_mp
#print axioms DPT.feasible_sound
#print axioms DPT.Certificate.accept
#print axioms DPT.Certificate.accept_sound
#print axioms DPT.Certificate.accept_complete
#print axioms DPT.linearPolicy
#print axioms DPT.hardPolicy
#print axioms DPT.attains_budget_mono
#print axioms DPT.attains_threshold_anti
#print axioms DPT.attains_zero_iff
#print axioms DPT.Tree.size_plug
#print axioms DPT.duplicate_size
