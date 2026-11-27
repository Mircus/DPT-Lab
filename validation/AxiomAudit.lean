import AxiomAuditCore
import DPT
import PaperClaimProbes

/-! Built by `lake build DPTValidation`; fails the build on any policy violation.
    Scope: every declaration from modules `DPT*` and `PaperClaimProbes`,
    including auxiliary compiler-generated ones. -/
namespace DPTValidation

def inScope (m : Lean.Name) : Bool := m.getRoot == `DPT || m == `PaperClaimProbes

/-- Declarations listed in docs/ROADMAP.md and the paper-claim probes. -/
def required : List Lean.Name :=
  [``DPT.Derivation.sound, ``DPT.Derivation.cost, ``DPT.feasible_mono, ``DPT.feasible_mp,
   ``DPT.feasible_sound, ``DPT.Certificate.accept, ``DPT.Certificate.accept_sound,
   ``DPT.Certificate.accept_complete, ``DPT.linearPolicy, ``DPT.hardPolicy,
   ``DPT.attains_budget_mono, ``DPT.attains_threshold_anti, ``DPT.attains_zero_iff,
   ``DPT.Tree.size_plug, ``DPT.duplicate_size,
   ``DPT.Probe.accept_iff, ``DPT.Probe.feasible_of_derivation,
   ``DPT.Probe.not_feasible_bot_2, ``DPT.Probe.pn_cost,
   -- v0.4 feasibility spectra
   ``DPT.Derivation.vcost_unit, ``DPT.feasibleV_iff_upClosure, ``DPT.feasibleV_unit_iff,
   ``DPT.feasibleV_mp, ``DPT.feasibleV_andI, ``DPT.dominance, ``DPT.attainsV_unit_iff,
   ``DPT.exists_paretoMin_below, ``DPT.attains_iff_min, ``DPT.min_conj_sandwich,
   ``DPT.dickson_one, ``DPT.paretoMin_seq_repeats,
   ``DPT.exists_generates, ``DPT.isBasis_minimize, ``DPT.exists_basis,
   ``DPT.antichain_unique, ``DPT.IsBasis.unique, ``DPT.IsBasis.eq_nil_iff, ``DPT.dickson_of,
   ``DPT.Classical.exists_minCost, ``DPT.Classical.dickson, ``DPT.Classical.finite_basis,
   ``DPT.Classical.spectrum_basis, ``DPT.Classical.paretoMin_andI_dominates,
   ``DPT.Classical.paretoMin_mp_dominates]

run_cmd audit inScope required

end DPTValidation
