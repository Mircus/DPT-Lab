# Research roadmap

## v0.2 — starter

| Mathematical claim | Lean declaration (built with Lean 4.19.0; see [VALIDATION.md](VALIDATION.md)) |
|---|---|
| Natural deduction soundness | `DPT.Derivation.sound` |
| Budget monotonicity | `DPT.feasible_mono` |
| Budgeted modus ponens | `DPT.feasible_mp` |
| Feasibility implies validity in a satisfying valuation | `DPT.feasible_sound` |
| Certificate acceptance implies feasibility | `DPT.Certificate.accept_sound` |
| Complete acceptance for a valid bound on a typed certificate | `DPT.Certificate.accept_complete` |
| Antitone bounded scores | `DPT.Policy`, `DPT.linearPolicy`, `DPT.hardPolicy` |
| Threshold laws | `DPT.attains_budget_mono`, `DPT.attains_threshold_anti`, `DPT.attains_zero_iff` |
| Exact skeleton replacement | `DPT.Tree.size_plug` |
| Exponential tree expansion | `DPT.duplicate_size` |

## v0.3 — paper revision and next implementation milestone

The paper now defines structural feasibility and a product-order TTP, states a dominance proposition, and distinguishes proof representations. **Lean code remains at the v0.2 baseline.** See [SCOPE.md](SCOPE.md) for ownership and the evidence contract. First validate that baseline; do not implement the full structural agenda at once.

1. Run `lake build`; repair elaboration errors if any, without weakening theorem statements. Record compiler version, output and commit. Inspect theorem axioms with `#print axioms` and document dependencies. Establish CI green.
2. Replace unit charges with a rule-weight record and a product resource algebra. Prove monotonicity and certificate correctness for vectors. Implement rule-local credibility propagation with independent leaf scores, then prove the multiplicative factorization theorem for a suitable exact score type.
3. Add an untrusted raw proof AST, a total checker that returns typed evidence or a structured error, and soundness/completeness relative to the raw syntax. Test wrong indices, mismatched premises, and underclaimed costs.
4. Add a simply typed term calculus with de Bruijn indices and explicit weakening/substitution; prove a usage-sensitive cost identity and ordinary subject reduction. Distinguish tree cost from DAG cost. Add adversarial examples for contraction and discarded arguments.
5. Specify small-step evaluation strategies and separate charges for reductions, copied nodes and output materialization. Prove an operational bound for a restricted affine fragment before generalizing. No bound may be inferred merely from a derivation's node count.

## Small structural milestone (after baseline validation)

- Choose a typed, scoped tree representation and a canonical equality for exact subtree sharing. Compute tree size, shared DAG size and their difference. Demonstrate an equal-length pair with unequal sharing and a sharing-versus-expansion family.
- Prove nonnegativity of duplication and preservation of typing under one explicit local refactoring. Specify whether construction, storage, or checking cost is being measured. Do not assume all metrics improve under normalization.
- Lift the scalar policy to a finite product of cost coordinates; prove budget monotonicity, resource dominance, and scalar recovery. Leave cognitive costs, proof-graph genus, and symmetry discovery as later experiments.

## v0.4a — feasibility spectra (completed)

Paper v0.4, section "Feasibility Spectra and their Finite Antichain Representation"; research note [FEASIBILITY_SPECTRA.md](FEASIBILITY_SPECTRA.md). The scalar v0.2 theory is recovered as the one-dimensional unit model.

| Mathematical claim | Lean declaration | Logic |
|---|---|---|
| ℕ^k is a resource algebra (componentwise order) | `DPT.Profile.*` (`le_trans`, `add_le_add`, `zero_le`, …) | constructive |
| Rule-weighted vector cost; scalar recovery | `DPT.Derivation.vcost`, `vcost_unit`, `feasibleV_unit_iff`, `attainsV_unit_iff` | constructive |
| Region = upward closure of attainable set | `DPT.feasibleV_iff_upClosure`, `feasibleV_upward` | constructive |
| Dominance; monotone scalarizations | `DPT.dominance`, `attainsV_of_dominating`, `VPolicy.ofScalar` | constructive |
| Composition inclusions (→E, ∧I, ∧E) | `DPT.attainable_mp`, `attainable_andI`, `feasibleV_andL/R`, … | constructive |
| Scalar bounds; threshold form of FT_B = δ(m) | `DPT.min_mp`, `min_conj_sandwich`, `attains_iff_min` | constructive |
| Pareto minima exist below attainable profiles | `DPT.exists_paretoMin_below` (decidability hyp.), `Classical.exists_paretoMin_attainable` | hyp. / classical |
| Finite generation (geometric proof) | `DPT.exists_generates` | `ExistsDecidable` hyp. |
| Finite antichain basis, uniqueness, empty and k = 0 cases | `DPT.exists_basis`, `isBasis_minimize`, `antichain_unique`, `IsBasis.unique`, `IsBasis.eq_nil_iff`, `IsBasis.dim_zero` | hyp. / constructive |
| Dickson's lemma, every k | `DPT.dickson_of`, `DPT.Classical.dickson`; constructive `dickson_one` | hyp. / classical |
| Finite basis of every feasibility spectrum | `DPT.Classical.spectrum_basis`, `paretoMin_andI_dominates`, `paretoMin_mp_dominates` | classical |
| Minimum scalar cost exists | `DPT.Classical.exists_minCost` | classical |

Open (not formalized): decidability of bounded feasibility, constructive Dickson for k ≥ 2, the normalization gap, and frontiers under composition. See FEASIBILITY_SPECTRA.md §7.

## v0.4 — constructive FOL and ultrafinitism

Add first-order signatures, sorted term syntax, quantifiers, disjunction and equality, with eigenvariable constraints and a sound translation into dependent types. Formalize budget-relative consistency for finite theories and investigate minimum contradiction cost. Compare successor and binary encodings of numeral access, and relate induced fuzzy profiles to the closure requirements in the 2006 paper. Distinguish cost of reaching a numeral from cost of proving statements about it.

## v0.5 — experiments and external tools

Export costed derivations to a graph format; compare alternative proof routes, sharing, and policy thresholds. Consider an optional ProofScope interchange adapter only after the core cost model is validated; the extraction and explanation pipeline belongs to ProofScope. Lean kernel wall-clock measurements, elaborator work, and human comprehension require separate experiments and calibration.

## Acceptance standard

Every new theorem should have an explicit domain, cost model, and representation. CI must build all modules without proof placeholders. A mathematical claim is not a formalized result until its exact statement has been accepted by the pinned Lean compiler. An executable example is not a general theorem; a structural certificate is not a runtime guarantee.
