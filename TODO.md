# DPT-Lab — Research TODOs

This is a backlog, not authorization to implement everything. Preserve the v0.4 baseline; take one mathematically well-defined task at a time. Existing detailed design decisions remain in `docs/ROADMAP.md` and `docs/FEASIBILITY_SPECTRA.md`.

## P0 — Release and reproducibility

- [x] Consolidate v0.4 on `main` (`d4cef49`): clean `lake build --wfail`, examples, probes, axiom audit (578 declarations) and byte-identical PDF rebuild. CI passed on the three integrated branch tips (checked by the maintainer).
- [ ] Confirm remote CI on `main` and tag `v0.4.0` only after the maintainer approves the release.
- [x] Confirm README commands and all links against the consolidated tree (branch `branding-and-community`).

## P1 — Algebra of feasibility spectra

- [ ] Define finite-antichain union/minimization and prove its upward-closure semantics. **Good first theorem.** Ingredients exist in `DPT/Spectra/Basis.lean` (`minimize`, `isBasis_minimize`, `generates_union`); the union statement itself is not yet formalized.
- [ ] Define finite-antichain Minkowski sum/minimization and establish its upward-closure semantics.
- [ ] Prove the elementary algebraic laws (associativity, distributivity, identity and zero); explore the connection to monomial ideals without conflating operations with logical connectives.
- [ ] Specify useful one-sided composition bounds for conjunction and implication under explicit cost models; construct counterexamples to unjustified equalities. Done in v0.4 for rule-weighted models: `feasibleV_andI`, `feasibleV_mp`, `min_andI`, `min_mp`, `min_conj_sandwich`, `Classical.paretoMin_andI_dominates`, `Classical.paretoMin_mp_dominates`, and the slack-bound counterexample `conj_gap` in `DPT/Spectra/Examples.lean`. Open: bounds for other rules and tightness results.
- [ ] Relate positive-cap natural scores to normalized rational credibility, and clarify which policy laws survive normalization. The manuscript states the correspondence informally (paragraph "Integer scores as rational credibility", including the zero cap); no Lean statement yet.

## P2 — Computability and constructive strength

- [ ] Study bounded feasibility under strictly positive rule weights and a precisely specified finite search space; prove decidability or identify a counterexample.
- [ ] Investigate zero-cost rules and unrestricted bottom elimination separately; infinite derivation sets alone do not establish undecidability.
- [ ] Analyze constructive variants of Dickson's lemma for dimensions ≥ 2 (e.g. almost-full relations); distinguish the statement from arbitrary-subset finite-basis extraction. v0.4 status: k ≤ 1 is constructive (`dickson_one`); all k follow from one explicit inhabitation-decidability hypothesis (`dickson_of`), discharged classically in `DPT.Classical.Spectra`.
- [ ] Investigate cut versus normal proof cost bounds and give explicit families exhibiting a gap (`docs/FEASIBILITY_SPECTRA.md` §7, item 3).

## P3 — First experiments in proof morphology

- [ ] Define a typed, scoped proof representation and exact sharing-based redundancy metric; state what counts as equality.
- [ ] Implement a small, correctness-preserving proof refactoring and prove a strict cost improvement on a nontrivial family.
- [ ] Work through examples of logical flow graphs from Alessandra Carbone and Stephen Semmes; compare them with derivation trees and dependency DAGs.
- [ ] Identify a nontrivial class of symmetries of proof schemas; prove an invariance or compression result with an explicit representation and accounting model.
- [ ] Develop a restricted language of intelligible proof generators; separate description length, execution cost and mathematical explanation.

## P4 — Longer-term questions

- [ ] Investigate genus, cycles and structural detours as resource measures with explicit graph semantics.
- [ ] Extend the calculus to constructive first-order logic, with careful substitution and quantifier cost rules.
- [ ] Study resource-sensitive compositional semantics when proofs share evidence.
- [ ] Explore cognitive feasibility experimentally without treating subjective elegance as logical truth.
- [ ] Consider an optional exchange format for ProofScope measurements and provenance; no mandatory cross-repository dependency.

## Definition of done

A task is complete when the mathematical statement, assumptions, example/counterexample, verification status and limitations are documented. Code tasks must pass the pinned Lean build, probes and audit. Conjectures and empirical observations must remain clearly distinguished from proved results. Mark a box only when the corresponding evidence is committed.
