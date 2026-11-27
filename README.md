# DPT-Lab — Dissipative Proof Theory

Research prototype accompanying **Dissipative Proof Theory via Resource-Bounded Curry–Howard**, Mirco A. Mannucci, HoloMathics LLC (paper v0.3, November 2026; Lean starter unchanged from v0.2).

[Read the paper (PDF)](Paper/main.pdf) · [LaTeX source](Paper/main.tex) · [Research roadmap](docs/ROADMAP.md) · [Scope and ProofScope boundary](docs/SCOPE.md)

## Why this exists

A proof's logical validity, its resource cost, its accessibility under a budget, and its credibility under a chosen Truth Transfer Policy are different notions. DPT-Lab is a small test bed for making those distinctions precise. It revisits the dissipative proof theory of Mannucci and Cherubin ([2006](https://arxiv.org/abs/cs/0611100)) through a resource-bounded Curry–Howard perspective.

The initial implementation deliberately uses a deep embedding of intuitionistic propositional natural deduction, with derivations in `Type`, rather than attempting to instrument Lean's own elaborator or kernel. Costs are derivation-tree node counts. No empirical claims about checking time, proof search complexity or human comprehension are made.

## Structural feasibility (paper v0.3)

The revised paper extends the original Truth Transfer Policy to a multidimensional profile of operational and structural costs, including representation-dependent repetition, detours, graph genus, generative description, and agent-relative comprehension. It places this proposal in the tradition of Statman, Buss, Girard, and especially Carbone and Semmes. These additions are mathematical definitions, examples, and a research agenda, not new Lean implementations.

**DPT-Lab is not ProofScope.** DPT-Lab is the laboratory for formal definitions, resource policies, budgeted consequence, and certified measurements or refactorings. [ProofScope](https://github.com/Mircus/ProofScope) is the separate project for extracting and interpreting actual formal proofs and producing evidence-linked human-readable explanations. No runtime dependency, shared implementation, or automatic explanation engine is introduced here.

## Run locally

Install Lean with [elan](https://lean-lang.org/install/). From the repository root:

```sh
lake build
lake env lean DPT/Examples.lean
```

The repository pins Lean 4.19.0 (a baseline, not a claim that this is the latest release). It uses only `Std`, with no Mathlib dependency. The first run may need internet access to install the pinned compiler.

**Validation status:** `lake build --wfail` succeeds with Lean 4.19.0 from a clean tree, the examples produce the outputs below, and `#print axioms` shows only `propext` and `Quot.sound` (no `sorryAx`, no `Classical.choice`). No `sorry`, `admit` or `axiom` declarations. See [docs/VALIDATION.md](docs/VALIDATION.md) for details, including theorem-to-paper faithfulness and known gaps.

## What is included

| Module | Contents |
|---|---|
| `DPT/Core.lean` | Formulas, indexed derivations, cost extraction, logical soundness, budget laws, typed certificate checker |
| `DPT/Policy.lean` | Antitone integer credibility policies, hard cutoff, threshold evidence |
| `DPT/Expansion.lean` | Exact replacement size identity and exponential unfolding of shared proof skeletons |
| `DPT/Examples.lean` | Modus ponens, accepted/rejected certificates, policy and expansion examples |
| `DPT/Spectra/` | v0.4: ℕ^k profiles, weighted vector costs, feasibility regions, dominance, Pareto minima, Dickson (k ≤ 1); see [docs/FEASIBILITY_SPECTRA.md](docs/FEASIBILITY_SPECTRA.md) |
| `DPT/Classical/` | v0.4: classical consequences (existence of minima, finite basis from Dickson); the only place `Classical.choice` is permitted |
| `validation/` | Semantic axiom audit and paper-claim regression probes (`lake build DPTValidation`) |
| `Paper/` | Revised manuscript and compiled PDF |
| `docs/` | Theorem map, scope and development roadmap |

Smoke-test outputs (observed with Lean 4.19.0):

```text
3
false
true
7
[(0, 1), (1, 3), (2, 7), (3, 15), (4, 31), (5, 63), (6, 127), (7, 255), (8, 511), (9, 1023), (10, 2047)]
```

The certificate verifies that the claimed upper bound covers the actual node count and is within the budget. Because the proof is intrinsically typed, the checker does not parse arbitrary proof bytes. A rejected certificate does not mean the theorem is false, or that no other proof fits the budget.

## Contributing

Start with an issue describing the cost metric, representation, theorem statement, and test case. Keep logical soundness separate from resource adequacy. Include a small executable counterexample whenever a proposed accounting principle fails. Do not introduce an axiom or a proof placeholder to make the build pass.

This research draft and code are provided for author review. A public distribution license has not been selected; choose one before accepting external contributions or publishing the repository.
