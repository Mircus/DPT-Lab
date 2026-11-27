<div align="center">
  <img src="assets/DPT-Lab-logo.png" alt="DPT-Lab — a tangled proof graph crystallizing into a symmetric lattice" width="540" />

# DPT-Lab

**Dissipative Proof Theory · Resource-bounded Curry–Howard · Lean 4**

*The shortest proof is not necessarily the simplest proof.*

![Lean](https://img.shields.io/badge/Lean-4.19.0-3159a6) ![Research baseline](https://img.shields.io/badge/research-v0.4-008b8b) [![License: MIT](https://img.shields.io/badge/License-MIT-goldenrod.svg)](LICENSE)

[Read the paper](Paper/main.pdf) · [Contribute](CONTRIBUTING.md) · [Research TODOs](TODO.md) · [Roadmap](docs/ROADMAP.md)
</div>

## Why DPT-Lab?

A proof can be correct and still be practically inaccessible. It may take too long to construct, require too many resources to check, repeat the same argument many times, or obscure a simple symmetry behind layers of formal detail.

DPT-Lab asks a mathematical question: **what makes a proof feasible for a finite intelligence?** We study resource-bounded evidence, the geometry and structure of derivations, and how available resources constrain access to truth. We do not change the notion of logical validity.

The project revisits the ultrafinitist work of Mirco A. Mannucci and Rose Cherubin ([2006 paper](https://arxiv.org/abs/cs/0611100)) through a resource-bounded Curry–Howard perspective. It combines a mathematical manuscript with a small, reproducible Lean laboratory. The structural-complexity agenda draws on the work of Alessandra Carbone, Stephen Semmes and others discussed in the manuscript.

## A tiny example

Suppose two proofs of the same proposition have resource profiles `(2, 10)` and `(7, 3)`. Neither dominates the other. A third proof with profile `(8, 12)` dominates `(2, 10)` and so adds no new feasible budgets. The first two form the minimal antichain for this example; the lab checks this by evaluation in [`DPT/Spectra/Examples.lean`](DPT/Spectra/Examples.lean).

This is the idea behind **feasibility spectra**. For finitely many natural-valued resources, every spectrum has a unique finite antichain of Pareto-minimal profiles whose upward closure is exactly the set of feasible budgets; the antichain is empty exactly when the sequent has no derivation. The lab proves this by a geometric slicing argument and obtains Dickson's lemma for every dimension as a corollary. This is an existence result, not a general algorithm for discovering the basis.

## What's in the lab?

| Research component | Status at the v0.4 baseline |
| --- | --- |
| Costed intuitionistic propositional derivations and typed certificates | Formalized |
| Scalar Truth Transfer Policies (antitone natural-valued scores) and budget laws | Formalized |
| Substitution-size accounting for proof skeletons and exponential unfolding | Formalized |
| Multidimensional profiles and resource dominance | Formalized |
| Finite antichain representation, uniqueness and Dickson's lemma | Formalized; the one classical step is isolated in `DPT.Classical.Spectra` |
| One-sided resource-sensitive composition bounds (∧I, →E) | Formalized under rule-weighted cost models |
| Logical-flow geometry, redundancy, symmetry, generative and cognitive complexity | Research agenda; not yet implemented |

The implementation is a deep embedding, not a modification of Lean's kernel. It is not a general proof analyzer, a full first-order calculus, or a tool that assigns objective elegance scores. A rejected budget certificate does not establish logical falsity, nor that no other proof fits the budget.

## Start exploring

Install Lean using [the official instructions](https://lean-lang.org/install/). Access to the private repository is required until the maintainer decides to publish it.

```sh
git clone https://github.com/Mircus/DPT-Lab.git
cd DPT-Lab
lake build --wfail                 # library, warnings treated as errors
lake env lean DPT/Examples.lean    # scalar smoke test
lake build --wfail DPTValidation   # semantic axiom audit + paper-claim probes
Paper/build.sh                     # optional: reproducible PDF build (Docker, TeX Live)
```

The repository pins Lean 4.19.0 and has no Mathlib dependency (core and `Std` only). The first build may download the compiler. See [validation notes](docs/VALIDATION.md) for the axiom-audit procedure and regression checks.

Expected scalar smoke-test outputs:

```text
3
false
true
7
[(0, 1), (1, 3), (2, 7), (3, 15), (4, 31), (5, 63), (6, 127), (7, 255), (8, 511), (9, 1023), (10, 2047)]
```

## Find your way around

| Path | What's there |
| --- | --- |
| [`Paper/main.pdf`](Paper/main.pdf) | Research paper, including the geometric finite-basis proof and bibliography |
| [`Paper/main.tex`](Paper/main.tex) | LaTeX source; [`Paper/build.sh`](Paper/build.sh) rebuilds the PDF reproducibly |
| [`DPT/`](DPT/) | Lean definitions, theorems and examples: `Core` (derivations, costs, soundness, budget laws, certificates), `Policy` (credibility policies), `Expansion` (skeleton unfolding), `Examples` |
| [`DPT/Spectra/`](DPT/Spectra/) | Resource profiles, feasibility regions, Pareto minima, finite basis theory |
| [`DPT/Classical/`](DPT/Classical/) | Explicitly isolated classical results; the only place `Classical.choice` is permitted |
| [`validation/`](validation/) | Semantic axiom audit and paper-claim probes (`lake build DPTValidation`) |
| [`docs/FEASIBILITY_SPECTRA.md`](docs/FEASIBILITY_SPECTRA.md) | Mathematical design, limitations and open conjectures |
| [`docs/ROADMAP.md`](docs/ROADMAP.md) | Theorem map and development roadmap |
| [`docs/VALIDATION.md`](docs/VALIDATION.md) | Validation report and reproduction commands |
| [`docs/SCOPE.md`](docs/SCOPE.md) | Architectural scope and relation to ProofScope |
| [`TODO.md`](TODO.md) | Open problems and contribution-sized tasks |

## DPT-Lab and ProofScope

DPT-Lab develops the **mathematics of proof feasibility**. [ProofScope](https://github.com/Mircus/ProofScope) investigates the recovery of evidence-linked, human-understandable explanations from actual formal proofs. They are independent projects; neither is required to build the other.

## Help shape the research

You do not have to be a Lean expert. Mathematicians, logicians, constructive mathematicians, computer scientists and educators can contribute through examples, counterexamples, definitions, literature notes, proofs or formalizations. Start with [the contributor guide](CONTRIBUTING.md) and [the open research questions](TODO.md).

## Verification and release status

The v0.4 baseline is commit `d4cef49` on `main`. On that commit, a clean Lean 4.19.0 build passes with warnings treated as failures; the examples, paper-claim probes and semantic axiom audit (578 declarations) pass; no `sorry`, `admit`, `native_decide` or custom axioms occur; and `Paper/build.sh` reproduces the committed 29-page `Paper/main.pdf` byte for byte under the `texlive/texlive:latest-medium` image. Constructive modules use only `propext` and `Quot.sound`; `Classical.choice` is confined to `DPT.Classical.Spectra`, and existence there does not imply computability.

GitHub Actions passed on the three branch tips integrated into v0.4, as checked by the maintainer. CI on `main` and the `v0.4.0` release tag are pending the maintainer's confirmation.

## Citation

Mirco A. Mannucci, *Dissipative Proof Theory via Resource-Bounded Curry–Howard: Costs, Credibility, Structural Feasibility, and the Geometry of Proofs*, research draft v0.4, November 2026, HoloMathics LLC. Cite the precise version or commit used.

## License

[MIT](LICENSE). The license covers original repository materials to the extent the copyright holders have the right to license them; it does not relicense third-party works cited in the manuscript.
