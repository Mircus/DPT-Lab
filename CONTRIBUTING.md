# Contributing to DPT-Lab

Welcome. DPT-Lab is a research laboratory, not a race to accumulate Lean code. A crisp counterexample or a better definition can be more valuable than hundreds of lines of formalization.

## Where you can help

| Background | A good first contribution |
| --- | --- |
| Proof theory or logic | Check a cost law, find a counterexample, clarify a structural invariant |
| Constructive mathematics | Analyze the logical strength of a finite-basis statement |
| Lean | Formalize a small lemma or add an executable regression example |
| Combinatorics or geometry | Compare graph representations and identify precisely what a metric measures |
| Mathematics education | Compare two proofs and explain their different conceptual demands |
| Literature and exposition | Verify references, refine definitions or improve the paper's examples |

Read the [paper](Paper/main.pdf), [scope note](docs/SCOPE.md) and [TODO list](TODO.md) before proposing a substantial change. The repository is currently private; request access from the maintainer if needed. An MIT license does not itself grant GitHub access.

## Proposing an idea

Open an issue (or discuss with the maintainer) stating the problem, the mathematical objects and assumptions, the proposed claim or experiment, a small example, and a criterion for success. For a theorem, state exactly what is claimed. For a conjecture, label it as such. For an empirical measure, explain what it estimates and what it does not.

## Making a contribution

1. Work from the approved baseline and create a focused branch, for example `research/shared-cost` or `docs/flow-graphs`.
2. Keep the change small. Separate mathematical definitions, proofs, examples and documentation where practical.
3. Build with `lake build --wfail`, run `lake env lean DPT/Examples.lean`, and run `lake build --wfail DPTValidation` (axiom audit and paper-claim probes). Follow the axiom-audit and manuscript-build instructions already documented in the repository. Preserve the pinned toolchain.
4. Open a pull request with a concise mathematical rationale, exact tests and known limitations. If submitting research rather than code, a Markdown or LaTeX note with a fully specified example is welcome.

## Mathematical and formal standards

- Distinguish logical correctness, proof resources, budget feasibility, credibility and explanatory adequacy.
- Declare the cost model, representation, order and background assumptions. A DAG, a logical flow graph and a conceptual graph are not interchangeable.
- Do not introduce `sorry`, `admit`, `native_decide` or custom axioms to bypass verification. Follow the project's actual axiom allowlist, not merely a text scan.
- Keep classical dependencies in the designated `DPT.Classical.*` modules. Do not present a classical existence result as an executable algorithm.
- Provide invariance and counterexample tests when introducing a structural metric. A lower metric is not automatically greater mathematical understanding.
- Keep ProofScope independent. Any interoperability proposal needs an explicit, optional interface and maintainer approval.
- Use AI tools if helpful, but independently review their mathematical claims, references and formal output. Disclose material AI assistance where relevant.

## Review and credit

Review is based on mathematical soundness, clarity, reproducibility and scope. Be respectful, criticize arguments rather than people, and cite prior work. Nontrivial research contributions will be discussed with the maintainer for appropriate acknowledgment or authorship according to actual contribution. By submitting an accepted contribution, you agree to license your original contribution under the repository's MIT license; do not submit material you lack permission to license.
