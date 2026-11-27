# DPT-Lab / ProofScope: project boundary

Paper v0.3, November 2026. Architectural intent, not a claim of integration.

| | DPT-Lab | ProofScope |
|---|---|---|
| Research question | What makes evidence feasible under a resource policy? | How do we reconstruct mathematical meaning from checked proofs? |
| Primary input | Explicit, typed proof representations and specified costs | Lean declarations, terms, proof states and provenance |
| Primary output | Definitions, theorems, resource vectors, verified bounds and certificates | Evidence-linked conceptual graphs, human-readable sketches, certified intermediate lemmas when possible |
| Owns | Cost algebra, feasible truth/consistency, structural metric semantics, certified refactoring conditions | Extraction, episode recognition, provenance, conceptual interpretation, explanatory rendering and transfer tests |
| Not responsible for | Lean extraction pipeline, heuristic explanation engine, or proof visualizer | Canonical Truth Transfer Policy or foundational resource-sensitive semantics |

The reference for ProofScope is the November 21, 2026 research proposal, *ProofScope: From Machine-Checked Proofs to Mathematical Understanding*, and its planned architecture, rather than a verified audit of its current remote implementation. The remote README could not be fetched (GitHub returned 404). No remote repository was modified.

## Optional future interface (not implemented)

For each measurement exchange: proof/environment identity; target statement and assumptions; graph/term representation and extraction version; metric identifier, definition version, units, and parameters; measured value or explicit unknown; evidence location and trust status. The consumer must not promote heuristic data to certified evidence.

A dependency DAG is not a logical flow graph; a conceptual graph is neither by default. A certified theorem-preserving transformation does not establish explanatory quality. A score describing one proof does not establish the minimum cost among all proofs of the theorem.

No mandatory package or runtime dependency in either direction. Develop and test DPT-Lab independently using small typed examples. Leave the RH-scale corpus and any evaluation on real large Lean proofs to a later, separately scoped collaboration.
