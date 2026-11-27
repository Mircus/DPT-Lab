# Validation report — DPT-Lab v0.3 baseline

> Historical record of the v0.3 validation. For the v0.4 feasibility-spectra extension see [FEASIBILITY_SPECTRA.md](FEASIBILITY_SPECTRA.md) §8. Since then the audit also skips compiler `_spec*` specializations, and the declaration count has grown.

Branch `validation-v03`, based on `d486acb` (Initial DPT-Lab v0.3). Validation date 2026-11-27.
This step only validates what exists. It does not add to the library: the `DPT` library source is unchanged.

## 1. Toolchain and build

| Item | Result |
|---|---|
| Toolchain | `leanprover/lean4:v4.19.0` as pinned (Lean 4.19.0, commit `6caaee842e94`, Lake 5.0.0). **Not upgraded.** |
| Platform | Windows 11 x86_64 (local); CI target is `ubuntu-latest` |
| Dependencies | None (`lake-manifest.json` has no packages); only core/`Std`. **No Mathlib.** |
| Clean build | `rm -rf .lake && lake build`: all 7 jobs built, `Build completed successfully` |
| Warnings | `lake build --wfail`: zero warnings, zero errors |
| Compilation errors found | **None.** No Lean source was modified. |

Note: the first `lake build` printed "Replayed" because a local, git-ignored `.lake/` cache was already present. All results above come from a clean rebuild.

## 2. Examples

`lake env lean DPT/Examples.lean` output, which matches the expected output in README exactly:

```text
3
false
true
7
[(0, 1), (1, 3), (2, 7), (3, 15), (4, 31), (5, 63), (6, 127), (7, 255), (8, 511), (9, 1023), (10, 2047)]
```

All nine `example` assertions in `DPT/Examples.lean` (`rfl`/`decide`) are accepted by the kernel.

## 3. Placeholders and axioms

- No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by` or `extern` anywhere in `DPT/`, `DPT.lean` or `validation/`.
- The initial audit ran `#print axioms` on the 15 declarations named in the ROADMAP. The semantic audit in §4a supersedes it and gives the same results:

| Declaration | Axioms |
|---|---|
| `Derivation.cost`, `feasible_mono`, `Certificate.accept`, `Certificate.accept_sound`, `attains_budget_mono`, `attains_threshold_anti`, `attains_zero_iff` | none |
| `Derivation.sound`, `feasible_sound`, `Certificate.accept_complete` | `propext` |
| `feasible_mp`, `linearPolicy`, `hardPolicy`, `Tree.size_plug`, `duplicate_size` | `propext`, `Quot.sound` |

No declaration depends on `sorryAx`, `Classical.choice` or `Lean.ofReduceBool`. In particular, soundness is proved without choice.

## 4. GitHub Actions workflow

I reviewed it statically. It could not be run here: `gh` is not authenticated and nothing was pushed.

| Finding | Severity | Correction |
|---|---|---|
| The placeholder step `! grep …` passes **silently** when grep itself fails (exit 2 negated to 0), for example if a path is missing. I reproduced this locally. | Implementation bug | Replaced with an explicit status check: 0 means fail, 1 means pass, >1 means fail |
| The scan did not cover `axiom` declarations, `native_decide`, `implemented_by`/`extern`, or the scripts | Gap | Pattern extended (superseded by §4a) |
| No axiom audit in CI | Gap (ROADMAP step 1) | Added (superseded by the semantic audit, §4a) |
| Build warnings not enforced | Hardening | `build-args: "--wfail"` |
| Paper-claim probes not run | Gap | Added; now built as part of `DPTValidation` |

### 4a. Revised audit (consolidation, Phase A.6)

The first audit mixed two different questions: "which axioms does a theorem rest on?" (a logical question) and "does a forbidden word appear in the text?" (a lexical one). These are now separated.

**Semantic audit (authoritative), `validation/AxiomAuditCore.lean` and `validation/AxiomAudit.lean`.** This is built by `lake build --wfail DPTValidation` and fails the build on violation.

- It visits every constant whose module of origin is `DPT*` or `PaperClaimProbes`: 289 at present, including auxiliary `match_`/`proof_` declarations. For each one it computes `Lean.collectAxioms`.
- Policy by module:
  - `propext` and `Quot.sound` are always allowed.
  - `Classical.choice` is allowed **only** in modules with a `Classical` name component, such as a future `DPT.Classical.*`. It is excluded from the constructive baseline, but it is not treated as illegitimate in itself.
  - Anything else fails: `sorryAx`, `Lean.ofReduceBool`/`ofReduceNat` (from `native_decide`), or any user `axiom`.
- The 19 ROADMAP and probe declarations must exist, which guards against a theorem silently disappearing through a rename. Their axiom sets are printed.
- Code-generator IR constants (`_cstage*`, `_elambda*`) are skipped as roots. They are not kernel-checked and legitimately mention `lcProof`. This is sound, because a kernel-checked declaration that used one would still show the offending axiom in its own set.
- Negative tests, run locally:
  - a keyword only in a comment: passes
  - `sorry`: fails (`sorryAx`)
  - `native_decide`: fails (`Lean.ofReduceBool`)
  - a custom `axiom`: fails (the axiom's name)
  - `Classical.em` in a baseline module: fails (`Classical.choice`)
  - the `Classical` module policy admits choice

**Lexical scan (secondary).** This covers only what the axiom audit cannot see:

- `@[implemented_by]`/`@[extern]` and `unsafe`, which can make `#eval` output disagree with the kernel without adding any axiom
- `debug.skipKernelTC`
- `native_decide` inside `example`s, which are not stored in the environment

Line and block comments are stripped before matching. `sorry` inside an `example` is caught instead by `--wfail` ("declaration uses sorry").

Known limits:

- The comment stripper does not parse string literals.
- A `Classical`-named module is a convention, not an enforcement of content.
- Declarations in files outside both libraries are not audited.

## 5. Faithfulness of theorem statements to the paper

| Paper claim | Lean | Verdict |
|---|---|---|
| §Lean "Logical soundness" | `Derivation.sound` | Faithful (valuation `Nat → Prop`, all seven rules) |
| Thm "Budget laws" (1) | `feasible_mono` | Faithful (scalar `Nat`, ≤) |
| Thm "Budget laws" (2), "by erasure" | `feasible_sound` | Faithful but **stronger and different**: Lean proves semantic validity under satisfying valuations. The paper's statement (derivability in the underlying logic) is the projection `Feasible → Nonempty (Derivation Γ A)`, which holds by definition. |
| Thm "Budget laws" (3) | `feasible_mp` | Faithful with κ_ΠE = 1 |
| Thm "Budget laws" (4) | not in library | Probe `feasible_of_derivation` (trivial) |
| §Lean "Certificate soundness": "accepts *exactly* when C(d) ≤ c ≤ B" | `accept_sound` + `accept_complete` | Faithful. The iff is proved as probe `accept_iff`. "Complete" means complete for *that* certificate, not complete for `Feasible`, as the README states. |
| E_{B,k}: monotone in B, antitone in k, E_{B,0} ⇔ feasibility | `Attains`, `attains_*` | Faithful, with ℕ-valued scores in place of [0,1] |
| δ_M(n) = max(M−n, 0); score 7 at M=10 | `linearPolicy` (truncated `-`) | Faithful |
| Hard feasibility policy | `hardPolicy` | Faithful |
| Thm "Exact replacement accounting" | `Tree.size_plug` | Faithful, including "no recursive replacement inside u" |
| Prop "Exponential exposure" (about ND proofs p_{n+1} = ⟨p_n, p_n⟩) | `duplicate_size` on untyped `Tree` | **Proved for a skeleton, not for derivations.** Probe `pn_cost` proves `(pn n).cost + 1 = 2^(n+1)` for the actual `Derivation`s. The "n+1 shared nodes" half is not formalized because no DAG representation exists. |
| §uf: from {P, P→⊥}, a contradiction costs 3 and none costs 1 or 2 | not in library | Verified by the probes (`Feasible T .bot 3` and `not_feasible_bot_2`) |
| §Lean module table and example numbers (3, accept/reject, 7, 2047) | `Examples.lean` | Match the observed output |

Paper-claim probes (`validation/PaperClaimProbes.lean`) are retained as a **regression verification instrument**. They live in the separate `DPTValidation` library, which `DPT` does not import, and they do not count as formalized library results in ROADMAP.

### Paper content with no Lean counterpart (expected at v0.3, listed so nothing is assumed formalized)

These have no formal counterpart:

- general resource algebras, rule weights κ_r, and vector costs
- real-valued TTPs into [0,1]
- FT_B (supremum) and the identity FT_B = δ(m_Γ(A))
- the minimum cost m_Γ
- rule-local credibility propagation and the q^{C(d)} factorization
- B-consistency as a general notion
- Dickson-style frontiers
- the structural profile, the dominance proposition, K_{L,G}, crystallization
- everything Π/Σ/Id/FOL

## 6. Mathematical weaknesses (separate from implementation)

None of these affect the Lean code. They concern the manuscript, which was **not modified**.

1. **Term cost vs derivation cost.** `Cost(t)` is used for terms in Remark "Budgets and feasibility", §Credibility of proofs, Example 2 and §Cut. `C(d)` is used for derivations in §3.3 and later. With a charged `Conv` rule (Appendix A), one term has derivations of unboundedly many costs, so `Cost(t)` is ill-defined unless it is defined as a minimum over derivations. §3.3 acknowledges this, but the earlier notation contradicts it.
2. **"Costed constructive translation" is labelled a Theorem but is schematic and has no proof.** As stated, ρ_π is computed compositionally by construction, so the content is the typability of t_π, which is the standard Curry–Howard result. This should be either proved for a stated rule set or labelled a construction or claim.
3. **"Feasible truth as a semantics" (§8.3) has no compositional clauses.** No relation is given between FT_B(A∧B), FT_B(A→B) and their components. Only monotonicity in B and the implication-elimination lower bound (Budget law 3) are established. "Semantics" currently means a valuation of formulas, not a compositional interpretation.
4. **The exponential-decay policy e^{−α‖ρ‖} (§9.2)** is antitone only if ‖·‖ is monotone with respect to ⪯. That holds for ℕ^k with componentwise order and ℓ¹, but not for an arbitrary resource preorder. The hypothesis should be stated.
5. **Exponential exposure is stated for ND proofs, but the cited formal evidence is a binder-free tree.** The paper's §Lean "Expansion" paragraph discloses this. The derivation-level count now holds by the probe, but the comparison with a shared representation (n+1 nodes) has no formal object yet.
6. **Codomain mismatch.** TTPs are maps into [0,1] with optional normalization δ(0)=1. Lean policies are ℕ-valued with a cap and need not satisfy `score 0 = cap`. The paper states division by M is possible, which is fine. But no Lean result yet transfers to real-valued policies, and normalization is not enforced.
7. **Dominance proposition (structural TTPs)** is correct but immediate. It is the only proved statement in §15. The substantive claims there remain programmatic, as the text itself says: non-additivity of genus/K, and existence of minimal profiles when w_E is real-valued.
8. **The rule-local propagation claim** (root score exactly q^{C(d)} when leaves score q^{κ}) is correct by induction. It assumes the leaf charge κ_l is the hypothesis-rule overhead. It is not formalized; this is ROADMAP item 2.

I checked the following and found them correct:

- the 1/(n+1) counterexample to submultiplicativity
- hard-indicator submultiplicativity when 0 is least
- the (2,10)/(7,3) frontier example
- the path-calculus failure of cut at budget 1
- the hole/leaf cases of the replacement identity
- 2(2^{n+1}−1)+1 = 2^{n+2}−1
- G_B(0) = 1
- the n(n+1) reindexing

## 7. Stale statements

- `Paper/main.tex` §"The Lean Laboratory", paragraph "Verification status", still says the scripts are not kernel-checked. **Left unchanged pending authorization.** Suggested replacement: the scripts are accepted by Lean 4.19.0 with no placeholders, and only `propext`/`Quot.sound` are used.
- README "Validation status" / "not observed in Lean yet" and the ROADMAP "(scripts pending build)" header were outdated. Updated on this branch.

## 8. Architecture

There is no ProofScope dependency, import, submodule or shared code. `lake-manifest.json` has no packages.

## Reproduce

```sh
rm -rf .lake && lake build --wfail
lake env lean DPT/Examples.lean
lake build --wfail DPTValidation   # semantic axiom audit + paper-claim probes
```
