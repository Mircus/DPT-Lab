# Feasibility spectra (v0.4 research note)

Branch `feasibility-spectra-v04`. This note is the mathematical companion to `DPT/Spectra/*` and `DPT/Classical/Spectra.lean`. Each claim below is tagged:

- **[L]** proved in Lean, constructive
- **[Lc]** proved in Lean using classical logic
- **[Lh]** proved in Lean from an explicit hypothesis
- **[P]** proved on paper only
- **[C]** conjecture or open

The scope is the propositional calculus of `DPT.Core` (atoms, ⊥, ∧, →; seven rules). The v0.2 scalar theory is untouched and is recovered as a special case.

## 1. Profiles and cost models

A *profile* is an element of ℕ^k (`Profile k := Fin k → ℕ`). It carries pointwise `+`, zero, and the componentwise order ≤.

**Prop 1.1 [L]** (ℕ^k, +, 0, ≤) is a resource algebra in the sense of the paper:

- a commutative monoid
- a partial order
- 0 is least
- + is monotone in both arguments

The order is decidable.

A *cost model* is a weight map `w : Rule → ℕ^k`. The cost of a derivation is `C_w(d) = w(r(d)) + Σ C_w(premises)` (`Derivation.vcost`).

**Prop 1.2 (scalar recovery) [L]**

- If every rule has weight 1 in coordinate i, then `C_w(d)_i = cost(d)`, the v0.2 node count.
- In particular the model `k = 1`, `w ≡ 1` gives `cost` (`vcost_unit`).
- Feasibility and threshold evidence agree with v0.2's `Feasible` and `Attains` (`feasibleV_unit_iff`, `attainsV_unit_iff`).

## 2. Attainable sets and feasibility regions

For a sequent Γ ⊢ A, define:

- `Att_w(Γ,A) = { C_w(d) : d derives Γ ⊢ A }`
- `Reg_w(Γ,A) = { b : ∃ d, C_w(d) ≤ b }`

**Prop 2.1 [L]**

1. `Reg` is upward closed.
2. `Reg = ↑Att`, its upward closure.
3. `b ∈ Reg` implies that A holds in every valuation satisfying Γ.
4. `C_w(d) ∈ Reg` for every derivation d.

## 3. Dominance and structural policies

A *structural policy* is a bounded antitone map `δ : ℕ^k → ℕ` (`VPolicy`). Threshold evidence `E_{b,t}` means that some d has `C_w(d) ≤ b` and `t ≤ δ(C_w(d))`.

**Prop 3.1 (dominance) [L]** If `C_w(e) ≤ C_w(d)`, then every budget admitting d admits e, and `δ(C_w(d)) ≤ δ(C_w(e))`. In addition:

- `E_{b,t}` is monotone in b and antitone in t.
- `E_{b,0}` holds iff b ∈ Reg.
- If every derivation is dominated by one in a set S, then threshold evidence can always be taken from S (`attainsV_of_dominating`). This is the precise form of "discarding dominated profiles changes no feasible-truth value".

**Prop 3.2 [L]** `δ ∘ σ` is a structural policy whenever δ is a scalar policy and `σ : ℕ^k → ℕ` is monotone for the product order. The ℓ¹ total is monotone (`VPolicy.ofTotal`). This is the Lean counterpart of the manuscript's monotone-scalarization requirement.

## 4. Pareto-minimal profiles

c is *Pareto-minimal* in P ⊆ ℕ^k if c ∈ P and no c' ∈ P lies strictly below c.

**Prop 4.1 [L]** Pareto-minimal elements form an antichain: if m ≤ m' are both minimal, then m = m'.

**Thm 4.2 (minimal elements exist) [Lh]/[Lc]**

- Assume it is decidable, for each c, whether some element of P lies strictly below c. Then every element of P dominates a Pareto-minimal element of P [Lh].
- Consequently `Reg = ↑Min(Att)`.
- Excluded middle discharges the hypothesis for every P [Lc].

*Proof idea.* Strict domination strictly decreases the ℓ¹ total (`total_lt`), so recursion on the total terminates.

Thm 4.2 does **not** use Dickson's lemma. Well-foundedness of ℕ^k suffices for existence of minimal elements; Dickson is needed only for *finitely many* of them (§6).

*Remark (why classical).* For k = 1 and an arbitrary predicate P, Thm 4.2 says that every inhabited subset of ℕ has a least element. That implies a form of excluded middle for P. So the classical step is unavoidable in general, not an artefact of the formalization. Where attainability is decidable, the hypothesis can be discharged constructively. Whether it is decidable for this calculus is open (see §7).

**Cor 4.3 (scalar minimum cost) [Lc]** Every derivable sequent has a minimum node count `m_Γ(A)` (`exists_minCost`). It is not effectively computable in general.

**Thm 4.4 (threshold form of FT_B = δ(m)) [L]** Let n be the minimum cost of Γ ⊢ A. Then `E_{B,t}(A)` holds iff `n ≤ B` and `t ≤ δ(n)`. This formalizes the manuscript's identity `FT_B(A) = δ(m_Γ(A))` if `m_Γ(A) ≤ B`, and 0 otherwise. Because scalar ℕ costs attain their infimum, the supremum in FT_B is attained.

## 5. Composition inequalities

**Prop 5.1 (exact composition) [L]** For any cost model:

- `Att(A→B) + Att(A) + w(→E) ⊆ Att(B)`
- `Att(A) + Att(B) + w(∧I) ⊆ Att(A∧B)`
- `Att(A∧B) + w(∧E₁) ⊆ Att(A)`, and similarly for ∧E₂

The same inclusions hold for regions (`feasibleV_mp`, `feasibleV_andI`, `feasibleV_andL/R`). These are Minkowski-sum inclusions; the first is Budget law (3) in vector form.

**Cor 5.2 (minimum costs, unit charges) [L]**

- `m(B) ≤ m(A→B) + m(A) + 1`
- `max(m(A), m(B)) ≤ m(A∧B) + 1 ≤ m(A) + m(B) + 2`

The vector analogue [P, immediate from 5.1 and 4.2]: every profile in `Min(A) + Min(B) + w(∧I)` dominates some element of `Min(A∧B)`.

**Example 5.3 (the bounds are not tight) [L]** From Γ = [A∧B], we have m(A∧B) = 1 and m(A) = m(B) = 2. The lower bound is attained; the upper bound 5 overshoots by 4.

There is no lower bound for implication in terms of components. A→B is derivable with cost 2 whenever B ∈ Γ, whatever m(A) is. So the cost of A→B carries no information about the cost of A. This is one concrete reason why FT_B is not compositional (manuscript §8.3).

**Example 5.4 (incomparable routes) [L]** Take Γ = [P→Q, P, Q∧Q] with hypotheses free, →E costing (2,10) and ∧E₁ costing (7,3). Then Q has routes costing (2,10) and (7,3).

- The two profiles are incomparable.
- Budget (5,5) admits neither route; budget (8,5) admits the second.
- The ℓ¹ total prefers the second route (10 < 12), while the first coordinate alone prefers the first (2 < 7). A scalar score is a policy-dependent view of the frontier.

The Lean check concerns the two exhibited derivations. It does not prove that these are the only minimal profiles of Q.

## 6. Finite basis and Dickson's lemma

**Dickson's lemma (sequence form).** Every f : ℕ → ℕ^k has indices i < j with f(i) ≤ f(j). In Lean, `Dickson k` is a `Prop` used as a hypothesis, not as an axiom.

**Thm 6.1 [L]** `Dickson 0` and `Dickson 1` hold. For k = 1 the proof is constructive: a sequence starting at value n has a good pair among its first n + 2 terms.

**Thm 6.2 (finite basis) [Lh]/[Lc]** Assume `Dickson k`. Then for every P ⊆ ℕ^k:

1. Every sequence of Pareto-minimal elements of P repeats a value [Lh, constructive given the hypothesis].
2. The set of Pareto-minimal elements of P is the set of entries of a finite list [Lh + Lc].

With Thm 4.2, every feasibility region `Reg_w(Γ,A) ⊆ ℕ^k` is the upward closure of finitely many attainable profiles. For k = 1 this is unconditional: the region is `[m, ∞)` or empty.

### Dickson feasibility study

| Route | Content | Estimate | Assessment |
|---|---|---|---|
| A. Self-contained classical proof | Peak lemma: every ℕ-sequence has a nondecreasing subsequence (classical, about 100 lines). Strengthen to "every sequence in ℕ^k has a subsequence nondecreasing in all coordinates" by induction on k, using subsequence composition (about 100–150 lines). `Dickson k` follows from the first two terms. | 250–350 lines; no new dependency | **Recommended.** It fits the existing pattern (statement constructive, proof in `DPT.Classical`). It keeps DPT-Lab Mathlib-free and keeps the toolchain pinned. The obstacles are routine bookkeeping with strictly monotone index maps, without Mathlib's `StrictMono` API. |
| B. Constructive proof | Almost-full relations: ≤ on ℕ is almost full, and almost-full relations are closed under products (intuitionistic Ramsey). Reference: Vytiniotis–Coquand–Wahlstedt, *Stop when you are almost-full* (ITP 2012, in Coq). | 600–1000 lines | Mathematically the better fit for a constructive baseline, because it makes the k = 1 bounded-search argument uniform. Too large for this milestone. |
| C. Import Mathlib | Mathlib states Dickson-type results as partial well-orders on finite products. I believe the lemma is `Pi.isPWO` in `Mathlib/Order/WellFoundedSet.lean`, with antichain finiteness derivable there; I have **not** verified the exact names against a Mathlib release compatible with Lean 4.19.0. | Trivial proof; heavy dependency | **Not preferable now.** It brings in a large dependency and build time, and couples us to Mathlib's release cadence under the pinned toolchain, for one lemma. It becomes reasonable if later milestones need substantial order theory: well-quasi-orders on words or trees, or Higman/Kruskal for proof skeletons. |

Recommendation: route A in a follow-up, once you confirm it. `DPT.Classical.finite_basis` already takes `Dickson k` as its only open hypothesis, so a proof of `∀ k, Dickson k` immediately makes Thm 6.2 unconditional.

## 7. Conjectures and open questions

1. **[C] Dickson for all k**, to be formalized via route A.
2. **[C] Decidability of feasibility.** For fixed Γ, A, w and b, is `b ∈ Reg_w(Γ,A)` decidable?
   - ⊥E can conclude arbitrary formulas at fixed cost, so there are infinitely many derivations below any budget containing ⊥E-subtrees.
   - A positive answer would need a cost-aware subformula property.
   - Zero weights, as in Example 5.4, permit infinitely many derivations with equal cost.
   - If decidable, Thm 4.2 and Cor 4.3 become constructive and m_Γ(A) becomes computable.
3. **[C] Normalization and the cut bound.** `m(B) ≤ m(A→B) + m(A) + 1` is a cut bound. How large can the gap be between m(B) and the minimum cost over *normal* derivations? The exponential gap for skeletons (`duplicate_size`) suggests it is large, but nothing here proves it.
4. **[C] Shape of frontiers under composition.** Characterize `Min(A∧B)` from `Min(A)` and `Min(B)` beyond the domination inclusion of Cor 5.2. Can `Min(A∧B)` contain profiles not dominated by any `Min(A)+Min(B)+w(∧I)` element? Yes, when A∧B is itself a hypothesis (Example 5.3), so only the one-sided inclusion can hold in general.
5. **[C] Compositional bounds for FT_B.** Thm 4.4 and Cor 5.2 give a lower bound: `FT_B(A∧B) ≥ δ(m(A)+m(B)+1)` when that cost is within B. No upper bound in terms of components exists for →. A *partial* compositional semantics (inequalities only) may be achievable for the →-free fragment.

## 8. Verification status (this branch)

- `lake build --wfail` succeeds from a clean tree (Lean 4.19.0, no Mathlib). The v0.2 modules and outputs are unchanged.
- The semantic axiom audit (`lake build --wfail DPTValidation`) passes on 521 declarations.
  - All `DPT.Spectra.*` results use at most `propext` and `Quot.sound`.
  - `Classical.choice` appears only in `DPT.Classical.Spectra` (`exists_minCost`, `finite_basis`, and their dependants), where the audit policy permits it.
- Nothing in this note is reflected in the manuscript yet.
