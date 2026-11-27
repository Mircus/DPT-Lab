# Feasibility spectra (v0.4 research note)

Branch `feasibility-spectra-v04` (paper v0.4). This note is the mathematical companion to `DPT/Spectra/*` and `DPT/Classical/Spectra.lean`. Each claim below is tagged:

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

## 6. Finite basis theorem and Dickson's lemma

The manuscript's section "Feasibility Spectra and their Finite Antichain Representation" gives the human-readable proofs, with a correspondence table. Lean: `DPT/Spectra/Basis.lean` and `DPT/Classical/Spectra.lean`.

**Lemma 6.1 (finite generation) [Lh]/[Lc]** Every S ⊆ ℕ^k has a finite G ⊆ S such that every element of S dominates an element of G (`exists_generates`).

*Geometric proof, by induction on k.*

- ℕ^0 is a single point.
- For k + 1, if S is empty take G = ∅. Otherwise pick a ∈ S.
- Every s ∈ S either dominates a, or has s_i < a_i for some i, i.e. lies in a slice `S_{i,j} = {s ∈ S | s_i = j}` with j < a_i.
- Deleting coordinate i (`deleteAt`) embeds each slice in ℕ^k. The induction hypothesis applies, and the generators are lifted back by inserting j at position i (`insertAt`, which is monotone).
- G = {a} ∪ ⋃ G_{i,j}.

This is the approach you proposed. It formalized directly, in about 120 lines including the coordinate maps, with no infinite sequences or subsequence extraction. I therefore did not implement the subsequence/WQO route.

**Thm 6.2 (finite antichain representation) [Lh]/[Lc]** For every S ⊆ ℕ^k there is a finite list M with all of the following properties (`exists_basis`, `IsBasis`):

1. Its entries are exactly `Min(S)`.
2. `↑M = ↑S`.
3. It is an antichain.
4. It is empty iff S is empty (`IsBasis.eq_nil_iff`).
5. In dimension 0 it has at most one distinct entry (`IsBasis.dim_zero`).
6. Every antichain with the same upward closure has the same entries (`antichain_unique`, `IsBasis.unique`).

*Proof.* Minimize the generators of Lemma 6.1 (`minimize`, `isBasis_minimize`): descent on the coordinate sum inside a finite list, then the two inclusions and the uniqueness argument. This part is constructive.

**Thm 6.3 (feasibility spectra) [Lc]** For every cost model w : Rule → ℕ^k and sequent Γ ⊢ A, `spectrum_basis` gives a list M with:

- entries exactly the Pareto-minimal attainable profiles;
- `b` feasible iff `b` dominates an entry of M;
- M an antichain;
- M empty iff Γ ⊢ A has no derivation;
- uniqueness among antichains with the same feasible region.

In addition, the sum of minimal profiles of the premises plus the rule overhead dominates a minimal profile of the conclusion, for ∧I and →E (`paretoMin_andI_dominates`, `paretoMin_mp_dominates`).

**Cor 6.4 (Dickson's lemma, every k) [Lh]/[Lc]** Every f : ℕ → ℕ^k has a good pair (`dickson_of`, `Classical.dickson`). Apply Lemma 6.1 to the range of f and take an index beyond those of the finitely many generators. Dickson is now a **theorem**, and no result carries it as a hypothesis. The earlier Dickson-conditional `finite_basis` has been replaced by the unconditional one.

### Where classical logic enters, and what is computable

**Where classical logic enters.** The constructive modules take one explicit hypothesis, `ExistsDecidable`: for every n and every predicate Q on ℕ^n, Q is inhabited or not. It is used only to decide whether S, and each slice, is empty. `DPT.Classical.Spectra` discharges it by excluded middle, and it is the only module whose results depend on `Classical.choice`.

This use is necessary in general. For k = 1, Thm 6.2 gives a least element of every inhabited S ⊆ ℕ, and the least-number principle for arbitrary predicates implies excluded middle for "S is inhabited". `dickson_one` and the minimization step remain fully constructive.

**What is computable.** All results are `Prop`-level existence statements; none is an algorithm.

- For a decidable S ⊆ ℕ^k, computing `Min(S)` would decide emptiness of S, which is impossible in general.
- For spectra, a computed basis would decide feasibility at every budget. Whether that is decidable for this calculus is open (§7).
- When S is given by a finite list, the basis *is* computed. `minimize` is executable, and the examples evaluate it by `rfl`: `minimize [(2,10),(7,3),(8,12)] = [(2,10),(7,3)]`.

### Routes not taken

| Route | Status |
|---|---|
| Subsequence / WQO proof (classical) | Not needed: the geometric proof is shorter and avoids index bookkeeping. |
| Constructive almost-full relations | Still the right tool for a fully constructive Dickson for k ≥ 2. Not pursued in this milestone. |
| Mathlib | Not used. A self-contained proof without the dependency was short, so importing Mathlib for one lemma was never justified. |

## 7. Conjectures and open questions

1. **[C] Decidability of feasibility.** For fixed Γ, A, w and b, is `b ∈ Reg_w(Γ,A)` decidable?
   - ⊥E concludes arbitrary formulas at fixed cost, and zero weights are allowed, so bounded-cost derivations are not finitely many.
   - A positive answer would need a cost-aware subformula property.
   - It would make Thm 6.3 effective and the minimum cost m_Γ(A) computable.
2. **[C] Constructive Dickson for k ≥ 2** (almost-full relations), removing `ExistsDecidable` from `dickson_of`. It is not needed for any result here.
3. **[C] Normalization and the cut bound.** How large can the gap be between m(B) and the minimum cost over *normal* derivations?
4. **[C] Frontiers under composition.** Characterize `Min(A∧B)` from `Min(A)` and `Min(B)` beyond the one-sided domination of Thm 6.3. When A∧B is itself a hypothesis, `Min(A∧B)` contains profiles below every sum.
5. **[C] Partial compositional bounds for FT_B.** These are lower bounds via composition. No upper bound in terms of components exists for →.

## 8. Verification status (this branch)

- `lake build --wfail` succeeds from a clean tree (Lean 4.19.0, no Mathlib). The v0.2 modules and outputs are unchanged.
- The semantic axiom audit (`lake build --wfail DPTValidation`) passes on 578 declarations.
  - Every `DPT.Spectra.*` result uses at most `propext` and `Quot.sound`.
  - `Classical.choice` appears only in `DPT.Classical.Spectra`, where the policy permits it.
  - The audit also skips compiler `_spec*` specializations: like `_cstage*`/`_elambda*` they are code-generator IR, not kernel-checked declarations.
- There are no `sorry`, `admit`, `native_decide` or custom axioms, and no toolchain change.
