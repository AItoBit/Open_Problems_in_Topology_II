# Selection principles and special sets of reals

Boaz Tsaban, *Open Problems in Topology II* (2007), pp. 91–108.

## Problem 6.2 · margin numbers 237 and 238

**Both answers are yes.** The [Lean development](Selection.lean) proves that each of $S_{\mathrm{fin}}(\Gamma,\Omega)$ and $S_1(\Gamma,\Omega)$ passes from a topological space to every $F_\sigma$ subspace. This includes the stated case of subsets of the real line. These answers were established in [Orenshtein and Tsaban, *Linear σ-additivity and some applications*, Corollary 2.4](https://u.cs.biu.ac.il/~tsaban/Pdf/PublishedBackUp/LinSAddBU.pdf). The formal proof below works directly with extensions of covers.

A γ-cover is an infinite family of proper open subsets such that each point misses only finitely many members. An ω-cover is a family of proper open subsets such that each finite set lies in one member. The input is a sequence of γ-covers. We choose finitely many members per row for $S_{\mathrm{fin}}$ and exactly one per row for $S_1$. The union of the choices must be an ω-cover. Covers in Lean are sets, so repetitions do not change these tests.

### Proof

Write $A=\bigcup_n C_n$ with $C_n$ closed in the ambient space $X$ and increasing. For row $n$ and a relatively open member $V$ of that row, form

$$E_n(V)=(X\setminus C_n)\cup V.$$

This is open in $X$: take an ambient open representative of $V$ and union it with the complement of $C_n$. On $C_n$ the extension agrees with $V$.

1. If arbitrarily late rows have a member extending to all of $X$, take one such member whenever possible and any member elsewhere. Every finite subset of $A$ lies in every sufficiently late $C_n$, so these choices work.
2. Otherwise, beyond some $N$, each extended family consists of proper open sets. Each point still misses only finitely many members. Every finite set is covered by one member, since its part in $A$ is covered by one original member. An ω-cover cannot be finite, as a choice of one omitted point per member would give a finite set it misses. Thus the extended families really are γ-covers, even when extensions coincide.
3. Apply the ambient selection principle to these rows, repeating row $N$ in the initial positions. Lift each selected extension to an original member. Use arbitrary singleton choices before $N$.
4. Deleting any finite prefix of finite selections preserves ω-coverage. To see this, enlarge a test set by one point omitted by each discarded member, forcing a witness outside the prefix. Given a finite subset of $A$, choose this prefix long enough that the set lies in every subsequent $C_n$. The lifted witness then covers the original finite set.

The final declarations are `TopologyII.Selection.sfin_fsigma` and `TopologyII.Selection.sone_fsigma`. The two cover classes, both selection principles and the countable closed union are defined in the same file. All 11 public theorem checks compile with Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Their dependencies use at most `propext`, `Classical.choice` and `Quot.sound`.

## Chapter ledger

A literature result below has no Lean proof here unless specifically indicated. “Unchecked” records the scope of this development and makes no global claim about current research status.

| Local problems | Margin numbers | Scope and evidence |
| --- | --- | --- |
| 2.1–2.3 | 216–220 | Scheepers implications, generation of Borel groups and σ-compact interpolation. Unchecked. |
| 3.1–3.6 | 221–226 | Critical-size examples, direct constructions and Borel conjecture variants. Unchecked. |
| 4.1–4.2 | 227–232 | Realizations under CH and MA. Unchecked. |
| 5.1 | 233 | The δ and γ properties. No proof here. |
| 5.2 | 234 | Yes by the linear σ-additivity theorem in Orenshtein–Tsaban, Theorem 2.1, using Jordan’s result. |
| 6.1 | 235–236 | Borel heredity. Unchecked. |
| **6.2** | **237–238** | **Both implications proved in Lean.** |
| 6.3–6.6 | 239–243 | Powers of Borel selection principles and products. Unchecked. |
| 6.7 | 244 | Consistent positive case for Menger sets of reals by [Zdomskyy, Theorem 1.1](https://www.dmg.tuwien.ac.at/zdomskyy/men_times_men_in_miller_model.pdf). |
| 6.8–6.15 | 245–253 | Hausdorff dimension, unions and additivity bounds. Unchecked. |
| 7.1–7.10 | 254–283 | τ-covers, linear refinements and groupability. Unchecked. |
| 8.1–8.7 | 284–296 | Splitting implications, products, additivity and heredity. Unchecked. |
| 9.1–9.4 | 297–300 | Pointwise function spaces. Unchecked. The indices κ and λ in 9.1 differ in the source. |
| 10.1–10.6 | 301–307 | Bounded groups, measure zero and generating sets. Unchecked. |
| 10.7 | 308–309 | The open-cover alternative follows under CH by Orenshtein–Tsaban, §5. Under CH an uncountable such subgroup has continuum size. The Borel alternative is unchecked here. |
| 11.1 | 310 | No. [Malliaris and Shelah](https://math.uchicago.edu/~mem/Malliaris-Shelah-CST.pdf) prove that the pseudointersection and tower numbers coincide. |
| 11.2 | 311 | Equality is not a ZFC theorem. [Machura, Shelah and Tsaban](https://arxiv.org/pdf/1404.2239), p. 1, give a consistent strict inequality for the linear refinement number. |
| 11.3 | 312 | O-diagonalization. Unchecked. |
| 11.4 | 313 | Yes on paper. Substitute $\mathfrak p=\mathfrak t$ into the chapter’s identity $\mathfrak p_{\mathfrak t}=\mathfrak t$ on p. 104. |
| 11.5 | 314 | Excluded middle and domination. Unchecked. |
| 12.1–12.7 | 315–323 | Dominating images, concentration, Luzin sets and additive ideals. Unchecked. |
