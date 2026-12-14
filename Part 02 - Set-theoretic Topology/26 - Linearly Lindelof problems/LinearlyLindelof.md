# Chapter 26 · Linearly Lindelöf problems

Elliott Pearl, *Open Problems in Topology II* (2007), pp. 225–231. Throughout, LL means that every increasing well-ordered open cover admits a countable subcover. The [Lean file](LinearlyLindelof.lean) uses ordinary Mathlib topologies, open covers, subspaces and products. Its namespace is `TopologyII.LinearlyLindelof`.

## Question 20 (486) · Both product assertions as printed are false

There is a significant difference in wording. Page 230 asks whether the product is **Lindelöf**. The earlier [Spring 2004 Conference Report, Problem 9, p. 312](https://topology.nipissingu.ca/tp/reprints/v28/tp28122.pdf) asks whether it is **linearly Lindelöf**. The following argument addresses the printed Chapter 26 question only.

Use [Kenneth Kunen, *Small locally compact linearly Lindelöf spaces*, Theorem 1](https://topology.nipissingu.ca/tp/reprints/v29/tp29116.pdf), *Topology Proceedings* 29 (2005), 193–198. Take a compact Hausdorff space $K$ and $p\in K$ of uncountable character such that no sequence in $X=K\setminus\{p\}$ indexed by an uncountable regular cardinal converges to $p$. There is an earlier version of this [existence theorem from 2002](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0201/Kunen.pdf).

* The point $p$ is not a $G_\delta$. Otherwise, by regularity choose closed neighborhoods $F_n$ of $p$ with intersection $\{p\}$. Compactness makes the finite intersections of their interiors a countable local base. Indeed the complements of the $F_n$ cover the compact complement of each open neighborhood of $p$.
* Any well-ordered sequence in $X$ converging to $p$ has a countable cofinal set of indices. Otherwise restriction to an increasing cofinal sequence of length the cofinality would contradict the cited theorem, since an infinite cofinality is regular.
* The puncture $X$ is LL. If an increasing open cover $U_i$ had no countable subcover, pick $x_i\in X\setminus U_i$. For every open neighborhood $W$ of $p$, its compact complement lies in some $U_j$ by compactness and monotonicity. Thus $x_i\in W$ for all $i\ge j$. The preceding cofinality statement gives a countable cofinal subcover, a contradiction.
* $X$ is a $p$-space in the compactification definition. It is open and dense in $K$. At every level use the one-element open family $\{X\}$, so for each point the intersection of its stars misses the remainder.
* $X$ cannot be Lindelöf. Otherwise, separate every $x\in X$ from $p$ by disjoint open sets. Countably many open sets on the $X$ side cover $X$, and the corresponding open sets on the $p$ side intersect in $\{p\}$.
* Both $X\times X$ and $X^{\mathbb N}$ map continuously onto $X$ by projection. Neither can be Lindelöf.

The last four steps are checked in `problem20_reduction`. The external inputs are Kunen's existence theorem and the first two conversions of its hypotheses. The Lean statement assumes `NoLongApproach p` and failure of the singleton $G_\delta$ condition explicitly.

Two stronger equivalences are formalized. For compact Hausdorff $K$, the puncture is Lindelöf exactly when the point is $G_\delta$ (the converse uses a countable union of compact sets). The puncture is LL exactly when `NoLongApproach p` holds. To see the remaining direction, for a convergent sequence indexed by a well-order take the complements of the closures of its tails. They cover the puncture by Hausdorff separation. A countable subcover has cofinal indices, since a sequence term belongs to the closure of each tail starting at or before its own index. These are `puncture_lindelof_iff` and `puncture_ll_iff`.

## Questions 1 and 3 · Two countable-cover arguments

### A criterion for Question 1

In a regular LL space, Lindelöfness is equivalent to the following condition (`problem1_criterion`). For every closed $F$, each countable open cover of $F$ has a countable closed refinement covering $F$ and contained in $F$. The necessity follows by shrinking once at every point and using Lindelöfness of $F$.

For sufficiency well-order an arbitrary open cover $U_i$ and put $V_i=\bigcup_{j\le i}U_j$. A closed set covered by increasing open sets can be covered by countably many of them by adjoining its complement at each index and using LL. The refinement hypothesis then splits that closed set into countably many closed pieces, each lying in one level.

Induct on $i$ to cover every closed $F\subseteq V_i$ by countably many original members. Apply the preceding splitting argument to $F\setminus U_i$ and the levels $V_j$ for $j<i$. Induction covers each resulting piece. Add $U_i$. Finally the same splitting argument applies to the whole space and all levels. This proves sufficiency without separation assumptions. The missing step in Question 1 is to establish the refinement condition from normality and LL or exhibit its failure.

### A sufficient condition for Questions 3 and 4

If every discrete $D$ has Lindelöf closure, and each point of $\overline D$ belongs to the closure of some countable subset of $D$, the space is Lindelöf. This assumes tightness only on discrete sets and requires no separation hypothesis. See `problem3_discrete_tightness`.

Suppose an open cover has no countable subcover. Fix a member $U(x)$ at each point. For discrete $D$ fix a countable selection $J(D)$ covering its closure and use the empty selection for other sets. Recursively for $i<\omega_1$ put $D_i=\{x_j:j<i\}$ and choose $x_i$ outside all members of $J(D_k)$ for $k\le i$ and outside all $U(x_j)$ for $j<i$. Only countably many members are excluded at each stage. By induction $x_i\notin\overline{D_i}$, since the earlier points form a discrete set. Indeed each $x_j$ has the isolating open set $U(x_j)\setminus\overline{D_j}$. Thus the full range $D$ is discrete too.

By the tightness hypothesis every point of $\overline D$ lies in some $\overline{D_i}$, since countable subsets of $\omega_1$ are bounded. The open sets $\bigcup J(D_i)$ therefore cover $\overline D$. By Lindelöfness countably many suffice. A later $x_k$ lies outside all of them, a contradiction.

## Inventory of the remaining scope

“Unresolved here” concerns this contribution and makes no claim about the full literature.

| Question (margin) | Subject and result |
|---|---|
| 1 (464) | Normal LL implies Lindelöf. Criterion above, general implication unresolved here. |
| 2 (465) | ZFC sequentially LL example failing Lindelöfness. Unresolved here. |
| 3 (466–468) | Discretely Lindelöf implies Lindelöf under regularity, complete regularity or normality. The discrete tightness case is proved above. |
| 4 (469) | Locally compact version of 3. Same partial result. |
| 5 (470) | Continuum bound for first countable Hausdorff $\omega_1$-Lindelöf spaces. `problem5_separable` proves it in the separable case, even for Fréchet–Urysohn spaces. Code a point by a sequence in a countable dense set converging to it and use uniqueness of limits. |
| 6 (471) | Continuum bound under separability, Hausdorffness, $\omega_1$-Lindelöfness, countable tightness and countable pseudocharacter. `problem6_regular` proves it for regular spaces from separability and countable pseudocharacter alone. For each point choose countably many closed neighborhoods intersecting in the point. The traces of their interiors on a fixed countable dense set determine the point. |
| 7–8 (472–473) | Cardinality and sequentiality of compacta with Hušek number at most $\aleph_1$. Puncture characterizations above, no general conclusions here. |
| 9 (474) | Metrizability of compacta with LL co-diagonal. Unresolved here. |
| 10 (475) | ZFC realcompact LL example failing Lindelöfness. Unresolved here. |
| 11–12 (476–478) | First countability or countable pseudocharacter under the stated continuum assumptions. Unresolved here. |
| 13 (479) | Pseudocompact first countable LL example failing compactness. Unresolved here. |
| 14–16 (480–482) | LL with local compactness and first countability, a base of countable order, or local compactness and realcompactness. The criterion above applies, the general cases remain unresolved here. |
| 17 (483) | Two Lindelöf factors with LL product failing Lindelöfness. The example for 20 fails the factor hypothesis. |
| 18–19 (484–485) | LL counterexamples of size $\aleph_\omega$, or normal ones of weight $\aleph_\omega$. Neither is produced here. |
| 20 (486) | Negative as printed, via the cited compactum. The distinct conference question remains outside the proof. |

Run `lean LinearlyLindelof.lean` in the configured Mathlib environment. The seven axiom reports audit the proofs independently of the literature inputs.
