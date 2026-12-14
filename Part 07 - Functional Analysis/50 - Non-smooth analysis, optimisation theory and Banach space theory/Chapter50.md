# Non-smooth analysis, optimisation theory and Banach space theory

Jonathan M. Borwein and Warren B. Moors, *Open Problems in Topology II* (2007), pp. 549–559.

[Lean source](Chapter50.lean) · Namespace `TopologyII.Namioka`

**Questions 8.2 and 8.3 admit exact tests using spaces of functions.** For Question 8.2 the test uses only compact families of continuous functions on the given space. For Question 8.3 it still quantifies over Baire test domains. Lean also verifies that every separable Baire space is Namioka and every compact metric space is co-Namioka.

## Question 8.2 · 1167

A space $X$ is Namioka if for every compact Hausdorff $Y$ and separately continuous $f:X\times Y\to\mathbb R$, some dense $G_\delta$ set $D\subseteq X$ has joint continuity at every point of $D\times Y$.

**Arbitrary spaces.** By `namioka_iff_dense_equicontinuity`, $X$ is Namioka if and only if every pointwise compact family $K\subseteq C(X,\mathbb R)$ has a dense set of points of equicontinuity. In other words, every nonempty open set contains a point $x$ such that for each $\epsilon>0$ some neighborhood $V$ of $x$ satisfies

$$|g(s)-g(t)|<\epsilon\qquad(g\in K,\ s,t\in V).$$

For necessity use the separately continuous evaluation function on $X\times K$. For sufficiency use the pointwise compact family $K=\{f(\cdot,y):y\in Y\}$, the continuous image of $Y$ in the product topology. The countable intersection of the open sets of small oscillation described below contains the given dense set of equicontinuity points. Hence it is dense without a Baire assumption. Testing compact Hausdorff spaces in the universe of $X$ suffices, and `DenseEquicontinuityTest.fibres` allows compact parameter spaces in any universe.

**Completely regular spaces.** By `namioka_iff_compact_family`, it suffices and is necessary that for every such $K$, each $\epsilon>0$ and each nonempty open $U\subseteq X$, some nonempty open $V\subseteq U$ satisfies the displayed inequality. Here $V$ may be chosen separately for each scale, with no common point specified. The same equivalence holds for Baire spaces by `compact_family_necessary` and `CompactFamilyTest.fibres`.

### Why the local test forces Baireness under complete regularity

The proof of `CompactFamilyTest.baire` also gives the Baire implication cited on p. 556, reference [72], for completely regular domains. Suppose a nonempty open $U$ misses the intersection of open dense sets $D_n$. Put $W_n=U\cap\bigcap_{j\le n}D_j$. In each $W_n$, choose by maximality a family of continuous $[0,1]$-valued functions with pairwise disjoint cozero sets contained in $W_n$. Their cozero sets have dense union in $W_n$, since complete regularity supplies another function inside any missed nonempty open set.

For each function include all its compositions with
$$p_k(t)=\max(0,\min(1,kt,3-kt)),\qquad k\in\mathbb N.$$
For $0<t\le1$, some $k$ has $1\le kt\le2$, so $p_k(t)=1$. Only finitely many $k$ give nonzero values. Thus every nonempty open subset of $W_n$ contains a point where some composition equals $1$. Each point lies in only finitely many $W_n$ and at most one original cozero set per level. Consequently all but finitely many compositions vanish at any fixed point. Adjoining the zero function makes this family pointwise compact by convergence along the cofinite filter.

Given nonempty open $V\subseteq U$, pick $x\in V$ and $n$ with $x\notin D_n$. The open set $V\cap W_n$ is nonempty. Some level-$n$ function attains $1$ there and vanishes at $x$, contradicting the local test at $\epsilon=1$.

**Scope of the Baire implication.** The definition on pp. 555–556 imposes no explicit separation condition on $X$. Taken literally it admits a non-Baire Namioka space, as verified in `cofinite_naturals`. On $\mathbb N$ with the cofinite topology any two nonempty open sets intersect, so continuous real-valued functions are constant. Every separately continuous function therefore depends only on the second variable and is jointly continuous. The complements of the singletons are dense open sets with empty intersection. This $T_1$ example explains the need for a hypothesis in the Baire implication.

**Separable Baire case.** Restricting $K$ to a countable dense subset of $X$ gives a continuous injection into a countable product of real lines. By compactness this is an embedding, so $K$ is metrizable. Apply the compact metric case below to evaluation on $X\times K$ to obtain the local test. This proves `separable_baire`, the separable case of item (ii) on p. 556.

Piotrowski and Waller, [*Baire and weakly Namioka spaces*](https://arxiv.org/abs/1207.3436) [[4]](https://consensus.app/papers/piotrowski-waller-baire-and-weakly-namioka-spaces/w:1325d9f8-3720-40c8-b260-08b78f00f50f/?utm_source=chatgpt), give the complete regularity hypothesis in the statement about Baireness. The cofinite example above explains its role.

## Question 8.3 · 1168

Let $Y$ be compact Hausdorff and $C_p(Y)$ carry the pointwise topology. Then $Y$ is co-Namioka exactly when every continuous map $g:X\to C_p(Y)$ from a Baire space has this property. In every nonempty open $U\subseteq X$ and for every $\epsilon>0$, there is a nonempty open $V\subseteq U$ with

$$|g(s)(y)-g(t)(y)|<\epsilon\quad(s,t\in V,\ y\in Y).$$

Equivalently one can demand uniform diameter less than $\epsilon$ by first using $\epsilon/2$. This characterization, `coNamioka_iff`, is a condition on maps into the pointwise function space. It still quantifies over Baire test domains. The passage between this form and separately continuous functions sends $g$ to $(x,y)\mapsto g(x)(y)$ and conversely.

## Proof of the local test and application

For a separately continuous $f$ write $G_\epsilon$ for the union of open sets where all horizontal sections oscillate by less than $\epsilon$ simultaneously.

* If the fibre over $x$ consists of points of joint continuity, the set $\{(s,y):|f(s,y)-f(x,y)|<\epsilon/2\}$ contains the whole fibre in its interior. Compactness gives a tube $V\times Y$ in that interior, with $x\in V$ and $V$ open. Two applications of the estimate give $x\in G_\epsilon$. A dense family of such fibres therefore gives the local test.
* Conversely the test makes each $G_\epsilon$ open and dense. Their intersection at scales $1/(n+1)$ is a dense $G_\delta$ by the Baire property. At a point $(x,y)$ above this intersection, bound $|f(s,z)-f(x,z)|$ using one sufficiently small scale and $|f(x,z)-f(x,y)|$ by continuity of the vertical section. This gives joint continuity.

The key formal statements are `fibre_small`, `joint_of_good` and `fibres_iff_local`.

**Compact metric case.** Fix $\epsilon>0$ and write $\delta=\epsilon/5$. Let $A_n$ be the set of $x$ for which $d(y,z)<1/(n+1)$ implies $|f(x,y)-f(x,z)|\leq\delta$. These sets are closed and cover $X$ by uniform continuity of each vertical section. Every nonempty open set meets the interior of some $A_n$. Pick $x$ there and a finite $1/(n+1)$-net in $Y$. By continuity at the finitely many net coordinates, shrink to an open neighborhood of $x$ inside the given open set and $A_n$ where each net value changes by less than $\delta$. Two transitions to a common net point and two comparisons to the values at $x$ give oscillation at most $4\delta<\epsilon$. This proves the test, as checked by `compact_metric`.

## Other questions

| Questions | Status in this contribution |
|---|---|
| 1.1–1.3 · 1150–1152 | No geometric characterization of weak Asplund spaces or resolution of the split interval function-space questions. |
| 2.1–2.2 · 1153–1154 | No implication from residual norm attainment to dual differentiability or dentability is established. |
| 3.1–3.2 · 1155–1156 | Complex supportless sets and attainable approximation, including the $L^1$ test, remain untreated. |
| 4.1–4.4 · 1157–1160 | No ZFC construction, biorthogonal classification, all-support-point convex set or Fréchet space criterion. |
| 5.1–5.3 · 1161–1163 | No decision on nonconvex Chebyshev sets, nowhere attained exterior distances for proper sets, or companion bodies. |
| 6.1 · 1164 | Metrizability from separability on the extreme boundary is untreated. |
| 7.1 · 1165 | Yes by H. Pfitzner, [*Boundaries for Banach spaces determine weak compactness*](https://arxiv.org/abs/0807.2810). This is an external theorem. |
| 8.1 · 1166 | No by [*On a problem of Talagrand concerning separately continuous functions*](https://doi.org/10.1017/S1474748019000677), which gives a separately continuous function with no joint continuity point. This construction is external. |

All 24 theorems in the file include axiom checks. Lean reported only `propext`, `Classical.choice` and `Quot.sound`.
