# Non-smooth analysis, optimisation theory and Banach space theory

Jonathan M. Borwein and Warren B. Moors, *Open Problems in Topology II* (2007), pp. 549–559.

[Lean source](Chapter50.lean) · Namespace `TopologyII.Namioka`

**Questions 8.2 and 8.3 admit exact tests using spaces of functions.** These criteria replace a joint continuity conclusion on a dense $G_\delta$ set by a local oscillation condition. They do not give a list of spaces recognizable from elementary topological invariants. As an application, Lean verifies the co-Namioka property of every compact metric space.

## Question 8.2 · 1167

For a Baire space $X$, the following are equivalent.

1. For every compact Hausdorff $Y$ and separately continuous $f:X\times Y\to\mathbb R$, there is a dense $G_\delta$ subset $D$ of $X$ on whose fibres $f$ is jointly continuous at every point.
2. For every pointwise compact family $K\subseteq C(X,\mathbb R)$, every $\epsilon>0$ and every nonempty open $U\subseteq X$, some nonempty open $V\subseteq U$ satisfies
   $$|g(s)-g(t)|<\epsilon\quad(g\in K,\ s,t\in V).$$

For necessity use the separately continuous evaluation function on $X\times K$. For sufficiency use the pointwise compact family $K=\{f(\cdot,y):y\in Y\}$, a continuous image of $Y$ in the product topology. Thus the tests only use compact families of functions on $X$. The two formal results are `compact_family_necessary` and `CompactFamilyTest.fibres`. Necessity only needs test spaces in the universe of $X$, while sufficiency allows compact parameter spaces in any universe.

The Baire hypothesis is needed for the sufficiency argument. To state the criterion on arbitrary spaces, require both Baireness and condition 2. Necessity of Baireness for Namioka spaces is the external result cited by the chapter on p. 556, reference [72], outside this Lean file.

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

All eleven theorems in the file include axiom checks. Lean reported only `propext`, `Classical.choice` and `Quot.sound`.
