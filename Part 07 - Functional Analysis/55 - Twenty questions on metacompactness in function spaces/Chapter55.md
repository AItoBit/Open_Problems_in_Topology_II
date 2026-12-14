# A dense metacompact subspace of the pointwise function space on an ordinal interval

**Problem 19 (1236) has an affirmative answer.** The proof below applies to every linearly ordered space with a greatest element and an immediate successor at every smaller point. [Chapter55.lean](Chapter55.lean) proves both the general result and its specialization to the closed ordinal interval $[0,\omega_1]$. This is a result about a dense subspace. The question about the whole space in Problem 18 requires a separate argument.

The numbering follows V. V. Tkachuk, [Twenty questions on metacompactness in function spaces](https://doi.org/10.1016/B978-044452208-5/50055-7), *Open Problems in Topology II* (2007), pp. 595–598. No priority claim is intended.

## A point-finite refinement lemma

Suppose a space $Y$ admits compact sets $K_i$ and open sets $W_i$, indexed by the same set, such that $\{K_i\cap W_i\}$ covers $Y$ and each $y\in Y$ lies in only finitely many $W_i$. Then $Y$ is metacompact. Given an open cover, for each $i$ select finitely many members covering $K_i$. Intersect those selected members with $W_i$. The resulting sets are open, refine the given cover and cover $Y$. At any fixed $y$ only finitely many indices can contribute, and each contributes finitely many sets. This proves the lemma even if $K_i$ extends outside $W_i$.

## Construction and proof

Let $X$ have the indicated order topology and write $b$ for its greatest element. For each $i\in X$ put $e_i=\mathbf 1_{(-\infty,i]}$. The initial segment is closed and is open as well, since it is either $X$ or the open ray below the immediate successor $i^+$. In particular $e_b$ is the constant one function. Put

$$
D=\left\{\sum_{i\in s}a_i e_i : s\subset X\text{ finite},\ a_i\in\mathbb R\right\}\subset C_p(X).
$$

**Density.** Given a finite list of distinct points and prescribed values, process the points in decreasing order. Starting at zero, correct the current value at $i$ by adding the discrepancy times $e_i$. This leaves every larger point unchanged. Thus every finite prescription is met exactly. Every neighborhood in the pointwise topology contains a basic neighborhood testing finitely many coordinates, which proves density.

**Recovering the support.** Define continuous linear functionals on $C_p(X)$ by

$$
d_i(f)=f(i)-f(i^+)\quad(i<b),\qquad d_b(f)=f(b).
$$

For every $i,j$, $d_i(e_j)$ equals one if $i=j$ and zero otherwise. Thus $s(f)=\{i:d_i(f)\ne0\}$ is finite for $f\in D$, and $f=\sum_{i\in s(f)}d_i(f)e_i$. This is the step that enables a point-finite refinement.

**Compact pieces.** For finite $s\subset X$ and integer $m\ge0$, let $K_{s,m}$ consist of sums over $s$ with coefficients of absolute value at most $m$. It is the continuous image of a compact cube, because every output coordinate is a finite sum of input coordinates. In Lean the cube is $[-m,m]^X$ and the map ignores every coordinate outside $s$. Define

$$
W_{s,m}=\{f\in D:s\subseteq s(f)\}
\cap\bigcup_{i\in X}\{f\in D:|d_i(f)|>m-1\}.
$$

The first condition is a finite conjunction of open conditions. The second is an arbitrary union of open conditions. Fix $f\in D$ and take $m$ least among the nonnegative integers bounding all $|d_i(f)|$. With $s=s(f)$ we have $f\in K_{s,m}\cap W_{s,m}$. At $m=0$ the strict inequality holds even at $i=b$. At $m>0$ it follows by minimality. Moreover, any $W_{t,n}$ containing $f$ has $t\subseteq s(f)$ and $n\le m$. Consequently the refinement lemma applies.

## Formal verification

The pointwise topology is the subtype topology on continuous members of $X\to\mathbb R$. The definition of metacompactness requires an open point-finite refinement of every open cover. The key Lean declarations in namespace `TopologyII.Chapter55` are `compact_pieces`, `interpolate`, `jump_series`, `dense_steps`, `guard_finite`, and `steps_metacompact`. The two final declarations `problem19_general` and `problem19` were checked with Lean 4.24.0, with only `propext`, `Classical.choice`, and `Quot.sound` reported by the axiom audit.

## Scope of the other questions

These are consequences and reductions, with the remaining general questions undecided in this contribution. Implications invoking named results below use the references in Tkachuk's chapter and are outside the Lean proof.

| Problems | What follows |
|---|---|
| 1–4, 11–12, 17 | A positive answer to 1 implies 2 and 11 directly, and implies 4 by Asanov's theorem. The chapter records that 4 implies 3. Restricting 4 to compacta gives 12, which implies 17 by the countable tightness theorem for dyadic compacta. The missing step is a consequence of metacompactness of the whole function space. |
| 5–6, 15–16 | The square is homeomorphic to the pointwise function space of the disjoint sum of two copies of $X$. Since a regular Lindelöf space is metacompact, 5 implies 6 and 15 implies 16. The construction above does not settle preservation of metacompactness under squaring. |
| 7–8, 14 | A positive answer to 7 implies 8, and a positive answer to 8 implies 14. For compact $X$, every continuous function is bounded. The closed subspaces of functions taking values in $[-m,m]$, $m\ge1$, cover $C_p(X)$ and each is affinely homeomorphic to $C_p(X,[0,1])$. |
| 9–10 | The theorem proves 9 for the stated orders. The same proof works whenever there is a family of functions with dense linear span and biorthogonal continuous coefficient functionals. No such family is assumed for general $X$. Problem 10 would imply 20. |
| 13 | If $Y$ is a retract of $X$ via $r$, pullback by $r$ embeds $C_p(Y)$ as the closed subspace satisfying $f(x)=f(r(x))$ for each $x$. Closed heredity gives this case. Arbitrary closed $Y$ require more. |
| 18–20 | Problem 19 is proved above. A positive answer to 18 would imply 20 by taking $Y=\omega_1+1$. The argument uses finite support in $D$ and gives neither 18 nor 20. |
