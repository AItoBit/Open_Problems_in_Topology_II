# Chapter 47 · Open problems in complex dynamics and “complex” topology

Robert L. Devaney, *Open Problems in Topology II*, pp. 469–478. [Chapter47.lean](Chapter47.lean) treats the address obstruction in 4–5, quantitative escape in 6 and the sufficient center symmetries in 7–8. The general topology of the indecomposable continua is not resolved here.

## Equal escape times, Problem 7

Equal escape times alone do not classify holes. For $F_c(z)=z^n+c/z^n$, $n\ge2$, let $c,d$ be the **centers** of the two holes. By [Devaney and Pilgrim, Escape Time Conjugacy Theorem, pp. 184–185](https://www.impan.pl/shop/en/publication/transaction/download/product/89093), the Julia dynamics for parameters from the two holes are conjugate if and only if for some $a$ with $a^{n-1}=1$,
$$
d=a^2c\quad\text{or}\quad d=a^2\overline c .
$$
Thus the comparison requires the symmetry orbits of the centers. Moving parameters inside their holes need not preserve this numerical relation between the individual parameter values.

The sufficient symmetries of the centers are formalized in `center_symmetry`. Since $a^n=a$, multiplication by $a$ intertwines the maps at $c$ and $a^2c$. Complex conjugation intertwines those at $c$ and $\overline c$. These identities hold at the pole and at infinity in the one-point compactification of the complex plane. Both transformations are homeomorphisms fixing infinity. Conjugacy transports convergence to infinity in both directions, hence transports the boundaries of the escaping sets. The checked theorem uses the chapter's boundary definition of the Julia set. The necessity and the reduction from whole holes to their centers use the cited paper.

## The cosine parameter in Problem 6

The imaginary axis is invariant under $z\mapsto i\mu\cos z$. Its real coordinate map is $g_\mu(y)=\mu\cosh y$. The critical value of the parameter for escape of the orbit of zero is
$$
\mu_* = \max_{y\ge0} y/\cosh y.
$$
The derivative has the sign of $1-y\tanh y$. The latter decreases from 1 to negative values, giving a unique maximum. Below or at that maximum the increasing orbit from zero is bounded by the first nonnegative fixed point and converges to it. Above it there is no nonnegative fixed point and the orbit increases without bound. This calculus argument concerns the critical orbit only.

The formal proof `cosine_escape` certifies that **0.67 lies strictly on the escape side**. For $x\ge0$ use the double-angle identities and $\sinh x\ge x$ repeatedly to obtain
$$
\cosh x\ge 1+x^2/2+5x^4/128.
$$
Completing squares gives $\mu\cosh x\ge x+1/1000$ for every $\mu\ge67/100$. Thus the imaginary part of the $n$th iterate of zero is at least $n/1000$. This computation does not decide the topology of the hairs after the bifurcation.

## All eight questions

| Problem | Margin | Result or gap |
|---|---|---|
| 1 | 1095 | Homeomorphism of the compactified continua for different real parameters above $1/e$ remains unresolved here. Nonconjugacy of the dynamics alone does not decide this. |
| 2 | 1096 | No complete topological model constructed here. See [Devaney and Moreno Rocha’s semilinear model](https://topology.nipissingu.ca/tp/reprints/v26/tp26111.pdf) for a related construction. |
| 3 | 1097 | No classification of the composant containing the fixed point. |
| 4 | 1098 | `iter_bound` gives a necessary growth constraint for addresses and `unrealized` gives empty examples among arbitrary integer sequences. This does not classify realized addresses. See also [*Indecomposable continua for unbounded itineraries of exponential maps*](https://doi.org/10.3934/dcds.2025080). |
| 5 | 1099 | The same obstruction works for every complex exponential parameter. A full taxonomy of nonempty fibers remains unresolved here. |
| 6 | 1100 | Critical-orbit escape as above. No general result here on indecomposability after bifurcation. |
| 7 | 1101 | Exact answer by Devaney and Pilgrim. The explicit conjugacies at the centers are checked in Lean. |
| 8 | 1102 | The center result treats escaping Sierpiński holes. The sphere symmetries continue to give conjugacies outside these holes, without establishing a classification of all other cases. |

For the address obstruction, bound the magnitude of the $n$th iterate starting at $z$ by the $n$th iterate of $t\mapsto |c|e^t$ starting at any $t\ge|z|$. Choose the $n$th strip with lower edge above this bound for $t=n$. Every proposed starting point fails that test for sufficiently large $n$. Empty formal addresses are excluded when one speaks only of itineraries actually attained by an orbit.

The file prints the dependencies of its principal theorems. They use only propositional extensionality, classical choice and quotient soundness.
