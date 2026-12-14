# Chapter 49 · Computational topology

Blackmore and Peters, *Open Problems in Topology II* (2007). The [Lean development](Chapter49.lean) treats Questions 3.3, 5.5, 6.3, 9.1 and 10.3. The classification arguments below use external theorems. Much of the chapter asks for design criteria whose answer depends on the input model and the required output.

## 3.1–3.4 · No universal tolerance for intersection topology

**Question 3.3 (1113) has an affirmative answer.** Intersect the two smooth graph patches
$$
z=0,\qquad z=x^2-t,\qquad |x|\le1,\quad 0\le y\le1.
$$
For $t<0$ the intersection is empty. At zero it is one segment. For $t=a^2$ with $0<a\le1$ it consists of two disjoint segments at $x=\pm a$. Connectivity fails by the intermediate value theorem applied to the first coordinate. The second graph has moved vertically by only $a^2$ from the tangent configuration. For every $\delta>0$ and proposed Lipschitz bound $L\ge0$, choose $a=\min(\delta/2,1/(L+1))$. Then $a^2<\delta$ and $La^2<a$, where $a$ is the displacement of the positive root. All these assertions are proved in `question3_3` and its supporting lemmas.

Thus a bound on absolute input error alone cannot uniformly certify the topology over this family. If the measured parameter is $b$ with certified error $r$, the test $r<|b|$ certifies its sign (`question5_5`). With a promise $|t|<1$ this distinguishes the transverse and empty regimes. An interval containing zero calls for more information or an explicit undecided outcome. This addresses 3.1, 3.4, 5.5 and 6.10–6.11 for a specified family. The application-specific precision study in 3.2 and a general-purpose procedure remain outstanding.

## 9.1 (1141) · A sufficient condition for valid mesh motion

Let $E$ be a real Banach space, and let the displacement $v:E\to E$ be globally Lipschitz with constant $K<1$. Then
$$
(t,x)\longmapsto (t,x+t v(x))
$$
is a homeomorphism of $[0,1]\times E$ fixing the initial time slice pointwise. It gives an ambient isotopy. At fixed $(t,y)$ the inverse coordinate is the unique fixed point of $x\mapsto y-t v(x)$. Contractivity gives existence, uniqueness and the error bound
$$
\|x-x_{t,y}\|\le\frac{\|x-(y-t v(x))\|}{1-K}.
$$
Holding $x$ equal to the inverse at a chosen parameter proves joint continuity of the inverse. This is checked in `question9_1`, including the inverse.

Transporting the entire embedded mesh by these maps preserves its incidences and avoids new intersections. If $v$ is affine on each simplex, moving just the vertices and interpolating linearly gives exactly that transport. For a finite conforming subdivision of a convex region a common strict upper bound on the operator norms of the affine displacement gradients gives the Lipschitz bound by subdividing each segment. For the ambient theorem the bound must hold on all of $E$, for example after continuous zero extension from a bounded convex region with zero boundary displacement. Material quality constraints such as minimum angle are additional specifications.

A separate estimate for Questions 6.3–6.4 (1128–1129) is checked in `question6_3`. If different features have separation at least $\delta$ and each point moves by at most $r$ with $2r<\delta$, the features remain separated. It does not repair incorrectly matched seams.

### 5.6 (1117) · Why proximity alone fails

The description on pp. 514–515 leaves the hypotheses of SIPKP informal. The interpretation that a sufficiently close, homeomorphic embedded curve in a thin tube has the same ambient knot type is false. Start with a round circle and replace a short arc inside a tiny ball by a scaled trefoil tangle with the same endpoints, matching collars smoothly. Equivalently take a connected sum with a trefoil in that ball. The result is a trefoil. The homeomorphism can equal the identity away from the ball and moves points by at most the ball's diameter. The complement groups distinguish the embeddings, as on p. 509. Shrinking the ball gives arbitrarily close examples. This concerns positional control. It does not refute isotopy extension under its regularity hypotheses. The Lipschitz condition above supplies one sufficient replacement.

## 10.3 (1145) · A computable stable multiparameter invariant

Use coordinatewise sublevel sets $F_a=\{x:f(x)\le a\}$, and define $G_a$ similarly. Suppose $|f_j(x)-g_j(x)|\le\varepsilon$ for every coordinate and sample. For $a\le b$ there are inclusions
$$
F_{a-\varepsilon}\subseteq G_a\subseteq G_b\subseteq F_{b+\varepsilon}.
$$
The rank of the composite on rational homology cannot exceed the rank of the middle map. Writing $r_f$ for the image rank from one level to another gives
$$
r_f(a-\varepsilon,b+\varepsilon)\le r_g(a,b).
$$
Interchanging the functions gives the reverse comparison with the parameter shift. This is a stability statement under erosion of parameter windows. It does not assert equality of ranks at an unchanged parameter. For a finite filtered simplicial complex, use rational boundary matrices to compute cycles at $a$ and boundaries at $b$. Inside the chain group at $b$, compute $\dim(Z_a+B_b)-\dim B_b$ by column reduction. This takes polynomially many field operations for each queried pair and gives a partial invariant. The Lean theorem checks the sublevel inclusions and rank comparison for any assignment of linear maps respecting composition. Homology functoriality and implementation of matrix reduction are external.

## 5.7–5.14 and 12.1 · Decision problems

Assume finite triangulations as input. A promise that a space is simply connected materially changes the problem. An algorithm on promised inputs need not recognize the promise. No computational complexity for converting arbitrary analytic input into a triangulation is included.

* **5.10 (1121).** On promised closed simply connected 3-manifolds the Poincaré theorem forces the single type $S^3$. Returning that type has constant cost. Testing an arbitrary triangulation for this property is a separate problem.
* **5.11 (1122).** For promised closed simply connected smoothable PL 4-manifolds use rank, signature and parity of the intersection form. See [*Small Triangulations of 4-Manifolds*, Theorem 3](https://link.springer.com/article/10.1007/s00454-026-00818-w) and [*Algorithms in 4-manifold topology*](https://arxiv.org/abs/2411.08775). Compare signatures up to sign when orientations need not be preserved. In a simplicial encoding one can compute a rational basis of second cohomology and its cup-product matrix on the fundamental cycle by elimination. Compute inertia by exact symmetric elimination, allowing two-by-two pivots. For parity use the mod-two cup squares of a basis over the binary field. Every mod-two degree-two class lifts integrally by the coefficient sequence and $H^3(M;\mathbb Z)=0$ from duality and simple connectivity. The square is additive in characteristic two. Thus this test detects evenness without finding an integral basis. The matrices have dimension at most the number of simplices. These operations have polynomial bit cost using fraction-free elimination and minor bounds on intermediate numerators and denominators. This estimate concerns the promised simplicial case.
* **5.12 (1123).** [Nabutovsky and Weinberger, Theorem 1](https://arxiv.org/abs/math/9707232) give recognition of a fixed simply connected smooth or PL manifold of dimension at least five among simply connected manifolds. This statement has a fixed target. The requested general complexity estimate is not supplied here. For simply connected homology spheres the generalized Poincaré theorem again leaves one topological type under the promise.
* **5.13 (1124).** The universal claim fails even for a fixed recognition target. [Gordon (2022)](https://doi.org/10.53733/205) proves unrecognizability of the connected sum of twelve copies of $S^2\times S^2$ among closed 4-manifolds. Realize each finite triangulation linearly in $\mathbb R^9$ by placing the vertices at distinct integer parameters on the moment curve. Any ten vertices are affinely independent, so two simplices meet only along common faces. Their open faces give a finite smooth Whitney stratification. Even if one restricts to nonmanifolds, attach a single extra edge at a vertex. The original 4-manifold is recovered as the closure of the locus locally homeomorphic to $\mathbb R^4$. Conversely any homeomorphism of the connected manifolds can be adjusted to match the chosen vertices by moving one point along a finite chain of coordinate balls, then extended along the attached edge. This effective construction reduces the same undecidable recognition problem to connected compact stratified nonmanifolds.
* **12.1 (1147).** The chapter records membership of 3-sphere recognition in NP. [Zentner](https://zentner.app.uni-regensburg.de/splicing.pdf) gave a conditional coNP bound. A [2026 preprint by Baldwin and Sivek](https://arxiv.org/abs/2611.06705) reports an unconditional coNP bound. Under this bound NP-hardness by polynomial many-one reductions would imply NP = coNP. This implication does not decide NP-hardness.

## Further design questions and limits

| Questions | Scope |
|---|---|
| 2.1, 5.1–5.4 | One workable restricted model is a finite embedded simplicial complex with a stratification, rational coordinates or certified intervals, and explicit incidence maps. Record approximation error, the requested equivalence and certificate separately. Compare time and space in input bits, output bits and requested accuracy. No global optimum is asserted. |
| 4.1–4.4, 13.7 | For collision-free motion ambient isotopy controls embedding type. Smooth constraints may require diffeotopy. The certificate above gives one algorithmic test, without optimality. |
| 5.7–5.9, 5.14 | The full embedded classification, complexity comparisons for recognition and projection question remain untreated. |
| 6.1–6.2, 6.5–6.9, 6.12 | Tube selection, Čech comparison, tolerant representations and arithmetic design remain outside the checked results. |
| 7.1–7.4, 8.1–8.2, 9.2 | No necessary-and-sufficient reconstruction, chart optimization or skeleton algorithm is claimed. |
| 10.1–10.2, 11.1 | Discrete Morse reduction, small complexes and dynamic visualization are outside the present results. |
| 13.1–13.6, 13.8–13.9 | A possible representation pairs a labelled incidence complex with per-stratum regularity data and uncertainty bounds. Such annotations distinguish intentional sharp strata from unresolved features. No universal conversion procedure is provided. |

Run `lean Chapter49.lean` in the configured Mathlib environment. The five audited theorems in `TopologyII.Chapter49` depend only on standard Lean principles.
