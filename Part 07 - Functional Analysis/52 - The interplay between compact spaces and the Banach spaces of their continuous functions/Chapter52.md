# Compact spaces and the Banach spaces of their continuous functions

Piotr Koszmider, chapter 52 of *Open Problems in Topology II* (2007), pp. 567–578, questions 1171–1196. The Lean file uses real-valued continuous functions and the supremum norm. The external results cited below are not dependencies of the formal module.

## What was proved in Lean

**A test for Q7.** A real normed space $E$ has the Grothendieck property exactly when every norm-closed convex subset of $E^*$ is sequentially closed for pointwise convergence on $E$. In the forward direction, separate an excluded limit by a continuous linear functional on the dual using geometric Hahn–Banach. This contradicts weak convergence. For the converse, if a bidual evaluation fails to converge, a reindexed sequence with indices tending to infinity stays on the wrong side of a closed half-space. The test applied to that sequence gives a contradiction. This is `grothendieck_iff`. It is a functional-analytic test. A purely topological classification would require an additional step.

**The convergent-sequence obstructions.** Suppose $x_n\to x$ and $x_n\ne x$ for every $n$. The measures $\delta_{x_n}$ converge weak-star to $\delta_x$. Let $M$ consist of the functionals on $C(K)$ annihilating all functions supported inside some open neighbourhood of $x$, where the neighbourhood may depend on the functional. Intersecting two such neighbourhoods proves convexity. All $\delta_{x_n}$ lie in $M$. For $m\in M$, Urysohn separation yields a function vanishing off the chosen neighbourhood, equal to one at $x$, with norm at most one. Hence $\|\delta_x-m\|\ge1$. The norm closure of $M$ violates the test. In particular a first-countable compact Hausdorff $K$ with Grothendieck $C(K)$ is discrete and therefore finite. The converse follows by finite dimensionality.

For the Nikodým property use $n(\delta_x-\delta_{x_n})$. The same norm estimate gives a lower bound of $n$, while on each fixed clopen indicator the value is eventually zero. Thus both properties exclude nontrivial convergent sequences. See `no_convergent_sequence`, `first_countable_discrete`, `difference_grows` and `difference_eventually_zero`.

**Pullbacks and complements.** A continuous surjection $q:K\to L$ yields a linear isometry by composition, proved by both norm inequalities. A continuous section $i$ gives a left inverse on functions and the bounded projection $f\mapsto f\circ i\circ q$. Its range is closed because it is the fixed set of the projection. These are `pull_isometry`, `pull_right_inverse` and `pull_projection`.

For closed $A,B$ covering $K$ and meeting at one point $p$, pinch $B$ to $p$ and leave $A$ fixed. The resulting map is continuous by closed pasting. Precomposition gives a projection whose fixed space consists of functions constant on $B$ and whose kernel consists of functions zero on $A$. This yields the internal decomposition corresponding to $C(A)\oplus C_0(B,p)$. The theorem `wedge_projection` proves both identifications on $K$. Existence of the particular cover of $\omega^*$ and nonisomorphism of its summands require further arguments.

## Question ledger

| Q | Result and boundary |
|---|---|
| 1 | The chapter gives the Corson conclusion under MA + ¬CH. No ZFC proof here. |
| 2 | For metrizable compacta, countable compacta are already zero-dimensional and the uncountable case follows from Milutin’s theorem by comparison with the Cantor set. The three broader classes are not settled here. |
| 3–4 | A positive instance of Q4 gives Q3. Pull back the function space of the continuous image isometrically and restrict to its closed totally disconnected subcompactum. Tietze extension gives surjectivity. [Koszmider’s later study](https://arxiv.org/abs/1509.05282) distinguishes the closed-subspace-only obstruction from the image question. |
| 5(a,b) | Yes to both by [Brech, Theorem 2.4](https://www.ime.usp.br/~brech/publ/BrechHabilitation.pdf#page=25). Adding $\aleph_2$ Cohen reals to a CH model gives the stated failure for $C([0,\omega_2])$. |
| 6 | No ZFC universal-space theorem of this form, assuming consistency of ZFC. [Brech–Koszmider, Theorem 1.3](https://arxiv.org/abs/1005.3530) give a model with no universal Banach space of density continuum. A smaller density cannot accommodate all spaces of that density either. |
| 7 | Exact closed-convex test and first-countable classification above. General intrinsic topology remains. |
| 8–9 | The convergent-sequence test excludes both properties in that case. No consistency proof for the implications in the chapter is supplied. |
| 10 | The obstructions explain the lower bounds from compacta without convergent sequences. No full cardinal-invariant calculation follows from them. |
| 11 | No for infinite algebras. [Koszmider–Shelah](https://doi.org/10.1007/s00012-013-0227-2) prove the existence of the continuum-sized independent family. |
| 12 | No by [*The complemented subspace problem for C(K)-spaces*, 2023](https://www.sciencedirect.com/science/article/pii/S0001870823002463), even with a contractive projection. The retraction case above is positive. |
| 13 | [Plebanek](https://www.math.uni.wroc.pl/~grzes/papers/kosp_rev.pdf) gives a ZFC few-operators construction. The additional embedding in $\ell_\infty$ is not inferred from the countable chain condition. |
| 14 | Yes. [Koszmider](https://arxiv.org/abs/1106.2917) constructs nonisomorphic spaces of continuous functions complemented in each other. |
| 15 | The literal question allows finite dimension. Lean’s `rank_one` constructs a projection onto any prescribed line by Hahn–Banach. For the zero space the zero projection works. The intended infinite-dimensional consistency question is separate. |
| 16 | [Koszmider’s survey, slide 37](https://www.logic.univie.ac.at/~dsobota/sibs/Koszmider.pdf#page=37) records the Koszmider–Shelah–Świętek construction of arbitrarily large indecomposable spaces under GCH. Thus a general bound cannot be a ZFC theorem assuming consistency. |
| 17 | Finite compacta satisfy the literal condition vacuously. For the intended infinite example, `pull_projection` shows how all small infinite retracts would give small complemented copies. No such infinite example is built here. |
| 18 | Yes in ZFC by [Koszmider–Laustsen, Theorem 2 and Lemma 22](https://arxiv.org/abs/2003.03832). The argument is given below. |
| 19 | The injective case of the representation problem is not decided by the general counterexample to Q12. |
| 20–21 | The closed-cover decomposition above isolates the projection step. The consistency requirements remain untreated here. |

**Details for Q18.** In Koszmider–Laustsen’s Theorem 2 take the locally compact Mrówka space of the uncountable almost disjoint family and its one-point compactification $K$. This compactum is scattered, with isolated natural numbers followed by the points of the family and then the compactification point. The uncountable discrete family subspace precludes metrizability. The authors explain before Theorem 2 that $C_0$ of the locally compact space is isomorphic to $C(K)$ because the former absorbs a scalar summand. On the former, every operator is a scalar plus an operator with separable range. Lemma 22 places the closure of that range inside a closed copy of $c_0$. Conjugate by the isomorphism to obtain exactly the range condition in Q18.

## Verification

`Chapter52.lean` checks 15 named theorems with only standard Lean foundations. The consistency constructions and cited Banach space counterexamples are literature results.
