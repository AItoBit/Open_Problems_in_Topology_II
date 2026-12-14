# Chapter 37 · Thirty open problems in the theory of homogeneous continua

Janusz R. Prajs, *Open Problems in Topology II* (2007), pp. 345–355. The [Lean development](Chapter37.lean) gives a complete counterexample to the **last clause of Question 28 (818) as printed**. It uses a nondegenerate example. Questions 4 and 5 have affirmative literature answers. The other questions are accounted for below.

## Question 28 · Closed minimal ample family need not force Class IV

The dyadic solenoid is
$$
S=\{z\in (S^1)^{\mathbb N}:z_{n+1}^2=z_n\text{ for every }n\}.
$$

It is a nontrivial compact connected metrizable homogeneous space. Its only ample subcontinuum is the whole solenoid. Consequently its minimal ample family is the singleton $\{S\}$, closed in the Hausdorff hyperspace of subcontinua. Every singleton of $S$ is a co-filament subcontinuum. Thus the whole space is **not** the only co-filament subcontinuum, which contradicts the Class IV conclusion.

This reading also follows from the chapter's Proposition 3.2 and its explicit placement of solenoids in Class Ib on p. 352. The sentence preceding Question 28 appears to overlook Class I. There is no claim of novelty. A version excluding indecomposable examples would require further work. The example gives the trivial one-part partition, so it leaves the universal partition and Jones decomposition clauses undecided.

### A direct proof checked in Lean

1. **Topology.** The equations cut out a closed subgroup of the countable product of unit circles. Compactness and metrizability follow. Translations are transitive homeomorphisms. For any open neighborhood $U$ of a point $x$, all sufficiently late coordinate fibers through $x$ lie in $U$. Otherwise the nested closed sets $\{y\notin U:y_n=x_n\}$ would have a common point, necessarily $x$. This is `fiber_inside`.
2. **Connectedness.** The continuous winding $w(t)_n=\exp(it/2^n)$ hits every value in each coordinate. It meets every neighborhood by the fiber property and has connected domain, hence $S$ is connected. The zeroth coordinate takes both $1$ and $-1$.
3. **Empty interior.** Suppose a proper closed connected $K$ contains $y$ in its interior and choose $x\notin K$. Choose $n$ sufficiently large that the fiber over $y_n$ lies in $K$ and the fiber over $x_n$ misses $K$. There is $z$ with $z_{n+1}=-y_{n+1}$, so $z_n=y_n$ and $z\in K$. On $K$ the continuous function
   $$
   v(u)=\operatorname{Im}(u_{n+1}/x_{n+1})
   $$
   takes opposite values at $y$ and $z$. A zero forces the unit ratio to be real, hence its square is $1$. Thus $u_n=x_n$, a contradiction. This is `proper_empty_interior`.
4. **Ample family.** Any proper subcontinuum $A$ misses some $p$. Applying ampleness inside $S\setminus\{p\}$ would give a proper subcontinuum containing $A$ in its interior, impossible by step 3. The whole space is ample. Therefore $\mathcal A_0(S)=\{S\}$ (`minimal_family`).
5. **Co-filament sets.** For any compact connected nonempty $K$ missing $p$, choose an open neighborhood $U$ of $K$ whose closure misses $p$. The closure of each component of $U$ is connected and proper. Its interior is empty by step 3. Thus $K$ is filament, proving that $\{p\}$ is co-filament. Since $S$ is nondegenerate this rules out Class IV.

The existential theorem `TopologyII.Chapter37.question28_classIV_false` quantifies over actual metric spaces. It uses the subtype of connected members of Mathlib's nonempty compact hyperspace and its Hausdorff metric. No solenoid classification theorem is assumed. The three axiom reports at the end of the file use only propositional extensionality, classical choice and quotient soundness.

## Further answers and restricted cases

* **4–5 (791–792).** Both answers are yes. Janusz R. Prajs, [*Uniformly Path Connected Homogeneous Continua*](https://topology.nipissingu.ca/tp/reprints/v48/tp48021p1.pdf), *Topology Proceedings* 48 (2016), 299–308, states the uniform path connectedness result in its abstract and reports his earlier weak chainability theorem on p. 299. These are literature answers, outside the Lean development.
* **13 (800), with hereditary unicoherence.** Suppose intersections of subcontinua are connected whenever nonempty. If countably many indecomposable subcontinua cover $X$, Baire's theorem gives one, $K$, with nonempty interior. The interiors of its homeomorphic translates cover $X$. If two such interiors meet, the intersection of the translates is a subcontinuum with nonempty relative interior in each. A proper subcontinuum of an indecomposable continuum has empty relative interior, so the translates coincide. The distinct interiors are therefore disjoint open sets covering a connected space. There is just one, and $K=X$. Without the intersection hypothesis this proof fails at the subcontinuum step.
* **14 (801), with an arc.** The arc and $X$ generate the same components when $\kappa(X)=1$. A connected finite union of arcs is path connected. Thus $X$ is path connected in this case.
* **23 (811), singleton case.** If one point is co-filament then every point is, by homogeneity. Every nonempty set is then co-filament by upward closure, so Proposition 3.2 implies indecomposability. For a two-point co-filament set the same conclusion holds under 2-homogeneity. Every two-point subset is then co-filament, so any proper subcontinuum is filament because its open complement contains two points in a nondegenerate continuum. Filament subcontinua have empty interior, precluding a decomposition into two proper subcontinua by Baire's theorem.
* **29 (819), when the path-connected subcontinuum has interior.** Its translates have interiors covering $X$. Each path component is open, since every point belongs to the interior of a path-connected translate. Connectedness finishes the proof. Ampleness alone does not give the needed interior in this argument.

## Remaining scope by chapter number

| Numbers | Scope |
|---|---|
| 1–3 | The three-space classification and the local connectedness question for simply connected homogeneous continua remain untreated. |
| 4–5 | Affirmative literature results above. |
| 6–9 | Path lifting and graph, circle, Menger or manifold inverse systems. No general resolution here. |
| 10–12 | Weakly chainable, indecomposable or terminal subcontinua versus arcs. No general resolution here. |
| 13–14 | Restricted arguments above. Local connectedness in 14 is untreated. |
| 15–19 | Filament additivity, almost filament limits, category of composants in their closures and the union condition. No general resolution here. |
| 20–21 | Projection and product questions. No general resolution here. |
| 22–26 | Minimal ample members, finite co-filament sets and indecomposability. Only the restricted cases of 23 above are concluded here. |
| 27 | Deformation retraction of the hyperspace onto its ample part remains untreated. |
| 28 (816–818) | Last conclusion false by the checked solenoid. First two clauses remain undecided here. |
| 29–30 | Interior case of 29 above. The general ample case and the micro-local covering representation remain untreated. |

Run `lean Chapter37.lean` in the configured Mathlib environment.
