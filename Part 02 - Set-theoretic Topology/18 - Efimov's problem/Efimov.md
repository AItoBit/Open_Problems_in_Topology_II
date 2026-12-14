# Chapter 18 · Efimov’s problem

K. P. Hart, *Open Problems in Topology II*, pp. 171–177, margins 397–404. [Chapter text](https://fa.ewi.tudelft.nl/~hart/37/publications/the_papers/efimov.pdf)

[Efimov.lean](Efimov.lean) checks two equivalent formulations of the second alternative of the main problem, a conditional cardinality result for Question 5 and a criterion for Question 7. The unrestricted dichotomy is **not proved**. [Brian and Dow, §6](https://www.sciencedirect.com/science/article/abs/pii/S0168007221001019) discuss consistent counterexamples and the reverse consistency problem. No forcing argument is formalized here.

## A test for a copy of the Stone–Čech compactification

For compact Hausdorff $X$, the following are equivalent.

1. $X$ contains an embedded $\beta\mathbb N$.
2. There is a map $f:\mathbb N\to X$ such that disjoint subsets of the domain have images with disjoint closures.
3. There are continuum many pairs of disjoint closed sets $F(A,0),F(A,1)$, indexed by $A\subseteq\mathbb N$, which realize every finite binary assignment. Thus given finitely many distinct indices, the intersection after selecting either side at each index is nonempty.

The Lean proofs are `betaNat_iff_separates` and `betaNat_iff_dyadic`. For (1) to (2), extend characteristic functions to the compactification, then use closedness of the embedding. For the converse extend $f$ continuously. Two distinct points of the compactification have disjoint open neighborhoods. By density their images lie in the closures of the images of the two traces on the naturals. Condition (2) separates these images, giving injectivity.

For (2) to (3), enumerate the countably many tests $(K,T)$ with $K$ a finite set of naturals and $T$ a family of subsets of $K$. A test returns the truth value of $A\cap K\in T$. Every finite assignment is realized. Select a coordinate distinguishing each pair of distinct indices in the finite assignment, collect them in $K$, and let $T$ contain exactly the traces assigned true. For each index take the closures of the images under $f$ of the tests returning false and true, respectively. Condition (2) makes these closures disjoint.

Conversely, compactness realizes every total assignment. For each $n$ choose a point with bits $A\mapsto [n\in A]$. If $A,B$ are disjoint, the coordinate $A$ separates the images of $A$ and $B$, including their closures.

## Cardinality and discreteness

**Question 5 under the additional hypothesis of a copy of $\beta\mathbb N$.** The theorem `betaNat_many_limits` produces a countably infinite relatively discrete set $D$ and an injection
$$
2^{\mathcal P(\mathbb N)}\hookrightarrow \overline D\setminus D.
$$
Here 2 denotes the two-element set. Take $D$ to be the range of $f$. Separating a singleton and its complement isolates each point. Compactness realizes each full assignment inside the closure, and disjointness makes the chosen points distinct. To avoid the countable original range, reserve the coordinates $\{0,n+1\}$ and set each such bit opposite to that of the preimage of $f(n)$ whenever there is one. The coordinates $\{n+1:n\in A\}$ still encode every assignment injectively. All remaining closure points are accumulation points. The bound is sharp since each point of $\overline D$ is determined by the family of traces on $D$ of its open neighborhoods. Indeed, disjoint neighborhoods of two distinct points cannot have the same nonempty trace, and traces of two neighborhoods of a single closure point always intersect. This upper bound is a paper argument.

**Question 7.** In any $T_1$ space a discrete set has full-sized closure exactly when there exists a closed subspace of cardinality $|X|$ with dense isolated points. Here the left side means existence of such a set. Any open set cutting the discrete set down to one point cuts its closure down to the same point, by closedness of singletons. Conversely each isolated point in the closure belongs to the original set. In the reverse direction, take the isolated points of the closed subspace. This proves `full_discrete_closure_iff`, a structural criterion which does not assert universal existence.

## Scope by margin number

| Margin | Question | Result and remaining issue |
|---|---|---|
| 397 | Infinite compact Hausdorff dichotomy | `dichotomy_of_seqCompact` extracts an injective convergent sequence in the sequentially compact case. `dichotomy_iff` reduces the remaining case to finding the system in (3). |
| 398 · Q1 | Does MA with failure of CH, or PFA, force a copy in the absence of nontrivial convergent sequences? | The equivalence applies in either setting. The existence step under these axioms is missing. |
| 399 · Q2 | Continuous images onto cubes of weight $\omega_1$ or every infinite weight below the continuum | The cardinal injection proved here does not furnish a continuous surjection. No implication from the proposed axioms established here. |
| 400 · Q3 | Consistency and PFA for simple inverse limits | No positive consistency result proved here. See [Efimov Spaces, CH, and Simple Extensions](https://topology.nipissingu.ca/tp/reprints/v33/tp33020.pdf) for work on the CH side. |
| 401 · Q4 | Structural conditions ensuring a copy of $\alpha\kappa$ or $\beta\kappa$ | No uncountable dichotomy established. As Hart observes, ordinal compacta show why a size threshold alone is insufficient. |
| 402 · Q5 | More than one accumulation point for each countably infinite discrete set implies the maximal number for one | The conditional theorem above supplies the lower bound. The premise alone has not been shown here to give the separating map. Hart, p. 176, gives a separate positive argument under MA. |
| 403 · Q6 | For infinite $\kappa$, pass from more than $\kappa$ accumulation points to at least $2^{2^\kappa}$ for some discrete set of size $\kappa$ | `cube_injection` gives the lower bound if the derived set contains a dyadic system indexed by the subsets of $\kappa$. The premise does not supply such a system in this proof. |
| 404 · Q7 | Attainment of the full size by a discrete closure | Exact criterion above. Finding further classes satisfying it remains separate. |

The file reports dependencies of its principal theorems with `#print axioms`. They use only propositional extensionality, classical choice and quotient soundness.
