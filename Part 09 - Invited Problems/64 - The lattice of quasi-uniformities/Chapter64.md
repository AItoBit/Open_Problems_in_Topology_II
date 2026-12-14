# The lattice of quasi-uniformities

E. P. de Jager and H.-P. A. Künzi, *Open Problems in Topology II*, pp. 691–696. [Lean source](Chapter64.lean) · Namespace **TopologyII.Quasi**

**Question 3 has a necessary and sufficient test in terms of ordinary ultrafilters on pairs.** The same construction gives a test for nontransitivity. Other results below cover Ramsey ultrafilters, finite intersections of total preorders, and complements of atoms.

We order entourage families by inclusion. **QU** records the filter laws, reflexivity and the square-root axiom. Every entourage contains the diagonal $\Delta$, so maximality among quasi-uniformities omitting $\Delta$ is exactly the anti-atom property. The code calls this **Anti**. All underlying sets in the chapter are nonempty.

## Question 1 · 1498

For any free ultrafilter $F$ there are **at least two** anti-atoms above $U_{F,F}$. There are **exactly two** if $F$ is Ramsey for unordered pairs. See **question1**. The result is conditional on the Ramsey property and asserts no existence theorem for such ultrafilters.

Choose a linear order. Use the base $\Delta\cup (A^2\cap{\leq})$ for $A\in F$. Every base member is a preorder and has an off-diagonal pair since $A$ is infinite. Extend this family to an anti-atom by Zorn's lemma. The union of a nonempty chain of admissible families is admissible, including the square-root axiom. Repeat with the reverse order. No nondiscrete extension can contain both orders, since their intersection is $\Delta$.

Every anti-atom contains one of the two orders. Indeed if it omits $\leq$, adjoining $\geq$ preserves nondiscreteness. Otherwise an old entourage intersected with $\geq$ would lie in $\Delta$, forcing that entourage to lie in $\leq$. Maximality now gives the claim.

For an anti-atom containing $\leq$ and extending $U_{F,F}$, color each increasing pair by membership in a fixed entourage. A homogeneous $F$-set cannot have the negative color, since intersecting the entourage with the corresponding directed clique would yield the diagonal. Thus the original directed clique base already generates the whole anti-atom. Reverse the order for the second one. The unrestricted cardinal count remains undetermined here.

## Questions 2–3 · 1499–1500

Call a sequence of reflexive relations a tower if $E_{n+1}\circ E_{n+1}\subseteq E_n$ for every $n$. For an ultrafilter $p$ on $X^2$ avoiding the diagonal let $R(p)$ consist of supersets of the first terms of towers contained in $p$. Say that $p$ is saturated for this test if every ultrafilter $q$ avoiding the diagonal and containing $R(p)$ satisfies $R(q)\subseteq R(p)$. Both definitions use only binary relations and ultrafilters.

**Criterion.** A quasi-uniformity $U$ is an infimum of anti-atoms if and only if for every tower with $E_0\notin U$, there exists a saturated $q$ containing $U$ and missing some $E_n$.

1. Towers intersect termwise, and deleting the first term supplies a square root. Thus $R(p)$ is a quasi-uniformity. It is the largest one contained in $p$, since every entourage admits a sequence of successive roots within its quasi-uniformity.
2. Every nondiscrete quasi-uniformity extends as a filter to an ultrafilter avoiding the diagonal. Indeed every entourage meets the complement of the diagonal $X^2\setminus\Delta$. Thus by maximality the anti-atoms are exactly the families $R(p)$ for saturated $p$. Conversely any proper quasi-uniform refinement of such a family could be extended in the same way, contradicting saturation if the refinement is strict and nondiscrete. This is **anti_iff**.
3. A tower generates a quasi-uniformity since its terms decrease. If $U$ is the greatest lower bound in the question, a tower starting outside $U$ cannot be contained in all the representing anti-atoms. In the corresponding ultrafilter some term must be absent, since otherwise the entire tower, including all its tails, belongs to its root family.
4. Conversely take all anti-atoms above $U$. If a lower bound contains an entourage outside $U$, take successive square roots in that lower bound. The ultrafilter supplied by the test gives an anti-atom above $U$ omitting one of those terms. This contradicts the lower bound property.

**question3** checks both directions. The greatest lower bound here is taken in the lattice of quasi-uniformities. Treating an arbitrary intersection of filters as that meet would skip a square-root condition.

For Question 2 this gives a reduction. A nontransitive anti-atom exists exactly when some saturated $p$ has a tower in $p$ whose first term contains no preorder in $p$. Every preorder in $p$ lies in $R(p)$ by the constant tower. This consequence is outside Lean. We do not construct such a $p$.

## Questions 4–5 · 1501–1502

For a total preorder $S$, the relation $D=\Delta\cup S^c$ is itself a preorder. Suppose $M$ is maximal omitting $T$, where $T\subseteq S$ and $S\notin M$. Adjoining $D$ cannot force $T$, since $E\cap D\subseteq T$ would imply $E\subseteq S$. Hence $D\in M$. Every strict refinement contains $T$ and thus $S$, so contains $\Delta$. In particular this covers $T$ equal to a finite intersection of total preorders, one of which must be missing from $M$. See **maximal_omitting** and **finite_intersection**.

If uniformities $U\subset V$ differ on a total preorder $S\in V\setminus U$, adjoin $S$ to $U$. This yields a quasi-uniformity contained in $V$. If it contained $S^{-1}$, there would be $E\in U$ with $E\cap S\subseteq S^{-1}$. Totality implies $E^{-1}\subseteq S$, impossible by symmetry of $U$. See **between**. Neither argument covers arbitrary distinguishing relations.

## Questions 6–7 · 1503–1504

For Question 6, if complementary families have witnesses $E\in U$ and $F\in V$ with $E\cap F=\Delta$ and $F$ admits a preorder refinement $T\in V$, then the principal family generated by $T$ works. Its common lower bounds with $U$ are also common lower bounds of $U,V$. Its join with $U$ stays discrete. This is **complement**. A transitive complement suffices. The unrestricted existence claim remains unproved here.

For Question 7 there is a direct count for each atom, given here on paper. Write the generating preorder as $S_A=X^2\setminus B$, where $B=A\times(X\setminus A)$ and $A$ is nonempty and proper. Its complements correspond bijectively to proper filters on $B$.

Indeed, discreteness of the join forces the complement to contain $\Delta\cup B$. Its base then consists of $\Delta\cup C$ for the traces $C$ of its entourages on $B$. The traces form a proper filter, since otherwise the complement would be discrete and the meet would be the original atom. Conversely any proper filter gives such a base of preorders. The join is discrete. If a common lower bound were nontrivial, it would equal the atom by minimality, forcing $S_A$ into the complement, impossible because its trace is empty. The two constructions are inverse.

For finite $|B|=m$ this gives $2^m-1$ complements by the nonempty generating sets. For infinite $|B|=\kappa$ it gives $2^{2^\kappa}$. For the lower bound, use a set of size $\kappa$ consisting of pairs $(s,H)$ with $s$ a finite subset of $\kappa$ and $H\subseteq\mathcal P(s)$. For each $D\subseteq\kappa$ take the set of pairs with $D\cap s\in H$. These sets form an independent family, since any finitely many distinct $D$ have distinct traces on some finite $s$, and $H$ can prescribe each sign. Every choice of signs generates a different proper filter. The matching upper bound counts all families of subsets. General complement counts beyond these cases remain untreated.

[Verification instructions](../../VERIFICATION.md)
