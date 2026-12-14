# The split interval and monotone compactness

**Question 10(a), margin 15. No.** [DoubleArrow.lean](DoubleArrow.lean) proves `OrderedProblems.question10a` with the order topology of the lexicographic product of the closed real unit interval and the two-element chain. No metrization theorem is assumed.

## Proof

Write $L_t=(t,0)$ and $R_t=(t,1)$. Suppose an operator assigns each open cover a finite open refinement and preserves refinement. For each interior $t$ use the two rays below $R_t$ and above $L_t$. Choose a member $V_t$ of the assigned refinement containing $L_t$. Its openness gives a rational $q_t<t$ with $L_{q_t}\in V_t$.

Fix $t$. Consider all $s<t$ with $q_s=q_t$. If there are any, take the union of their two-ray covers and apply the operator. Each $V_s$ is contained in some member of this one finite refinement. Every such member contains the common anchor $L_{q_t}$. It therefore refines a left ray below $R_z$ for one of the eligible $z<t$, since all the right rays miss the anchor. Finitely many such $z$ bound the eligible $s$ strictly below $t$.

Pick a rational $p_t<t$ strictly above every such $s$, choosing any rational below $t$ for the empty family. The pair $(q_t,p_t)$ determines $t$, since two equal pairs with $s<t$ would imply both $s<p_t$ and $p_t=p_s<s$. This injects the open unit interval into the countable rational plane, a contradiction.

## Chapter coverage

The reference is Bennett and Lutzer, pp. 3–7. Pending means this project has not supplied a full proof. It makes no claim that the question is open today.

| Question | Margin | Result or remaining task |
| --- | --- | --- |
| 1–2 | 1–3 | Pending. Consistency over ZFC for each prescribed cardinal above ℵ₁, including the perfect LOTS embedding. |
| 3–5 | 4–6 | [Order criteria](Cleavability.md) in Lean, using marked rays, dense sets and countable separation tests. |
| 6–7 | 7–9 | Pending. Cleavability into a fixed ordered target, including the zero-dimensional and homogeneous cases. [Levine](https://doi.org/10.1016/j.topol.2012.06.005) gives a partial result with a separable target and scattered nontrivial fibers. |
| 8 | 10–13 | Gruenhage’s Theorem 5.1 covers Suslin lines. A ccc ordered continuum is first countable and hereditarily Lindelöf, so the theorem also applies to every subspace. Given a Suslin line, its compact completion with endpoints supplies the nonseparable hereditary example. This is a conditional argument outside Lean. |
| 9 | 14 | Yes by Theorem 5.1 outside Lean. A perfect Lindelöf GO-space is hereditarily Lindelöf since every open set is a countable union of closed sets. Points are Gδ, giving first countability by taking finite intersections of convex neighborhoods shrinking to the point and trimming any side with an immediate neighbor. Both properties pass to subspaces. |
| 10 | 15–17 | (a) No, checked here. (b) Yes by Theorem 5.1, since compact spaces are Lindelöf. (c) Yes by Theorem 4.1, even without first countability. The two general theorems are external. |
| 11–13 | 18–22 | Pending. Dense Lindelöf subspaces, countably many rectangles, and hereditary paracompactness off the diagonal require different arguments. |
| 14–16 | 23–25 | Pending. Scott domains, bases of countable order, and a proof using elementary submodels. |
| 17–18 | 26–27 | Pending. Inheritance of weak perfection and metrizability from the small diagonal with a p-embedding. |
| 19–20 | 28–31 | Pending. Branch space characterizations and the two Aronszajn line questions. |
| 21 | 32 | Pending. The weaker separation condition on the three-variable function must be retained. |

**Reference.** Gary Gruenhage, [Monotonically compact and monotonically Lindelöf spaces](https://webhome.auburn.edu/~gruengf/papers/monocomp2.pdf), Theorems 2.1, 4.1 and 5.1. The proof above specializes the finite refinement argument to the particular split interval.
