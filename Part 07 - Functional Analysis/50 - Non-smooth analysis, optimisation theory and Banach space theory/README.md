# Chapter 50. Non-smooth analysis, optimisation theory and Banach space theory

[All parts](../../) · [Part 7. Functional Analysis](../)

**Jonathan M. Borwein and Warren B. Moors**

*Open Problems in Topology II*, edited by Elliott Pearl (Elsevier, 2007), pp. 549–559.

## Problem numbers by page

| Printed page | Margin numbers |
| ---: | --- |
| 549 | 1150 |
| 550 | 1151–1153 |
| 551 | 1154–1156 |
| 552 | 1157–1159 |
| 553 | 1160–1163 |
| 554 | 1164–1165 |
| 555 | 1166 |
| 556 | 1167–1168 |

[← Chapter 49](../../Part%2006%20-%20Computer%20Science/49%20-%20Computational%20topology/) · [Chapter 51 →](../51%20-%20Topological%20structures%20of%20ordinary%20differential%20equations/)

## Lean 4

**Questions 8.2, 8.3 · Characterizations**

Dense equicontinuity of compact function families characterizes Namioka spaces. The cofinite example is Namioka but fails to be Baire. The co-Namioka test still quantifies over Baire spaces.

[`namioka_iff_dense_equicontinuity`](Chapter50.lean#L358) · [`cofinite_naturals`](Chapter50.lean#L374) · [`coNamioka_iff`](Chapter50.lean#L403)

### What remains

Q8.1 needs a construction of a separately continuous function on a Baire space times a compact space with no point of joint continuity. The cited example is external.

### Files

- [Chapter50.lean](Chapter50.lean) · [Proofs and scope](Chapter50.md)

[All chapter results](../../RESULTS.md) · [Verification](../../VERIFICATION.md)
