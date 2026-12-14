# Chapter 56. Open problems in infinite-dimensional topology

[All parts](../../) · [Part 8. Dimension Theory](../)

**Taras Banakh, Robert Cauty and Michael Zarichnyi**

*Open Problems in Topology II*, edited by Elliott Pearl (Elsevier, 2007), pp. 601–624.

## Problem numbers by page

| Printed page | Margin numbers |
| ---: | --- |
| 602 | 1238–1239 |
| 603 | 1240–1242 |
| 604 | 1243–1246 |
| 605 | 1247–1250 |
| 606 | 1251–1254 |
| 607 | 1255–1256 |
| 608 | 1257–1259 |
| 609 | 1260–1265 |
| 610 | 1266–1268 |
| 611 | 1269–1272 |
| 612 | 1273–1275 |
| 613 | 1276–1278 |
| 614 | 1279–1284 |
| 615 | 1285–1286 |
| 616 | 1287–1288 |
| 617 | 1289–1291 |
| 618 | 1292–1294 |
| 619 | 1295–1300 |
| 620 | 1301–1310 |
| 621 | 1311–1316 |

[← Chapter 55](../../Part%2007%20-%20Functional%20Analysis/55%20-%20Twenty%20questions%20on%20metacompactness%20in%20function%20spaces/) · [Chapter 57 →](../57%20-%20Classical%20dimension%20theory/)

## Lean 4

**Questions 9.3, 9.14 · Sharp bound in dimension zero**

The dimension sublevels are dense Gδ sets. The bound is Π⁰₂-complete at zero. A two-point example rules out the printed global almost-convex metric condition.

[`dimension_sublevel`](Chapter56.lean#L136) · [`dimension_zero_complete`](Chapter56.lean#L477) · [`dimension_complete_iff`](Chapter56.lean#L524) · [`two_point_example`](Chapter56.lean#L621)

### What remains

For positive n the sharpness argument requires a single compact metric example of dimension above n. The classical lower bound on cube dimension would suffice.

### Files

- [Chapter56.lean](Chapter56.lean) · [Proofs and scope](Chapter56.md)

[All chapter results](../../RESULTS.md) · [Verification](../../VERIFICATION.md)
