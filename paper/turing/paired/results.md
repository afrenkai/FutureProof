# Ordinary Lean and FutureProof

Medians in milliseconds for the same 64 local lemmas. Speedup divides the Lean median by the FutureProof median at the same thread budget. Wins count faster FutureProof trials out of six paired rounds.

## AMD EPYC 9654 96-Core Processor

Job 2790445 on compute-3-03.

| Threads | Lean local | FutureProof | Speedup | Wins |
|---:|---:|---:|---:|---:|
| 2 | 1468 | 1008 | 1.46× | 6/6 |
| 4 | 1471 | 725 | 2.03× | 6/6 |
| 8 | 1511 | 494 | 3.06× | 6/6 |
| 16 | 1506 | 497 | 3.03× | 6/6 |
| 32 | 1476 | 549 | 2.69× | 6/6 |

At one thread Lean took 1578 ms and FutureProof took 1561 ms.

## Intel(R) Xeon(R) 6767P

Job 2790446 on compute-4-01.

| Threads | Lean local | FutureProof | Speedup | Wins |
|---:|---:|---:|---:|---:|
| 2 | 1691 | 1484 | 1.14× | 6/6 |
| 4 | 1719 | 1014 | 1.70× | 6/6 |
| 8 | 1741 | 860 | 2.03× | 6/6 |
| 16 | 1772 | 986 | 1.80× | 6/6 |
| 32 | 1727 | 999 | 1.73× | 6/6 |

At one thread Lean took 1700 ms and FutureProof took 1573 ms.

