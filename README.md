# Graph distances and matrix rank

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.1.0](https://github.com/macklpgr/matrix-distances/releases/tag/v1.1.0)

Every finite connected graph of diameter at most two admits a placement of its vertices in a matrix space over any fixed field for which the rank of each difference is proportional to distance. On bipartite graphs of diameter three, exact realizability is undecidable and the graphs admitting arbitrarily accurate approximation are not computably enumerable. The same threshold holds for real orthogonal projections of rank half their order.

A graph on 22 vertices forces relative error at least 1/65. A graph on 2,183 vertices admits no exact realization, yet its infimum relative error at matrix order N is of order 1/N over every fixed field. Recovering sums of subspaces from shortest paths also identifies the closed linear rank cone with an exposed face of a cone of rank distances.

## Changes since [v1.0.0](https://github.com/macklpgr/matrix-distances/releases/tag/v1.0.0)

Improved the obstruction on 22 vertices from 1/127 to 1/65 by pairing each matrix with its transpose. Proved a rank defect of at most seven in the 2,183-vertex construction and gave explicit fixed-order bounds. Updated the finite checks and the comparison with earlier work.

## Scope and verification

Matrix order is unbounded in the decision problems. The approximation result concerns infimum error zero. We make no claim about decidability at a fixed positive tolerance or the optimality of either example.

Run `python3 -B check/checks.py` with Python 3.10 or later to reproduce the [recorded results](check/output.txt). The [checks](check/checks.py) include every two-distance assignment on three through five points over two small fields, the transpose bound for all triples of 2-by-2 matrices over those fields, all 165,600 distances for a positive example and all 2,381,653 distances in the 2,183-vertex graph. Add `--edges` to print the latter graph as 5,891 zero-based undirected edges.

The [Lean proof](lean/README.md) checks the joined permutation in Section 8 for every positive integer parameter. The decision results and the larger example still rely on written arguments.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean proves the 1/65 obstruction from the 22-vertex graph and gives a recursive construction for every two-distance pattern over every field at order $2^n$. It also checks the exact relator ranks 3 and 7, the finite-group obstruction, the triangle estimates and the quantitative inverse for subset ranks. The extension below proves the sharper order in Section 2. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves Theorem 1(i) for all three matrix classes, the order $2^{n-2}$ construction of Proposition 3, the bounded-ratio metric result and Theorem 11 on exposed faces and the penalty bound. The 2,183-vertex theorem, decision reductions and nonclosedness result remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/matrix-distances/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
