# Graph distances and matrix rank

The field is arbitrary, including characteristic two, except where the reals are specified. The graph results use square matrices indexed by `Fin N` and mathlib’s shortest-path distance.

## Diameter at most two

Let $G$ be a finite connected simple graph on $n$ vertices with diameter $D\le 2$. Each result gives a positive integer $c$ and matrices satisfying $\operatorname{rank}(A_i-A_j)=c\,d_G(i,j)$ for **every** pair. If $D>0$, then $cD=N$. Put $m=2^{\max(n-2,0)}$.

| Theorem 1(i) | Matrices | Order |
| --- | --- | --- |
| [`ParityBlocks.graph`](DiameterTwo.lean) | Unrestricted | $m$ |
| [`RankDistance.idempotent_graph`](GraphIdempotents.lean) | Half-rank idempotents | Some positive $N$ |
| [`RankDistance.real_graph`](RealGraph.lean) | Real half-rank orthogonal projections and symmetric orthogonal matrices of trace zero | $2m$ |

In **Proposition 3**, [`ParityBlocks.matrices`](DiameterTwo.lean) takes any symmetric Boolean table on $n\ge3$ labels. It ignores the diagonal. At order $m$ the ranks are $2^{n-3}$ for false and $2^{n-2}$ for true. The [induction](SharpDistances.lean) starts with two points in dimension one. It tracks two maps per point. Their difference maps compose in either order to zero or identity. Each [doubling](ParityBlocks.lean) balances their ranks.

For the metric extension in Section 2, [`ParityBlocks.limiting`](MetricLimit.lean) gives relative errors tending uniformly to zero for any finite symmetric table with off-diagonal entries in $[a,2a]$, $a>0$. For $n\ge3$ and entries normalized to $[1,2]$, [`bounded_real` and `bounded_rational`](BoundedMetrics.lean) give error at most $1/(2k)$ at order $km$ and scale $k2^{n-3}$ for every positive integer $k$, and exact equality for rational entries at some such order.

## Lemma 2 and the matrix conversions

For a finite family in a finite-dimensional space, [`RankDistance.subspace_models`](ScalarDescent.lean) gives idempotents over the original field. One positive integer multiplies ambient dimension, individual dimensions and subspace distances. The [common form](CommonForm.lean) proof counts exceptional scalars using independent eigenvectors. [`RankDistance.half_rank`](GraphIdempotents.lean) applies this to graphs of endomorphisms. [`RankDistance.real_models`](RealProjections.lean) doubles order and distances over the reals. [`balance_idem`, `balance_rank` and `balance_dist`](BalancedModels.lean) verify $P\oplus(I-P)$.

## Theorem 11 and its exposed face

For a finite ground type with decidable equality, [`RankFace.rankCone` and `RankFace.distCone`](ConeCoordinates.lean) take topological closures of nonnegative real spans over all finite-dimensional configurations over one fixed field. Labels are all subsets, and matrices may coincide. The maps are $(Lr)(S,T)=2r(S\cup T)-r(S)-r(T)$ and $(Rd)(S)=d(\varnothing,S)$.

- [`RankFace.exposed_face`](ExposedFace.lean) proves nonnegativity of $\Delta$, image equality with its zero set inside the distance cone, and both inverse identities for $L,R$. [`RankFace.inverse`](ConeInverse.lean) uses the supplement’s quantitative estimates on approximating conic combinations.
- [`RankFace.penalty_iff`](ExposedFace.lean) proves both directions for every real coefficient family with penalty $\Delta\sum_S |a_S|$.
- [`RankFace.whole` and `RankFace.strict`](FaceSize.lean) show the face is the whole cone for at most one ground element and proper for at least two. [`RankFace.half_cone` and `RankFace.real_cones`](RestrictedCones.lean) prove invariance under the matrix restrictions above.

These files do not prove the diameter-three decision reductions, the 2,183-vertex example, or the final nonclosedness example. They make no claim that the matrix orders are minimal.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
