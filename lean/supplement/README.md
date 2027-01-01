# Graph distances and matrix rank

Lean proofs for two-distance patterns, the 22-vertex obstruction and selected steps of Sections 3, 5 and 7–9. The files are self-contained apart from Lean and mathlib. They do not import the earlier `Shift.lean` calculation.

## Replay

Use Lean **4.37.1** and mathlib **58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf**, with all packages already compiled. Set `PROJECT` to the absolute path of that project and run the following command here.

```sh
./replay.sh "$PROJECT/.lake/packages"
```

Replay checks the Lean version and uses the supplied builds offline. The caller supplies the pinned mathlib revision. Set `LEAN_BIN` if Lean is outside the standard elan toolchain location.

Replay runs one checker at a time with `-j1 -DwarningAsError=true` and nice 10. Set `LEAN_ALREADY_NICE=1` if the shell already runs at that priority. Local modules are rebuilt in a fresh directory and removed on exit. The main declarations print their dependencies. The expected list contains only `propext`, `Classical.choice` and `Quot.sound`.

## All two-distance patterns

[TwoDistances.lean](TwoDistances.lean) gives a second proof of the existence assertion for unrestricted matrices in Theorem 1(i). The theorem `TwoDistances.realize` accepts a symmetric Boolean table on any finite set, with `true` for the long pairs. Over any field, it constructs endomorphisms in dimension $N=2^n$ whose differences have rank $N/2$ on short pairs and $N$ on long pairs. This also covers characteristic two. The paper's exterior algebra proof saves a factor of four in the order for $n\ge3$.

All operators have square zero. Add a new point by replacing $V$ by $V\oplus V$. The new operator and the replacement for an old operator $A_i$ are

$$
B=\begin{pmatrix}0&0\\ I&0\end{pmatrix},
\qquad
B_i=\begin{pmatrix}A_i&-b_i I\\ 0&-A_i\end{pmatrix},
$$

where $b_i$ is one for a long pair with the new point and zero otherwise. The difference $B-B_i$ squares to $b_i I$. Its image contains its kernel. The same two properties persist for old pairs, with their original pair labels, by solving for the second component first. Rank-nullity now gives both ranks. For diameter two use the nonedges as long pairs. For diameter one make every distinct pair long, giving scale $N$.

## The 22-vertex obstruction

[Desargues.lean](Desargues.lean) proves `Desargues.Graph.error_floor` from the relative-error definition for the graph in Section 5. For any field, finite-dimensional endomorphism space and positive real scale, every uniform upper bound on the relative error is at least $1/65$.

- `Graph.inc` specifies the incidences on the 22 vertices. `Graph.Shortest` minimizes the length of an edge walk. The proof establishes each required distance directly and translates the bottom to zero. The two-point line joins $C_1,C_2$. Interchanging indices 2 and 3 identifies this choice with the Python check.
- `triangle` pairs the image of each map with the annihilator of its kernel. The latter is the row space in dual coordinates. This proves the doubled triangle estimate directly.
- `relation_bound` and `desargues` use a linear relation in place of chosen sections. `metric_obstruction` combines the subspace argument with the rank bounds to prove $c\le65\eta c$.

## The 6k-symbol example

In `JoinedCycle`, the defect of $T$ is $\dim\mathrm{im}(T-I)$. Permutations act by pullback on functions, so the first factor acts first on the coordinate index.

- [Cycles.lean](Cycles.lean) constructs the permutations on `Fin (2*k) × Fin 3`. Two bijective numberings conjugate the two steps to cyclic increment. The commutator moves every symbol. `rel_apply` computes the relator on every coordinate.
- [Defect.lean](Defect.lean) identifies the kernel of a permutation difference with functions on cycle representatives. It also proves three-colourability for a fixed-point-free permutation and full rank for the resulting diagonal commutator.
- [Example.lean](Example.lean) proves `relator_rank` over **every field** for every positive $k$. At $k=1$ there are three swaps, giving rank 3. For $k>1$ a 3-cycle and a 6-cycle give rank 7. All remaining symbols are fixed.
- [FiniteQuotient.lean](FiniteQuotient.lean) proves that in any finite group, $sa^2s^{-1}=a^3$ implies $[a,sas^{-1}]=1$. The proof that $sas^{-1}$ is a power of $a$ only requires $a$ to have finite order.

`Example.lean` also proves `witnesses`. Given three distinct nonzero field elements, there exist invertible linear maps $A,S,T$ in dimension $6k$ such that, for $W=[A,SAS^{-1}]$,

$$
\operatorname{rank}(SA^2S^{-1}A^{-3}-I)=
\begin{cases}3& k=1,\\7& k>1,\end{cases}
\qquad \operatorname{rank}([W,T]-I)=6k.
$$

The size hypothesis is an embedding of `Fin 3` into the field's units. Constructing a field extension for smaller fields is outside the proof.

## From distances to dimensions

Namespace `RankDistance` uses linear maps between finite-dimensional spaces over any field. Error bounds and coefficients can be taken in any linearly ordered field. Write $d(A,B)=\operatorname{rank}(A-B)$ and $[A,B,C]=d(A,B)+d(B,C)-d(A,C)$.

- [Subspaces.lean](Subspaces.lean) proves restricted rank-nullity and the triangle and contraction bounds for $\rho$. Its directed loss is $\ell(U,V)=\dim(U+V)-\dim V$.
- [Geodesic.lean](Geodesic.lean) proves both estimates of the join lemma. For $q(A,B,C)=\ell(\mathrm{im}\,B,\mathrm{im}\,A+\mathrm{im}\,C)$, the sum of $q$ and its dual is at most $[A,B,C]$. The dual contribution is computed as $\dim B(\ker A\cap\ker C)$. The bound on $\rho(\mathrm{im}\,B,\mathrm{im}\,A+\mathrm{im}\,C)$ adds $[0,A,B]+[0,C,B]$ to $[A,B,C]$.
- [Triangle.lean](Triangle.lean) identifies dependencies of the edge spaces $(x,-Ax,0),(0,y,-By),(-Cz,0,z)$ with $\ker(CBA-I)$. Their span has dimension $2m+\operatorname{rank}(CBA-I)$ for arbitrary endomorphisms in dimension $m$. `triangle_error` bounds the change after a common linear map and three replacements by the corresponding directed losses, with the map's kernel dimension charged only for a possible drop.
- [Transfer.lean](Transfer.lean) assumes $h(\varnothing)=0$ and subset labels $M_S$ with all rank distances within $\mu$ of $2h(S\cup T)-h(S)-h(T)$. For $U_i=\mathrm{im}(M_{\{i\}}-M_\varnothing)$ and nonempty $S$, `transfer` proves

$$
\left|\dim\sum_{i\in S}U_i-h(S)\right|\le (1+9(|S|-1))\mu.
$$

Starting from one singleton saves one join. For the paper's application, take $h=cr$ and label each subset by its closure. The flat distance formula is an input to that application.

[Penalty.lean](Penalty.lean) treats arbitrary subset labels on a finite ground set. For each ordered pair $S,T$ with $J=S\cup T$, sum the defects of the paths $(S,J,T),(\varnothing,S,J),(\varnothing,T,J)$ to form $\Delta$. Write $r'(S)=\dim\sum_{i\in S}U_i$.

- `origin_gap` bounds $|r'(S)-d(M_\varnothing,M_S)|$ by $\Delta$.
- `distance_gap` bounds $|d(M_S,M_T)+r'(S)+r'(T)-2r'(J)|$ by $5\Delta$. Both formulas become equalities with zero error when $\Delta=0$ (`tight_inverse`).
- `penalty` transfers any linear rank inequality valid for all subspace families in the target space to the origin distances with additive penalty $\Delta\sum_S|a_S|$, where $a_S$ are its coefficients.

## Limits of the verification

These are finite algebraic statements. The 2,183-vertex graph construction and distance formula, recovery of invertible edge labels, projection and scalar restriction arguments, passages to closed cones or limits, and decision reductions remain outside the formalization. In particular these files do not establish the larger graph's vertex count, its asymptotic error theorem, or the full exposed-face equivalence.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
