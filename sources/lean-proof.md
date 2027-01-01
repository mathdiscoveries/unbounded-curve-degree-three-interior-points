# The Lean proof beside the written proof

The section and lemma numbers are those of `proof.md`. All of the project's own declarations are in the
namespace `NoUniformDegreeBoundCurvesThroughExtremePoints` (with nested sub-namespaces such as `Config`,
`Table`, and `IsOMinimalRealFieldExpansion`), while the copied files in `OMinimal` use `Real.OMinimalStructure`,
`FirstOrder.Language`, `Set` and `OrderIso`, and those in `RealElimination` use `SPLP.RealElimination` and
`SPLP.RealElimination.Sturm`. The files named below are in the folder
`NoUniformDegreeBoundCurvesThroughExtremePoints`.
The three interior points are called centers, as in `proof.md`. In Lean they have the numbers `0`, `1`, `2` for
`A`, `B`, `C`, and the edges of the two circuits have the same numbers as colors.

## Main differences

1. **The tools from o-minimality are proved.** Uniform finiteness of definable fibers, definable choice and the
   monotonicity theorem come from copied Lean code, which proves cell decomposition on the way. The proofs here
   use these three results, with facts on finite unions of intervals, and not the cells themselves. For fixed parameters, the number of pairwise disjoint closed intervals `[a_i, b_i]` with `a_i < b_i` and
   `b_i < a_{i+1}` on which the endpoint truth vectors of finitely many definable conditions differ is at most the
   number of distinct change points.
2. **Explicit places in place of generic choices.** The centers have the heights `1`, `2` and `2^(2L+4)`, not
   `1`, `2`, `3`. The factor of row `ρ` is `2 - 1/(ρ+1)`. Inside a cluster the nominal places are integers, and
   those at the two ends of an edge have different parity. The difference of two levels along an edge is that of the
   nominal places, or that plus an even integer (`lev_sub`). So the points of two tied clusters always have
   different levels (`lev_ne`). Clusters of different rows are not tied, and the further points are tied to no other point.
3. **Vertical translation in place of the homothety (9).** The one moved cluster of each circuit and row is
   translated vertically. A horizontal adjustment in `Table.shift` compensates the vertical lift at the incoming center, so only the
   outgoing level gains the prescribed jump. One parameter
   `t` drives the perturbation: the size of the clusters is of order `t`, the vertical shifts too, and the third
   center moves to the right by `t²`.
4. **The infinite array becomes a limit along an ultrafilter** in the proof of Lemma 4, and Higman's lemma is
   taken from Mathlib.
5. **No forests in Lemma 9.** A restriction with fewer marks than a circuit has vertices misses a vertex of each
   circuit in each row. Cutting the circuits there gives explicit new places without vertical shifts.
6. **Theorem 1.2 of Dobbins and Lee is proved**, not assumed, by another argument than theirs. It is described at
   the end.

## The beginning and Section 1

| Written proof | Lean |
|---|---|
| Extreme points are determined by the signs | `mem_hull_iff` in `Hull.lean`. The proof uses triangles in place of hull edges: a label is interior exactly if it lies inside a triangle of three other labels (`mem_hull_iff_not_insideTriangle`). |
| An extreme label stays extreme in a restriction | `SimpleOrderType.mem_hull_sub` in `MinimalFailures.lean`. |
| Lemma 1, equation (1) and the order of slopes | `slopeAt_sub` in `Slopes.lean` is equation (1), solved for the difference of the slopes and written with the determinants `[D,P,E]` and `[D,Q,E]` in place of the transverse coordinates, for `P` and `Q` off the line `DE`. `slopeAt_lt_iff` is the order of the slopes. The slope is defined by `slopeAt` as a quotient of a scalar product and a determinant. |
| Lemma 1, pairs of slopes have empty interior | `interior_slopes_eq_empty` for one set. The definability of the family of pairs, with the positions of the centers as parameters, is proved inside `exists_slope_list`. |
| Cell decomposition | Replaced by `exists_ncard_le` (uniform finiteness), `exists_choice` and `exists_monotone_pieces` in `DefinableSets.lean`, all for `IsOMinimalRealFieldExpansion`. They are derived from the copied files in `OMinimal`, where `CellDecomposition.lean` has cell decomposition (`exists_cellPartition_zero`) and the uniform bound for fibers. |
| Lemma 2 | `hasMonotoneList` in `MonotoneLists.lean`. `finite_vertical`, `exists_graph_cover` and `hasMonotoneList_graph` are its steps: finitely many vertical lines, finitely many graphs for the rest, and pieces of a graph between its finitely many exceptional points. |
| Lemmas 1 and 2 together | `exists_slope_list`. |

## Section 2

| Written proof | Lean |
|---|---|
| Base positions and ties, (2) | `Table.expo`, `Table.base` and `base_tie_iff` in `Samples.lean`. The parameter of a vertex `(i, j)` is `2^(i + (2L+4) j)` in place of `2^i 3^j`. |
| The slopes (3) of the base positions | Replaced. The order of slopes in any realization is computed from signs in `ClusterSlopes.lean`. |
| Lemma 3, the circuits and the table (4) | `Circuits.lean`: `Place` lists the vertices and colors of the first circuit, `coord` and `color` give both circuits. `coord_succ` says that consecutive vertices are joined by an edge of the given color. For `L ≥ 1`, `color_succ` says that consecutive colors differ, `coord_inj` that the circuits have only two vertices in common, and `coord_edge` that there are no other edges. |
| Lemma 3, the girth | Not needed. The proof of Lemma 9 uses each of the two circuits and not the shortest one. |
| Lemma 3, the centers are strictly inside | `inl_notMem_hull` in `ClusterType.lean`, for the points after the perturbation, and `hull_config` in `SampleType.lean`. |

## Section 3

| Written proof | Lean |
|---|---|
| Letters and words | `run` applies the functions of one turn, and `runWord` in `Rounds.lean` a word of turns. |
| Higman's lemma for finite alphabets | `wellQuasiOrdered_sublist` in `Words.lean`, from Mathlib. |
| Lemma 4 | `exists_two_starts` in `Words.lean`. `exists_two_starts_of_rows` is the version for infinitely many rows. |
| The truth values of (6) and the number `J` | `exists_alternation_bound` in `MonotoneLists.lean` and, for the conditions (6), `exists_rounds` in `Rounds.lean`. |
| The numbers of rounds, columns and offsets, (7) and (8) | `exists_block_size` in `Rounds.lean`. Every row has `4N` columns, whatever its size `m`. Lean uses half-column units. For `0 ≤ j ≤ 4m - 2`, index `j` represents the written column `j/2`. The rest of the `4N` columns are extra. In Lean units a turn of the first circuit advances by `2` and a turn of the second by `2m - 1`. |

## Section 4

| Written proof | Lean |
|---|---|
| Any number of blocks and further points | `Table` and `Table.config` in `Samples.lean`. The further points lie on the parabola to the right of all clusters. |
| The homotheties (9) | Replaced by `Table.lift`, the vertical shift of the cluster at place `1` of a circuit. |
| Lemma 5, the type is simple | `eventually_sign_side`, `eventually_sign_view`, `eventually_sign_centers` and `sign_three_centers` in `Perturbation.lean` compute the signs of the four kinds of triples for small `t > 0`. `Valid.exists_good` in `ClusterType.lean` gives one `t` for all triples. |
| Lemma 5, all points other than the centers are extreme and the centers are not | `hull_config`, from `hull_eq_range`. Each point other than a center is extreme because, for small `t > 0`, all other points lie strictly above a line through it (`eventually_above`, `inr_mem_hull`). |
| Lemma 5, part 1 | `slope_lt_same` in `ClusterSlopes.lean`, for every realization. |
| Lemma 5, part 2 and (10) | `lev_sub` in `Samples.lean` gives the difference of the levels along an edge, `nominal_step` in `SampleSlopes.lean` the comparison with the advance, and `slope_lt_tie` the order of the slopes in every realization. |

## Section 5

| Written proof | Lean |
|---|---|
| Lemma 6 | Inside `exists_block_size`. One choice of parameters for each vertex of each circuit is part of its hypothesis, and `exists_block` in `SampleSlopes.lean` gets it from `exists_slope_list`. The common offsets of a row come from the pigeonhole principle. |
| Lemma 7, (11) | `Measured.run_bounds` in `Rounds.lean`. |
| Lemma 7, (12) and the two comparisons | The steps `hlower` and `hupper` in the proof of `exists_block_size`. |
| Lemma 8 | `exists_block_size` without geometry, and `exists_block` for the points of the example. |

## Section 6

| Written proof | Lean |
|---|---|
| Lemma 9 | `markedDisk_small` in `SampleType.lean`, for fewer extreme points than the length `4L + 8` of a circuit. `exists_missing` finds the missing vertices, `cut` gives the new places, and `markedDisk_restrict_of_shift` in `ClusterType.lean` shows that the signs are the prescribed ones. |
| The forest and the merged orders | Replaced by the cuts. |
| The projective map `Φ` | `diskMap` in `ParabolaDisk.lean`, with `orientDet_diskMap` for the determinants and `markedDisk_of_parabola` for the conclusion. |

## Section 7

| Written proof | Lean |
|---|---|
| The constants `ε` and `H`, exact numbers of points | `exists_orderTypes_of_family` in `Obstruction.lean`. Each proof uses `ε` equal to the reciprocal of twice its own block size. Lean takes its threshold `H` to be the size of one Lean block, and the written proof takes twice the written block size, `H = 2H_0`. |
| The Tarski-Seidenberg theorem | `signRepresentation_project` in the copied folder `RealElimination`, and `hasSignRepresentation_of_definable` in `Semialgebraic.lean` for all first-order formulas. |
| Semialgebraic sets are an o-minimal structure | `semialgebraic_isOMinimal`. |
| Curves of degree at most `d` as one family | `exists_curve_family` in `Curves.lean`. |
| A nonzero polynomial has a zero set with empty interior | `interior_zeroSet`, from Mathlib's theorem that a polynomial vanishing on a product of infinite sets is zero. |
| Theorem 1.2 of Dobbins and Lee | `markedDisk_of_interior_le_two`; see below. |
| `d_k ≥ 2` | `two_le_degreeBound` in `Examples.lean`, by a triangle. |
| `d_k = 2` for `k ≤ 2` and `d_k = ∞` for `k ≥ 3` | `degreeBound_eq`. |
| No single algebraic curve for `k ≥ 3` | `no_universal_zeroSet`. |
| Minimal failures | `exists_minimalFailure` in `MinimalFailures.lean`. It requires that the condition is inherited under marked embeddings, including removal of marks, and that it holds for every hull-marked type with at most two interior points. Starting with a type with three interior points that fails the condition and whose restrictions with at most `r` marks satisfy it, it yields a minimal failure with three interior points and more than `r` hull vertices. `large_minimal_degree_failures` and `large_minimally_uninscribable` apply it to the two conditions. |
| Fewer extreme points on the circle, as allowed by Dobbins and Lee | `hereditary_markedDisk` in `MinimalFailures.lean`. `IsMinimalFailure` asks for all surviving marks on the circle, and the condition for fewer marks follows. |

## Theorem 1.2 of Dobbins and Lee

Dobbins and Lee describe an order type with two interior points by a pair of functions and build a realization on
a circle by induction. The Lean proof is different.

Let `D` and `E` be the two interior points. The sign conditions say that the extreme points on one side of the
line `DE` are seen in the same order from `D` and from `E` (`same_order`), and that one implication holds between
the orders on the two sides. Put `D = (0, 1)`, `E = (0, 2)` and the extreme points at `(2^p, 4^p)` on one side and
`(-2^(-q), 4^(-q))` on the other. Then the view from `D` compares `p` with `q`, and the view from `E` compares `p`
with `q + 1`. So numbers are needed whose order is prescribed without and with a shift by one unit.
`exists_unit_shift` in `TwoInterior.lean` finds them by induction along a finite linear order. The remaining
signs, those of triples of extreme points, are determined because no extreme point lies in a triangle of other
points (`sign_eq_majority`, `outside_of_mem_hull`). This gives `markedDisk_of_twoCenters`.

For fewer interior points and at least three labels, points are added inside a triangle, off all lines through two
points of the configuration (`exists_add_interior` in `AtMostTwo.lean`). With at most two labels the points are
placed on the parabola directly.
