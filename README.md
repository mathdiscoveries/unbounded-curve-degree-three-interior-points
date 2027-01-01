# Unbounded curve degree with three interior points

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

The extreme points of a finite set of points in the plane are the vertices of its convex hull. Michael Gene
Dobbins and Seunghun Lee asked whether every order type with at most `k` interior points can be realized with its
extreme points on an algebraic curve of some bounded degree `d_k`. They also asked whether only finitely many
order types with exactly three interior points are minimally uninscribable. This package proves in Lean 4 that
both answers are no: `d_k` is infinite for every `k ≥ 3`, and minimally uninscribable order types with exactly
three interior points can be arbitrarily large.

The written result is on its
[companion page](https://mathdiscoveries.org/results/unbounded-curve-degree-three-interior-points).

## Setting

- A *simple realizable planar order type* is a finite set of labels with a sign for every ordered triple. The signs
  are those of `det(P_j - P_i, P_k - P_i)` for some distinct points `P_i` in the plane, no three on a line. A
  *realization* is any configuration of distinct points with these signs.
- A label is *extreme* if its point is a vertex of the convex hull. This does not depend on the realization
  (`mem_hull_iff`). The other labels are *interior*. The extreme labels are marked.
- A *restriction* keeps a set of labels with their signs and with the marks of the original extreme labels. A label
  that becomes extreme in a restriction gets no mark.
- The *marked disk condition* asks for a realization in a closed disk of positive radius with all marked points on
  the boundary circle. The *degree-`d` condition* asks for a realization with all marked points on the zero set of
  one nonzero real polynomial in two variables of total degree at most `d`.
- A *minimal failure* of a condition fails it, while every restriction to a proper subset of the labels satisfies
  it. For the disk this is called *minimally uninscribable*.
- `d_k` is the least `d` such that all order types with at most `k` interior points satisfy the degree-`d`
  condition, and `∞` if there is none. The realization and the polynomial may depend on the order type.
- An *o-minimal expansion of the ordered real field* is a first-order structure on `ℝ` in which addition,
  multiplication and the order are definable and every definable subset of `ℝ` is a finite union of intervals and
  points. Real parameters are allowed.

## What is proved

The library proves all nine theorems listed in `comparator.json`. It uses no `sorry`, no `native_decide` and no
unproved hypothesis from the literature, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.
The names are in the namespace `NoUniformDegreeBoundCurvesThroughExtremePoints`. "Order type" means simple
realizable planar order type.

1. `mem_hull_iff`. Any one realization decides which labels are extreme.
2. `markedDisk_of_interior_le_two`. Every order type with at most two interior points has a realization in a closed
   disk with all extreme points on the boundary circle. This is Theorem 1.2 of Dobbins and Lee, with another proof.
3. `definable_family_obstruction`. Fix an o-minimal expansion of the ordered real field, an integer `r ≥ 1` and a
   definable family of plane sets `S_a`, `a ∈ T`, each with empty interior. There are `ε > 0` and an integer
   `H > 0` such that for every `h ≥ H` some order type has exactly `h` extreme and three interior points with two
   properties. In every realization each `S_a` contains at most `(1 - ε)h` of the extreme points. Every restriction
   that keeps at most `r` of the original extreme points satisfies the marked disk condition.
4. `polynomial_obstruction`. For `r ≥ 1` and `d ≥ 2` the same holds for the zero sets of all nonzero real polynomials
   of total degree at most `d`, with `ε` and `H` depending only on `r` and `d`.
5. `no_universal_zeroSet`. For every nonzero polynomial `f` there is an order type with exactly three interior points
   such that in every realization some extreme point is not on the zero set of `f`.
6. `degreeBound_eq`. `d_k = 2` for `k ≤ 2` and `d_k = ∞` for every `k ≥ 3`. The values for `k ≤ 2` and the bound
   `d_k ≥ 3` for `k ≥ 3` are due to Dobbins and Lee.
7. `large_minimal_degree_failures`. For every `d ≥ 2` and every `n` some order type with at least `n` extreme and
   exactly three interior points is a minimal failure of the degree-`d` condition.
8. `large_minimally_uninscribable`. For every `n` some order type with at least `n` extreme and exactly three interior
   points is minimally uninscribable.
9. `three_interior_obstructions`. The statements 3, 4, 6, 7 and 8 together.

Items 5, 6 and 8 answer Questions 1.5, 1.6 and 4.3 of Dobbins and Lee negatively, the first two for `k ≥ 3`. No
explicit value of `ε` or `H` is given. The minimal failures in 7 and 8 are found separately and may be different
order types.

## How the claims are counted

The nine compared theorems and the rows of `NoUniformDegreeBoundCurvesThroughExtremePoints/fidelity.json` are different
counts. That file has 11 rows, each comparing one claim in words with the Lean theorem that states it. Two theorems
state two of these claims each, so there are more rows than theorems.

- Ten rows, `C1` to `C10`, are claims of this finding. They have `counts_as_lean: true`.
- One row, `S1`, is Theorem 1.2 of Dobbins and Lee, item 2 above. It is proved here, but it is an earlier result and
  no claim of this finding, so it has `counts_as_lean: false`.

All 11 rows are graded `exact`. In `NoUniformDegreeBoundCurvesThroughExtremePoints/receipt.json` the fields
`total_claims`, `exact_lean_claims` and `lean_coverage_pct` count every row, whatever its `counts_as_lean`: 11 of 11, or
100 percent. For the claims of this finding alone the count is 10 of 10.

## Layout

- `Challenge.lean`: the definitions and the nine statements, with placeholders for the proofs.
- `Solution.lean`: imports the library, which has the same statements with proofs.
- `NoUniformDegreeBoundCurvesThroughExtremePoints/`: the library. `Defs.lean` has the definitions, `Hull.lean` the
  proof of `mem_hull_iff`, `Main.lean` the other eight theorems, `Sanity.lean` the witnesses and tests, and
  `Verify.lean` prints the axioms of the declarations listed in it.
- `sources/`: the written statement (`target.md`), the written proof (`proof.md`), a comparison of the Lean proof
  with the written one (`lean-proof.md`) and notes on earlier work.

To build with Lean and Mathlib `v4.35.0`:

    lake exe cache get
    lake build Solution NoUniformDegreeBoundCurvesThroughExtremePoints.Verify

## Copied code

Two folders of the library are copied from other projects under the Apache License 2.0. Unused parts were left
out, and the imports, the module headers and some proof steps were changed for Lean and Mathlib `v4.35.0`. The
header of each file names its original.

- `OMinimal/` (15 files), from [formal-papers](https://github.com/google-deepmind/formal-papers) by Google DeepMind,
  commit `829bf655c57354b315b04986a4be2a6d4e7388a4`, library PaperLib. It has cell decomposition, uniform
  finiteness and definable choice in o-minimal expansions of the ordered real field, and the monotonicity theorem in
  densely ordered o-minimal structures.
- `RealElimination/` (26 files), from
  [entropy-cone-not-semialgebraic](https://github.com/xttglobal/entropy-cone-not-semialgebraic) by Julius Chandler
  (XTT), commit `78b0ad2397a771c737d32989f62084b8cfea70fd`, folder `SPLP`. It has the Tarski-Seidenberg theorem. The
  six files whose names begin with `Sturm` are in that project a modified port of
  [real_closed_field](https://github.com/artie2000/real_closed_field), commit
  `dd7b36ea30300a100ed9a44b6fdcd85b0830276b`, by Alain Chavarri Villarello, Pedro Saccomani, Sarah Pereira and Tomaz
  Mascarenhas.

## Earlier work

- Michael Gene Dobbins and Seunghun Lee, *Inscribable order types*, arXiv:2206.01253, ask the questions answered
  here and prove Theorem 1.2, that every simple order type with at most two interior points is inscribable. The
  written proof uses this theorem, and the library proves it by another argument. They also construct infinitely many
  minimally uninscribable order types, with a growing number of interior points.
- Alexander Pilz, Emo Welzl and Manuel Wettstein, *From Crossing-Free Graphs on Wheel Sets to Embracing Simplices and
  Polytopes with Few Vertices*, arXiv:1812.01595, place the extreme points on a circle in the case of one interior
  point.
- Michel Coste, *An Introduction to O-minimal Geometry*, arXiv:2611.32426, has the theorems on o-minimal structures
  used here. They go back to Pillay and Steinhorn, to Knight, Pillay and Steinhorn, and to the book of van den
  Dries.

Released under the Apache License 2.0.

## Prior Work and Antecedents

- **Michael Gene Dobbins and Seunghun Lee**, *"Inscribable order types"* (`https://arxiv.org/abs/2206.01253`) (`arXiv:2206.01253v2`) — Theorem 1.2 (every simple order type with at most 2 interior points is inscribable) is markedDisk_of_interior_le_two. The written proof, sources/proof.md, uses it in its last section, for the upper bound d_k <= 2 for k <= 2 and, in the arguments for minimal failures of the degree-d condition and of the marked disk condition, to rule out fewer than three interior points. Lean does not assume it and proves it by another argument than the paper. The paper also gives d_k = 2 for k <= 2 and d_k >= 3 for k >= 3, which degreeBound_eq contains. It asks Questions 1.5, 1.6 and 4.3. no_universal_zeroSet, degreeBound_eq and large_minimally_uninscribable answer them negatively, the first two for k >= 3.
- **Alexander Pilz, Emo Welzl, and Manuel Wettstein**, *"From Crossing-Free Graphs on Wheel Sets to Embracing Simplices and Polytopes with Few Vertices"* (`https://arxiv.org/abs/1812.01595`) (`arXiv:1812.01595v2`) — The proof of Theorem 1 realizes each order type with one interior point with its extreme points on a circle around the interior point. The inscription on a circle is the case of one interior point of markedDisk_of_interior_le_two, which Lean proves by another argument.
- **Michel Coste**, *"An Introduction to O-minimal Geometry"* (`https://arxiv.org/abs/2611.32426`) — States the monotonicity theorem (2.1), uniform finiteness (2.9), cell decomposition (2.10) and definable choice (3.1). The written proof uses cell decomposition for the monotone lists and for the bound on the number of changes. Lean has the other three in the folder OMinimal, the monotonicity theorem as exists_isContinuousMonotonicityPartition_of_definableFun. The proof uses these consequences for o-minimal expansions of the ordered real field: exists_monotone_pieces (off a finite set a definable function of one variable is continuous, and near each point outside that set it is nondecreasing or nonincreasing), exists_ncard_le (if all fibers of a definable family of subsets of the line are finite, their sizes are uniformly bounded) and exists_choice (a definable choice of a real number in each nonempty fiber of such a family). Section 1.2 describes the semialgebraic sets.
- **Thomas Scanlon** (2024), *"Cell decomposition"* (`https://wp.math.berkeley.edu/model-theory/2024/10/30/cell-decomposition/`) — A page of the Berkeley Model Theory Seminar of October 30, 2024. The written proof links to it for the cell decomposition theorem, which Lean has for o-minimal expansions of the ordered real field as exists_cellPartition_zero in the folder OMinimal.
- **Lou van den Dries** (1998), *"Tame topology and o-minimal structures"* (`https://zbmath.org/0953.03045`) — Source for cell decomposition. As quoted in Coste, Theorem 2.10. The book was not read. The copied file Structure.lean takes its definition of an o-minimal structure from it.
- **Anand Pillay and Charles Steinhorn** (1986), *"Definable sets in ordered structures. I"* (`https://doi.org/10.1090/S0002-9947-1986-0833697-X`) — One of the two papers that Coste names as the origin of his treatment of monotonicity, here for the monotonicity theorem, as quoted in Coste, Theorem 2.1. The paper was not read. The copied file MonotonicityGlobal.lean proves the theorem.
- **Julia F. Knight, Anand Pillay, and Charles Steinhorn** (1986), *"Definable sets in ordered structures. II"* (`https://doi.org/10.1090/S0002-9947-1986-0833698-1`) — The other paper that Coste names as the origin of his treatment of monotonicity, here for the monotonicity theorem and cell decomposition, as quoted in Coste, Theorem 2.1 and as quoted in Coste, Theorem 2.10. The paper was not read. The copied files MonotonicityGlobal.lean and CellDecomposition.lean prove the two theorems, the second for expansions of the real field.
- **Benjamin Bakker, Yohan Brunebarbe, Bruno Klingler, Amador Martin-Pizarro, and Olivier de Gaay Fortman** (2019), *"o-Minimal structures in Algebraic Geometry"* (`https://www.math.ens.psl.eu/~odegaay/Freiburg.pdf`) — Notes by Olivier de Gaay Fortman of a summer school in Freiburg in 2019. Theorem 1.16, from the introductory talk by Amador Martin-Pizarro, is the Tarski-Seidenberg theorem in the form that the written proof uses. Lean proves it as hasSignRepresentation_of_definable and semialgebraic_isOMinimal.
- **Jacek Bochnak, Michel Coste, and Marie-Françoise Roy** (1998), *"Real Algebraic Geometry"* (`https://zbmath.org/0912.14023`) — A standard reference for semialgebraic sets. The book was not read.
- **Graham Higman** (1952), *"Ordering by divisibility in abstract algebras"* (`https://doi.org/10.1112/plms/s3-2.1.326`) — The original source of Higman's lemma on words, as quoted in Powell, Theorem 1. The paper was not read. The lemma for finite alphabets is wellQuasiOrdered_sublist. The written proof proves it, and Lean takes it from Mathlib.
- **Thomas Powell**, *"Applying Gödel's Dialectica Interpretation to Obtain a Constructive Proof of Higman's Lemma"* (`https://arxiv.org/abs/1210.3117`) (`arXiv:1210.3117`) — Theorem 1 states Higman's lemma, which exists_two_starts uses for finite alphabets. The written proof proves that case, and Lean takes it from Mathlib as wellQuasiOrdered_sublist. The constructive proof of this paper is not used.
- **Google DeepMind**, *"formal-papers (PaperLib)"* ((external online repository)) — Lean code under the Apache License 2.0. The 15 files in the folder OMinimal are copied from its library PaperLib, with unused parts left out and changed imports, headers and proof steps. They prove cell decomposition, uniform finiteness and definable choice in o-minimal expansions of the ordered real field, and the monotonicity theorem in densely ordered o-minimal structures.
- **Julius Chandler**, *"entropy-cone-not-semialgebraic"* ((external online repository)) — Lean code under the Apache License 2.0, copyright XTT. The 26 files in the folder RealElimination are copied from it, with unused parts left out and changed imports and proof steps. They prove the Tarski-Seidenberg theorem. Six of them are its modified port of real_closed_field.
- **Alain Chavarri Villarello, Pedro Saccomani, Sarah Pereira, and Tomaz Mascarenhas**, *"real_closed_field"* ((external online repository)) — Lean code under the Apache License 2.0. The origin of the six files on Sturm's theorem in the folder RealElimination, whose names begin with Sturm. They were copied through entropy-cone-not-semialgebraic.
- **Tyler B. Hughes** (2026), *"Dobbins-Lee Q4.5: 12-pt 3-interior non-realizable order type"* (https://doi.org/10.5281/zenodo.24692257) — The abstract describes a simple order type with three interior points and no realization. The present theorems concern realizable order types.
- **Jürgen Bokowski and Bernd Sturmfels** (1989), *"An infinite family of minor-minimal nonrealizable 3-chirotopes"* (`https://doi.org/10.1007/BF01160956`) — Not read. Known from its review zbMATH 0645.05027. The minimal obstructions there are to realizability itself. Those of the present result are realizable.
- **Stefan Felsner and Manfred Scheucher**, *"Arrangements of Pseudocircles: On Circularizability"* (`https://arxiv.org/abs/1712.02149`) (`arXiv:1712.02149`) — Which small arrangements of pseudocircles can be drawn with circles. It does not treat order types with interior points.
- **Joseph Doolittle, Jean-Philippe Labbé, Carsten E. M. C. Lange, Rainer Sinn, Jonathan Spreer, and Günter M. Ziegler**, *"Combinatorial Inscribability Obstructions for Higher-Dimensional Polytopes"* (`https://arxiv.org/abs/1910.05241`) (`arXiv:1910.05241`) — Obstructions to inscribed realizations of polytopes of dimension four and higher. It does not treat planar order types.
- **Hao Chen and Arnau Padrol**, *"Scribability Problems for Polytopes"* (`https://arxiv.org/abs/1508.03537`) (`arXiv:1508.03537`) — Polytopes whose faces are tangent to a sphere or cut it. It does not treat planar order types.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
