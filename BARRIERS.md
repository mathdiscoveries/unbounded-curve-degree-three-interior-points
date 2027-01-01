# Status

All nine theorems listed in `comparator.json` are proved in the library, without an unproved hypothesis from the
literature. The library has no `sorry` and no `native_decide`, and the only axioms are `propext`, `Classical.choice`
and `Quot.sound`. No barrier remains.

| Theorem | File |
|---|---|
| `mem_hull_iff` | `Hull.lean` |
| `markedDisk_of_interior_le_two` | `Main.lean`, from `TwoInterior.lean` and `AtMostTwo.lean` |
| `definable_family_obstruction` | `Main.lean`, from `Obstruction.lean` |
| `polynomial_obstruction` | `Main.lean`, from `Obstruction.lean`, `Curves.lean` and `Semialgebraic.lean` |
| `no_universal_zeroSet` | `Main.lean` |
| `degreeBound_eq` | `Main.lean` |
| `large_minimal_degree_failures` | `Main.lean`, from `MinimalFailures.lean` |
| `large_minimally_uninscribable` | `Main.lean`, from `MinimalFailures.lean` |
| `three_interior_obstructions` | `Main.lean` |

Results that Mathlib does not have, and how the library proves them:

- **Cell decomposition, uniform finiteness and definable choice in o-minimal expansions of the ordered real field, and
  the monotonicity theorem in densely ordered o-minimal structures.** Proved, in the files of the folder `OMinimal`,
  which are copied from the library PaperLib of `formal-papers` (see `README.md`).
- **The Tarski-Seidenberg theorem.** Proved, in the files of the folder `RealElimination`, which are copied from
  `entropy-cone-not-semialgebraic`. `Semialgebraic.lean` derives from it that the semialgebraic sets form an o-minimal
  expansion of the ordered real field.
- **Theorem 1.2 of Dobbins and Lee.** Proved by another argument, which uses numbers whose order is prescribed without
  and with a shift by one unit (`TwoInterior.lean`).

Not formalized: that a definable plane set has empty interior exactly if its dimension is at most one. The theorems
assume empty interior.
