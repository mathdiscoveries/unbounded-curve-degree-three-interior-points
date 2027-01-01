/-
Copyright (c) 2026 XTT. All rights reserved.
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/xttglobal/entropy-cone-not-semialgebraic, commit
78b0ad2397a771c737d32989f62084b8cfea70fd, file SPLP/PolynomialTarskiComputation.lean.
Notice of modifications: changed module system, imports and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.RealElimination.PolynomialTarskiQueries
public import NoUniformDegreeBoundCurvesThroughExtremePoints.RealElimination.SturmTheorem

@[expose] public section

/-! Bridge from literal root-sign queries to the signed remainder algorithm.
The parameter-semialgebraicity of that algorithm is a separate obligation. -/
namespace SPLP.RealElimination
noncomputable section
open Polynomial
open scoped Classical

theorem rationalSign_eq_sturm (x : ℝ) : rationalSign x = (Sturm.sgn x : ℚ) := by
  change (SignType.sign x : ℚ) = (Sturm.sgn x : ℚ)
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sign_apply, Sturm.sgn, h, not_lt_of_ge h.le, ne_of_lt h]
  · simp [Sturm.sgn]
  · simp [sign_apply, Sturm.sgn, h]

/-- Literal sum over `H.roots.toFinset` (the distinct real roots of `H` when `H ≠ 0`,
and the empty finset with sum `0` when `H = 0`) equals a computation using only
polynomial arithmetic, zero tests, degrees and leading-coefficient signs. -/
theorem tarskiQuery_eq_remainder_variation (H Q : ℝ[X]) :
    tarskiQuery H Q = (Sturm.seqVarRSturm H (H.derivative * Q) : ℚ) := by
  rw [← Sturm.sturm_tarski_R]
  simp only [tarskiQuery, Sturm.tarskiQuery_R, Int.cast_sum, rationalSign_eq_sturm]

end
end SPLP.RealElimination
