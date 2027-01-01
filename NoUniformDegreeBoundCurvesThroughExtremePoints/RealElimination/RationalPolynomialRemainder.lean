/-
Copyright (c) 2026 XTT. All rights reserved.
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/xttglobal/entropy-cone-not-semialgebraic, commit
78b0ad2397a771c737d32989f62084b8cfea70fd, file SPLP/RationalPolynomialRemainder.lean.
Notice of modifications: changed module system, imports and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.RealElimination.RationalPolynomialSelection
public import NoUniformDegreeBoundCurvesThroughExtremePoints.RealElimination.PolynomialRemainderFuel

@[expose] public section

/-! Parameter closure of actual polynomial remainders, proved by finite
long division. No semialgebraic projection premise occurs. -/
namespace SPLP.RealElimination
noncomputable section
open Polynomial Set
open scoped Classical
variable {ι : Type*} {C : PolynomialSignDomain ι}
namespace RationalPolynomial
variable {p q : (ι → ℝ) → ℝ[X]}

theorem division_step (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => divisionStep (p x) (q x)) :=
  hp.sub (hq.mul ((C_poly hp.leadingCoeff).mul (hp.X_pow_degree_sub hq)))

theorem remainderFuel (n : ℕ) (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => monicRemainderFuel n (p x) (q x)) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    have hS := C.inter hp.nonzero_set (hq.degree_le_degree_set hp)
    have h := RationalPolynomial.ite
      {x | p x ≠ 0 ∧ (q x).natDegree ≤ (p x).natDegree}
      hS (ih (hp.division_step hq)) hp
    apply h.congr
    intro x
    by_cases hx : p x ≠ 0 ∧ (q x).natDegree ≤ (p x).natDegree
    · simp only [monicRemainderFuel, mem_ofPred_eq, ite_eq_left hx]
    · simp only [monicRemainderFuel, mem_ofPred_eq, ite_eq_right hx]

/-- Bounded piecewise-rational polynomial families are closed under the
literal field remainder operation, including zero and constant divisors. -/
theorem remainder (hp : RationalPolynomial C p) (hq : RationalPolynomial C q) :
    RationalPolynomial C (fun x => p x % q x) := by
  obtain ⟨D, hD⟩ := hp.bounded
  have hnorm : RationalPolynomial C (fun x => q x * Polynomial.C ((q x).leadingCoeff⁻¹)) :=
    hq.mul (C_poly hq.leadingCoeff.inv)
  have h := RationalPolynomial.ite {x | q x = 0} hq.zero_set hp
    (remainderFuel (D + 1) hp hnorm)
  apply h.congr
  intro x
  by_cases hx : q x = 0
  · simp [hx]
  · simpa only [mem_ofPred_eq, ite_eq_right hx] using
      (remainder_eq_normalized_fuel D (p x) (q x) (hD x)).symm

end RationalPolynomial
end
end SPLP.RealElimination
