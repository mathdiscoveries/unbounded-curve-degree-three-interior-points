/-
Copyright (c) 2026 XTT. All rights reserved.
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/xttglobal/entropy-cone-not-semialgebraic, commit
78b0ad2397a771c737d32989f62084b8cfea70fd, file SPLP/PolynomialSturmFuel.lean.
Notice of modifications: changed module system, imports and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.RealElimination.PolynomialTailPatterns

@[expose] public section

/-! A fixed finite-depth remainder sequence for the parameter argument. -/
namespace SPLP.RealElimination
noncomputable section
open Polynomial
open scoped Classical

def sturmSeqFuel : ℕ → ℝ[X] → ℝ[X] → List ℝ[X]
  | 0, _, _ => []
  | n + 1, p, q => if p = 0 then [] else p :: sturmSeqFuel n q (-p % q)

@[simp] theorem sturmSeqFuel_zero (n : ℕ) (q : ℝ[X]) : sturmSeqFuel n 0 q = [] := by
  cases n <;> simp [sturmSeqFuel]

/-- The degree bound controls the whole sequence, including a zero or
constant divisor. No iteration until numerical convergence is required. -/
theorem sturmSeqFuel_eq (n : ℕ) (p q : ℝ[X])
    (hn : (if q = 0 then 1 else q.natDegree + 2) ≤ n) :
    sturmSeqFuel n p q = Sturm.sturmSeq p q := by
  induction n generalizing p q with
  | zero => split_ifs at hn <;> omega
  | succ n ih =>
    by_cases hp : p = 0
    · subst p
      simp
    by_cases hq : q = 0
    · subst q
      simp [sturmSeqFuel, hp]
    have hr : (if -p % q = 0 then 1 else (-p % q).natDegree + 2) ≤ n := by
      rw [ite_eq_right hq] at hn
      split_ifs with hz
      · omega
      · have hd : (-p % q).natDegree < q.natDegree :=
          natDegree_lt_natDegree hz (degree_mod_lt (-p) hq)
        omega
    rw [sturmSeqFuel, ite_eq_right hp, ih q (-p % q) hr]
    conv_rhs => rw [Sturm.sturmSeq, ite_eq_right hp]

theorem sturmSeqFuel_eq_of_degree_le {D : ℕ} (p q : ℝ[X]) (hq : q.natDegree ≤ D) :
    sturmSeqFuel (D + 2) p q = Sturm.sturmSeq p q := by
  apply sturmSeqFuel_eq
  split_ifs <;> omega

theorem tarskiQuery_eq_fuel {D : ℕ} (H Q : ℝ[X])
    (hD : (H.derivative * Q).natDegree ≤ D) :
    tarskiQuery H Q = (Sturm.seqVarR (sturmSeqFuel (D + 2) H (H.derivative * Q)) : ℚ) := by
  rw [sturmSeqFuel_eq_of_degree_le H _ hD, tarskiQuery_eq_remainder_variation]
  rfl

end
end SPLP.RealElimination
