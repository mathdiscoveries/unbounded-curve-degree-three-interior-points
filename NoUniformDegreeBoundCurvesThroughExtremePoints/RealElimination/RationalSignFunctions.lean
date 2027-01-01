/-
Copyright (c) 2026 XTT. All rights reserved.
Copyright (c) 2026 Tyler B. Hughes (adaptations).
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/xttglobal/entropy-cone-not-semialgebraic, commit
78b0ad2397a771c737d32989f62084b8cfea70fd, file SPLP/RationalSignFunctions.lean.
Notice of modifications: changed module system, imports and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.RealElimination.PiecewiseRational
public import Mathlib.Basic.Sign.Basic

@[expose] public section

/-! Every sign test on a finitely piecewise rational parameter function
is already a finite Boolean polynomial sign condition. -/
namespace SPLP.RealElimination
noncomputable section
open Set MvPolynomial
open scoped Classical
variable {ι : Type*} {C : PolynomialSignDomain ι} {f g : (ι → ℝ) → ℝ}

namespace PiecewiseRational

theorem zero_set (hf : PiecewiseRational C f) : C.holds {x | f x = 0} := by
  obtain ⟨I, hI, S, p, q, hS, coverS, hF⟩ := hf
  letI := hI
  have h := C.iUnion (fun i => S i ∩ {x | eval x (p i) = 0})
    (fun i => C.inter (hS i) (C.zero (p i)))
  have heq : {x | f x = 0} = ⋃ i, S i ∩ {x | eval x (p i) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := coverS x
      obtain ⟨hq, hfi⟩ := hF i x hi
      refine ⟨i, hi, ?_⟩
      simpa only [hfi, div_eq_zero_iff, or_false, hq] using hx
    · rintro ⟨i, hi, hp⟩
      rw [(hF i x hi).2, hp, zero_div]
  exact heq.symm ▸ h

theorem positive_set (hf : PiecewiseRational C f) : C.holds {x | 0 < f x} := by
  obtain ⟨I, hI, S, p, q, hS, coverS, hF⟩ := hf
  letI := hI
  have h := C.iUnion (fun i => S i ∩ {x | 0 < eval x (p i * q i)})
    (fun i => C.inter (hS i) (C.positive (p i * q i)))
  have heq : {x | 0 < f x} = ⋃ i, S i ∩ {x | 0 < eval x (p i * q i)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := coverS x
      refine ⟨i, hi, ?_⟩
      simpa only [(hF i x hi).2, eval_mul, div_pos_iff, mul_pos_iff] using hx
    · rintro ⟨i, hi, hp⟩
      simpa only [(hF i x hi).2, eval_mul, div_pos_iff, mul_pos_iff] using hp
  exact heq.symm ▸ h

theorem negative_set (hf : PiecewiseRational C f) : C.holds {x | f x < 0} := by
  simpa only [Left.neg_pos_iff] using hf.neg.positive_set

theorem sign_set (hf : PiecewiseRational C f) (s : SignType) :
    C.holds {x | SignType.sign (f x) = s} := by
  cases s with
  | zero => simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using hf.zero_set
  | pos => simpa only [SignType.pos_eq_one, sign_eq_one_iff] using hf.positive_set
  | neg => simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using hf.negative_set

/-- Arbitrary predicates on finitely many rational-function signs are
finite unions of simultaneous sign fibers. This is a proof, not an
enumeration of the sign patterns. -/
theorem sign_condition {κ : Type*} [Finite κ] (a : κ → (ι → ℝ) → ℝ)
    (ha : ∀ i, PiecewiseRational C (a i)) (Φ : (κ → SignType) → Prop) :
    C.holds {x | Φ (fun i => SignType.sign (a i x))} := by
  classical
  let A : (κ → SignType) → Set (ι → ℝ) :=
    fun s => if Φ s then ⋂ i, {x | SignType.sign (a i x) = s i} else ∅
  have hA : ∀ s, C.holds (A s) := by
    intro s
    dsimp [A]
    split_ifs
    · exact C.iInter _ (fun i => (ha i).sign_set (s i))
    · exact C.empty
  have heq : {x | Φ (fun i => SignType.sign (a i x))} = ⋃ s, A s := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      refine ⟨fun i => SignType.sign (a i x), ?_⟩
      simp [A, hx]
    · rintro ⟨s, hs⟩
      by_cases hΦ : Φ s
      · have hsign : ∀ i, SignType.sign (a i x) = s i := by simpa [A, hΦ] using hs
        rwa [funext hsign]
      · simp [A, hΦ] at hs
  exact heq.symm ▸ C.iUnion A hA

end PiecewiseRational
end
end SPLP.RealElimination
