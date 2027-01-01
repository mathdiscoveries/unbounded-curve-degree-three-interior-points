/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.ClusterType
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Slopes

/-!
# The order of slopes in an arbitrary realization

In every realization of the order type of a configuration of clusters, the slopes of the lines from a center to
the other points are ordered as the data say: points on the same side of the axis by their cluster and their
place in it, and two tied points on different sides by their levels.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

namespace Config

variable {I : Type} [Finite I] {𝒞 : Config I} {t : ℝ} {h𝒞 : 𝒞.Valid} {ht : 𝒞.Good t}
  {P : Fin 3 ⊕ I → Plane}

/-- The sign of a point other than the centers, seen from a center together with the partner of this center. -/
theorem sign_partner (hP : Realizes (orderType h𝒞 ht).sign P) (D : Fin 3) (i : I) :
    SignType.sign (orientDet (P (Sum.inl D)) (P (Sum.inr i)) (P (Sum.inl (partner D)))) =
      (if D = 0 then 1 else -1) * SignType.sign (𝒞.base i) := by
  have h2 : ∀ D D' : Fin 3, D < D' → SignType.sign (orientDet (P (Sum.inl D)) (P (Sum.inl D'))
      (P (Sum.inr i))) = -SignType.sign (𝒞.base i) := fun D D' h => by
    rw [hP.2]; exact ht.two D D' h i
  have hD : D = 0 ∨ D = 1 ∨ D = 2 := (by decide : ∀ D : Fin 3, D = 0 ∨ D = 1 ∨ D = 2) D
  rcases hD with rfl | rfl | rfl
  · have := h2 0 1 (by decide)
    rw [show partner 0 = 1 from rfl, orientDet_swap, Left.sign_neg, this]
    generalize SignType.sign (𝒞.base i) = s
    revert s; decide
  · have := h2 0 1 (by decide)
    rw [show partner 1 = 0 from rfl, ← orientDet_rotate, ← orientDet_rotate, orientDet_rotate,
      ← orientDet_rotate, ← orientDet_rotate, orientDet_rotate, this]
    generalize SignType.sign (𝒞.base i) = s
    revert s; decide
  · have := h2 1 2 (by decide)
    rw [show partner 2 = 1 from rfl, ← orientDet_rotate, ← orientDet_rotate, orientDet_rotate,
      ← orientDet_rotate, this]
    generalize SignType.sign (𝒞.base i) = s
    revert s; decide

theorem partner_ne_zero (hP : Realizes (orderType h𝒞 ht).sign P) (D : Fin 3) (i : I) :
    orientDet (P (Sum.inl D)) (P (Sum.inr i)) (P (Sum.inl (partner D))) ≠ 0 := by
  rw [← sign_ne_zero, sign_partner hP]
  refine mul_ne_zero (by split_ifs <;> decide) (sign_ne_zero.2 (h𝒞.base_ne i))

/-- The order of two slopes at a center, in terms of the data. -/
theorem slope_lt_iff (hP : Realizes (orderType h𝒞 ht).sign P) (D : Fin 3) {i j : I} (hij : i ≠ j) :
    centerSlope (fun D => P (Sum.inl D)) D (P (Sum.inr i)) <
      centerSlope (fun D => P (Sum.inl D)) D (P (Sum.inr j)) ↔
    𝒞.view D i j * (SignType.sign (𝒞.base i) * SignType.sign (𝒞.base j)) = 1 := by
  unfold centerSlope
  rw [slopeAt_lt_iff (partner_ne_zero hP D i) (partner_ne_zero hP D j), ← sign_eq_one_iff, sign_mul, sign_mul,
    sign_partner hP, sign_partner hP]
  have h1 : SignType.sign (orientDet (P (Sum.inl D)) (P (Sum.inr i)) (P (Sum.inr j))) = 𝒞.view D i j := by
    rw [hP.2]; exact ht.one D i j hij
  rw [h1]
  generalize 𝒞.view D i j = a
  generalize SignType.sign (𝒞.base i) = b
  generalize SignType.sign (𝒞.base j) = c
  split_ifs <;> (revert a b c; decide)

/-- Points on the same side of the axis have the same order of slopes at every center. -/
theorem slope_lt_same (hP : Realizes (orderType h𝒞 ht).sign P) (D : Fin 3) {i j : I}
    (hs : 0 < 𝒞.base i * 𝒞.base j)
    (h : 𝒞.base i < 𝒞.base j ∨ 𝒞.base i = 𝒞.base j ∧ 𝒞.shift i < 𝒞.shift j) :
    centerSlope (fun D => P (Sum.inl D)) D (P (Sum.inr i)) <
      centerSlope (fun D => P (Sum.inl D)) D (P (Sum.inr j)) := by
  have hij : i ≠ j := by
    rintro rfl
    rcases h with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2
  rw [slope_lt_iff hP D hij, ← sign_mul, sign_pos hs, mul_one]
  unfold view
  rcases h with h | ⟨h, h'⟩
  · have hd := h𝒞.height_pos D
    rw [ite_eq_right h.ne, ite_eq_right (by positivity)]
    exact sign_pos (mul_pos (by linarith) (by positivity))
  · rw [ite_eq_left h]
    exact sign_pos (by linarith)

/-- Two tied points have the order of their levels. -/
theorem slope_lt_tie (hP : Realizes (orderType h𝒞 ht).sign P) (D : Fin 3) {i j : I}
    (h : 𝒞.base i * 𝒞.base j + 𝒞.height D = 0) (hl : 𝒞.level D i < 𝒞.level D j) :
    centerSlope (fun D => P (Sum.inl D)) D (P (Sum.inr i)) <
      centerSlope (fun D => P (Sum.inl D)) D (P (Sum.inr j)) := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hl
  have hneg : 𝒞.base i * 𝒞.base j < 0 := by linarith [h𝒞.height_pos D]
  rw [slope_lt_iff hP D hij, ← sign_mul, sign_neg hneg]
  unfold view
  rw [ite_eq_right (fun e => by rw [e] at hneg; linarith [mul_self_nonneg (𝒞.base j)]), ite_eq_left h,
    sign_neg (by linarith)]
  decide

end Config

end NoUniformDegreeBoundCurvesThroughExtremePoints
