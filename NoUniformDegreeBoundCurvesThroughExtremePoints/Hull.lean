/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Defs
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Extreme labels

A label is interior exactly when its point lies strictly inside a triangle of three other points, which is a
condition on the signs alone. So one realization decides which labels are extreme.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

theorem orientDet_swap (p q r : Plane) : orientDet p r q = -orientDet p q r := by
  unfold orientDet; ring

theorem orientDet_rotate (p q r : Plane) : orientDet q r p = orientDet p q r := by
  unfold orientDet; ring

/-- The three barycentric coordinates of `v`, multiplied by the determinant of the triangle, add up to it. -/
theorem orientDet_add (p q r v : Plane) :
    orientDet v q r + orientDet p v r + orientDet p q v = orientDet p q r := by
  unfold orientDet; ring

/-- Cramer's rule for the barycentric coordinates of `v`. -/
theorem orientDet_smul (p q r v : Plane) :
    orientDet v q r • p + orientDet p v r • q + orientDet p q v • r = orientDet p q r • v := by
  unfold orientDet
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

variable {V : Type} {χ : V → V → V → SignType} {P : V → Plane}

/-- The label `v` lies inside a positively oriented triangle of three labels, read off from the signs. -/
def InsideTriangle (χ : V → V → V → SignType) (v : V) : Prop :=
  ∃ i j k : V, i ≠ v ∧ j ≠ v ∧ k ≠ v ∧ χ i j k = 1 ∧ χ v j k = 1 ∧ χ i v k = 1 ∧ χ i j v = 1

theorem Realizes.sign_eq_one (hP : Realizes χ P) (i j k : V) :
    χ i j k = 1 ↔ 0 < orientDet (P i) (P j) (P k) := by
  rw [← hP.2 i j k, sign_eq_one_iff]

theorem Realizes.sign_eq_zero (hP : Realizes χ P) (i j k : V) :
    χ i j k = 0 ↔ orientDet (P i) (P j) (P k) = 0 := by
  rw [← hP.2 i j k, sign_eq_zero_iff]

theorem Realizes.det_ne_zero (hP : Realizes χ P)
    (hs : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k → χ i j k ≠ 0) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : orientDet (P i) (P j) (P k) ≠ 0 :=
  fun h => hs i j k hij hik hjk ((hP.sign_eq_zero i j k).2 h)

theorem mem_convexHull_of_insideTriangle (hP : Realizes χ P) {v : V} (h : InsideTriangle χ v) :
    P v ∈ convexHull ℝ (P '' {v}ᶜ) := by
  obtain ⟨i, j, k, hi, hj, hk, h0, h1, h2, h3⟩ := h
  rw [hP.sign_eq_one] at h0 h1 h2 h3
  have hC := convex_convexHull ℝ (P '' {v}ᶜ)
  have mem : ∀ l, l ≠ v → P l ∈ convexHull ℝ (P '' {v}ᶜ) := fun l hl =>
    subset_convexHull ℝ _ ⟨l, hl, rfl⟩
  set D := orientDet (P i) (P j) (P k) with hD
  have key : (∑ t : Fin 3, (![orientDet (P v) (P j) (P k) / D, orientDet (P i) (P v) (P k) / D,
      orientDet (P i) (P j) (P v) / D] : Fin 3 → ℝ) t • (![P i, P j, P k] : Fin 3 → Plane) t) = P v := by
    have h := orientDet_smul (P i) (P j) (P k) (P v)
    rw [← hD] at h
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
    have h' := congrArg (fun z => D⁻¹ • z) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h0.ne', one_smul] at h'
    simpa only [div_eq_inv_mul] using h'
  rw [← key]
  refine hC.sum_mem (fun t _ => ?_) ?_ (fun t _ => ?_)
  · fin_cases t <;> simp <;> positivity
  · have := orientDet_add (P i) (P j) (P k) (P v)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
    rw [← add_div, ← add_div, this, ← hD, div_self h0.ne']
  · fin_cases t
    exacts [mem i hi, mem j hj, mem k hk]

theorem insideTriangle_of_mem_convexHull (hP : Realizes χ P)
    (hs : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k → χ i j k ≠ 0) {v : V}
    (h : P v ∈ convexHull ℝ (P '' {v}ᶜ)) : InsideTriangle χ v := by
  obtain ⟨ι, hι, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h3 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq h3
    exact h1.trans (Nat.succ_le_succ h2)
  choose l hl hlz using fun t : ι => hz ⟨t, rfl⟩
  have hinj : ∀ s t : ι, s ≠ t → l s ≠ l t := fun s t hst he =>
    hst (hind.injective (by rw [← hlz s, ← hlz t, he]))
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  have hw1' : ∑ t : Fin n, w (e t) = 1 := by rw [← hw1]; exact e.sum_comp w
  have hsum' : ∑ t : Fin n, w (e t) • P (l (e t)) = P v := by
    rw [← hsum, ← e.sum_comp]; simp only [hlz]
  have hne : ∀ s t : Fin n, s ≠ t → l (e s) ≠ l (e t) := fun s t hst => hinj _ _ (e.injective.ne hst)
  have hlv : ∀ t : Fin n, l (e t) ≠ v := fun t => hl (e t)
  have hpos : ∀ t : Fin n, 0 < w (e t) := fun t => hw (e t)
  rw [hn] at hcard
  generalize hW : (fun t => w (e t)) = W at *
  generalize hJ : (fun t => l (e t)) = J at *
  have eW : ∀ t, w (e t) = W t := fun t => congrFun hW t
  have eJ : ∀ t, l (e t) = J t := fun t => congrFun hJ t
  simp only [eW, eJ] at hw1' hsum' hne hlv hpos
  clear hW hJ eW eJ e hn
  interval_cases n
  · simp at hw1'
  · simp only [Finset.univ_unique, Finset.sum_singleton] at hw1' hsum'
    rw [hw1', one_smul] at hsum'
    exact absurd (hP.1 hsum') (hlv _)
  · exfalso
    simp only [Fin.sum_univ_two] at hw1' hsum'
    apply hP.det_ne_zero hs (hne 0 1 (by decide)) (hlv 0) (hlv 1)
    rw [← hsum']
    have : W 0 = 1 - W 1 := by linarith
    simp only [orientDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this]
    ring
  · simp only [Fin.sum_univ_three] at hw1' hsum'
    have hD := hP.det_ne_zero hs (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
    have h0 : W 0 = 1 - W 1 - W 2 := by linarith
    have e1 : orientDet (P v) (P (J 1)) (P (J 2)) =
        W 0 * orientDet (P (J 0)) (P (J 1)) (P (J 2)) := by
      rw [← hsum']
      simp only [orientDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h0]
      ring
    have e2 : orientDet (P (J 0)) (P v) (P (J 2)) =
        W 1 * orientDet (P (J 0)) (P (J 1)) (P (J 2)) := by
      rw [← hsum']
      simp only [orientDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h0]
      ring
    have e3 : orientDet (P (J 0)) (P (J 1)) (P v) =
        W 2 * orientDet (P (J 0)) (P (J 1)) (P (J 2)) := by
      rw [← hsum']
      simp only [orientDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h0]
      ring
    rcases lt_or_gt_of_ne hD with hneg | hpos'
    · refine ⟨J 0, J 2, J 1, hlv 0, hlv 2, hlv 1, ?_, ?_, ?_, ?_⟩ <;> rw [hP.sign_eq_one, orientDet_swap]
      · linarith
      · rw [e1]; nlinarith [hpos 0]
      · rw [e3]; nlinarith [hpos 2]
      · rw [e2]; nlinarith [hpos 1]
    · refine ⟨J 0, J 1, J 2, hlv 0, hlv 1, hlv 2, ?_, ?_, ?_, ?_⟩ <;> rw [hP.sign_eq_one]
      · exact hpos'
      · rw [e1]; exact mul_pos (hpos 0) hpos'
      · rw [e2]; exact mul_pos (hpos 1) hpos'
      · rw [e3]; exact mul_pos (hpos 2) hpos'

/-- A point of a set is a vertex of the convex hull if it is not in the convex hull of the other points. -/
theorem mem_extremePoints_insert {x : Plane} {S : Set Plane} (hx : x ∉ convexHull ℝ S) :
    x ∈ (convexHull ℝ (insert x S)).extremePoints ℝ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (Set.mem_insert _ _), ?_⟩
  intro a ha b hb hab
  rw [convexHull_insert hS, mem_convexJoin] at ha hb
  obtain ⟨xa, hxa, a', ha', α₁, α₂, hα₁, hα₂, hα, ea⟩ := ha
  obtain ⟨xb, hxb, b', hb', β₁, β₂, hβ₁, hβ₂, hβ, eb⟩ := hb
  rw [Set.mem_singleton_iff.1 hxa] at ea
  rw [Set.mem_singleton_iff.1 hxb] at eb
  subst ea eb
  obtain ⟨s, t, hs, ht, hst, he⟩ := hab
  have hc : 0 ≤ s * α₂ + t * β₂ := by positivity
  rcases hc.eq_or_lt with h0 | hpos
  · have h1 : s * α₂ = 0 := by nlinarith [mul_nonneg hs.le hα₂, mul_nonneg ht.le hβ₂]
    have h2 : t * β₂ = 0 := by nlinarith [mul_nonneg hs.le hα₂, mul_nonneg ht.le hβ₂]
    have h3 : α₂ = 0 := (mul_eq_zero.1 h1).resolve_left hs.ne'
    have h4 : β₂ = 0 := (mul_eq_zero.1 h2).resolve_left ht.ne'
    have h5 : α₁ = 1 := by linarith
    have h6 : β₁ = 1 := by linarith
    subst h3 h4 h5 h6
    simp
  · exfalso
    apply hx
    set c := s * α₂ + t * β₂ with hc'
    have key : (s * α₂ / c) • a' + (t * β₂ / c) • b' = x := by
      have e1 : s * α₁ + t * β₁ = 1 - c := by
        rw [hc', show α₁ = 1 - α₂ by linarith, show β₁ = 1 - β₂ by linarith]
        linear_combination hst
      have e2 : c • x = (s * α₂) • a' + (t * β₂) • b' := by
        have : (s * α₁ + t * β₁) • x + ((s * α₂) • a' + (t * β₂) • b') = x := by
          refine Eq.trans ?_ he; module
        rw [e1] at this
        rw [eq_comm, ← add_right_inj ((1 - c) • x), this]; module
      have := congrArg (fun z => c⁻¹ • z) e2
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
      simpa only [div_eq_inv_mul] using this.symm
    rw [← key]
    exact convex_convexHull ℝ S ha' hb' (by positivity) (by positivity)
      (by rw [← add_div, ← hc', div_self hpos.ne'])

theorem mem_extremePoints_iff (hinj : Function.Injective P) (v : V) :
    P v ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ ↔ P v ∉ convexHull ℝ (P '' {v}ᶜ) := by
  have hr : Set.range P = insert (P v) (P '' {v}ᶜ) := by
    rw [← Set.image_univ, ← Set.image_insert_eq]
    congr 1
    ext w
    simp [em]
  constructor
  · intro h h'
    rw [(convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at h
    refine h.2 (convexHull_mono ?_ h')
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨w, rfl⟩, fun he => hw (hinj he)⟩
  · intro h
    rw [hr]
    exact mem_extremePoints_insert h

theorem extreme_iff_not_insideTriangle (X : SimpleOrderType) {P : X.Label → Plane}
    (hP : Realizes X.sign P) (v : X.Label) :
    P v ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ ↔ ¬ InsideTriangle X.sign v := by
  rw [mem_extremePoints_iff hP.1]
  exact not_congr ⟨insideTriangle_of_mem_convexHull hP X.simple, mem_convexHull_of_insideTriangle hP⟩

/-- The extreme labels are determined by the signs. -/
theorem mem_hull_iff_not_insideTriangle (X : SimpleOrderType) (v : X.Label) :
    v ∈ X.hull ↔ ¬ InsideTriangle X.sign v := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := X.realizable
    exact (extreme_iff_not_insideTriangle X hP v).1 (h P hP)
  · intro h P hP
    exact (extreme_iff_not_insideTriangle X hP v).2 h

/-- Being extreme does not depend on the realization: a label is extreme if and only if its point is a vertex of
the convex hull in any one given realization. -/
theorem mem_hull_iff (X : SimpleOrderType) (P : X.Label → Plane) (hP : Realizes X.sign P) (v : X.Label) :
    v ∈ X.hull ↔ P v ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ := by
  rw [mem_hull_iff_not_insideTriangle, extreme_iff_not_insideTriangle X hP]

end NoUniformDegreeBoundCurvesThroughExtremePoints
