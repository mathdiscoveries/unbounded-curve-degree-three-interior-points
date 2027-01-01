/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.TwoInterior
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Curves
public import NoUniformDegreeBoundCurvesThroughExtremePoints.MinimalFailures

/-!
# Order types with at most two interior points

An order type with at least three labels and fewer than two interior points becomes one with exactly two interior
points when generic points inside a triangle are added. The original extreme points stay extreme. So the case of
exactly two interior points gives all cases with at least three labels, and fewer labels are placed on the parabola
directly.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set MvPolynomial

/-- For two distinct points `a` and `b`, the polynomial whose zero set is the line through `a` and `b`; when
`a = b`, this is the zero polynomial. -/
def linePoly (a b : Plane) : MvPolynomial (Fin 2) ℝ :=
  C (a.2 - b.2) * X 0 + C (b.1 - a.1) * X 1 + C (a.1 * b.2 - a.2 * b.1)

theorem eval_linePoly (a b z : Plane) : eval ![z.1, z.2] (linePoly a b) = orientDet z a b := by
  simp only [linePoly, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, orientDet]
  ring

theorem linePoly_ne_zero {a b : Plane} (hab : a ≠ b) : linePoly a b ≠ 0 := by
  intro h
  have h1 := eval_linePoly a b (a.1 + (a.2 - b.2), a.2 + (b.1 - a.1))
  rw [h, map_zero] at h1
  have h2 : (a.2 - b.2) ^ 2 + (b.1 - a.1) ^ 2 = 0 := by
    unfold orientDet at h1
    linarith
  have h3 : (a.2 - b.2) ^ 2 = 0 := by linarith [sq_nonneg (a.2 - b.2), sq_nonneg (b.1 - a.1)]
  have h4 : (b.1 - a.1) ^ 2 = 0 := by linarith [sq_nonneg (a.2 - b.2), sq_nonneg (b.1 - a.1)]
  have h5 := pow_eq_zero_iff (two_ne_zero) |>.1 h3
  have h6 := pow_eq_zero_iff (two_ne_zero) |>.1 h4
  exact hab (Prod.ext (by linarith) (by linarith))

/-- Inside a triangle there is a point that lies on no line through two of finitely many points. -/
theorem exists_generic {V : Type} [Finite V] {P : V → Plane} (hP : Function.Injective P) {a b c : Plane}
    (habc : 0 < orientDet a b c) : ∃ z : Plane, 0 < orientDet z a b ∧ 0 < orientDet z b c ∧ 0 < orientDet z c a ∧
      ∀ i j, i ≠ j → orientDet z (P i) (P j) ≠ 0 := by
  classical
  cases nonempty_fintype V
  let f : MvPolynomial (Fin 2) ℝ := ∏ p ∈ (Finset.univ : Finset V).offDiag, linePoly (P p.1) (P p.2)
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    linePoly_ne_zero fun h => (Finset.mem_offDiag.1 hp).2.2 (hP h)
  let U : Set Plane := {z | 0 < orientDet z a b ∧ 0 < orientDet z b c ∧ 0 < orientDet z c a}
  have hcont : ∀ p q : Plane, Continuous fun z : Plane => orientDet z p q := fun p q => by
    unfold orientDet; fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const (hcont a b)).inter
    ((isOpen_lt continuous_const (hcont b c)).inter (isOpen_lt continuous_const (hcont c a)))
  have hcen : (((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3) : Plane) ∈ U := by
    let g : Plane := ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
    have h1 : orientDet g a b = orientDet a b c / 3 := by simp only [g]; unfold orientDet; ring
    have h2 : orientDet g b c = orientDet a b c / 3 := by simp only [g]; unfold orientDet; ring
    have h3 : orientDet g c a = orientDet a b c / 3 := by simp only [g]; unfold orientDet; ring
    show 0 < orientDet g a b ∧ 0 < orientDet g b c ∧ 0 < orientDet g c a
    rw [h1, h2, h3]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ U, z ∉ zeroSet f := by
    by_contra h
    push Not at h
    have h1 : U ⊆ interior (zeroSet f) := interior_maximal h hU
    rw [interior_zeroSet hf] at h1
    exact h1 hcen
  refine ⟨z, hz.1, hz.2.1, hz.2.2, fun i j hij h0 => hz' ?_⟩
  show eval ![z.1, z.2] f = 0
  rw [map_prod]
  refine Finset.prod_eq_zero (i := (i, j)) (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩) ?_
  rw [eval_linePoly]; exact h0

/-- An order type with at least three labels embeds into one with one more interior label, such that extreme labels
stay extreme. -/
theorem exists_add_interior (X : SimpleOrderType) {i j k : X.Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ X' : SimpleOrderType, Embeds X.markHull X'.markHull ∧
      X'.interiorLabels.ncard = X.interiorLabels.ncard + 1 ∧
      ∃ i' j' k' : X'.Label, i' ≠ j' ∧ i' ≠ k' ∧ j' ≠ k' := by
  classical
  have hfin : Finite X.Label := X.finite
  obtain ⟨P, hP⟩ := X.realizable
  wlog hpos : 0 < orientDet (P i) (P j) (P k) generalizing j k
  · refine this hik hij hjk.symm ?_
    have h1 := hP.det_ne_zero X.simple hij hik hjk
    rw [orientDet_swap]
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) h1)
  obtain ⟨z, h1, h2, h3, hz⟩ := exists_generic hP.1 hpos
  let P' : Option X.Label → Plane := fun o => o.elim z P
  have hother : ∀ v : X.Label, ∃ w, v ≠ w := fun v => by
    by_cases h : v = i
    · exact ⟨j, by rw [h]; exact hij⟩
    · exact ⟨i, h⟩
  have hzP : ∀ v, z ≠ P v := fun v h => by
    obtain ⟨w, hw⟩ := hother v
    refine hz v w hw ?_
    rw [h]; unfold orientDet; ring
  have hinj : Function.Injective P' := by
    rintro (_ | u) (_ | v) h
    · rfl
    · exact absurd h (hzP v)
    · exact absurd h.symm (hzP u)
    · exact congrArg some (hP.1 h)
  have hdet : ∀ u v w : Option X.Label, u ≠ v → u ≠ w → v ≠ w → orientDet (P' u) (P' v) (P' w) ≠ 0 := by
    rintro (_ | u) (_ | v) (_ | w) huv huw hvw
    · exact absurd rfl huv
    · exact absurd rfl huv
    · exact absurd rfl huw
    · exact hz v w fun h => hvw (congrArg some h)
    · exact absurd rfl hvw
    · rw [← orientDet_rotate]
      exact hz w u fun h => huw (congrArg some h.symm)
    · rw [← orientDet_rotate, ← orientDet_rotate]
      exact hz u v fun h => huv (congrArg some h)
    · exact hP.det_ne_zero X.simple (fun h => huv (congrArg some h)) (fun h => huw (congrArg some h))
        fun h => hvw (congrArg some h)
  let X' : SimpleOrderType := ofPoints P' hinj hdet
  have hP' : Realizes X'.sign P' := ⟨hinj, fun _ _ _ => rfl⟩
  have hzmem : z ∈ convexHull ℝ (range P) := by
    let T := orientDet (P i) (P j) (P k)
    have hT : orientDet z (P j) (P k) + orientDet z (P k) (P i) + orientDet z (P i) (P j) = T := by
      simp only [T]; unfold orientDet; ring
    have hsum := (convex_convexHull ℝ (range P)).sum_mem (t := (Finset.univ : Finset (Fin 3)))
      (w := ![orientDet z (P j) (P k) / T, orientDet z (P k) (P i) / T, orientDet z (P i) (P j) / T])
      (z := ![P i, P j, P k])
      (by
        intro m _
        fin_cases m
        · exact div_nonneg h2.le hpos.le
        · exact div_nonneg h3.le hpos.le
        · exact div_nonneg h1.le hpos.le)
      (by
        rw [Fin.sum_univ_three]
        show orientDet z (P j) (P k) / T + orientDet z (P k) (P i) / T + orientDet z (P i) (P j) / T = 1
        rw [← add_div, ← add_div, hT]
        exact div_self hpos.ne')
      (by
        intro m _
        fin_cases m
        · exact subset_convexHull ℝ _ ⟨i, rfl⟩
        · exact subset_convexHull ℝ _ ⟨j, rfl⟩
        · exact subset_convexHull ℝ _ ⟨k, rfl⟩)
    rw [Fin.sum_univ_three] at hsum
    have heq : (orientDet z (P j) (P k) / T) • P i + (orientDet z (P k) (P i) / T) • P j +
        (orientDet z (P i) (P j) / T) • P k = z := by
      have hT0 : T ≠ 0 := hpos.ne'
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        simp only [T]; unfold orientDet; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        simp only [T]; unfold orientDet; ring
    rw [← heq]; exact hsum
  have hconv : convexHull ℝ (range P') = convexHull ℝ (range P) := by
    apply Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨_ | v, rfl⟩
      · exact hzmem
      · exact subset_convexHull ℝ _ ⟨v, rfl⟩
    · refine convexHull_mono ?_
      rintro _ ⟨v, rfl⟩
      exact ⟨some v, rfl⟩
  have hsome : ∀ v : X.Label, (some v : Option X.Label) ∈ X'.hull ↔ v ∈ X.hull := fun v => by
    rw [mem_hull_iff X P hP v, mem_hull_iff X' P' hP' (some v), hconv]
    rfl
  have hnone : (none : Option X.Label) ∉ X'.hull := by
    rw [mem_hull_iff_not_insideTriangle, not_not]
    exact insideTriangle_of_views (χ := X'.sign) hP' (a := some i) (b := some j) (c := some k)
      ((hP'.sign_eq_one _ _ _).2 h1) ((hP'.sign_eq_one _ _ _).2 h2) ((hP'.sign_eq_one _ _ _).2 h3)
  refine ⟨X', ⟨some, Option.some_injective _, fun u v w => (hP.2 u v w).symm, fun v hv => (hsome v).2 hv⟩, ?_,
    some i, some j, some k, fun h => hij (Option.some_injective _ h), fun h => hik (Option.some_injective _ h),
    fun h => hjk (Option.some_injective _ h)⟩
  have hint : (X'.interiorLabels : Set (Option X.Label)) = insert none (some '' X.interiorLabels) := by
    ext o
    rcases o with _ | v
    · exact iff_of_true hnone (mem_insert _ _)
    · have h4 : (some v : Option X.Label) ∈ insert none (some '' X.interiorLabels) ↔ v ∈ X.interiorLabels := by
        simp
      rw [h4]
      exact not_congr (hsome v)
  calc (X'.interiorLabels : Set (Option X.Label)).ncard
      = (insert none (some '' X.interiorLabels) : Set (Option X.Label)).ncard := by rw [hint]
    _ = (some '' X.interiorLabels : Set (Option X.Label)).ncard + 1 :=
        ncard_insert_of_notMem (by simp) (toFinite _)
    _ = X.interiorLabels.ncard + 1 := by rw [ncard_image_of_injective _ (Option.some_injective _)]

/-- At least three labels and at most two interior points. -/
theorem markedDisk_of_three_labels (n : ℕ) : ∀ X : SimpleOrderType, X.interiorLabels.ncard + n = 2 →
    (∃ i j k : X.Label, i ≠ j ∧ i ≠ k ∧ j ≠ k) → MarkedDisk X.markHull := by
  induction n with
  | zero =>
    intro X hX _
    obtain ⟨D, E, hne, hDE⟩ := ncard_eq_two.1 (by simpa using hX)
    refine markedDisk_of_twoCenters X (D := D) (E := E) ⟨hne, fun v => ?_⟩
    have h : v ∉ X.hull ↔ v = D ∨ v = E := by
      have : v ∈ X.interiorLabels ↔ v ∈ ({D, E} : Set X.Label) := by rw [hDE]
      simp only [mem_insert_iff, mem_singleton_iff] at this
      exact this
    rw [← not_or, ← h, not_not]
  | succ n ih =>
    rintro X hX ⟨i, j, k, hij, hik, hjk⟩
    obtain ⟨X', hemb, hcard, hthree⟩ := exists_add_interior X hij hik hjk
    exact hereditary_markedDisk _ _ hemb (ih X' (by omega) hthree)

/-- The argument for Theorem 1.2 of Dobbins and Lee in all cases. -/
theorem markedDisk_of_le_two (X : SimpleOrderType) (hX : X.interiorLabels.ncard ≤ 2) : MarkedDisk X.markHull := by
  classical
  by_cases h3 : ∃ i j k : X.Label, i ≠ j ∧ i ≠ k ∧ j ≠ k
  · exact markedDisk_of_three_labels (2 - X.interiorLabels.ncard) X (by omega) h3
  · have hfin : Finite X.Label := X.finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.Label
    obtain ⟨P, hP⟩ := X.realizable
    let x : X.Label → ℝ := fun v => ((e v : ℕ) : ℝ)
    have hx : Function.Injective x := fun u v h => e.injective (Fin.ext (Nat.cast_injective h))
    refine markedDisk_of_parabola X.markHull (fun v => (x v, x v ^ 2)) ⟨fun u v h => hx (congrArg Prod.fst h), ?_⟩
      (fun v => le_rfl) fun v _ => rfl
    exact (alternating_sign _).ext_distinct hP.alternating fun i j k hij hik hjk =>
      absurd ⟨i, j, k, hij, hik, hjk⟩ h3

end NoUniformDegreeBoundCurvesThroughExtremePoints
