/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Hull
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Examples

/-!
# Minimal failures

Both conditions on marked labels pass to a marked order type that embeds into another one with its marks among
the marks of that one. If a condition of this kind holds for all order types with at most two interior points and
fails for one with three, then a smallest failing set of labels contains the three interior points, and it gives
a minimal failure.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set

/-- The marked order type `Y'` embeds into `Y` with the same signs, and marks go to marks. -/
def Embeds (Y' Y : MarkedOrderType) : Prop :=
  ∃ e : Y'.Label → Y.Label, Function.Injective e ∧ (∀ i j k, Y'.sign i j k = Y.sign (e i) (e j) (e k)) ∧
    ∀ v ∈ Y'.marks, e v ∈ Y.marks

/-- A condition on marked order types that passes to embedded ones. -/
def Hereditary (Q : MarkedOrderType → Prop) : Prop := ∀ Y' Y, Embeds Y' Y → Q Y → Q Y'

theorem Realizes.comp {V W : Type} {χ : V → V → V → SignType} {χ' : W → W → W → SignType} {P : V → Plane}
    (hP : Realizes χ P) {e : W → V} (he : Function.Injective e)
    (hs : ∀ i j k, χ' i j k = χ (e i) (e j) (e k)) : Realizes χ' (P ∘ e) :=
  ⟨hP.1.comp he, fun i j k => (hP.2 _ _ _).trans (hs i j k).symm⟩

theorem hereditary_markedDisk : Hereditary MarkedDisk := by
  rintro Y' Y ⟨e, he, hs, hm⟩ ⟨P, hP, c, ρ, hρ, h1, h2⟩
  exact ⟨P ∘ e, hP.comp he hs, c, ρ, hρ, fun v => h1 _, fun v hv => h2 _ (hm v hv)⟩

theorem hereditary_markedDegree (d : ℕ) : Hereditary (MarkedDegree d) := by
  rintro Y' Y ⟨e, he, hs, hm⟩ ⟨P, hP, f, hf, hd, h⟩
  exact ⟨P ∘ e, hP.comp he hs, f, hf, hd, fun v hv => h _ (hm v hv)⟩

/-- The marked disk condition gives the degree-`2` condition: the circle is a curve of degree `2`. -/
theorem MarkedDisk.markedDegree {Y : MarkedOrderType} (h : MarkedDisk Y) {d : ℕ} (hd : 2 ≤ d) :
    MarkedDegree d Y := by
  obtain ⟨P, hP, c, ρ, hρ, -, h2⟩ := h
  let f : MvPolynomial (Fin 2) ℝ := (MvPolynomial.X 0 - MvPolynomial.C c.1) ^ 2 +
    (MvPolynomial.X 1 - MvPolynomial.C c.2) ^ 2 - MvPolynomial.C (ρ ^ 2)
  have heval : ∀ p : Plane, MvPolynomial.eval ![p.1, p.2] f = (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 - ρ ^ 2 := by
    intro p; simp [f]
  refine ⟨P, hP, f, fun h0 => ?_, ?_, fun v hv => ?_⟩
  · have := heval c
    rw [h0, map_zero] at this
    have h3 : 0 < ρ ^ 2 := by positivity
    simp only [sub_self] at this
    linarith
  · refine le_trans ?_ hd
    have hsub : ∀ (i : Fin 2) (a : ℝ), (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin 2) ℝ).totalDegree
        ≤ 1 := fun i a => (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le
    have hsq : ∀ (i : Fin 2) (a : ℝ),
        ((MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 := fun i a =>
      (MvPolynomial.totalDegree_pow _ _).trans (by have := hsub i a; omega)
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ((MvPolynomial.totalDegree_add _ _).trans ?_)
    exact max_le (hsq _ _) (hsq _ _)
  · show MvPolynomial.eval ![(P v).1, (P v).2] f = 0
    rw [heval, h2 v hv, sub_self]

/-- The order type on a set of labels. -/
def SimpleOrderType.sub (X : SimpleOrderType) (U : Set X.Label) : SimpleOrderType where
  Label := U
  finite := @Subtype.finite X.Label X.finite (fun v => v ∈ U)
  sign := fun i j k => X.sign i j k
  simple := fun i j k hij hik hjk => X.simple i j k (fun h => hij (Subtype.ext h)) (fun h => hik (Subtype.ext h))
    fun h => hjk (Subtype.ext h)
  realizable := X.realizable.elim fun P hP => ⟨P ∘ Subtype.val, hP.comp Subtype.val_injective fun _ _ _ => rfl⟩

/-- Extreme labels stay extreme in a set of labels. -/
theorem SimpleOrderType.mem_hull_sub (X : SimpleOrderType) (U : Set X.Label) (v : U) (hv : (v : X.Label) ∈ X.hull) :
    v ∈ (X.sub U).hull := by
  obtain ⟨P, hP⟩ := X.realizable
  have hP' : Realizes (X.sub U).sign (P ∘ Subtype.val) := hP.comp Subtype.val_injective fun _ _ _ => rfl
  refine (mem_hull_iff (X.sub U) _ hP' v).2 ((mem_extremePoints_iff hP'.1 v).2 ?_)
  rw [mem_hull_iff _ _ hP, mem_extremePoints_iff hP.1] at hv
  refine fun h => hv (convexHull_mono ?_ h)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(w : U).1, fun e => hw (Subtype.ext e), rfl⟩

/-- A condition that passes to embedded marked order types, holds for all order types with at most two interior
points, and fails for an order type with three interior points although it holds for all restrictions with at most
`r` marks, has a minimal failure with three interior points and more than `r` extreme points. -/
theorem exists_minimalFailure {Q : MarkedOrderType → Prop} (hQ : Hereditary Q)
    (htwo : ∀ X : SimpleOrderType, X.interiorLabels.ncard ≤ 2 → Q X.markHull) (X : SimpleOrderType)
    (h3 : X.interiorLabels.ncard = 3) (hfail : ¬ Q X.markHull) (r : ℕ)
    (hsmall : ∀ U : Set X.Label, (U ∩ X.hull).ncard ≤ r → Q (X.markHull.restrict U)) :
    ∃ X' : SimpleOrderType, r < X'.hull.ncard ∧ X'.interiorLabels.ncard = 3 ∧ IsMinimalFailure Q X' := by
  have hfinite : Finite X.Label := X.finite
  have huniv : ¬ Q (X.markHull.restrict univ) := fun h => hfail
    (hQ _ _ (⟨fun v => ⟨v, mem_univ _⟩, fun v w h => congrArg Subtype.val h, fun _ _ _ => rfl,
      fun _ hv => hv⟩ : Embeds X.markHull (X.markHull.restrict univ)) h)
  obtain ⟨U, hU, hmin⟩ : ∃ U : Set X.Label, ¬ Q (X.markHull.restrict U) ∧
      ∀ W, W ⊂ U → Q (X.markHull.restrict W) := by
    obtain ⟨U, hU⟩ := (Set.toFinite {U : Set X.Label | ¬ Q (X.markHull.restrict U)}).exists_minimal
      ⟨univ, huniv⟩
    exact ⟨U, hU.prop, fun W hW => by_contra fun h => hW.not_subset (hU.le_of_le h hW.subset)⟩
  have hfinU : Finite (X.sub U).Label := (X.sub U).finite
  have hint : (Subtype.val '' (X.sub U).interiorLabels : Set X.Label) ⊆ X.interiorLabels := by
    rintro _ ⟨v, hv, rfl⟩ hv'
    exact hv (X.mem_hull_sub U v hv')
  have hcard : (Subtype.val '' (X.sub U).interiorLabels : Set X.Label).ncard =
      (X.sub U).interiorLabels.ncard := ncard_image_of_injective _ Subtype.val_injective
  have hembed : Embeds (X.markHull.restrict U) (X.sub U).markHull :=
    ⟨fun v => v, fun _ _ h => h, fun _ _ _ => rfl, fun v hv => X.mem_hull_sub U v hv⟩
  have hge : 3 ≤ (X.sub U).interiorLabels.ncard := by
    by_contra h
    exact hU (hQ _ _ hembed (htwo _ (by omega)))
  have heq : (Subtype.val '' (X.sub U).interiorLabels : Set X.Label) = X.interiorLabels :=
    eq_of_subset_of_ncard_le hint (by omega) (toFinite _)
  have hthree : (X.sub U).interiorLabels.ncard = 3 := by rw [← hcard, heq, h3]
  have hmarks : ∀ v : U, v ∈ (X.sub U).hull → (v : X.Label) ∈ X.hull := by
    intro v hv
    by_contra h
    have h1 : (v : X.Label) ∈ X.interiorLabels := h
    rw [← heq] at h1
    obtain ⟨w, hw, hwv⟩ := h1
    exact hw (Subtype.ext hwv ▸ hv)
  refine ⟨X.sub U, ?_, hthree, fun h => hU (hQ _ _ hembed h), fun W hW => ?_⟩
  · by_contra h
    refine hU (hsmall U ?_)
    have h1 : U ∩ X.hull ⊆ Subtype.val '' (X.sub U).hull := fun v hv => ⟨⟨v, hv.1⟩, X.mem_hull_sub U _ hv.2, rfl⟩
    have h2 := ncard_le_ncard h1 (toFinite _)
    have h4 : (Subtype.val '' (X.sub U).hull : Set X.Label).ncard = (X.sub U).hull.ncard :=
      ncard_image_of_injective _ Subtype.val_injective
    omega
  · let W' : Set X.Label := Subtype.val '' W
    have hsub : W' ⊂ U := by
      refine ⟨by rintro _ ⟨w, -, rfl⟩; exact w.2, fun h => hW ?_⟩
      refine eq_univ_of_forall fun v => ?_
      obtain ⟨w, hw, hwv⟩ := h v.2
      exact Subtype.ext hwv ▸ hw
    have hemb : Embeds ((X.sub U).markHull.restrict W) (X.markHull.restrict W') := by
      refine ⟨fun v => ⟨v.1.1, v.1, v.2, rfl⟩, fun v w h => ?_, fun _ _ _ => rfl, fun v hv => ?_⟩
      · exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      · exact hmarks v.1 hv
    exact hQ _ _ hemb (hmin W' hsub)

end NoUniformDegreeBoundCurvesThroughExtremePoints
