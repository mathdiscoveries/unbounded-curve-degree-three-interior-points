/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Obstruction
public import NoUniformDegreeBoundCurvesThroughExtremePoints.AtMostTwo

/-!
# The main theorems

This file proves the statements of `Challenge.lean` about order types with at most two and with exactly three
interior points. The remaining statement, `mem_hull_iff`, is proved in the module `Hull`.
-/

@[expose] public section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

/-- A share below one of a positive number of extreme points is not all of them. -/
theorem not_card_le_of_forall {X : SimpleOrderType} {ε : ℝ} (hε : 0 < ε) {H : ℕ} (hH : 0 < H)
    (hcard : X.hull.ncard = H) {p : X.Label → Prop} (hall : ∀ v ∈ X.hull, p v) :
    ¬ ((({v ∈ X.hull | p v}.ncard : ℕ) : ℝ) ≤ (1 - ε) * H) := by
  have h1 : {v ∈ X.hull | p v} = X.hull := Set.ext fun v => and_iff_left_of_imp (hall v)
  rw [h1, hcard]
  have h2 : (0 : ℝ) < ε * H := mul_pos hε (by exact_mod_cast hH)
  intro h
  linarith

theorem MarkedDegree.mono {Y : MarkedOrderType} {d d' : ℕ} (h : MarkedDegree d Y) (hd : d ≤ d') :
    MarkedDegree d' Y := by
  obtain ⟨P, hP, f, hf, hdf, hz⟩ := h
  exact ⟨P, hP, f, hf, hdf.trans hd, hz⟩

/-- Every simple realizable planar order type with at most two interior points has a realization in a closed
disk with all extreme points on its boundary circle. This is Theorem 1.2 of Dobbins and Lee, *Inscribable order
types* (arXiv:2206.01253). -/
theorem markedDisk_of_interior_le_two (X : SimpleOrderType) (hX : X.interiorLabels.ncard ≤ 2) :
    MarkedDisk X.markHull := by
  exact markedDisk_of_le_two X hX

/-! ## The obstruction with three interior points -/

/-- Let `S_a`, for `a` in a definable set `T ⊆ ℝ^m`, be the fibers of one definable set `S ⊆ T × ℝ²` in an
o-minimal expansion of the ordered real field, each with empty interior in the plane, and let `r ≥ 1`. There
are `ε > 0` and a positive integer `H` such that for every `h ≥ H` some simple realizable planar order type has
exactly `h` extreme and three interior points, in every realization each `S_a` contains at most `(1 - ε) h` of
the extreme points, and every restriction that keeps at most `r` of the original extreme points satisfies the
marked disk condition. -/
theorem definable_family_obstruction.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ]
    (hL : IsOMinimalRealFieldExpansion L) (r : ℕ) (hr : 1 ≤ r) (m : ℕ) (T : Set (Fin m → ℝ))
    (S : Set ((Fin m → ℝ) × Plane)) (hT : (Set.univ : Set ℝ).Definable L T) (hS : IsDefinableFamily L S)
    (hST : ∀ z ∈ S, z.1 ∈ T) (hint : ∀ a ∈ T, interior {p : Plane | (a, p) ∈ S} = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, 0 < H ∧ ∀ h : ℕ, H ≤ h → ∃ X : SimpleOrderType,
      X.hull.ncard = h ∧ X.interiorLabels.ncard = 3 ∧
      (∀ P : X.Label → Plane, Realizes X.sign P → ∀ a ∈ T,
        (({v ∈ X.hull | (a, P v) ∈ S}.ncard : ℕ) : ℝ) ≤ (1 - ε) * h) ∧
      ∀ U : Set X.Label, (U ∩ X.hull).ncard ≤ r → MarkedDisk (X.markHull.restrict U) := by
  exact exists_orderTypes_of_family hL r hr hS hST hint

/-- The case of plane algebraic curves. For `r ≥ 1` and `d ≥ 2` there are `ε > 0` and a positive integer `H`
such that for every `h ≥ H` some simple realizable planar order type has exactly `h` extreme and three interior
points, in every realization the zero set of each nonzero real polynomial of total degree at most `d` contains
at most `(1 - ε) h` of the extreme points, and every restriction that keeps at most `r` of the original extreme
points satisfies the marked disk condition. -/
theorem polynomial_obstruction (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, 0 < H ∧ ∀ h : ℕ, H ≤ h → ∃ X : SimpleOrderType,
      X.hull.ncard = h ∧ X.interiorLabels.ncard = 3 ∧
      (∀ P : X.Label → Plane, Realizes X.sign P → ∀ f : MvPolynomial (Fin 2) ℝ,
        f ≠ 0 → f.totalDegree ≤ d →
        (({v ∈ X.hull | P v ∈ zeroSet f}.ncard : ℕ) : ℝ) ≤ (1 - ε) * h) ∧
      ∀ U : Set X.Label, (U ∩ X.hull).ncard ≤ r → MarkedDisk (X.markHull.restrict U) := by
  obtain ⟨m, T, S, hS, hST, hint, hall⟩ := exists_curve_family.{0, 0} d
  obtain ⟨ε, hε, H, hH, h⟩ := exists_orderTypes_of_family semialgebraic_isOMinimal r hr hS hST hint
  refine ⟨ε, hε, H, hH, fun n hn => ?_⟩
  obtain ⟨X, h1, h2, h3, h4⟩ := h n hn
  refine ⟨X, h1, h2, fun P hP f hf hdf => ?_, h4⟩
  obtain ⟨a, ha, hiff⟩ := hall f hf hdf
  have h5 := h3 P hP a ha
  simp only [hiff] at h5
  exact h5

/-- An order type with three interior points that fails the degree-`d` condition although all its restrictions with
at most `r` marks satisfy the marked disk condition. -/
theorem exists_degree_failure (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) :
    ∃ X : SimpleOrderType, X.interiorLabels.ncard = 3 ∧ ¬ MarkedDegree d X.markHull ∧
      ∀ U : Set X.Label, (U ∩ X.hull).ncard ≤ r → MarkedDisk (X.markHull.restrict U) := by
  obtain ⟨ε, hε, H, hH, h⟩ := polynomial_obstruction r d hr hd
  obtain ⟨X, h1, h2, h3, h4⟩ := h H le_rfl
  refine ⟨X, h2, ?_, h4⟩
  rintro ⟨P, hP, f, hf, hdf, hz⟩
  exact not_card_le_of_forall hε hH h1 hz (h3 P hP f hf hdf)

/-- No proper algebraic zero set serves all order types with three interior points: for every nonzero real
polynomial `f` in two variables there is a simple realizable planar order type with exactly three interior
points such that in every realization some extreme point lies outside the zero set of `f`. -/
theorem no_universal_zeroSet (f : MvPolynomial (Fin 2) ℝ) (hf : f ≠ 0) :
    ∃ X : SimpleOrderType, X.interiorLabels.ncard = 3 ∧
      ∀ P : X.Label → Plane, Realizes X.sign P → ∃ v ∈ X.hull, P v ∉ zeroSet f := by
  obtain ⟨ε, hε, H, hH, h⟩ := polynomial_obstruction 1 (max 2 f.totalDegree) le_rfl (le_max_left _ _)
  obtain ⟨X, h1, h2, h3, -⟩ := h H le_rfl
  refine ⟨X, h2, fun P hP => ?_⟩
  by_contra hcon
  push Not at hcon
  exact not_card_le_of_forall hε hH h1 hcon (h3 P hP f hf (le_max_right _ _))

/-! ## The least sufficient degree and minimal failures -/

/-- The least degree that suffices for all simple realizable planar order types with at most `k` interior
points is `2` for `k = 0, 1, 2` and infinite for every `k ≥ 3`. -/
theorem degreeBound_eq (k : ℕ) : degreeBound k = if k ≤ 2 then 2 else ⊤ := by
  split_ifs with hk
  · refine le_antisymm (sInf_le ⟨2, rfl, fun X hX => ?_⟩) (two_le_degreeBound k)
    exact (markedDisk_of_le_two X (hX.trans hk)).markedDegree le_rfl
  · refine sInf_eq_top.2 ?_
    rintro _ ⟨d, rfl, hd⟩
    exfalso
    obtain ⟨X, h1, h2, -⟩ := exists_degree_failure 1 (max 2 d) le_rfl (le_max_left _ _)
    exact h2 ((hd X (by omega)).mono (le_max_right _ _))

/-- For every `d ≥ 2` there are arbitrarily large simple realizable planar order types with exactly three
interior points that are minimal failures of the degree-`d` condition. -/
theorem large_minimal_degree_failures (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    ∃ X : SimpleOrderType, n ≤ X.hull.ncard ∧ X.interiorLabels.ncard = 3 ∧
      IsMinimalFailure (MarkedDegree d) X := by
  obtain ⟨X, h1, h2, h3⟩ := exists_degree_failure (n + 1) d (by omega) hd
  obtain ⟨X', h4, h5, h6⟩ := exists_minimalFailure (hereditary_markedDegree d)
    (fun X hX => (markedDisk_of_le_two X hX).markedDegree hd) X h1 h2 (n + 1)
    fun U hU => (h3 U hU).markedDegree hd
  exact ⟨X', by omega, h5, h6⟩

/-- There are arbitrarily large minimally uninscribable simple realizable planar order types with exactly three
interior points. -/
theorem large_minimally_uninscribable (n : ℕ) :
    ∃ X : SimpleOrderType, n ≤ X.hull.ncard ∧ X.interiorLabels.ncard = 3 ∧
      IsMinimalFailure MarkedDisk X := by
  obtain ⟨X, h1, h2, h3⟩ := exists_degree_failure (n + 1) 2 (by omega) le_rfl
  obtain ⟨X', h4, h5, h6⟩ := exists_minimalFailure hereditary_markedDisk markedDisk_of_le_two X h1
    (fun h => h2 (h.markedDegree le_rfl)) (n + 1) h3
  exact ⟨X', by omega, h5, h6⟩

/-! ## The whole result -/

/-- The five parts of the result together. First, for every o-minimal expansion of the ordered real field,
every definable family of plane sets with empty interior and every `r ≥ 1` there are `ε > 0` and `H > 0` such
that for each `h ≥ H` some simple realizable planar order type has exactly `h` extreme and three interior
points, has at most `(1 - ε) h` extreme points on each member of the family in every realization, and satisfies
the marked disk condition on every restriction that keeps at most `r` original extreme points. Second, for all
`r ≥ 1` and `d ≥ 2` the same holds for the zero sets of all nonzero real polynomials of total degree at most
`d`. Third, `d_k` is `2` for `k ≤ 2` and infinite for `k ≥ 3`. Fourth and fifth, there are arbitrarily large
minimal failures with exactly three interior points, for each degree bound `d ≥ 2` and for the disk. -/
theorem three_interior_obstructions.{u, v} :
    (∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], IsOMinimalRealFieldExpansion L →
      ∀ r : ℕ, 1 ≤ r → ∀ (m : ℕ) (T : Set (Fin m → ℝ)) (S : Set ((Fin m → ℝ) × Plane)),
      (Set.univ : Set ℝ).Definable L T → IsDefinableFamily L S → (∀ z ∈ S, z.1 ∈ T) →
      (∀ a ∈ T, interior {p : Plane | (a, p) ∈ S} = ∅) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, 0 < H ∧ ∀ h : ℕ, H ≤ h → ∃ X : SimpleOrderType,
        X.hull.ncard = h ∧ X.interiorLabels.ncard = 3 ∧
        (∀ P : X.Label → Plane, Realizes X.sign P → ∀ a ∈ T,
          (({v ∈ X.hull | (a, P v) ∈ S}.ncard : ℕ) : ℝ) ≤ (1 - ε) * h) ∧
        ∀ U : Set X.Label, (U ∩ X.hull).ncard ≤ r → MarkedDisk (X.markHull.restrict U)) ∧
    (∀ r d : ℕ, 1 ≤ r → 2 ≤ d →
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, 0 < H ∧ ∀ h : ℕ, H ≤ h → ∃ X : SimpleOrderType,
        X.hull.ncard = h ∧ X.interiorLabels.ncard = 3 ∧
        (∀ P : X.Label → Plane, Realizes X.sign P → ∀ f : MvPolynomial (Fin 2) ℝ,
          f ≠ 0 → f.totalDegree ≤ d →
          (({v ∈ X.hull | P v ∈ zeroSet f}.ncard : ℕ) : ℝ) ≤ (1 - ε) * h) ∧
        ∀ U : Set X.Label, (U ∩ X.hull).ncard ≤ r → MarkedDisk (X.markHull.restrict U)) ∧
    (∀ k : ℕ, degreeBound k = if k ≤ 2 then 2 else ⊤) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, ∃ X : SimpleOrderType, n ≤ X.hull.ncard ∧
      X.interiorLabels.ncard = 3 ∧ IsMinimalFailure (MarkedDegree d) X) ∧
    (∀ n : ℕ, ∃ X : SimpleOrderType, n ≤ X.hull.ncard ∧
      X.interiorLabels.ncard = 3 ∧ IsMinimalFailure MarkedDisk X) := by
  exact ⟨fun L _ hL r hr m T S hT hS hST hint => definable_family_obstruction L hL r hr m T S hT hS hST hint,
    fun r d hr hd => polynomial_obstruction r d hr hd, degreeBound_eq, large_minimal_degree_failures,
    large_minimally_uninscribable⟩

end NoUniformDegreeBoundCurvesThroughExtremePoints
