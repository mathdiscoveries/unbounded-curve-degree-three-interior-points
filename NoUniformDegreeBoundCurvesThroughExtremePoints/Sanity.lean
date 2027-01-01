/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Examples
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Hull
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Main
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Semialgebraic

/-!
# Tests of the definitions and examples for the hypotheses

For every definition there is a test that holds and one that fails. For every theorem of `Challenge.lean` with
variables there is an example that meets all of its hypotheses. The order types are a triangle and a triangle
with one point inside it. The o-minimal structure is that of the semialgebraic sets, and the definable family
consists of the lines through the origin other than the vertical one.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints.Sanity

open NoUniformDegreeBoundCurvesThroughExtremePoints
open SPLP.RealElimination

/-! ## Order types -/

theorem orientDet_unit : orientDet (0, 0) (1, 0) (0, 1) = 1 := by norm_num [orientDet]

theorem orientDet_reversed : orientDet (0, 0) (0, 1) (1, 0) ≠ 1 := by norm_num [orientDet]

theorem realizes_triangle : Realizes triangle.sign trianglePoints := triangle_realizes

/-- The mirror image of a triangle does not realize its order type. -/
theorem not_realizes_mirror : ¬ Realizes triangle.sign ![(-1, 0), (0, 1), (1, 0)] := by
  intro h
  have h1 := (triangle_realizes.sign_eq_one (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)).2
    (by norm_num [orientDet, trianglePoints])
  have h2 := (h.sign_eq_one (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)).1 h1
  norm_num [orientDet] at h2

/-- Two labels are not realized by coinciding points, although the signs agree. -/
theorem not_realizes_coinciding : ¬ Realizes (fun _ _ _ : Fin 2 => 0) (fun _ => (0, 0)) := by
  intro h
  exact absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)

theorem triangle_labels : Nat.card (SimpleOrderType.Label triangle) = 3 := by simp

theorem no_collinear_labels : ¬ ∃ X : SimpleOrderType, ∃ i j k : X.Label,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ X.sign i j k = 0 := by
  rintro ⟨X, i, j, k, hij, hik, hjk, h⟩
  exact X.simple i j k hij hik hjk h

theorem hull_of_triangle : SimpleOrderType.hull triangle = Set.univ := triangle_hull

theorem corner_mem_hull_wheel : (0 : Fin 4) ∈ SimpleOrderType.hull wheel := wheel_corner

theorem centre_notMem_hull_wheel : ¬ (3 : Fin 4) ∈ SimpleOrderType.hull wheel := wheel_centre

theorem centre_mem_interior_wheel : (3 : Fin 4) ∈ SimpleOrderType.interiorLabels wheel := wheel_centre

theorem corner_notMem_interior_wheel : ¬ (0 : Fin 4) ∈ SimpleOrderType.interiorLabels wheel :=
  fun h => h wheel_corner

theorem corner_marked : (0 : Fin 4) ∈ (SimpleOrderType.markHull wheel).marks := wheel_corner

theorem centre_not_marked : ¬ (3 : Fin 4) ∈ (SimpleOrderType.markHull wheel).marks := wheel_centre

/-- The corner `1` keeps its mark when the corner `0` is removed. -/
theorem restrict_keeps_mark (h : (1 : Fin 4) ∈ SimpleOrderType.hull wheel) :
    (⟨(1 : Fin 4), one_mem_withoutCorner⟩ : withoutCorner) ∈
      (MarkedOrderType.restrict (SimpleOrderType.markHull wheel) withoutCorner).marks := h

/-- When a corner of the wheel is removed three labels remain, so the centre becomes extreme. It does not get a
mark. -/
theorem restrict_adds_no_mark :
    ¬ (⟨(3 : Fin 4), three_mem_withoutCorner⟩ : withoutCorner) ∈
      (MarkedOrderType.restrict (SimpleOrderType.markHull wheel) withoutCorner).marks := wheel_centre

/-! ## The two conditions on marked labels -/

theorem markedDisk_triangle : MarkedDisk triangle.markHull := triangle_markedDisk

/-- The centre of the wheel is not marked, so it may lie inside the circle. -/
theorem markedDisk_wheel : MarkedDisk wheel.markHull := by
  refine ⟨wheelPoints, wheel_realizes, (0, 0), 1, one_pos, fun v => ?_, fun v hv => ?_⟩
  · change Fin 4 at v
    fin_cases v <;> norm_num [wheelPoints]
  · change Fin 4 at v
    have hv' : v ≠ 3 := fun h => wheel_centre (h ▸ hv)
    revert hv'
    clear hv
    fin_cases v <;> norm_num [wheelPoints]

theorem not_markedDisk_wheelAllMarked : ¬ MarkedDisk wheelAllMarked :=
  not_markedDisk_of_insideTriangle wheelAllMarked rfl wheel_centre_inside

theorem mem_zeroSet_diagonal :
    ((2, 2) : Plane) ∈ zeroSet (MvPolynomial.X 0 - MvPolynomial.X 1) := by
  simp [zeroSet]

theorem notMem_zeroSet_diagonal :
    ¬ ((2, 3) : Plane) ∈ zeroSet (MvPolynomial.X 0 - MvPolynomial.X 1) := by
  simp only [zeroSet, Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Without one of its corners a triangle has all marked points on a line. -/
theorem markedDegree_edge (U : Set triangle.Label) (hU : U ≠ Set.univ) :
    MarkedDegree 1 (triangle.markHull.restrict U) := triangle_restrict_markedDegree_one U hU

theorem not_markedDegree_one_triangle : ¬ MarkedDegree 1 triangle.markHull := triangle_not_markedDegree_one

theorem triangle_minimalFailure : IsMinimalFailure (MarkedDegree 1) triangle :=
  ⟨triangle_not_markedDegree_one, triangle_restrict_markedDegree_one⟩

theorem triangle_not_uninscribable : ¬ IsMinimalFailure MarkedDisk triangle := fun h => h.1 triangle_markedDisk

theorem two_le_degreeBound_all (k : ℕ) : 2 ≤ degreeBound k := two_le_degreeBound k

theorem degreeBound_ne_one : degreeBound 0 ≠ 1 := by
  intro h
  have h2 := two_le_degreeBound 0
  rw [h] at h2
  exact absurd h2 (by decide)

/-! ## Definable families -/

theorem union_of_two_intervals : IsFiniteUnionOfIntervals (Set.Icc 0 1 ∪ {2}) := by
  refine ⟨{Set.Icc 0 1, {2}}, Set.toFinite _, ?_, ?_⟩
  · rintro I (rfl | rfl)
    · exact Set.ordConnected_Icc
    · exact Set.ordConnected_singleton
  · rw [Set.sUnion_insert, Set.sUnion_singleton]

/-- The set of integers is not a union of finitely many intervals and points. -/
theorem integers_not_union : ¬ IsFiniteUnionOfIntervals (Set.range ((↑) : ℤ → ℝ)) := by
  rintro ⟨F, hF, hI, hs⟩
  refine Set.infinite_range_of_injective (Int.cast_injective (α := ℝ)) ?_
  rw [hs]
  refine hF.sUnion fun I hIF => Set.Subsingleton.finite ?_
  have hsub : I ⊆ Set.range ((↑) : ℤ → ℝ) := hs ▸ Set.subset_sUnion_of_mem hIF
  have key : ∀ a ∈ I, ∀ b ∈ I, ¬ a < b := by
    intro a ha b hb hab
    obtain ⟨m, rfl⟩ := hsub ha
    obtain ⟨n, rfl⟩ := hsub hb
    have hmn : m + 1 ≤ n := Int.cast_lt.1 hab
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨l, hl⟩ := hsub ((hI I hIF).out ha hb
      (⟨by linarith, by linarith⟩ : (m : ℝ) + 1 / 2 ∈ Set.Icc (m : ℝ) n))
    have h1 : (m : ℝ) < l := by linarith
    have h2 : (l : ℝ) < m + 1 := by linarith
    have h1' : m < l := Int.cast_lt.1 h1
    have h2' : l < m + 1 := by exact_mod_cast h2
    omega
  intro a ha b hb
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

theorem semialgebraic_expansion : IsOMinimalRealFieldExpansion semialgebraicLanguage.{0, 0} :=
  semialgebraic_isOMinimal

/-- The language with a relation symbol for every subset of `ℝ^n`. -/
def fullLanguage : FirstOrder.Language.{0, 0} where
  Functions := fun _ => PEmpty
  Relations := fun n => Set (Fin n → ℝ)

instance fullStructure : fullLanguage.Structure ℝ where
  funMap := fun f _ => PEmpty.elim f
  RelMap := fun {n} (r : Set (Fin n → ℝ)) x => x ∈ r

/-- With every set definable, the structure is not o-minimal. -/
theorem full_not_expansion : ¬ IsOMinimalRealFieldExpansion fullLanguage := by
  have full_definable : ∀ {n : ℕ} (s : Set (Fin n → ℝ)), (Set.univ : Set ℝ).Definable fullLanguage s := by
    intro n s
    have h : (∅ : Set ℝ).Definable fullLanguage s := by
      rw [Set.empty_definable_iff]
      let r : fullLanguage.Relations n := s
      exact ⟨r.formula (fun i => FirstOrder.Language.Term.var i), by ext x; exact Iff.rfl⟩
    exact h.mono (Set.empty_subset _)
  exact fun h => integers_not_union (h.ominimal _ (full_definable _))

/-- The lines `y = a x`, one for each real parameter `a`. -/
def lines : Set ((Fin 1 → ℝ) × Plane) := {z | z.2.2 = z.1 0 * z.2.1}

theorem mem_lines : ((fun _ => 2, (1, 2)) : (Fin 1 → ℝ) × Plane) ∈ lines := by simp [lines]

theorem notMem_lines : ¬ ((fun _ => 2, (1, 3)) : (Fin 1 → ℝ) × Plane) ∈ lines := by
  simp only [lines, Set.mem_ofPred_eq]
  norm_num

theorem lines_definable.{u, v} : IsDefinableFamily semialgebraicLanguage.{u, v} lines := by
  apply definable_of_hasSignRepresentation
  convert HasSignRepresentation.zero (MvPolynomial.X (Sum.inr 1) -
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) using 1
  ext x
  simp [lines, sub_eq_zero]

theorem lines_interior (a : Fin 1 → ℝ) : interior {p : Plane | (a, p) ∈ lines} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have hsub : ∀ q ∈ interior {p : Plane | (a, p) ∈ lines}, q.2 = a 0 * q.1 := fun q hq => by
    have h : q ∈ {p : Plane | (a, p) ∈ lines} := interior_subset hq
    exact h
  have hpl := hsub p hp
  have hc : Continuous fun t : ℝ => ((p.1, p.2 + t) : Plane) := by fun_prop
  have hn : (fun t : ℝ => ((p.1, p.2 + t) : Plane)) ⁻¹' interior {p : Plane | (a, p) ∈ lines} ∈
      nhds (0 : ℝ) := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using isOpen_interior.mem_nhds hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hn
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h2 : p.2 + δ / 2 = a 0 * p.1 := hsub _ (hball hmem)
  linarith

/-- The points whose first coordinate is an integer, as a family with one member. -/
def integerColumns : Set ((Fin 0 → ℝ) × Plane) := {z | z.2.1 ∈ Set.range ((↑) : ℤ → ℝ)}

theorem mem_integerColumns : ((Fin.elim0, (1, 0)) : (Fin 0 → ℝ) × Plane) ∈ integerColumns := ⟨1, by simp⟩

theorem notMem_integerColumns :
    ¬ ((Fin.elim0, (1 / 2, 0)) : (Fin 0 → ℝ) × Plane) ∈ integerColumns := by
  rintro ⟨n, hn⟩
  have h : (n : ℝ) = 1 / 2 := hn
  have h' : (2 * n : ℝ) = 1 := by linarith
  have h'' : 2 * n = 1 := by exact_mod_cast h'
  omega

theorem integerColumns_not_definable :
    ¬ IsDefinableFamily semialgebraicLanguage.{0, 0} integerColumns := by
  intro h
  have h1 := HasSignRepresentation.reindex (hasSignRepresentation_of_definable h)
    (fun _ => (0 : Fin 1))
  exact integers_not_union (isFiniteUnionOfIntervals_of_hasSignRepresentation h1)

/-! ## Examples for the hypotheses of the theorems -/

theorem mem_hull_iff_nonvacuous :
    ∃ (X : SimpleOrderType) (P : X.Label → Plane) (_ : Realizes X.sign P) (_ : X.Label), True :=
  ⟨triangle, trianglePoints, triangle_realizes, (0 : Fin 3), trivial⟩

theorem markedDisk_of_interior_le_two_nonvacuous :
    ∃ (X : SimpleOrderType) (_ : X.interiorLabels.ncard ≤ 2), True :=
  ⟨triangle, by rw [triangle_interior, Set.ncard_empty]; exact Nat.zero_le _, trivial⟩

theorem definable_family_obstruction_nonvacuous.{u, v} :
    ∃ (L : FirstOrder.Language.{u, v}) (_ : L.Structure ℝ) (_ : IsOMinimalRealFieldExpansion L) (r : ℕ)
      (_ : 1 ≤ r) (m : ℕ) (T : Set (Fin m → ℝ)) (S : Set ((Fin m → ℝ) × Plane))
      (_ : (Set.univ : Set ℝ).Definable L T) (_ : IsDefinableFamily L S) (_ : ∀ z ∈ S, z.1 ∈ T)
      (_ : ∀ a ∈ T, interior {p : Plane | (a, p) ∈ S} = ∅), True :=
  ⟨semialgebraicLanguage, inferInstance, semialgebraic_isOMinimal, 1, le_rfl, 1, Set.univ, lines,
    Set.definable_univ, lines_definable, fun _ _ => Set.mem_univ _, fun a _ => lines_interior a, trivial⟩

theorem polynomial_obstruction_nonvacuous :
    ∃ (r d : ℕ) (_ : 1 ≤ r) (_ : 2 ≤ d), True := ⟨1, 2, le_rfl, le_rfl, trivial⟩

theorem no_universal_zeroSet_nonvacuous :
    ∃ (f : MvPolynomial (Fin 2) ℝ) (_ : f ≠ 0), True := ⟨1, one_ne_zero, trivial⟩

theorem degreeBound_eq_nonvacuous : ∃ (_ : ℕ), True := ⟨3, trivial⟩

theorem large_minimal_degree_failures_nonvacuous : ∃ (d : ℕ) (_ : 2 ≤ d) (_ : ℕ), True :=
  ⟨2, le_rfl, 100, trivial⟩

theorem large_minimally_uninscribable_nonvacuous : ∃ (_ : ℕ), True := ⟨100, trivial⟩

end NoUniformDegreeBoundCurvesThroughExtremePoints.Sanity
