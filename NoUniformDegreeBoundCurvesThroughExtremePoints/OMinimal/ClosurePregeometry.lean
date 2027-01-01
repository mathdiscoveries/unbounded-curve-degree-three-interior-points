/-
Copyright the authors of the file named below, and (c) 2026 Tyler B. Hughes for the changes.
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/google-deepmind/formal-papers, commit
829bf655c57354b315b04986a4be2a6d4e7388a4, file PaperLib/ModelTheory/OMinimality/Closure/Pregeometry.lean
(Apache License 2.0).
Notice of modifications: changed imports, module header and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.Basic
public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.IntervalAlgebra
public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.DefinableClosure
public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.Finiteness
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Intervals next to a boundary point

A boundary point of a finite union of points and open intervals that lies outside the set is an end point of an
open interval contained in the set.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section OrderedDclPregeometry

section SteinitzExchange

/-- Every boundary point `x₀ ∈ closure S \ S` of a finite union of points and open intervals `S`
in a densely ordered space admits a left or right open interval adjacent to `x₀` contained in
`S`. -/
theorem exists_Ioo_subset_of_mem_closure_sdiff {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [TopologicalSpace M] [OrderTopology M] {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) {x₀ : M} (hx₀ : x₀ ∈ closure S \ S) :
    (∃ u < x₀, Set.Ioo u x₀ ⊆ S) ∨ (∃ v > x₀, Set.Ioo x₀ v ⊆ S) := by
  rcases Set.isFiniteUnionOfPointsAndIntervals_iff.mp hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hcl : closure (P ∪ ⋃₀ ℐ) = P ∪ ⋃ I ∈ ℐ, closure I := by
    rw [closure_union, hP.isClosed.closure_eq, sUnion_eq_biUnion, hℐ.closure_biUnion]
  rcases (hcl ▸ hx₀.1 : x₀ ∈ P ∪ ⋃ I ∈ ℐ, closure I) with hx₀P | hx₀I
  · exact False.elim (hx₀.2 (Or.inl hx₀P))
  · obtain ⟨I, hImem, hx₀_clI⟩ := mem_iUnion₂.mp hx₀I
    have hx₀_notI : x₀ ∉ I := fun hxI ↦ hx₀.2 (Or.inr ⟨I, hImem, hxI⟩)
    have hI_sub : I ⊆ P ∪ ⋃₀ ℐ := (subset_sUnion_of_mem hImem).trans subset_union_right
    rcases Set.isOpenIntervalOrRay_iff.mp (hI I hImem) with
        rfl | rfl | ⟨d, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl⟩
    · simp at hx₀_clI
    · exact False.elim (hx₀_notI (mem_univ x₀))
    · by_cases hne : (Set.Iio d).Nonempty
      · have hx₀_le : x₀ ≤ d := by rwa [closure_Iio' hne] at hx₀_clI
        obtain ⟨u, hu⟩ := hne
        exact (le_antisymm hx₀_le (le_of_not_gt hx₀_notI)) ▸
          Or.inl ⟨u, hu, Ioo_subset_Iio_self.trans hI_sub⟩
      · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx₀_clI; cases hx₀_clI
    · by_cases hne : (Set.Ioi c).Nonempty
      · have hc_le : c ≤ x₀ := by rwa [closure_Ioi' hne] at hx₀_clI
        obtain ⟨v, hv⟩ := hne
        exact (le_antisymm (le_of_not_gt hx₀_notI) hc_le) ▸
          Or.inr ⟨v, hv, Ioo_subset_Ioi_self.trans hI_sub⟩
      · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx₀_clI; cases hx₀_clI
    · by_cases hcd : c < d
      · have hx₀_Icc : x₀ ∈ Set.Icc c d := by rwa [closure_Ioo hcd.ne] at hx₀_clI
        rcases eq_or_lt_of_le hx₀_Icc.1 with rfl | hcx₀
        · exact Or.inr ⟨d, hcd, hI_sub⟩
        · rcases eq_or_lt_of_le hx₀_Icc.2 with rfl | hx₀d
          · exact Or.inl ⟨c, hcx₀, hI_sub⟩
          · exact False.elim (hx₀_notI ⟨hcx₀, hx₀d⟩)
      · rw [Set.Ioo_eq_empty hcd, closure_empty] at hx₀_clI; cases hx₀_clI

end SteinitzExchange

end OrderedDclPregeometry

end FirstOrder.Language
