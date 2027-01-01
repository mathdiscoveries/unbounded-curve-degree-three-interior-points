/-
Copyright the authors of the file named below, and (c) 2026 Tyler B. Hughes for the changes.
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/google-deepmind/formal-papers, commit
829bf655c57354b315b04986a4be2a6d4e7388a4, file PaperLib/ModelTheory/Geometric/OMinimal/Basic.lean
(Apache License 2.0).
Notice of modifications: changed imports, module header and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.IntervalAlgebra
public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.Order.Basic

/-!
# O-minimal structures on linear orders

The class of structures in which every definable subset of the line is a finite union of points and open intervals.
In a densely ordered structure of this class every nonempty definable subset of the line that is bounded above has a
supremum, every one that is bounded below has an infimum, and closed intervals are definably connected.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set

section OMinimalDef

/-- A structure on a linearly ordered carrier `M` in a first-order language `L` is *o-minimal* if
every unary subset of `M` definable in `L` with parameters from `M` is a finite union of points and
open intervals. -/
class IsOMinimal (L : Language) (M : Type*) [LinearOrder M] [L.Structure M] : Prop where
  /-- Every unary definable subset of `M` (with parameters from `M`) is a finite union of points
  and open intervals. -/
  isFiniteUnionOfPointsAndIntervals_of_definable₁ :
    ∀ ⦃s : Set M⦄, (Set.univ : Set M).Definable₁ L s → s.IsFiniteUnionOfPointsAndIntervals

/-- In an o-minimal structure, any subset `s : Set M` unary definable over an arbitrary parameter
set `A : Set M` is a finite union of points and open intervals. -/
theorem _root_.Set.Definable₁.isFiniteUnionOfPointsAndIntervals {L : Language} {M : Type*}
    [LinearOrder M] [L.Structure M] [L.IsOMinimal M] {A : Set M} {s : Set M}
    (hs : A.Definable₁ L s) : s.IsFiniteUnionOfPointsAndIntervals :=
  IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (hs.mono (Set.subset_univ A))

end OMinimalDef

section InfiniteDichotomyDefinable

variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [L.Structure M] [L.IsOMinimal M]

/-- A unary definable subset of a densely ordered o-minimal structure is infinite if and only if
it contains a nonempty open interval `Set.Ioo a b` with `a < b`. -/
theorem infinite_iff_exists_Ioo_subset_of_definable₁ {S : Set M}
    (hS : (Set.univ : Set M).Definable₁ L S) :
    S.Infinite ↔ ∃ a b : M, a < b ∧ Set.Ioo a b ⊆ S :=
  hS.isFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset

end InfiniteDichotomyDefinable

section OrderedBoundsDefinable

variable {L : Language} {M : Type*} [Preorder M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M]

private lemma definable₁_forall_rel {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S)
    (i₁ i₂ : Fin 1 ⊕ Fin 1) :
    (Set.univ : Set M).Definable L
      {v : Fin 1 → M | ∀ w : Fin 1 → M, w 0 ∈ S →
        Sum.elim v w i₁ ≤ Sum.elim v w i₂} := by
  have hle_0 : (∅ : Set M).Definable L {p : Fin 1 ⊕ Fin 1 → M | p i₁ ≤ p i₂} := by
    rw [Set.empty_definable_iff]
    refine ⟨Term.le (α := Fin 1 ⊕ Fin 1) (n := 0)
        (Term.var (Sum.inl i₁)) (Term.var (Sum.inl i₂)), ?_⟩
    ext p; simp [Formula.Realize]
  have hmem : (Set.univ : Set M).Definable L {p : Fin 1 ⊕ Fin 1 → M | p (Sum.inr 0) ∈ S} :=
    hS.preimage_comp Sum.inr
  have himp : (Set.univ : Set M).Definable L
      {p : Fin 1 ⊕ Fin 1 → M | p (Sum.inr 0) ∈ S → p i₁ ≤ p i₂} := by
    have h_eq : {p : Fin 1 ⊕ Fin 1 → M | p (Sum.inr 0) ∈ S → p i₁ ≤ p i₂} =
        {p : Fin 1 ⊕ Fin 1 → M | p (Sum.inr 0) ∈ S}ᶜ ∪ {p | p i₁ ≤ p i₂} := by
      ext p; simp [imp_iff_not_or]
    exact h_eq ▸ hmem.compl.union (hle_0.mono (Set.empty_subset _))
  exact Definable.forall_of_finite himp

private lemma definable₁_upperBounds {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    (Set.univ : Set M).Definable₁ L (upperBounds S) := by
  have h := definable₁_forall_rel hS (Sum.inr 0) (Sum.inl 0)
  have h_eq : {v : Fin 1 → M | v 0 ∈ upperBounds S} =
      {v : Fin 1 → M | ∀ w : Fin 1 → M, w 0 ∈ S → w 0 ≤ v 0} := by
    ext v; simp only [mem_ofPred_eq, upperBounds]
    exact ⟨fun h w hw ↦ @h (w 0) hw, fun h x hx ↦ h (fun _ ↦ x) hx⟩
  rwa [Set.Definable₁, h_eq]

private lemma definable₁_lowerBounds {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S) :
    (Set.univ : Set M).Definable₁ L (lowerBounds S) := by
  have h := definable₁_forall_rel hS (Sum.inl 0) (Sum.inr 0)
  have h_eq : {v : Fin 1 → M | v 0 ∈ lowerBounds S} =
      {v : Fin 1 → M | ∀ w : Fin 1 → M, w 0 ∈ S → v 0 ≤ w 0} := by
    ext v; simp only [mem_ofPred_eq, lowerBounds]
    exact ⟨fun h w hw ↦ @h (w 0) hw, fun h x hx ↦ h (fun _ ↦ x) hx⟩
  rwa [Set.Definable₁, h_eq]

end OrderedBoundsDefinable

section DedekindAndConnectedness

variable {L : Language} {M : Type*} [LinearOrder M] [DenselyOrdered M]
  [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]

/-- **Definable Dedekind completeness (supremum).** Every nonempty unary definable subset `S` of a
densely ordered o-minimal structure that is bounded above admits a least upper bound in `M`. -/
theorem exists_isLUB_of_definable₁ {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S)
    (hne : S.Nonempty) (hbdd : BddAbove S) : ∃ c : M, IsLUB S c := by
  have hB_fin : (upperBounds S).IsFiniteUnionOfPointsAndIntervals :=
    (definable₁_upperBounds hS).isFiniteUnionOfPointsAndIntervals
  by_cases hB_univ : upperBounds S = Set.univ
  · obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨s₀, hB_univ ▸ mem_univ s₀, fun u _ ↦ (hB_univ ▸ mem_univ u : u ∈ upperBounds S) hs₀⟩
  · have hup : IsUpperSet (upperBounds S) := fun _ _ hu h₁ _ hx ↦ (h₁ hx).trans hu
    rcases hB_fin.exists_Ici_or_Ioi_of_isUpperSet hbdd hB_univ hup with ⟨c, hc | hc⟩
    · exact ⟨c, hc.symm ▸ self_mem_Ici, fun u hu ↦ show u ∈ Set.Ici c from hc ▸ hu⟩
    · exfalso
      have hc_not : c ∉ upperBounds S := by simp [hc]
      simp only [upperBounds, mem_ofPred_eq, not_forall] at hc_not
      rcases hc_not with ⟨s, hsS, hnotle⟩
      obtain ⟨d, hcd, hds⟩ := exists_between (lt_of_not_ge hnotle)
      exact lt_irrefl d (hds.trans_le ((hc.symm ▸ hcd : d ∈ upperBounds S) hsS))

/-- **Definable Dedekind completeness (infimum).** Every nonempty unary definable subset `S` of a
densely ordered o-minimal structure that is bounded below admits a greatest lower bound in `M`. -/
theorem exists_isGLB_of_definable₁ {S : Set M} (hS : (Set.univ : Set M).Definable₁ L S)
    (hne : S.Nonempty) (hbdd : BddBelow S) : ∃ c : M, IsGLB S c := by
  have hB_fin : (lowerBounds S).IsFiniteUnionOfPointsAndIntervals :=
    (definable₁_lowerBounds hS).isFiniteUnionOfPointsAndIntervals
  by_cases hB_univ : lowerBounds S = Set.univ
  · obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨s₀, hB_univ ▸ mem_univ s₀, fun l _ ↦ (hB_univ ▸ mem_univ l : l ∈ lowerBounds S) hs₀⟩
  · have hlow : IsLowerSet (lowerBounds S) := fun _ _ hl h₁ _ hx ↦ hl.trans (h₁ hx)
    rcases hB_fin.exists_Iic_or_Iio_of_isLowerSet hbdd hB_univ hlow with ⟨c, hc | hc⟩
    · exact ⟨c, hc.symm ▸ self_mem_Iic, fun l hl ↦ show l ∈ Set.Iic c from hc ▸ hl⟩
    · exfalso
      have hc_not : c ∉ lowerBounds S := by simp [hc]
      simp only [lowerBounds, mem_ofPred_eq, not_forall] at hc_not
      rcases hc_not with ⟨s, hsS, hnotle⟩
      obtain ⟨d, hsd, hdc⟩ := exists_between (lt_of_not_ge hnotle)
      exact lt_irrefl d (((hc.symm ▸ hdc : d ∈ lowerBounds S) hsS).trans_lt hsd)

private lemma not_definable₁_open_partition_Icc_of_mem_left [TopologicalSpace M] [OrderTopology M]
    {a b : M} {U V : Set M}
    (hVdef : (Set.univ : Set M).Definable₁ L V)
    (hVsub : V ⊆ Set.Icc a b)
    (haU : a ∈ U) (hVne : V.Nonempty) (hdisj : Disjoint U V) (hcov : Set.Icc a b = U ∪ V)
    (hUopen : IsOpen ((Subtype.val : Set.Icc a b → M) ⁻¹' U))
    (hVopen : IsOpen ((Subtype.val : Set.Icc a b → M) ⁻¹' V)) : False := by
  obtain ⟨c, hcGLB⟩ := exists_isGLB_of_definable₁ hVdef hVne ⟨a, fun v hv ↦ (hVsub hv).1⟩
  have hac : a ≤ c := hcGLB.2 fun v hv ↦ (hVsub hv).1
  obtain ⟨v₀, hv₀⟩ := hVne
  have hcb : c ≤ b := (hcGLB.1 hv₀).trans (hVsub hv₀).2
  rcases (hcov ▸ ⟨hac, hcb⟩ : c ∈ U ∪ V) with hcU | hcV
  · have hcb_lt : c < b := by
      refine lt_of_le_of_ne hcb ?_
      rintro rfl
      have hv₀_eq : v₀ = c := le_antisymm (hVsub hv₀).2 (hcGLB.1 hv₀)
      exact hdisj.le_bot ⟨hcU, hv₀_eq ▸ hv₀⟩
    obtain ⟨U₀, hU₀_open, hU₀_pre⟩ := isOpen_induced_iff.mp hUopen
    have hcU₀ : c ∈ U₀ := by
      have hc' : (⟨c, hac, hcb⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' U := hcU; rwa [← hU₀_pre] at hc'
    obtain ⟨d, ⟨hcd, _⟩, hd_sub⟩ := exists_Ico_subset_of_mem_nhds' (hU₀_open.mem_nhds hcU₀) hcb_lt
    have hd_lb : d ∈ lowerBounds V := fun v hv ↦ by
      by_contra hnotle
      have hvU₀ : (⟨v, hVsub hv⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' U₀ :=
        hd_sub ⟨hcGLB.1 hv, lt_of_not_ge hnotle⟩
      rw [hU₀_pre] at hvU₀
      exact hdisj.le_bot ⟨hvU₀, hv⟩
    exact lt_irrefl c (hcd.trans_le (hcGLB.2 hd_lb))
  · have hac_lt : a < c := lt_of_le_of_ne hac fun h_eq ↦ hdisj.le_bot ⟨haU, h_eq ▸ hcV⟩
    obtain ⟨V₀, hV₀_open, hV₀_pre⟩ := isOpen_induced_iff.mp hVopen
    have hcV₀ : c ∈ V₀ := (Set.ext_iff.mp hV₀_pre ⟨c, hac, hcb⟩).mpr hcV
    obtain ⟨d, ⟨had, hdc⟩, hd_sub⟩ := exists_Ioc_subset_of_mem_nhds' (hV₀_open.mem_nhds hcV₀) hac_lt
    obtain ⟨w, hdw, hwc⟩ := exists_between hdc
    have hw_Icc : w ∈ Set.Icc a b := ⟨had.trans hdw.le, hwc.le.trans hcb⟩
    have hwV₀ : (⟨w, hw_Icc⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' V₀ := hd_sub ⟨hdw, hwc.le⟩
    rw [hV₀_pre] at hwV₀
    exact lt_irrefl w (hwc.trans_le (hcGLB.1 hwV₀))

/-- **Definable connectedness of closed intervals.** In a densely ordered o-minimal structure
equipped with its order topology, no closed interval `Set.Icc a b` (`a ≤ b`) admits a partition
into two nonempty disjoint unary definable subsets that are both open in the subspace topology on
`Set.Icc a b`. -/
theorem not_exists_definable₁_open_partition_Icc [TopologicalSpace M] [OrderTopology M]
    {a b : M} (hab : a ≤ b) :
    ¬ ∃ U V : Set M, (Set.univ : Set M).Definable₁ L U ∧ (Set.univ : Set M).Definable₁ L V ∧
      U ⊆ Set.Icc a b ∧ V ⊆ Set.Icc a b ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
      Set.Icc a b = U ∪ V ∧ IsOpen ((Subtype.val : Set.Icc a b → M) ⁻¹' U) ∧
      IsOpen ((Subtype.val : Set.Icc a b → M) ⁻¹' V) := by
  rintro ⟨U, V, hUdef, hVdef, hUsub, hVsub, hUne, hVne, hdisj, hcov, hUopen, hVopen⟩
  rcases (hcov ▸ left_mem_Icc.mpr hab : a ∈ U ∪ V) with haU | haV
  · exact not_definable₁_open_partition_Icc_of_mem_left hVdef hVsub haU hVne hdisj
      hcov hUopen hVopen
  · rw [union_comm] at hcov
    exact not_definable₁_open_partition_Icc_of_mem_left hUdef hUsub haV hUne hdisj.symm
      hcov hVopen hUopen

end DedekindAndConnectedness

end FirstOrder.Language
