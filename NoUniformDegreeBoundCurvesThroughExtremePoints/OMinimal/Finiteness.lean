/-
Copyright the authors of the file named below, and (c) 2026 Tyler B. Hughes for the changes.
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/google-deepmind/formal-papers, commit
829bf655c57354b315b04986a4be2a6d4e7388a4, file PaperLib/ModelTheory/OMinimality/Basic.lean
(Apache License 2.0).
Notice of modifications: changed imports, module header and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.Basic
public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.IntervalAlgebra
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Rat

/-!
# Boundary points of definable sets on the line

In an o-minimal structure the frontier of a definable subset of the line is finite. In an ordered structure the
interior of a definable subset of the line is definable. The topology is the order topology.
-/

@[expose] public section

namespace Set

section BoundaryAndComplexity

/-- Every open interval or ray in a linear order is order-connected. -/
theorem IsOpenIntervalOrRay.ordConnected {M : Type*} [LinearOrder M] {I : Set M}
    (hI : I.IsOpenIntervalOrRay) : I.OrdConnected := by
  rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [ordConnected_empty, ordConnected_univ, ordConnected_Iio, ordConnected_Ioi,
    ordConnected_Ioo]
section OrderTopology
variable {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
/-- Every open interval or ray in a linear order is open in the order topology. -/
theorem IsOpenIntervalOrRay.isOpen {I : Set M} (hI : I.IsOpenIntervalOrRay) : IsOpen I := by
  rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]

/-- Characterization of `interior S` in the order topology via open intervals and rays. -/
theorem mem_interior_iff_exists_isOpenIntervalOrRay {S : Set M} {x : M} :
    x ∈ interior S ↔ ∃ I : Set M, I.IsOpenIntervalOrRay ∧ x ∈ I ∧ I ⊆ S := by
  rw [mem_interior]
  refine ⟨fun ⟨U, hUS, hUopen, hxU⟩ ↦ ?_, fun ⟨I, hI, hxI, hIS⟩ ↦ ⟨I, hIS, hI.isOpen, hxI⟩⟩
  have hnhds := hUopen.mem_nhds hxU
  by_cases hlow : ∃ l : M, l < x
  · by_cases hhigh : ∃ u : M, x < u
    · obtain ⟨a, b, hxab, habU⟩ := (mem_nhds_iff_exists_Ioo_subset' hlow hhigh).mp hnhds
      exact ⟨Set.Ioo a b, .Ioo a b, hxab, habU.trans hUS⟩
    · push Not at hhigh
      obtain ⟨a, hax, haU⟩ := exists_Ioc_subset_of_mem_nhds hnhds hlow
      have hIoi : Set.Ioi a = Set.Ioc a x := Set.ext fun y ↦ ⟨fun h ↦ ⟨h, hhigh y⟩, fun h ↦ h.1⟩
      exact ⟨Set.Ioi a, .Ioi a, hax, hIoi ▸ haU.trans hUS⟩
  · push Not at hlow
    by_cases hhigh : ∃ u : M, x < u
    · obtain ⟨b, hxb, hbU⟩ := exists_Ico_subset_of_mem_nhds hnhds hhigh
      have hIio : Set.Iio b = Set.Ico x b := Set.ext fun y ↦ ⟨fun h ↦ ⟨hlow y, h⟩, fun h ↦ h.2⟩
      exact ⟨Set.Iio b, .Iio b, hxb, hIio ▸ hbU.trans hUS⟩
    · push Not at hhigh
      exact ⟨Set.univ, .univ, trivial, fun y _ ↦ le_antisymm (hhigh y) (hlow y) ▸ hUS hxU⟩

/-- In the order topology, `S \ interior S` is finite for `IsFiniteUnionOfPointsAndIntervals S`. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_sdiff_interior {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : (S \ interior S).Finite := by
  rcases isFiniteUnionOfPointsAndIntervals_iff.mp hS with ⟨P, ℐ, hP, _, hI, rfl⟩
  exact hP.subset fun x ⟨hxU, hxInt⟩ ↦ hxU.elim id fun ⟨I, hImem, hxI⟩ ↦
    False.elim (hxInt (interior_maximal ((subset_sUnion_of_mem hImem).trans subset_union_right)
      (hI I hImem).isOpen hxI))

/-- In the order topology, `closure S \ S` is finite for `IsFiniteUnionOfPointsAndIntervals S`. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_closure_sdiff {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : (closure S \ S).Finite := by
  have heq : closure S \ S = Sᶜ \ interior Sᶜ := by
    ext x; simp only [mem_sdiff, mem_compl_iff, interior_compl, not_not]; exact and_comm
  exact heq ▸ hS.compl.finite_sdiff_interior

/-- In the order topology, `frontier S` is finite for `IsFiniteUnionOfPointsAndIntervals S`. -/
theorem IsFiniteUnionOfPointsAndIntervals.finite_frontier {S : Set M}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) : (frontier S).Finite :=
  (hS.finite_closure_sdiff.union hS.finite_sdiff_interior).subset fun x hx ↦
    (em (x ∈ S)).elim (fun hxS ↦ Or.inr ⟨hxS, hx.2⟩) fun hxS ↦ Or.inl ⟨hx.1, hxS⟩

end OrderTopology
end BoundaryAndComplexity
end Set

namespace FirstOrder.Language
open FirstOrder Structure Set

section BoundaryAndVariance
/-- In an ordered `L`-structure on a preorder, `{v | f v ≤ g v}` is `A`-definable whenever `f`
and `g` are `A`-definable functions. -/
theorem _root_.Set.DefinableFun.definable_le {L : Language} {M : Type*} [Preorder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {α : Type*}
    {f g : (α → M) → M} (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {v : α → M | f v ≤ g v} := by
  have hle : (∅ : Set M).Definable L {p : Fin 2 → M | p 0 ≤ p 1} :=
    Set.empty_definable_iff.mpr
      ⟨Term.le (α := Fin 2) (n := 0) (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)),
        by ext p; simp [Formula.Realize]⟩
  have hmap : A.DefinableMap L (fun v : α → M ↦ ![f v, g v]) := fun i ↦ by
    fin_cases i; exacts [hf, hg]
  exact (hle.mono (empty_subset A)).preimage_map hmap

/-- In an ordered `L`-structure on a preorder, `{v | f v < g v}` is `A`-definable whenever `f`
and `g` are `A`-definable functions. -/
theorem _root_.Set.DefinableFun.definable_lt {L : Language} {M : Type*} [Preorder M]
    [L.Structure M] [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {α : Type*}
    {f g : (α → M) → M} (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {v : α → M | f v < g v} := by
  have hlt : (∅ : Set M).Definable L {p : Fin 2 → M | p 0 < p 1} :=
    Set.empty_definable_iff.mpr
      ⟨Term.lt (α := Fin 2) (n := 0) (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)),
        by ext p; simp [Formula.Realize]⟩
  have hmap : A.DefinableMap L (fun v : α → M ↦ ![f v, g v]) := fun i ↦ by
    fin_cases i; exacts [hf, hg]
  exact (hlt.mono (empty_subset A)).preimage_map hmap

/-- In an ordered `L`-structure on a preorder, the strict coordinate-comparison locus
`{w | w i < w j}` is `A`-definable. -/
theorem definable_lt_coords {L : Language} {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] (A : Set M) {α : Type*} (i j : α) :
    A.Definable L {w : α → M | w i < w j} :=
  (Set.DefinableFun.proj L (i := i)).definable_lt (Set.DefinableFun.proj L (i := j))

/-- In an ordered `L`-structure on a preorder, the closed interval `Set.Icc a b` is `A`-definable
whenever `a, b ∈ A`. -/
theorem definable₁_Icc_of_mem (L : Language) {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {a b : M} (ha : a ∈ A) (hb : b ∈ A) :
    A.Definable₁ L (Set.Icc a b) :=
  ((L.definableFun_const (Fin 1) ha).definable_le (Set.DefinableFun.proj L (i := 0))).inter
    ((Set.DefinableFun.proj L (i := 0)).definable_le (L.definableFun_const (Fin 1) hb))

private lemma definable_forall_mem_of_pred {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {S : Set M} (hS : A.Definable₁ L S) {α : Type*}
    (P : (α ⊕ Fin 1 → M) → Prop) (hP : A.Definable L {p : α ⊕ Fin 1 → M | P p}) :
    A.Definable L {w : α → M | ∀ z : M, P (Sum.elim w (fun _ ↦ z)) → z ∈ S} := by
  have hzS : A.Definable L {p : α ⊕ Fin 1 → M | p (Sum.inr 0) ∈ S} := by
    simpa [Set.Definable₁] using hS.preimage_comp (fun _ : Fin 1 ↦ Sum.inr 0)
  have himp : A.Definable L {p : α ⊕ Fin 1 → M | P p → p (Sum.inr 0) ∈ S} := by
    convert hP.compl.union hzS using 1; ext p; simp [imp_iff_not_or]
  convert himp.forall_of_finite using 1
  ext w; simp only [mem_ofPred_eq]
  refine ⟨fun h u ↦ ?_, fun h z ↦ h (fun _ ↦ z)⟩
  have hu : (fun _ : Fin 1 ↦ u 0) = u := funext fun j ↦ by rw [Subsingleton.elim j 0]
  simpa [hu] using h (u 0)

private lemma definable₁_exists_ray {L : Language} {M : Type*} [Preorder M] [L.Structure M]
    [L.IsOrdered] [L.OrderedStructure M] {A : Set M} {S : Set M} (hS : A.Definable₁ L S)
    (i₀ i₁ : Fin 1 ⊕ Fin 1) (j₀ j₁ : (Fin 1 ⊕ Fin 1) ⊕ Fin 1) :
    A.Definable L {v : Fin 1 → M | ∃ c : M,
      Sum.elim v (fun _ : Fin 1 ↦ c) i₀ < Sum.elim v (fun _ : Fin 1 ↦ c) i₁ ∧
      ∀ z : M, Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ c)) (fun _ : Fin 1 ↦ z) j₀ <
        Sum.elim (Sum.elim v (fun _ : Fin 1 ↦ c)) (fun _ : Fin 1 ↦ z) j₁ → z ∈ S} := by
  have hall := definable_forall_mem_of_pred (α := Fin 1 ⊕ Fin 1) hS
    (fun p ↦ p j₀ < p j₁) (definable_lt_coords A j₀ j₁)
  convert ((definable_lt_coords A i₀ i₁).inter hall).exists_of_finite using 1
  ext v; simp only [mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun ⟨c, hvc, hc⟩ ↦ ⟨fun _ ↦ c, hvc, hc⟩, fun ⟨u, hvu, hu⟩ ↦ by
    have hu_eq : (fun _ : Fin 1 ↦ u 0) = u := funext fun j ↦ by rw [Subsingleton.elim j 0]
    exact ⟨u 0, hu_eq.symm ▸ hvu, fun z hz ↦ hu z (hu_eq ▸ hz)⟩⟩
section DefinableBoundary
variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M]
section OMinimalBoundary
variable [L.IsOMinimal M]

/-- In an o-minimal structure, `frontier S` is finite for unary definable `S`. -/
theorem _root_.Set.Definable₁.finite_frontier {A S : Set M} (hS : A.Definable₁ L S) :
    (frontier S).Finite := hS.isFiniteUnionOfPointsAndIntervals.finite_frontier

end OMinimalBoundary
section OrderedDefinableTopology
variable [L.IsOrdered] [L.OrderedStructure M]
/-- In an ordered `L`-structure with its order topology, `interior S` preserves `A`-definability. -/
theorem definable₁_interior {A : Set M} {S : Set M} (hS : A.Definable₁ L S) :
    A.Definable₁ L (interior S) := by
  have h0 : A.Definable L {v : Fin 1 → M | ∀ z : M, z ∈ S} := by
    simpa using definable_forall_mem_of_pred hS (fun _ ↦ True) definable_univ
  have h1 := definable₁_exists_ray hS (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inl (Sum.inr 0))
  have h2 := definable₁_exists_ray hS (Sum.inr 0) (Sum.inl 0) (Sum.inl (Sum.inr 0)) (Sum.inr 0)
  have h3 : A.Definable L
      {v : Fin 1 → M | ∃ a b : M, a < v 0 ∧ v 0 < b ∧ ∀ z : M, a < z ∧ z < b → z ∈ S} := by
    have hall := definable_forall_mem_of_pred (α := Fin 1 ⊕ Fin 2) hS
      (fun p ↦ p (Sum.inl (Sum.inr 0)) < p (Sum.inr 0) ∧ p (Sum.inr 0) < p (Sum.inl (Sum.inr 1)))
      ((definable_lt_coords A (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
        (definable_lt_coords A (Sum.inr 0) (Sum.inl (Sum.inr 1))))
    have hlt2 := (definable_lt_coords (L := L) A (α := Fin 1 ⊕ Fin 2) (Sum.inr 0) (Sum.inl 0)).inter
      (definable_lt_coords A (Sum.inl 0) (Sum.inr 1))
    convert (hlt2.inter hall).exists_of_finite using 1
    ext v; simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨a, b, hav, hvb, hab⟩ ↦ ⟨![a, b], ⟨hav, hvb⟩, hab⟩,
      fun ⟨u, ⟨huv0, huv1⟩, hu⟩ ↦ ⟨u 0, u 1, huv0, huv1, hu⟩⟩
  rw [Set.Definable₁]
  convert ((h0.union h1).union h2).union h3 using 1
  ext v; simp only [mem_ofPred_eq, mem_union, mem_interior_iff_exists_isOpenIntervalOrRay,
    Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨I, hI, hvI, hIS⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · cases hvI
    · exact Or.inl (Or.inl (Or.inl fun z ↦ hIS trivial))
    · exact Or.inl (Or.inl (Or.inr ⟨b, hvI, fun z hz ↦ hIS hz⟩))
    · exact Or.inl (Or.inr ⟨a, hvI, fun z hz ↦ hIS hz⟩)
    · exact Or.inr ⟨a, b, hvI.1, hvI.2, fun z hz ↦ hIS hz⟩
  · rcases h with ((hall | ⟨b, hvb, hb⟩) | ⟨a, hav, ha⟩) | ⟨a, b, hav, hvb, hab⟩
    exacts [⟨Set.univ, .univ, trivial, fun z _ ↦ hall z⟩, ⟨Set.Iio b, .Iio b, hvb, hb⟩,
      ⟨Set.Ioi a, .Ioi a, hav, ha⟩, ⟨Set.Ioo a b, .Ioo a b, ⟨hav, hvb⟩, hab⟩]

end OrderedDefinableTopology
end DefinableBoundary
end BoundaryAndVariance

section UniformAndStrongOMinimality
universe u v w w'

namespace Formula

end Formula

end UniformAndStrongOMinimality
end FirstOrder.Language
