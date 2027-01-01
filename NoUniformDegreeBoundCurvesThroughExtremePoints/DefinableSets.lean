/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Defs
public import NoUniformDegreeBoundCurvesThroughExtremePoints.OMinimal.CellDecomposition
public import Mathlib.Topology.Separation.Connected

/-!
# Definable sets in an o-minimal expansion of the ordered real field

The statement speaks of a first-order structure on `ℝ`. This file gives short rules for proving that a set or
a function is definable in it, passes to the o-minimal structures of the copied library, and takes three results
from there: a uniform bound for finite fibers, definable choice, and the monotonicity theorem.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set FirstOrder

universe u v

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {α β : Type}

/-- The condition `p` on tuples of real numbers is definable with real parameters. -/
abbrev Def (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] {α : Type} (p : (α → ℝ) → Prop) : Prop :=
  (Set.univ : Set ℝ).Definable L {x | p x}

/-- The real function `f` of tuples of real numbers is definable with real parameters. -/
abbrev DefFun (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] {α : Type} (f : (α → ℝ) → ℝ) : Prop :=
  (Set.univ : Set ℝ).DefinableFun L f

theorem Def.and {p q : (α → ℝ) → Prop} (hp : Def L p) (hq : Def L q) : Def L fun x => p x ∧ q x :=
  Set.Definable.inter hp hq

theorem Def.or {p q : (α → ℝ) → Prop} (hp : Def L p) (hq : Def L q) : Def L fun x => p x ∨ q x :=
  Set.Definable.union hp hq

theorem Def.not {p : (α → ℝ) → Prop} (hp : Def L p) : Def L fun x => ¬ p x :=
  Set.Definable.compl hp

theorem Def.imp {p q : (α → ℝ) → Prop} (hp : Def L p) (hq : Def L q) : Def L fun x => p x → q x := by
  have := hp.not.or hq
  simpa only [← imp_iff_not_or] using this

theorem Def.congr {p q : (α → ℝ) → Prop} (hp : Def L p) (h : ∀ x, p x ↔ q x) : Def L q := by
  have : p = q := funext fun x => propext (h x)
  rwa [← this]

theorem Def.preimage {p : (β → ℝ) → Prop} (hp : Def L p) (f : β → α) : Def L fun x : α → ℝ => p (x ∘ f) :=
  Set.Definable.preimage_comp f hp

theorem Def.exBlock [Finite β] {p : (α → ℝ) → (β → ℝ) → Prop}
    (hp : Def L fun v : α ⊕ β → ℝ => p (v ∘ Sum.inl) (v ∘ Sum.inr)) : Def L fun x => ∃ y, p x y := by
  have := Set.Definable.exists_of_finite hp
  simpa using this

theorem Def.ex {p : (α → ℝ) → ℝ → Prop} (hp : Def L fun v : Option α → ℝ => p (v ∘ some) (v none)) :
    Def L fun x => ∃ t, p x t := by
  have h1 : Def L fun v : α ⊕ Unit → ℝ => p (v ∘ Sum.inl) (v (Sum.inr ())) :=
    hp.preimage (fun | none => Sum.inr () | some a => Sum.inl a)
  refine (Def.exBlock (p := fun x (y : Unit → ℝ) => p x (y ())) h1).congr fun x => ?_
  exact ⟨fun ⟨y, hy⟩ => ⟨y (), hy⟩, fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩⟩

theorem Def.all {p : (α → ℝ) → ℝ → Prop} (hp : Def L fun v : Option α → ℝ => p (v ∘ some) (v none)) :
    Def L fun x => ∀ t, p x t :=
  (Def.ex (p := fun x t => ¬ p x t) hp.not).not.congr fun x => by simp

theorem Def.exFinite {ι : Type*} [Finite ι] {p : ι → (α → ℝ) → Prop} (hp : ∀ i, Def L (p i)) :
    Def L fun x => ∃ i, p i x := by
  have := Set.definable_iUnion_of_finite hp
  simpa only [← Set.ofPred_exists] using this

/-- Definable functions may be substituted for the variables of a definable condition. -/
theorem Def.subst [Finite β] {p : (β → ℝ) → Prop} (hp : Def L p) {F : (α → ℝ) → β → ℝ}
    (hF : ∀ i, DefFun L fun x => F x i) : Def L fun x => p (F x) :=
  Set.Definable.preimage_map hF hp

theorem DefFun.var (i : α) : DefFun L fun x => x i := Set.DefinableFun.proj L

theorem DefFun.const (c : ℝ) : DefFun L fun _ : α → ℝ => c := L.definableFun_const α (mem_univ c)

theorem DefFun.subst [Finite β] {f : (β → ℝ) → ℝ} (hf : DefFun L f) {F : (α → ℝ) → β → ℝ}
    (hF : ∀ i, DefFun L fun x => F x i) : DefFun L fun x => f (F x) :=
  Set.DefinableFun.comp hF hf

theorem DefFun.preimage {f : (β → ℝ) → ℝ} (hf : DefFun L f) (g : β → α) :
    DefFun L fun x : α → ℝ => f (x ∘ g) := by
  have := Set.Definable.preimage_comp (Option.map g) hf
  exact this

theorem DefFun.eq {f g : (α → ℝ) → ℝ} (hf : DefFun L f) (hg : DefFun L g) : Def L fun x => f x = g x :=
  Set.DefinableFun.ofPred_eq hf hg

theorem DefFun.ite {p : (α → ℝ) → Prop} [DecidablePred p] {f g : (α → ℝ) → ℝ} (hp : Def L p)
    (hf : DefFun L f) (hg : DefFun L g) : DefFun L fun x => if p x then f x else g x :=
  Set.DefinableFun.ite hp hf hg

/-- A function is definable as soon as the relation between its argument and its value is. -/
theorem DefFun.of_graph {f : (α → ℝ) → ℝ} (h : Def L fun v : Option α → ℝ => f (v ∘ some) = v none) :
    DefFun L f := h

namespace IsOMinimalRealFieldExpansion

variable (hL : IsOMinimalRealFieldExpansion L)
include hL

theorem lt [Finite α] {f g : (α → ℝ) → ℝ} (hf : DefFun L f) (hg : DefFun L g) : Def L fun x => f x < g x := by
  have h : Def L fun x : Fin 2 → ℝ => x 0 < x 1 := hL.definable_lt
  exact h.subst (F := fun x => ![f x, g x]) (by simp [Fin.forall_fin_two, hf, hg])

theorem le [Finite α] {f g : (α → ℝ) → ℝ} (hf : DefFun L f) (hg : DefFun L g) : Def L fun x => f x ≤ g x :=
  (hL.lt hg hf).not.congr fun _ => not_lt

theorem add [Finite α] {f g : (α → ℝ) → ℝ} (hf : DefFun L f) (hg : DefFun L g) :
    DefFun L fun x => f x + g x := by
  have h : DefFun L fun x : Fin 2 → ℝ => x 0 + x 1 := by
    have h0 : Def L fun x : Fin 3 → ℝ => x 0 + x 1 = x 2 := hL.definable_add
    exact h0.preimage (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
  exact h.subst (F := fun x => ![f x, g x]) (by simp [Fin.forall_fin_two, hf, hg])

theorem mul [Finite α] {f g : (α → ℝ) → ℝ} (hf : DefFun L f) (hg : DefFun L g) :
    DefFun L fun x => f x * g x := by
  have h : DefFun L fun x : Fin 2 → ℝ => x 0 * x 1 := by
    have h0 : Def L fun x : Fin 3 → ℝ => x 0 * x 1 = x 2 := hL.definable_mul
    exact h0.preimage (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
  exact h.subst (F := fun x => ![f x, g x]) (by simp [Fin.forall_fin_two, hf, hg])

theorem neg [Finite α] {f : (α → ℝ) → ℝ} (hf : DefFun L f) : DefFun L fun x => -f x := by
  simpa using hL.mul (DefFun.const (-1)) hf

theorem sub [Finite α] {f g : (α → ℝ) → ℝ} (hf : DefFun L f) (hg : DefFun L g) :
    DefFun L fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hL.add hf (hL.neg hg)

theorem polynomial [Finite α] (P : MvPolynomial α ℝ) : DefFun L fun x => MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (DefFun.const a : DefFun L fun _ : α → ℝ => a)
  | add p q hp hq => simpa using hL.add hp hq
  | mul_X p i hp => simpa using hL.mul hp (DefFun.var i)

end IsOMinimalRealFieldExpansion

theorem OrdConnected.isFiniteUnionOfPointsAndIntervals {I : Set ℝ} (hI : I.OrdConnected) :
    I.IsFiniteUnionOfPointsAndIntervals := by
  have hoc : (interior I).OrdConnected := by
    rw [← isPreconnected_iff_ordConnected] at hI ⊢
    exact (hI.ordConnected.convex.interior).isPreconnected
  have hsub : I ⊆ interior I ∪ {sInf I, sSup I} := by
    intro x hx
    by_cases h : x ∈ interior I
    · exact Or.inl h
    right
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have h1 : ∃ a ∈ I, a < x := by
      by_contra hc
      push Not at hc
      exact hne.1 (le_antisymm (le_csInf ⟨x, hx⟩ hc) (csInf_le ⟨x, hc⟩ hx))
    have h2 : ∃ b ∈ I, x < b := by
      by_contra hc
      push Not at hc
      exact hne.2 (le_antisymm (le_csSup ⟨x, hc⟩ hx) (csSup_le ⟨x, hx⟩ hc))
    obtain ⟨a, ha, hax⟩ := h1
    obtain ⟨b, hb, hxb⟩ := h2
    exact h (mem_interior.2 ⟨Ioo a b, fun y hy => hI.out ha hb ⟨hy.1.le, hy.2.le⟩, isOpen_Ioo, hax, hxb⟩)
  have hopen : (interior I).IsOpenIntervalOrRay := by
    rcases (interior I).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]; exact .empty
    by_cases hb : BddBelow (interior I) <;> by_cases ha : BddAbove (interior I)
    · have : interior I = Ioo (sInf (interior I)) (sSup (interior I)) := by
        refine Subset.antisymm (fun y hy => ?_) (_root_.IsConnected.Ioo_csInf_csSup_subset ⟨⟨x, hx⟩, hoc.isPreconnected⟩ hb ha)
        obtain ⟨l, u, hy', hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (isOpen_interior.mem_nhds hy)
        obtain ⟨p, hp⟩ := exists_between hy'.1
        obtain ⟨q, hq⟩ := exists_between hy'.2
        exact ⟨(csInf_le hb (hlu ⟨hp.1, hp.2.trans hy'.2⟩)).trans_lt hp.2,
          hq.1.trans_le (le_csSup ha (hlu ⟨hy'.1.trans hq.1, hq.2⟩))⟩
      rw [this]; exact .Ioo _ _
    · have : interior I = Ioi (sInf (interior I)) := by
        refine Subset.antisymm (fun y hy => ?_) (IsPreconnected.Ioi_csInf_subset hoc.isPreconnected hb ha)
        obtain ⟨l, u, hy', hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (isOpen_interior.mem_nhds hy)
        obtain ⟨p, hp⟩ := exists_between hy'.1
        exact (csInf_le hb (hlu ⟨hp.1, hp.2.trans hy'.2⟩)).trans_lt hp.2
      rw [this]; exact .Ioi _
    · have : interior I = Iio (sSup (interior I)) := by
        refine Subset.antisymm (fun y hy => ?_) (IsPreconnected.Iio_csSup_subset hoc.isPreconnected hb ha)
        obtain ⟨l, u, hy', hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (isOpen_interior.mem_nhds hy)
        obtain ⟨q, hq⟩ := exists_between hy'.2
        exact hq.1.trans_le (le_csSup ha (hlu ⟨hy'.1.trans hq.1, hq.2⟩))
      rw [this]; exact .Iio _
    · rw [IsPreconnected.eq_univ_of_unbounded hoc.isPreconnected hb ha]; exact .univ
  have heq : I = interior I ∪ (I ∩ {sInf I, sSup I}) := by
    ext x
    constructor
    · intro hx
      rcases hsub hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact interior_subset h
      · exact h.1
  rw [heq]
  exact (IsFiniteUnionOfPointsAndIntervals.of_isOpenIntervalOrRay hopen).union
    (IsFiniteUnionOfPointsAndIntervals.of_finite ((toFinite _).subset inter_subset_right))

theorem IsFiniteUnionOfIntervals.isFiniteUnionOfPointsAndIntervals {s : Set ℝ}
    (hs : IsFiniteUnionOfIntervals s) : s.IsFiniteUnionOfPointsAndIntervals := by
  obtain ⟨F, hF, hI, rfl⟩ := hs
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using (IsFiniteUnionOfPointsAndIntervals.empty (M := ℝ))
  | insert _ _ ih =>
    rw [sUnion_insert]
    exact (OrdConnected.isFiniteUnionOfPointsAndIntervals (hI _ (mem_insert _ _))).union
      (ih fun I hI' => hI I (mem_insert_of_mem _ hI'))

/-- The definable sets of an o-minimal expansion of the ordered real field, in the form that the copied library
uses. -/
def IsOMinimalRealFieldExpansion.toStructure (hL : IsOMinimalRealFieldExpansion L) : Real.OMinimalStructure :=
  ⟨fun n => {A | (Set.univ : Set ℝ).Definable L A}, by
    refine ⟨fun n => Set.definable_empty, fun n A hA => Set.Definable.compl hA,
      fun n A B hA hB => Set.Definable.union hA hB, fun n A hA => Set.Definable.preimage_comp Fin.castSucc hA,
      fun n A hA => Set.Definable.preimage_comp Fin.succ hA, fun n A hA => ?_,
      fun n i j => hL.lt (DefFun.var i) (DefFun.var j),
      fun n P => (hL.polynomial P).eq (DefFun.const 0), fun A hA => ?_⟩
    · refine Def.ex (p := fun (x : Fin n → ℝ) t => Fin.snoc (α := fun _ => ℝ) x t ∈ A) ?_
      have h := Def.preimage (p := fun x => x ∈ A) hA
        (Fin.lastCases none (fun i => some i) : Fin (n + 1) → Option (Fin n))
      refine h.congr fun v => iff_of_eq (congrArg (· ∈ A) (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · refine IsFiniteUnionOfIntervals.isFiniteUnionOfPointsAndIntervals (hL.ominimal _ ?_)
      have h : Def L fun x : Fin 1 → ℝ => x ∈ A := hA
      refine h.congr fun x => iff_of_eq (congrArg (· ∈ A) (funext fun i => ?_))
      rw [Subsingleton.elim i 0]; simp⟩

/-- If all fibers of a definable family of subsets of the line are finite, their sizes are uniformly bounded. -/
theorem IsOMinimalRealFieldExpansion.exists_ncard_le (hL : IsOMinimalRealFieldExpansion L) [Finite α]
    {Z : (α → ℝ) → ℝ → Prop} (hZ : Def L fun v : Option α → ℝ => Z (v ∘ some) (v none))
    (hfin : ∀ b, {t | Z b t}.Finite) : ∃ N : ℕ, ∀ b, {t | Z b t}.ncard ≤ N := by
  obtain ⟨p, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let S : Set (Fin (p + 1) → ℝ) := {x | Z (fun a => x (Fin.castAdd 1 (e a))) (x (Fin.natAdd p 0))}
  have hS : hL.toStructure.IsDefinable S :=
    Def.preimage (α := Fin (p + 1)) hZ fun
      | none => Fin.natAdd p 0
      | some a => Fin.castAdd 1 (e a)
  obtain ⟨N, hN⟩ := Real.OMinimalStructure.exists_uniform_connectedComponent_bound hS
  refine ⟨N, fun b => ?_⟩
  obtain ⟨h1, h2⟩ := hN (b ∘ e.symm)
  have hset : {y : Fin 1 → ℝ | Fin.append (b ∘ e.symm) y ∈ S} = {y | Z b (y 0)} := by
    ext y
    simp only [S, mem_ofPred_eq, Fin.append_left, Fin.append_right, Function.comp_apply,
      Equiv.symm_apply_apply]
  simp only [hset] at h1 h2
  set T : Set (Fin 1 → ℝ) := {y | Z b (y 0)} with hT
  have hTfin : T.Finite := by
    refine ((hfin b).image fun t => fun _ : Fin 1 => t).subset fun y hy => ⟨y 0, hy, ?_⟩
    funext i; rw [Subsingleton.elim i 0]
  have hcomp : ∀ y ∈ T, connectedComponentIn T y = {y} := fun y hy => by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_connectedComponentIn hy))
    have hsub := isPreconnected_connectedComponentIn (F := T) (x := y)
    have hss : (connectedComponentIn T y).Subsingleton := by
      by_contra hc
      exact (IsPreconnected.infinite_of_nontrivial hsub (not_subsingleton_iff.1 hc))
        (hTfin.subset (connectedComponentIn_subset T y))
    exact fun z hz => hss hz (mem_connectedComponentIn hy)
  have hinj : InjOn (connectedComponentIn T) T := fun y hy z hz h => by
    rw [hcomp y hy, hcomp z hz] at h
    exact singleton_injective h
  rw [hinj.ncard_image] at h2
  refine le_trans ?_ h2
  refine ncard_le_ncard_of_injOn (fun t => fun _ : Fin 1 => t) (fun t ht => ht) ?_ hTfin
  exact fun s _ t _ h => congrFun h 0

/-- Definable choice of a point in each nonempty fiber of a definable set. -/
theorem IsOMinimalRealFieldExpansion.exists_choice (hL : IsOMinimalRealFieldExpansion L) [Finite α]
    {Z : (α → ℝ) → ℝ → Prop} (hZ : Def L fun v : Option α → ℝ => Z (v ∘ some) (v none)) :
    ∃ f : (α → ℝ) → ℝ, DefFun L f ∧ ∀ b, (∃ t, Z b t) → Z b (f b) := by
  obtain ⟨p, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let S : Set (Fin (p + 1) → ℝ) := {x | Z (fun a => x (Fin.castSucc (e a))) (x (Fin.last p))}
  have hS : hL.toStructure.IsDefinable S :=
    Def.preimage (α := Fin (p + 1)) hZ fun
      | none => Fin.last p
      | some a => Fin.castSucc (e a)
  obtain ⟨s, hs, hsel⟩ := Real.OMinimalStructure.exists_definableFun_skolem hS
  refine ⟨fun b => s (b ∘ e.symm), ?_, fun b ⟨t, ht⟩ => ?_⟩
  · have h1 : Def L fun z : Fin (p + 1) → ℝ => (Fin.init z : Fin p → ℝ) ∈ (Set.univ : Set (Fin p → ℝ)) ∧
        z (Fin.last p) = s (Fin.init z) := hs
    have h2 := Def.preimage h1
      (Fin.lastCases none (fun i => some (e.symm i)) : Fin (p + 1) → Option α)
    refine DefFun.of_graph (h2.congr fun v => ?_)
    have h3 : Fin.init (v ∘ (Fin.lastCases none (fun i => some (e.symm i)) : Fin (p + 1) → Option α)) =
        (v ∘ some) ∘ e.symm := by
      funext i; simp [Fin.init]
    simp only [mem_univ, true_and, h3]
    simp [eq_comm]
  · have h := hsel (b ∘ e.symm) ⟨t, by simpa [S] using ht⟩
    simpa [S] using h

/-- From the monotonicity theorem: outside a finite set, at every point the definable function of one variable is
continuous and is nondecreasing or nonincreasing on some neighborhood of that point. -/
theorem IsOMinimalRealFieldExpansion.exists_monotone_pieces (hL : IsOMinimalRealFieldExpansion L) {f : ℝ → ℝ}
    (hf : DefFun L fun x : Fin 1 → ℝ => f (x 0)) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ x ∉ F, ContinuousAt f x ∧
      ∃ a b, a < x ∧ x < b ∧ (MonotoneOn f (Ioo a b) ∨ AntitoneOn f (Ioo a b)) := by
  let D := hL.toStructure
  have hf' : (Set.univ : Set ℝ).DefinableFun D.lang fun x : Fin 1 → ℝ => f (x 0) := by
    have h : Def L fun v : Fin 2 → ℝ => f (v 0) = v 1 :=
      Def.preimage (α := Fin 2) (p := fun v : Option (Fin 1) → ℝ => f (v (some 0)) = v none) hf fun
        | none => 1
        | some _ => 0
    have h2 : (Set.univ : Set ℝ).Definable D.lang {v : Fin 2 → ℝ | f (v 0) = v 1} :=
      Real.OMinimalStructure.definable_lang_iff.2 h
    exact Set.Definable.preimage_comp (![some 0, none] : Fin 2 → Option (Fin 1)) h2
  obtain ⟨P, 𝒥, hP⟩ := FirstOrder.Language.exists_isMonotonicityPartition_of_definableFun hf'
    (Set.IsOpenIntervalOrRay.univ (M := ℝ))
  obtain ⟨-, hPfin, -, -, hJ, hun, hmono⟩ := hP
  refine ⟨P ∪ {x | ¬ ContinuousAt f x},
    hPfin.union (FirstOrder.Language.finite_not_continuousAt_of_definableFun hf'), fun x hx => ?_⟩
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hx
  refine ⟨hx.2, ?_⟩
  obtain ⟨J, hJ𝒥, hxJ⟩ : x ∈ ⋃₀ 𝒥 := by
    have := hun ▸ mem_univ x
    exact this.resolve_left hx.1
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hJ J hJ𝒥).2.1.isOpen.mem_nhds hxJ)
  refine ⟨a, b, hab.1, hab.2, ?_⟩
  rcases hmono J hJ𝒥 with ⟨c, hc⟩ | h | h
  · exact Or.inl fun y hy z hz _ => by rw [hc y (hsub hy), hc z (hsub hz)]
  · exact Or.inl (h.monotoneOn.mono hsub)
  · exact Or.inr (h.antitoneOn.mono hsub)

end NoUniformDegreeBoundCurvesThroughExtremePoints
