/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.DefinableSets
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Order.Monotone.Union

/-!
# Bounded alternation, and lists of nondecreasing functions

Two consequences of o-minimality are proved, for an o-minimal expansion of the ordered real field. First, along an
increasing sequence of real numbers the truth values of finitely many definable conditions change a bounded number
of times, uniformly in the parameters. Second, which is Lemma 2 of the written proof, a definable family of plane
sets with empty interior has a finite list of definable families of nondecreasing functions such that every finite
sequence in one of the sets that increases in both coordinates lies on the graphs of the functions for one choice of
parameters.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set

universe u v

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {α : Type}

/-- Every neighborhood of `t` contains a point where `p` holds and a point where it fails. -/
def ChangesAt (p : ℝ → Prop) (t : ℝ) : Prop :=
  ∀ a c, a < t → t < c → (∃ s, (a < s ∧ s < c) ∧ p s) ∧ ∃ s, (a < s ∧ s < c) ∧ ¬ p s

theorem changesAt_iff_mem_frontier {p : ℝ → Prop} {t : ℝ} : ChangesAt p t ↔ t ∈ frontier {s | p s} := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_nhds, mem_closure_iff_nhds]
  constructor
  · intro h
    refine ⟨fun U hU => ?_, fun U hU => ?_⟩ <;>
    · obtain ⟨a, c, hac, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
      obtain ⟨⟨s, hs, hp⟩, ⟨s', hs', hp'⟩⟩ := h a c hac.1 hac.2
      first | exact ⟨s, hsub hs, hp⟩ | exact ⟨s', hsub hs', hp'⟩
  · rintro ⟨h1, h2⟩ a c hat htc
    obtain ⟨s, hs, hp⟩ := h1 (Ioo a c) (Ioo_mem_nhds hat htc)
    obtain ⟨s', hs', hp'⟩ := h2 (Ioo a c) (Ioo_mem_nhds hat htc)
    exact ⟨⟨s, hs, hp⟩, ⟨s', hs', hp'⟩⟩

theorem inter_frontier_nonempty {J s : Set ℝ} (hJ : IsPreconnected J) (h1 : (J ∩ s).Nonempty)
    (h2 : (J ∩ sᶜ).Nonempty) : (J ∩ frontier s).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hno : ∀ x ∈ J, x ∈ closure s → x ∈ interior s := fun x hx hc => by
    by_contra hi
    have : x ∈ J ∩ frontier s := ⟨hx, hc, hi⟩
    rw [hne] at this
    exact this
  obtain ⟨x, hx, hxs⟩ := h1
  obtain ⟨y, hy, hys⟩ := h2
  obtain ⟨z, -, hz1, hz2⟩ := hJ (interior s) (closure s)ᶜ isOpen_interior isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases hc : z ∈ closure s
      · exact Or.inl (hno z hz hc)
      · exact Or.inr hc)
    ⟨x, hx, hno x hx (subset_closure hxs)⟩ ⟨y, hy, fun hc => hys (interior_subset (hno y hy hc))⟩
  exact hz2 (interior_subset_closure hz1)

/-- A condition whose truth value differs at the ends of an interval changes at some point of it. -/
theorem exists_changesAt {p : ℝ → Prop} {x y : ℝ} (hxy : x ≤ y) (h : ¬ (p x ↔ p y)) :
    ∃ t ∈ Icc x y, ChangesAt p t := by
  have hx : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hy : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have key : (Icc x y ∩ frontier {s | p s}).Nonempty := by
    by_cases hpx : p x
    · have hpy : ¬ p y := fun hpy => h ⟨fun _ => hpy, fun _ => hpx⟩
      exact inter_frontier_nonempty isPreconnected_Icc ⟨x, hx, hpx⟩ ⟨y, hy, hpy⟩
    · have hpy : p y := by
        by_contra hpy
        exact h ⟨fun h => absurd h hpx, fun h => absurd h hpy⟩
      exact inter_frontier_nonempty isPreconnected_Icc ⟨y, hy, hpy⟩ ⟨x, hx, hpx⟩
  obtain ⟨t, ht, htf⟩ := key
  exact ⟨t, ht, changesAt_iff_mem_frontier.2 htf⟩

namespace IsOMinimalRealFieldExpansion

variable (hL : IsOMinimalRealFieldExpansion L)
include hL

/-- The set of points where a definable condition changes is again definable, uniformly in parameters. -/
theorem def_changesAt [Finite α] {Z : (α → ℝ) → ℝ → Prop}
    (hZ : Def L fun v : Option α → ℝ => Z (v ∘ some) (v none)) :
    Def L fun v : Option α → ℝ => ChangesAt (Z (v ∘ some)) (v none) := by
  have h1 : Def L fun v : Option (Option (Option (Option α))) → ℝ =>
      Z (fun i => v (some (some (some (some i))))) (v none) :=
    hZ.preimage (fun | none => none | some i => some (some (some (some i))))
  have h2 : Def L fun v : Option (Option (Option (Option α))) → ℝ =>
      v (some (some none)) < v none ∧ v none < v (some none) :=
    (hL.lt (.var _) (.var _)).and (hL.lt (.var _) (.var _))
  refine Def.all (p := fun v a => ∀ c, a < v none → v none < c → _) ?_
  refine Def.all (p := fun (v : Option (Option α) → ℝ) c => v none < v (some none) → v (some none) < c → _) ?_
  refine (hL.lt (.var (some none)) (.var (some (some none)))).imp
    ((hL.lt (.var (some (some none))) (.var none)).imp ?_)
  exact (Def.ex (h2.and h1)).and (Def.ex (h2.and h1.not))

/-- A definable set of real numbers changes only at finitely many points. -/
theorem finite_changesAt {p : ℝ → Prop} (hp : Def L fun v : Fin 1 → ℝ => p (v 0)) :
    {t | ChangesAt p t}.Finite := by
  have h := (IsFiniteUnionOfIntervals.isFiniteUnionOfPointsAndIntervals
    (hL.ominimal {t | p t} hp)).finite_frontier
  exact h.subset fun t ht => changesAt_iff_mem_frontier.1 ht

theorem fiber [Finite α] {Z : (α → ℝ) → ℝ → Prop}
    (hZ : Def L fun v : Option α → ℝ => Z (v ∘ some) (v none)) (b : α → ℝ) :
    Def L fun v : Fin 1 → ℝ => Z b (v 0) :=
  hZ.subst (F := fun (v : Fin 1 → ℝ) i => i.elim (v 0) b) fun i => by
    cases i with
    | none => exact DefFun.var 0
    | some a => exact DefFun.const _

theorem finite_changesAt_fiber [Finite α] {Z : (α → ℝ) → ℝ → Prop}
    (hZ : Def L fun v : Option α → ℝ => Z (v ∘ some) (v none)) (b : α → ℝ) :
    {t | ChangesAt (Z b) t}.Finite :=
  hL.finite_changesAt (hL.fiber hZ b)

/-- For finitely many definable conditions there is a number `J` such that, for all values of the parameters,
among `J + 1` successive disjoint pairs of arguments there is one at whose two members all the conditions have
the same truth value. -/
theorem exists_alternation_bound [Finite α] {ι : Type} [Finite ι] {Z : ι → (α → ℝ) → ℝ → Prop}
    (hZ : ∀ i, Def L fun v : Option α → ℝ => Z i (v ∘ some) (v none)) :
    ∃ J : ℕ, ∀ (b : α → ℝ) (lo hi : ℕ → ℝ), (∀ k ≤ J, lo k < hi k) → (∀ k < J, hi k < lo (k + 1)) →
      ∃ k ≤ J, ∀ i, Z i b (lo k) ↔ Z i b (hi k) := by
  have hW : Def L fun v : Option α → ℝ => ∃ i, ChangesAt (Z i (v ∘ some)) (v none) :=
    Def.exFinite fun i => hL.def_changesAt (hZ i)
  have hfin : ∀ b, {t | ∃ i, ChangesAt (Z i b) t}.Finite := fun b => by
    have : {t | ∃ i, ChangesAt (Z i b) t} = ⋃ i, {t | ChangesAt (Z i b) t} := by ext t; simp
    rw [this]
    exact finite_iUnion fun i => hL.finite_changesAt_fiber (hZ i) b
  obtain ⟨J, hJ⟩ := hL.exists_ncard_le (Z := fun b t => ∃ i, ChangesAt (Z i b) t) hW hfin
  refine ⟨J, fun b lo hi h1 h2 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hex : ∀ k : Fin (J + 1), ∃ t ∈ Icc (lo k) (hi k), ∃ i, ChangesAt (Z i b) t := fun k => by
    obtain ⟨i, hi'⟩ := hcon k (Nat.lt_succ_iff.1 k.2)
    obtain ⟨t, ht, hc⟩ := exists_changesAt (p := Z i b) (h1 k (Nat.lt_succ_iff.1 k.2)).le (by tauto)
    exact ⟨t, ht, i, hc⟩
  choose t ht hc using hex
  have hstep : ∀ k (hk : k < J), t ⟨k, by omega⟩ < t ⟨k + 1, by omega⟩ := fun k hk =>
    ((ht ⟨k, by omega⟩).2.trans_lt (h2 k hk)).trans_le (ht ⟨k + 1, by omega⟩).1
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun k => hstep k k.2
  have hcard : (range t).ncard = J + 1 := by
    rw [ncard_range_of_injective hmono.injective, Nat.card_fin]
  have hle := (ncard_le_ncard (s := range t) (t := {t | ∃ i, ChangesAt (Z i b) t})
    (range_subset_iff.2 hc) (hfin b)).trans (hJ b)
  omega

end IsOMinimalRealFieldExpansion

/-! ## Local monotonicity -/

/-- A function that is nondecreasing near each point of a closed interval is nondecreasing on it. -/
theorem monotoneOn_Icc_of_local {f : ℝ → ℝ} {x y : ℝ}
    (h : ∀ t ∈ Icc x y, ∃ a c, a < t ∧ t < c ∧ MonotoneOn f (Ioo a c)) : MonotoneOn f (Icc x y) := by
  rcases lt_or_ge y x with hxy | hxy
  · rw [Icc_eq_empty (not_le.2 hxy)]; exact fun _ h => h.elim
  let T : Set ℝ := {t | t ∈ Icc x y ∧ MonotoneOn f (Icc x t)}
  have hxT : x ∈ T := ⟨⟨le_rfl, hxy⟩, by rw [Icc_self]; exact fun a ha b hb _ => by rw [ha, hb]⟩
  have hbd : BddAbove T := ⟨y, fun t ht => ht.1.2⟩
  have hs : sSup T ∈ Icc x y := ⟨le_csSup hbd hxT, csSup_le ⟨x, hxT⟩ fun t ht => ht.1.2⟩
  obtain ⟨a, c, ha, hc, hm⟩ := h _ hs
  obtain ⟨t, htT, hat⟩ := exists_lt_of_lt_csSup ⟨x, hxT⟩ ha
  have hts : t ≤ sSup T := le_csSup hbd htT
  have hext : ∀ t' ∈ Icc t y, t' < c → t' ∈ T := fun t' ht' ht'c => by
    refine ⟨⟨htT.1.1.trans ht'.1, ht'.2⟩, ?_⟩
    rw [← Icc_union_Icc_eq_Icc htT.1.1 ht'.1]
    exact MonotoneOn.union_right htT.2 (hm.mono fun z hz => ⟨hat.trans_le hz.1, hz.2.trans_lt ht'c⟩)
      ⟨⟨htT.1.1, le_rfl⟩, fun z hz => hz.2⟩ ⟨⟨le_rfl, ht'.1⟩, fun z hz => hz.1⟩
  have hsy : sSup T = y := by
    by_contra hne
    have hlt : sSup T < y := lt_of_le_of_ne hs.2 hne
    obtain ⟨t', h1, h2⟩ := exists_between (lt_min hlt hc)
    have := le_csSup hbd (hext t' ⟨hts.trans h1.le, (h2.trans_le (min_le_left _ _)).le⟩
      (h2.trans_le (min_le_right _ _)))
    exact absurd h1 (not_lt.2 this)
  exact (hext y ⟨hts.trans hs.2, le_rfl⟩ (hsy ▸ hc)).2

theorem antitoneOn_Icc_of_local {f : ℝ → ℝ} {x y : ℝ}
    (h : ∀ t ∈ Icc x y, ∃ a c, a < t ∧ t < c ∧ AntitoneOn f (Ioo a c)) : AntitoneOn f (Icc x y) := by
  have := monotoneOn_Icc_of_local (f := fun t => -f t) (x := x) (y := y) fun t ht => by
    obtain ⟨a, c, h1, h2, h3⟩ := h t ht
    exact ⟨a, c, h1, h2, h3.neg⟩
  exact fun a ha b hb hab => neg_le_neg_iff.1 (this ha hb hab)

/-! ## Lists of nondecreasing functions -/

/-- Any two different points of `C` increase in both coordinates. -/
def IsIncreasing (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

theorem IsIncreasing.mono {C D : Finset (ℝ × ℝ)} (h : IsIncreasing C) (hD : D ⊆ C) : IsIncreasing D :=
  fun p hp q hq => h p (hD hp) q (hD hq)

theorem IsIncreasing.injOn {C : Finset (ℝ × ℝ)} (h : IsIncreasing C) :
    InjOn Prod.fst (C : Set (ℝ × ℝ)) := fun p hp q hq hpq => by
  by_contra hne
  rcases h p hp q hq hne with h | h
  · exact h.1.ne hpq
  · exact h.1.ne' hpq

/-- The family `E` of plane sets has a finite list of definable families of nondecreasing functions, such that
for each increasing finite set in a member of `E` one choice of parameters puts all its points on graphs from
the list. -/
def HasMonotoneList (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (E : (α → ℝ) → ℝ → ℝ → Prop) : Prop :=
  ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (h : ι → (κ → ℝ) → ℝ → ℝ),
    (∀ i θ, Monotone (h i θ)) ∧ (∀ i, DefFun L fun v : Option κ → ℝ => h i (v ∘ some) (v none)) ∧
    ∀ b (C : Finset (ℝ × ℝ)), IsIncreasing C → (∀ p ∈ C, E b p.1 p.2) →
      ∃ θ, ∀ p ∈ C, ∃ i, h i θ p.1 = p.2

/-- If each point of the family lies in one of finitely many families with lists, it has a list. -/
theorem HasMonotoneList.of_cover {ι₀ : Type} [Finite ι₀] {E : (α → ℝ) → ℝ → ℝ → Prop}
    {F : ι₀ → (α → ℝ) → ℝ → ℝ → Prop} (hF : ∀ i, HasMonotoneList L (F i))
    (hE : ∀ b x y, E b x y → ∃ i, F i b x y) : HasMonotoneList L E := by
  classical
  choose ι κ hι hκ h hm hd hs using hF
  refine ⟨Σ i, ι i, Σ i, κ i, inferInstance, inferInstance, fun i θ => h i.1 i.2 fun k => θ ⟨i.1, k⟩,
    fun i θ => hm _ _ _, fun i => ?_, fun b C hC hCE => ?_⟩
  · exact (hd i.1 i.2).preimage (α := Option (Σ i, κ i)) fun
      | none => none
      | some k => some ⟨i.1, k⟩
  · choose θ hθ using fun i => hs i b (C.filter fun p => F i b p.1 p.2) (hC.mono (Finset.filter_subset _ _))
      fun p hp => (Finset.mem_filter.1 hp).2
    refine ⟨fun k => θ k.1 k.2, fun p hp => ?_⟩
    obtain ⟨i, hi⟩ := hE _ _ _ (hCE p hp)
    obtain ⟨j, hj⟩ := hθ i p (Finset.mem_filter.2 ⟨hp, hi⟩)
    exact ⟨⟨i, j⟩, hj⟩

/-- If the points of each member have boundedly many abscissas, constant functions suffice. -/
theorem HasMonotoneList.of_ncard_le {E : (α → ℝ) → ℝ → ℝ → Prop} {V : (α → ℝ) → ℝ → Prop} {N : ℕ}
    (hEV : ∀ b x y, E b x y → V b x) (hfin : ∀ b, {x | V b x}.Finite) (hN : ∀ b, {x | V b x}.ncard ≤ N) :
    HasMonotoneList L E := by
  classical
  refine ⟨Fin N, Fin N, inferInstance, inferInstance, fun i θ _ => θ i, fun i θ => monotone_const,
    fun i => DefFun.var (some i), fun b C hC hCE => ?_⟩
  have hcard : C.card ≤ N := by
    refine le_trans ?_ (hN b)
    rw [← ncard_coe_finset, ← hC.injOn.ncard_image]
    refine ncard_le_ncard ?_ (hfin b)
    rintro _ ⟨p, hp, rfl⟩
    exact hEV _ _ _ (hCE p hp)
  let e := C.equivFin
  refine ⟨fun i => if hi : (i : ℕ) < C.card then (e.symm ⟨i, hi⟩).1.2 else 0, fun p hp => ?_⟩
  refine ⟨⟨e ⟨p, hp⟩, (e ⟨p, hp⟩).2.trans_le hcard⟩, ?_⟩
  simp

/-- The projection to `[lo, hi]` followed by the function `f` if `lo ≤ hi` and `f` is nondecreasing on `[lo, hi]`,
and the zero function otherwise. -/
def clamped (f : ℝ → ℝ) (lo hi x : ℝ) : ℝ :=
  open Classical in if lo ≤ hi ∧ MonotoneOn f (Icc lo hi) then f (max lo (min x hi)) else 0

theorem monotone_clamped (f : ℝ → ℝ) (lo hi : ℝ) : Monotone (clamped f lo hi) := by
  intro x y hxy
  unfold clamped
  split_ifs with h
  · have hmem : ∀ z, max lo (min z hi) ∈ Icc lo hi := fun z => ⟨le_max_left _ _, max_le h.1 (min_le_right _ _)⟩
    exact h.2 (hmem x) (hmem y) (max_le_max le_rfl (min_le_min hxy le_rfl))
  · exact le_rfl

theorem clamped_eq {f : ℝ → ℝ} {lo hi x : ℝ} (h : MonotoneOn f (Icc lo hi)) (hx : x ∈ Icc lo hi) :
    clamped f lo hi x = f x := by
  rw [clamped, ite_eq_left ⟨hx.1.trans hx.2, h⟩, min_eq_left hx.2, max_eq_right hx.1]

namespace IsOMinimalRealFieldExpansion

variable (hL : IsOMinimalRealFieldExpansion L)
include hL

/-- The graphs of a definable family of functions of one variable have a list. A list index records how many
points of a finite exceptional set lie below the argument, and whether the argument is one of these points. -/
theorem hasMonotoneList_graph [Finite α] {f : (α → ℝ) → ℝ → ℝ}
    (hf : DefFun L fun v : Option α → ℝ => f (v ∘ some) (v none)) :
    HasMonotoneList L fun b x y => y = f b x := by
  classical
  let Up : (α → ℝ) → ℝ → Prop := fun b x => ∃ a c, a < x ∧ x < c ∧ MonotoneOn (f b) (Ioo a c)
  let Dn : (α → ℝ) → ℝ → Prop := fun b x => ∃ a c, a < x ∧ x < c ∧ AntitoneOn (f b) (Ioo a c)
  have hfv : ∀ {γ : Type} [Finite γ] (g : α → γ) (t : γ), DefFun L fun v : γ → ℝ => f (v ∘ g) (v t) :=
    fun g t => hf.preimage (fun | none => t | some a => g a)
  have hUp : Def L fun v : Option α → ℝ => Up (v ∘ some) (v none) := by
    refine Def.ex (Def.ex ((hL.lt (.var _) (.var _)).and ((hL.lt (.var _) (.var _)).and ?_)))
    refine (Def.all (p := fun v s => (v (some none) < s ∧ s < v none) → ∀ t, (v (some none) < t ∧ t < v none) →
      s ≤ t → f (fun a => v (some (some (some a)))) s ≤ f (fun a => v (some (some (some a)))) t) ?_).congr
      fun v => ⟨fun h s hs t ht => h s hs t ht, fun h s hs t ht => h hs ht⟩
    refine ((hL.lt (.var _) (.var _)).and (hL.lt (.var _) (.var _))).imp (Def.all ?_)
    exact ((hL.lt (.var _) (.var _)).and (hL.lt (.var _) (.var _))).imp
      ((hL.le (.var _) (.var _)).imp (hL.le (hfv _ _) (hfv _ _)))
  have hDn : Def L fun v : Option α → ℝ => Dn (v ∘ some) (v none) := by
    refine Def.ex (Def.ex ((hL.lt (.var _) (.var _)).and ((hL.lt (.var _) (.var _)).and ?_)))
    refine (Def.all (p := fun v s => (v (some none) < s ∧ s < v none) → ∀ t, (v (some none) < t ∧ t < v none) →
      s ≤ t → f (fun a => v (some (some (some a)))) t ≤ f (fun a => v (some (some (some a)))) s) ?_).congr
      fun v => ⟨fun h s hs t ht => h s hs t ht, fun h s hs t ht => h hs ht⟩
    refine ((hL.lt (.var _) (.var _)).and (hL.lt (.var _) (.var _))).imp (Def.all ?_)
    exact ((hL.lt (.var _) (.var _)).and (hL.lt (.var _) (.var _))).imp
      ((hL.le (.var _) (.var _)).imp (hL.le (hfv _ _) (hfv _ _)))
  let Br : (α → ℝ) → ℝ → Prop := fun b x =>
    ¬ (Up b x ∨ Dn b x) ∨ ChangesAt (Up b) x ∨ ChangesAt (Dn b) x
  have hBr : Def L fun v : Option α → ℝ => Br (v ∘ some) (v none) :=
    (hUp.or hDn).not.or ((hL.def_changesAt hUp).or (hL.def_changesAt hDn))
  have hfin : ∀ b, {x | Br b x}.Finite := fun b => by
    obtain ⟨F, hF, hFx⟩ := hL.exists_monotone_pieces (f := f b) (by
      refine hf.subst (F := fun (v : Fin 1 → ℝ) i => i.elim (v 0) b) fun i => ?_
      cases i with
      | none => exact DefFun.var 0
      | some a => exact DefFun.const _)
    refine (hF.union ((hL.finite_changesAt_fiber hUp b).union (hL.finite_changesAt_fiber hDn b))).subset ?_
    rintro x (h | h | h)
    · left
      by_contra hx
      obtain ⟨-, a, c, h1, h2, h3⟩ := hFx x hx
      exact h (h3.imp (fun h3 => ⟨a, c, h1, h2, h3⟩) fun h3 => ⟨a, c, h1, h2, h3⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨N, hN⟩ := hL.exists_ncard_le hBr hfin
  let below : (α → ℝ) → ℝ → Set ℝ := fun b x => {t | Br b t ∧ t < x}
  have hbfin : ∀ b x, (below b x).Finite := fun b x => (hfin b).subset fun t ht => ht.1
  let cls : (α → ℝ) → ℝ → Fin (N + 1) × Bool := fun b x =>
    (⟨(below b x).ncard, Nat.lt_succ_of_le ((ncard_le_ncard (fun t ht => ht.1) (hfin b)).trans (hN b))⟩,
      decide (Br b x))
  have hcls : ∀ b x y, x < y → cls b x = cls b y → ∀ t ∈ Icc x y, ¬ Br b t := by
    intro b x y hxy hc t ht hBt
    have h1 : (below b x).ncard = (below b y).ncard := congrArg (fun c => (c.1 : ℕ)) hc
    have h2 : (Br b x ↔ Br b y) := by simpa [cls] using congrArg Prod.snd hc
    have h3 : below b x = below b y :=
      eq_of_subset_of_ncard_le (fun s hs => ⟨hs.1, hs.2.trans hxy⟩) h1.ge (hbfin b y)
    have h4 : ∀ s, Br b s → s < y → s < x := fun s hs hsy => (h3 ▸ (show s ∈ below b y from ⟨hs, hsy⟩)).2
    rcases ht.2.lt_or_eq with h | rfl
    · exact absurd (h4 t hBt h) (not_lt.2 ht.1)
    · exact absurd (h4 x (h2.2 hBt) hxy) (lt_irrefl _)
  have hinc : ∀ b x y, x < y → cls b x = cls b y → f b x < f b y → MonotoneOn (f b) (Icc x y) := by
    intro b x y hxy hc hfxy
    have hno := hcls b x y hxy hc
    have hconst : ∀ p : ℝ → Prop, (∀ t, ChangesAt p t → Br b t) → p x → ∀ t ∈ Icc x y, p t := by
      intro p hp hpx t ht
      by_contra hpt
      obtain ⟨s, hs, hcs⟩ := exists_changesAt (p := p) ht.1 (by tauto)
      exact hno s ⟨hs.1, hs.2.trans ht.2⟩ (hp s hcs)
    have hx : Up b x ∨ Dn b x := by
      by_contra h
      exact hno x ⟨le_rfl, hxy.le⟩ (Or.inl h)
    rcases hx with hx | hx
    · exact monotoneOn_Icc_of_local (hconst (Up b) (fun t ht => Or.inr (Or.inl ht)) hx)
    · have := antitoneOn_Icc_of_local (hconst (Dn b) (fun t ht => Or.inr (Or.inr ht)) hx)
      exact absurd (this ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.le) (not_le.2 hfxy)
  let ι := Fin (N + 1) × Bool
  refine ⟨ι, α ⊕ (ι × Bool), inferInstance, inferInstance,
    fun i θ => clamped (f (θ ∘ Sum.inl)) (θ (Sum.inr (i, false))) (θ (Sum.inr (i, true))),
    fun i θ => monotone_clamped _ _ _, fun i => ?_, fun b C hC hCE => ?_⟩
  · unfold clamped
    refine DefFun.ite ((hL.le (.var _) (.var _)).and ?_) ?_ (.const 0)
    · refine (Def.all (p := fun v s => (v (some (Sum.inr (i, false))) ≤ s ∧ s ≤ v (some (Sum.inr (i, true)))) →
        ∀ t, (v (some (Sum.inr (i, false))) ≤ t ∧ t ≤ v (some (Sum.inr (i, true)))) → s ≤ t →
        f (fun a => v (some (Sum.inl a))) s ≤ f (fun a => v (some (Sum.inl a))) t) ?_).congr
        fun v => ⟨fun h s hs t ht => h s hs t ht, fun h s hs t ht => h hs ht⟩
      refine ((hL.le (.var _) (.var _)).and (hL.le (.var _) (.var _))).imp (Def.all ?_)
      exact ((hL.le (.var _) (.var _)).and (hL.le (.var _) (.var _))).imp
        ((hL.le (.var _) (.var _)).imp (hL.le (hfv _ _) (hfv _ _)))
    · have hmin : ∀ {γ : Type} [Finite γ] {p q : (γ → ℝ) → ℝ}, DefFun L p → DefFun L q →
          DefFun L fun v => min (p v) (q v) := fun hp hq => by
        simpa only [min_def] using DefFun.ite (hL.le hp hq) hp hq
      have hmax : ∀ {γ : Type} [Finite γ] {p q : (γ → ℝ) → ℝ}, DefFun L p → DefFun L q →
          DefFun L fun v => max (p v) (q v) := fun hp hq => by
        simpa only [max_def] using DefFun.ite (hL.le hp hq) hq hp
      refine hf.subst (F := fun (v : Option (α ⊕ (ι × Bool)) → ℝ) j => j.elim
        (max (v (some (Sum.inr (i, false)))) (min (v none) (v (some (Sum.inr (i, true))))))
        fun a => v (some (Sum.inl a))) fun j => ?_
      cases j with
      | none => exact hmax (.var _) (hmin (.var _) (.var _))
      | some a => exact .var _
  · let Ci : ι → Finset ℝ := fun i => (C.filter fun p => cls b p.1 = i).image Prod.fst
    have hCi : ∀ i, ∃ lo hi : ℝ, ∀ p ∈ C, cls b p.1 = i → p.1 ∈ Icc lo hi ∧ MonotoneOn (f b) (Icc lo hi) := by
      intro i
      rcases (Ci i).eq_empty_or_nonempty with h0 | hne
      · refine ⟨0, 0, fun p hp hpi => ?_⟩
        have : p.1 ∈ Ci i := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hpi⟩)
        simp [h0] at this
      · refine ⟨(Ci i).min' hne, (Ci i).max' hne, fun p hp hpi => ?_⟩
        have hpm : p.1 ∈ Ci i := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hpi⟩)
        refine ⟨⟨Finset.min'_le _ _ hpm, Finset.le_max' _ _ hpm⟩, ?_⟩
        obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
        obtain ⟨r, hr, hre⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
        rw [Finset.mem_filter] at hq hr
        rcases (Finset.min'_le_max' (Ci i) hne).lt_or_eq with hlt | heq
        · rw [← hqe, ← hre] at hlt ⊢
          refine hinc b _ _ hlt (hq.2.trans hr.2.symm) ?_
          have hne' : q ≠ r := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          rw [← hCE q hq.1, ← hCE r hr.1]
          rcases hC q hq.1 r hr.1 hne' with h | h
          · exact h.2
          · exact absurd h.1 (not_lt.2 hlt.le)
        · rw [heq, Icc_self]
          exact fun a ha c hc _ => by rw [ha, hc]
    choose lo hi hlh using hCi
    refine ⟨Sum.elim b fun j => if j.2 then hi j.1 else lo j.1, fun p hp => ⟨cls b p.1, ?_⟩⟩
    obtain ⟨h1, h2⟩ := hlh (cls b p.1) p hp rfl
    simpa [clamped_eq h2 h1] using (hCE p hp).symm

/-- A definable family with uniformly bounded finite fibers over the line is covered by finitely many graphs. -/
theorem exists_graph_cover [Finite α] (N : ℕ) {E : (α → ℝ) → ℝ → Prop}
    (hE : Def L fun v : Option α → ℝ => E (v ∘ some) (v none)) (hfin : ∀ b, {y | E b y}.Finite)
    (hN : ∀ b, {y | E b y}.ncard ≤ N) :
    ∃ f : Fin N → (α → ℝ) → ℝ, (∀ i, DefFun L (f i)) ∧ ∀ b y, E b y → ∃ i, y = f i b := by
  induction N generalizing E with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun b y hy => ?_⟩
    have : {y | E b y} = ∅ := (ncard_eq_zero (hfin b)).1 (Nat.le_zero.1 (hN b))
    exact absurd (show y ∈ {y | E b y} from hy) (by rw [this]; exact fun h => h)
  | succ N ih =>
    obtain ⟨g, hg, hgE⟩ := hL.exists_choice hE
    have hg' : DefFun L fun v : Option α → ℝ => g (v ∘ some) := hg.preimage some
    obtain ⟨f, hf, hfE⟩ := ih (E := fun b y => E b y ∧ ¬ y = g b) (hE.and (DefFun.eq (.var _) hg').not)
      (fun b => (hfin b).subset fun y hy => hy.1) fun b => by
        rcases {y | E b y}.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
        · have : {y | E b y ∧ ¬ y = g b} = ∅ := by
            refine eq_empty_of_forall_notMem fun y hy => ?_
            have : y ∈ {y | E b y} := hy.1
            rw [h0] at this
            exact this
          rw [this]; simp
        · have h1 := ncard_sdiff_singleton_of_mem (show g b ∈ {y | E b y} from hgE b ⟨y, hy⟩)
          have h2 : {y | E b y ∧ ¬ y = g b} = {y | E b y} \ {g b} := rfl
          rw [h2, h1]
          have := hN b
          omega
    refine ⟨Fin.cons g f, fun i => Fin.cases hg hf i, fun b y hy => ?_⟩
    by_cases h : y = g b
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := hfE b y ⟨hy, h⟩
      exact ⟨i.succ, hi⟩

/-- In a definable plane set with empty interior only finitely many vertical lines contain an interval. -/
theorem finite_vertical {E : ℝ → ℝ → Prop} (hE : Def L fun v : Fin 2 → ℝ => E (v 0) (v 1))
    (hint : interior {p : ℝ × ℝ | E p.1 p.2} = ∅) :
    {x | ∃ l c, l < c ∧ ∀ y, l < y ∧ y < c → E x y}.Finite := by
  by_contra hinf
  have hE' : ∀ {γ : Type} [Finite γ] (s t : γ), Def L fun v : γ → ℝ => E (v s) (v t) := fun s t =>
    hE.preimage ![s, t]
  have hV : Def L fun v : Option (Option (Fin 1)) → ℝ =>
      v (some none) < v none ∧ ∀ y, v (some none) < y ∧ y < v none → E (v (some (some 0))) y :=
    (hL.lt (.var _) (.var _)).and (Def.all (((hL.lt (.var _) (.var _)).and (hL.lt (.var _) (.var _))).imp
      (hE' _ _)))
  have hV1 : Def L fun v : Option (Fin 1) → ℝ =>
      ∃ c, v none < c ∧ ∀ y, v none < y ∧ y < c → E (v (some 0)) y := Def.ex hV
  obtain ⟨l, hl, hlE⟩ := hL.exists_choice
    (Z := fun (v : Fin 1 → ℝ) s => ∃ c, s < c ∧ ∀ y, s < y ∧ y < c → E (v 0) y) hV1
  have hV2 : Def L fun v : Option (Fin 1) → ℝ =>
      l (v ∘ some) < v none ∧ ∀ y, l (v ∘ some) < y ∧ y < v none → E (v (some 0)) y := by
    have hl' : DefFun L fun v : Option (Option (Fin 1)) → ℝ => l (fun i => v (some (some i))) :=
      hl.preimage fun i => some (some i)
    exact (hL.lt (hl.preimage some) (.var _)).and
      (Def.all (((hL.lt hl' (.var _)).and (hL.lt (.var _) (.var _))).imp (hE' _ _)))
  obtain ⟨c, hc, hcE⟩ := hL.exists_choice
    (Z := fun (v : Fin 1 → ℝ) t => l v < t ∧ ∀ y, l v < y ∧ y < t → E (v 0) y) hV2
  have hone : ∀ g : (Fin 1 → ℝ) → ℝ, DefFun L g → DefFun L fun v : Fin 1 → ℝ => g fun _ => v 0 := fun g hg => by
    refine hg.preimage (α := Fin 1) (fun _ => 0)
  obtain ⟨F, hF, hFx⟩ := hL.exists_monotone_pieces (f := fun x => l fun _ => x) (hone l hl)
  obtain ⟨G, hG, hGx⟩ := hL.exists_monotone_pieces (f := fun x => c fun _ => x) (hone c hc)
  obtain ⟨u, w, huw, hsub⟩ := (IsFiniteUnionOfIntervals.isFiniteUnionOfPointsAndIntervals (hL.ominimal
    {x | ∃ l c, l < c ∧ ∀ y, l < y ∧ y < c → E x y} (by
      exact Def.ex (p := fun (v : Fin 1 → ℝ) l => ∃ c, l < c ∧ ∀ y, l < y ∧ y < c → E (v 0) y) hV1))).infinite_iff_exists_Ioo_subset.1 hinf
  obtain ⟨x, hx, hxFG⟩ := (Ioo_infinite huw).exists_notMem_finite (hF.union hG)
  simp only [mem_union, not_or] at hxFG
  have hcl := (hFx x hxFG.1).1
  have hcc := (hGx x hxFG.2).1
  have hprop : ∀ x ∈ Ioo u w, (l fun _ => x) < (c fun _ => x) ∧
      ∀ y, (l fun _ => x) < y ∧ y < (c fun _ => x) → E x y := fun x hx => by
    obtain ⟨l', c', h⟩ := hsub hx
    exact hcE _ (hlE (fun _ => x) ⟨l', c', h⟩)
  obtain ⟨p, hp1, hp2⟩ := exists_between (hprop x hx).1
  obtain ⟨q, hq1, hq2⟩ := exists_between hp2
  have hnhds : ∀ᶠ z in nhds x, z ∈ Ioo u w ∧ (l fun _ => z) < p ∧ q < c fun _ => z :=
    Filter.Eventually.and (Ioo_mem_nhds hx.1 hx.2) ((hcl.eventually (Iio_mem_nhds hp1)).and (hcc.eventually (Ioi_mem_nhds hq2)))
  obtain ⟨m, hm1, hm2⟩ := exists_between hq1
  have : (x, m) ∈ interior {p : ℝ × ℝ | E p.1 p.2} := by
    rw [mem_interior_iff_mem_nhds, nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hnhds (Ioo_mem_nhds hm1 hm2)) ?_
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    exact (hprop z hz.1).2 y ⟨hz.2.1.trans hy.1, hy.2.trans hz.2.2⟩
  rw [hint] at this
  exact this

/-- Lemma 2 of the written proof: a family of plane sets with empty interior that is definable in an o-minimal
expansion of the ordered real field has a finite list of definable families of nondecreasing functions through its
increasing finite sets. -/
theorem hasMonotoneList [Finite α] {E : (α → ℝ) → ℝ → ℝ → Prop}
    (hE : Def L fun v : Option (Option α) → ℝ => E (fun a => v (some (some a))) (v (some none)) (v none))
    (hint : ∀ b, interior {p : ℝ × ℝ | E b p.1 p.2} = ∅) : HasMonotoneList L E := by
  let V : (α → ℝ) → ℝ → Prop := fun b x => ∃ l c, l < c ∧ ∀ y, l < y ∧ y < c → E b x y
  have hE' : ∀ {γ : Type} [Finite γ] (g : α → γ) (s t : γ), Def L fun v : γ → ℝ => E (v ∘ g) (v s) (v t) :=
    fun g s t => hE.preimage (fun | none => t | some none => s | some (some a) => g a)
  have hV : Def L fun v : Option α → ℝ => V (v ∘ some) (v none) :=
    Def.ex (Def.ex ((hL.lt (.var _) (.var _)).and (Def.all
      (((hL.lt (.var _) (.var _)).and (hL.lt (.var _) (.var _))).imp (hE' _ _ _)))))
  have hfix : ∀ b, Def L fun v : Fin 2 → ℝ => E b (v 0) (v 1) := fun b =>
    hE.subst (F := fun (v : Fin 2 → ℝ) i => i.elim (v 1) fun i => i.elim (v 0) b) fun i => by
      rcases i with _ | _ | a
      · exact .var _
      · exact .var _
      · exact .const _
  have hVfin : ∀ b, {x | V b x}.Finite := fun b => hL.finite_vertical (hfix b) (hint b)
  obtain ⟨N₁, hN₁⟩ := hL.exists_ncard_le hV hVfin
  let E' : (Option α → ℝ) → ℝ → Prop := fun w y => E (w ∘ some) (w none) y ∧ ¬ V (w ∘ some) (w none)
  have hEd : Def L fun v : Option (Option α) → ℝ => E' (v ∘ some) (v none) :=
    Def.and hE (Def.not (hV.preimage some))
  have hEfin : ∀ w, {y | E' w y}.Finite := fun w => by
    by_contra hinf
    have h1 : Def L fun v : Fin 1 → ℝ => E' w (v 0) := hL.fiber hEd w
    obtain ⟨l, c, hlc, hsub⟩ := (IsFiniteUnionOfIntervals.isFiniteUnionOfPointsAndIntervals
      (hL.ominimal {y | E' w y} h1)).infinite_iff_exists_Ioo_subset.1 hinf
    obtain ⟨y, hy⟩ := exists_between hlc
    exact (hsub hy).2 ⟨l, c, hlc, fun z hz => (hsub hz).1⟩
  obtain ⟨N₂, hN₂⟩ := hL.exists_ncard_le hEd hEfin
  obtain ⟨f, hf, hfE⟩ := hL.exists_graph_cover N₂ hEd hEfin hN₂
  have hlist1 : HasMonotoneList L fun b x y => E b x y ∧ V b x :=
    HasMonotoneList.of_ncard_le (V := V) (fun b x y h => h.2) hVfin hN₁
  have hlist2 : ∀ i : Fin N₂, HasMonotoneList L fun (b : α → ℝ) x y => y = f i fun j => j.elim x b := fun i => by
    refine hL.hasMonotoneList_graph (f := fun b x => f i fun j => j.elim x b) ?_
    refine (hf i).subst fun j => ?_
    cases j with
    | none => exact .var _
    | some a => exact .var _
  refine HasMonotoneList.of_cover (ι₀ := Option (Fin N₂))
    (F := fun i b x y => i.elim (E b x y ∧ V b x) fun i => y = f i fun j => j.elim x b)
    (fun i => by cases i with | none => exact hlist1 | some i => exact hlist2 i) fun b x y h => ?_
  by_cases hVx : V b x
  · exact ⟨none, h, hVx⟩
  · obtain ⟨i, hi⟩ := hfE (fun j => j.elim x b) y ⟨h, hVx⟩
    exact ⟨some i, hi⟩

end IsOMinimalRealFieldExpansion

end NoUniformDegreeBoundCurvesThroughExtremePoints
