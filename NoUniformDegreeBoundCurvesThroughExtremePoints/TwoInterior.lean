/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.ParabolaDisk
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Slopes
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two points with all other points extreme

Suppose that all labels other than `D` and `E` are extreme. The orders in which the other points are seen from `D`
and from `E` are the same on each side of the line through `D` and `E`, and between the sides they are related by
one implication. An order with a shift by one unit then gives places on the parabola for all other points, with
`D` at `(0, 1)` and `E` at `(0, 2)`, and the signs of the remaining triples follow because no extreme point lies in
a triangle of other points.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set

/-! ## An order with a unit shift -/

/-- Let `κ` and `κ'` be two families of elements of a linear order, in the same order, with `κ l < κ' l`. On every
finite set that is closed downwards for these elements there is a strictly increasing real function that
takes values with difference one at `κ l` and `κ' l`. -/
theorem exists_unit_shift_aux {W ι : Type} [LinearOrder W] [Finite ι] {κ κ' : ι → W}
    (hlt : ∀ l, κ l < κ' l) (hκ : ∀ l m, κ' l < κ' m → κ l < κ m) (hκ' : ∀ l m, κ' l = κ' m → κ l = κ m)
    (F : Finset W) : (∀ l, ∀ y ∈ F, κ l ≤ y → κ l ∈ F) → (∀ l, ∀ y ∈ F, κ' l ≤ y → κ' l ∈ F) →
      ∃ h : W → ℝ, StrictMonoOn h F ∧ (∀ l, κ' l ∈ F → h (κ' l) = h (κ l) + 1) ∧
        ∀ l, κ l ∈ F → κ' l ∉ F → ∀ x ∈ F, h x < h (κ l) + 1 := by
  classical
  induction F using Finset.induction_on_max with
  | empty => exact fun _ _ => ⟨fun _ => 0, by simp [StrictMonoOn], by simp, by simp⟩
  | insert M F hM ih =>
    intro hd hd'
    have hMF : M ∉ F := fun h => lt_irrefl _ (hM M h)
    have hdown : ∀ x y, y ∈ F → x ≤ y → x ∈ insert M F → x ∈ F := by
      intro x y hy hxy hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact absurd (hM y hy) (not_lt.2 hxy)
      · exact hx
    obtain ⟨h, hmono, hshift, hpend⟩ := ih
      (fun l y hy hly => hdown _ y hy hly (hd l y (Finset.mem_insert_of_mem hy) hly))
      (fun l y hy hly => hdown _ y hy hly (hd' l y (Finset.mem_insert_of_mem hy) hly))
    -- the value at the new largest element
    obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v, (∀ x ∈ F, h x < v) ∧ (∀ l, κ' l = M → v = h (κ l) + 1) ∧
        ∀ l, κ l ∈ F → κ' l ∉ insert M F → v < h (κ l) + 1 := by
      by_cases hl : ∃ l, κ' l = M
      · obtain ⟨l, rfl⟩ := hl
        have hlF : κ l ∈ F := by
          rcases Finset.mem_insert.1 (hd l (κ' l) (Finset.mem_insert_self _ _) (hlt l).le) with h1 | h1
          · exact absurd h1 (hlt l).ne
          · exact h1
        refine ⟨h (κ l) + 1, hpend l hlF hMF, fun m hm => by rw [hκ' m l hm], fun m hm hm' => ?_⟩
        have h1 : κ' l < κ' m := by
          by_contra h2
          exact hm' (hd' m (κ' l) (Finset.mem_insert_self _ _) (not_lt.1 h2))
        have := hmono hlF hm (hκ l m h1)
        linarith
      · let hi : Set ℝ := {w | ∃ l, κ l ∈ F ∧ κ' l ∉ F ∧ w = h (κ l) + 1}
        have hhi : hi.Finite := (Set.finite_range fun l => h (κ l) + 1).subset (by
          rintro _ ⟨l, -, -, rfl⟩; exact ⟨l, rfl⟩)
        obtain ⟨v, h1, h2⟩ := Order.exists_between_finsets (F.image h) hhi.toFinset (by
          intro x hx y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨l, h3, h4, rfl⟩ := hhi.mem_toFinset.1 hy
          exact hpend l h3 h4 z hz)
        refine ⟨v, fun x hx => h1 _ (Finset.mem_image_of_mem _ hx), fun l h3 => absurd ⟨l, h3⟩ hl,
          fun l h3 h4 => h2 _ (hhi.mem_toFinset.2 ⟨l, h3, fun h5 => h4 (Finset.mem_insert_of_mem h5), rfl⟩)⟩
    have hold : ∀ x ∈ F, Function.update h M v x = h x := fun x hx =>
      Function.update_of_ne (fun e : x = M => hMF (by rw [← e]; exact hx)) _ _
    have hnew : Function.update h M v M = v := Function.update_self _ _ _
    refine ⟨Function.update h M v, ?_, fun l hl => ?_, fun l hl hl' x hx => ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx'
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | hy'
        · exact absurd hxy (lt_irrefl _)
        · exact absurd (hM y hy') hxy.not_gt
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | hy'
        · rw [hold x hx', hnew]; exact hv1 x hx'
        · rw [hold x hx', hold y hy']; exact hmono hx' hy' hxy
    · have hlF : κ l ∈ F := by
        rcases Finset.mem_insert.1 (hd l (κ' l) hl (hlt l).le) with h1 | h1
        · rcases Finset.mem_insert.1 hl with h2 | h2
          · exact absurd (h1.trans h2.symm) (hlt l).ne
          · have := hM _ h2
            rw [← h1] at this
            exact absurd (hlt l) this.not_gt
        · exact h1
      rw [hold _ hlF]
      rcases Finset.mem_insert.1 hl with h2 | h2
      · rw [h2, hnew]; exact hv2 l h2
      · rw [hold _ h2]; exact hshift l h2
    · rcases Finset.mem_insert.1 hl with h1 | h1
      · rw [h1, hnew]
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · rw [hnew]; linarith
        · rw [hold x hx']; linarith [hv1 x hx']
      · rw [hold _ h1]
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · rw [hnew]; exact hv3 l h1 hl'
        · rw [hold x hx']
          exact hpend l h1 (fun h2 => hl' (Finset.mem_insert_of_mem h2)) x hx'

/-- Numbers with a prescribed order: let two orders `a` and `e` on two finite sets be equal on each set, with no ties
between the two sets and with `e l < e i → a l < a i` for `i` in the first set and `l` in the second. Then there are
numbers that follow every strict inequality of `a`, and every one of `e` once those of the second set are shifted by
one unit. -/
theorem exists_unit_shift {R L : Type} [Finite R] [Finite L] (aR eR : R → ℝ) (aL eL : L → ℝ)
    (hR : ∀ i j, aR i < aR j ↔ eR i < eR j) (hL : ∀ l m, aL l < aL m ↔ eL l < eL m)
    (hne : ∀ i l, aR i ≠ aL l) (hne' : ∀ i l, eR i ≠ eL l) (himp : ∀ i l, eL l < eR i → aL l < aR i) :
    ∃ (p : R → ℝ) (q : L → ℝ), (∀ i j, aR i < aR j → p i < p j) ∧ (∀ l m, aL l < aL m → q l < q m) ∧
      (∀ i l, aL l < aR i → q l < p i) ∧ (∀ i l, aR i < aL l → p i < q l) ∧
      (∀ i l, eL l < eR i → q l + 1 < p i) ∧ (∀ i l, eR i < eL l → p i < q l + 1) := by
  classical
  cases nonempty_fintype R
  cases nonempty_fintype L
  let μ : L → WithBot ℝ := fun l => (Finset.univ.filter fun i => aR i < aL l).sup fun i => (eR i : WithBot ℝ)
  let W := Lex (WithBot ℝ × WithBot ℝ)
  let ρ : R → W := fun i => toLex ((eR i : WithBot ℝ), ⊥)
  let κ : L → W := fun l => toLex (μ l, (aL l : WithBot ℝ))
  let κ' : L → W := fun l => toLex ((eL l : WithBot ℝ), ⊥)
  have hμ : ∀ (l : L) (x : ℝ), μ l < (x : WithBot ℝ) ↔ ∀ i, aR i < aL l → eR i < x := by
    intro l x
    show Finset.sup _ _ < _ ↔ _
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe x)]
    simp [WithBot.coe_lt_coe]
  have hμmono : ∀ l m, aL l < aL m → μ l ≤ μ m := fun l m h =>
    Finset.sup_mono fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans h
  have c1 : ∀ l, κ l < κ' l := fun l => by
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
    show μ l < ((eL l : ℝ) : WithBot ℝ)
    refine (hμ l _).2 fun i hi => ?_
    rcases lt_trichotomy (eR i) (eL l) with h | h | h
    · exact h
    · exact absurd h (hne' i l)
    · exact absurd (himp i l h) hi.not_gt
  have c2 : ∀ l m, aL l < aL m → κ l < κ m := fun l m h => by
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases (hμmono l m h).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, WithBot.coe_lt_coe.2 h⟩
  have c3 : ∀ x y : ℝ, (toLex ((x : WithBot ℝ), (⊥ : WithBot ℝ)) : W) < toLex ((y : WithBot ℝ), ⊥) ↔ x < y := by
    intro x y
    rw [Prod.Lex.toLex_lt_toLex]
    simp [WithBot.coe_lt_coe]
  have c4 : ∀ i l, aL l < aR i → κ l < ρ i := fun i l h => by
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
    show μ l < ((eR i : ℝ) : WithBot ℝ)
    exact (hμ l _).2 fun j hj => (hR j i).1 (hj.trans h)
  have c5 : ∀ i l, aR i < aL l → ρ i < κ l := fun i l h => by
    have h1 : (eR i : WithBot ℝ) ≤ μ l :=
      Finset.le_sup (f := fun i => (eR i : WithBot ℝ)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, WithBot.bot_lt_coe _⟩
  let F : Finset W := Finset.univ.image ρ ∪ (Finset.univ.image κ ∪ Finset.univ.image κ')
  have mρ : ∀ i, ρ i ∈ F := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have mκ : ∀ i, κ i ∈ F := fun i =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have mκ' : ∀ i, κ' i ∈ F := fun i =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  obtain ⟨h, hmono, hshift, -⟩ := exists_unit_shift_aux c1
    (fun l m h => c2 l m ((hL l m).2 ((c3 _ _).1 h)))
    (fun l m h => by
      have h1 : eL l = eL m := by
        rcases lt_trichotomy (eL l) (eL m) with h2 | h2 | h2
        · exact absurd h ((c3 _ _).2 h2).ne
        · exact h2
        · exact absurd h ((c3 _ _).2 h2).ne'
      have h2 : aL l = aL m := by
        rcases lt_trichotomy (aL l) (aL m) with h2 | h2 | h2
        · exact absurd h1 ((hL _ _).1 h2).ne
        · exact h2
        · exact absurd h1 ((hL _ _).1 h2).ne'
      have h3 : μ l = μ m := by simp only [μ, h2]
      show toLex (μ l, (aL l : WithBot ℝ)) = toLex (μ m, (aL m : WithBot ℝ))
      rw [h3, h2])
    F (fun l _ _ _ => mκ l) (fun l _ _ _ => mκ' l)
  refine ⟨fun i => h (ρ i), fun l => h (κ l), fun i j hij => hmono (mρ i) (mρ j) ((c3 _ _).2 ((hR i j).1 hij)),
    fun l m hlm => hmono (mκ l) (mκ m) (c2 l m hlm), fun i l hil => hmono (mκ l) (mρ i) (c4 i l hil),
    fun i l hil => hmono (mρ i) (mκ l) (c5 i l hil), fun i l hil => ?_, fun i l hil => ?_⟩
  · rw [← hshift l (mκ' l)]; exact hmono (mκ' l) (mρ i) ((c3 _ _).2 hil)
  · rw [← hshift l (mκ' l)]; exact hmono (mρ i) (mκ' l) ((c3 _ _).2 hil)

/-! ## Signs of triples of extreme points -/

/-- The value that at least two of three nonzero signs have. -/
def majority (a b c : SignType) : SignType := if a = b then a else c

/-- `Outside D v a b` rules out strict containment of `v` in a positively oriented triangle with vertices
`D`, `a`, `b`. Both `Outside D v a b` and `Outside D v b a` are needed to rule out strict containment
regardless of the orientation of the triangle. -/
def Outside (D v a b : Plane) : Prop :=
  ¬ (0 < orientDet v a b ∧ 0 < orientDet v b D ∧ 0 < orientDet v D a)

/-- If none of three points lies inside the triangle of `D` and the two others, then the orientation of the three
points is the majority of the three orientations seen from `D`. -/
theorem sign_eq_majority {D p q r : Plane} (h1 : orientDet D p q ≠ 0) (h2 : orientDet D q r ≠ 0)
    (h3 : orientDet D r p ≠ 0) (h4 : orientDet p q r ≠ 0) (hp : Outside D p q r) (hp' : Outside D p r q)
    (hq : Outside D q p r) (hq' : Outside D q r p) (hr : Outside D r p q) (hr' : Outside D r q p) :
    SignType.sign (orientDet p q r) = majority (SignType.sign (orientDet D p q))
      (SignType.sign (orientDet D q r)) (SignType.sign (orientDet D r p)) := by
  have hsum : orientDet p q r = orientDet D p q + orientDet D q r + orientDet D r p := by
    unfold orientDet; ring
  unfold Outside at *
  rw [show orientDet p r q = -orientDet p q r by unfold orientDet; ring,
    show orientDet p q D = orientDet D p q by unfold orientDet; ring,
    show orientDet p D r = orientDet D r p by unfold orientDet; ring] at hp'
  rw [show orientDet p r D = -orientDet D r p by unfold orientDet; ring,
    show orientDet p D q = -orientDet D p q by unfold orientDet; ring] at hp
  rw [show orientDet q p r = -orientDet p q r by unfold orientDet; ring,
    show orientDet q r D = orientDet D q r by unfold orientDet; ring,
    show orientDet q D p = orientDet D p q by unfold orientDet; ring] at hq
  rw [show orientDet q r p = orientDet p q r by unfold orientDet; ring,
    show orientDet q p D = -orientDet D p q by unfold orientDet; ring,
    show orientDet q D r = -orientDet D q r by unfold orientDet; ring] at hq'
  rw [show orientDet r p q = orientDet p q r by unfold orientDet; ring,
    show orientDet r q D = -orientDet D q r by unfold orientDet; ring,
    show orientDet r D p = -orientDet D r p by unfold orientDet; ring] at hr
  rw [show orientDet r q p = -orientDet p q r by unfold orientDet; ring,
    show orientDet r p D = orientDet D r p by unfold orientDet; ring,
    show orientDet r D q = orientDet D q r by unfold orientDet; ring] at hr'
  generalize orientDet D p q = A at *
  generalize orientDet D q r = B at *
  generalize orientDet D r p = C at *
  generalize orientDet p q r = T at *
  simp only [Left.neg_pos_iff] at hp hp' hq hq' hr hr'
  have hdec : ∀ (x y z w : ℝ), (x < 0 ∨ 0 < x) → (y < 0 ∨ 0 < y) → (z < 0 ∨ 0 < z) → (w < 0 ∨ 0 < w) →
      ¬ (0 < x ∧ 0 < y ∧ w < 0) → ¬ (0 < y ∧ 0 < z ∧ w < 0) → ¬ (0 < x ∧ 0 < z ∧ w < 0) →
      ¬ (x < 0 ∧ y < 0 ∧ 0 < w) → ¬ (y < 0 ∧ z < 0 ∧ 0 < w) → ¬ (x < 0 ∧ z < 0 ∧ 0 < w) →
      SignType.sign w = majority (SignType.sign x) (SignType.sign y) (SignType.sign z) := by
    intro x y z w
    simp only [← sign_eq_one_iff, ← sign_eq_neg_one_iff]
    generalize SignType.sign x = x'
    generalize SignType.sign y = y'
    generalize SignType.sign z = z'
    generalize SignType.sign w = w'
    rintro (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) k1 k2 k3 k4 k5 k6 <;>
      first
        | exact absurd ⟨rfl, rfl, rfl⟩ k1
        | exact absurd ⟨rfl, rfl, rfl⟩ k2
        | exact absurd ⟨rfl, rfl, rfl⟩ k3
        | exact absurd ⟨rfl, rfl, rfl⟩ k4
        | exact absurd ⟨rfl, rfl, rfl⟩ k5
        | exact absurd ⟨rfl, rfl, rfl⟩ k6
        | rfl
  exact hdec A B C T (lt_or_gt_of_ne h1) (lt_or_gt_of_ne h2) (lt_or_gt_of_ne h3) (lt_or_gt_of_ne h4)
    (fun h => hq ⟨h.2.2, h.2.1, h.1⟩) (fun h => hr' ⟨h.2.2, h.2.1, h.1⟩) (fun h => hp' ⟨h.2.2, h.1, h.2.1⟩)
    (fun h => hq' ⟨h.2.2, h.1, h.2.1⟩) (fun h => hr ⟨h.2.2, h.1, h.2.1⟩) (fun h => hp ⟨h.2.2, h.2.1, h.1⟩)

/-- A point of the parabola does not lie inside a triangle of points of which none lies below the parabola. -/
theorem outside_parabola {D a b : Plane} {x : ℝ} (hD : D.1 ^ 2 ≤ D.2) (ha : a.1 ^ 2 ≤ a.2) (hb : b.1 ^ 2 ≤ b.2)
    (hne : a.1 ≠ x) : Outside D (x, x ^ 2) a b := by
  rintro ⟨h1, h2, h3⟩
  have hf : ∀ p : Plane, p.1 ^ 2 ≤ p.2 → 0 ≤ p.2 - 2 * x * p.1 + x ^ 2 := fun p hp => by
    have := sq_nonneg (p.1 - x)
    linarith
  have hfa : 0 < a.2 - 2 * x * a.1 + x ^ 2 := by
    have : 0 < (a.1 - x) ^ 2 := by have := sub_ne_zero.2 hne; positivity
    linarith
  have key : orientDet (x, x ^ 2) a b * (D.2 - 2 * x * D.1 + x ^ 2) +
      orientDet (x, x ^ 2) b D * (a.2 - 2 * x * a.1 + x ^ 2) +
      orientDet (x, x ^ 2) D a * (b.2 - 2 * x * b.1 + x ^ 2) = 0 := by
    unfold orientDet; ring
  have k1 := mul_nonneg h1.le (hf D hD)
  have k2 := mul_pos h2 hfa
  have k3 := mul_nonneg h3.le (hf b hb)
  linarith

/-! ## The realization on the parabola -/

/-- The labels `D` and `E` are distinct, and the extreme labels are exactly the other ones. -/
structure TwoCenters (X : SimpleOrderType) (D E : X.Label) : Prop where
  ne : D ≠ E
  hull : ∀ v, v ∈ X.hull ↔ v ≠ D ∧ v ≠ E

/-- The other labels. -/
abbrev Others (X : SimpleOrderType) (D E : X.Label) : Type := {v : X.Label // v ≠ D ∧ v ≠ E}

section

variable {X : SimpleOrderType} {D E : X.Label} {P : X.Label → Plane}

/-- An extreme label lies in the strict interior of no triangle of configuration labels. -/
theorem outside_of_mem_hull (hP : Realizes X.sign P) {v : X.Label} (hv : v ∈ X.hull) (a b c : X.Label) :
    Outside (P c) (P v) (P a) (P b) := by
  rintro ⟨h1, h2, h3⟩
  rw [mem_hull_iff_not_insideTriangle] at hv
  exact hv (insideTriangle_of_views hP ((hP.sign_eq_one _ _ _).2 h1) ((hP.sign_eq_one _ _ _).2 h2)
    ((hP.sign_eq_one _ _ _).2 h3))

/-- Two extreme points on the same side of the line through `D` and `E` are seen in the same order from `D` and
from `E`. -/
theorem same_order (hP : Realizes X.sign P) {i j : X.Label} (hi : i ∈ X.hull) (hj : j ∈ X.hull)
    (hs : 0 < orientDet (P D) (P E) (P i) * orientDet (P D) (P E) (P j))
    (h : 0 < orientDet (P D) (P i) (P j)) : 0 ≤ orientDet (P E) (P i) (P j) := by
  by_contra hneg
  have h1 := outside_of_mem_hull hP hi D E j
  have h2 := outside_of_mem_hull hP hi E D j
  have h3 := outside_of_mem_hull hP hj D E i
  have h4 := outside_of_mem_hull hP hj E D i
  unfold Outside at h1 h2 h3 h4
  have e1 : orientDet (P i) (P D) (P E) = orientDet (P D) (P E) (P i) := by unfold orientDet; ring
  have e2 : orientDet (P i) (P E) (P j) = -orientDet (P E) (P i) (P j) := by unfold orientDet; ring
  have e3 : orientDet (P i) (P j) (P D) = orientDet (P D) (P i) (P j) := by unfold orientDet; ring
  have e4 : orientDet (P j) (P E) (P D) = -orientDet (P D) (P E) (P j) := by unfold orientDet; ring
  have e5 : orientDet (P j) (P D) (P i) = orientDet (P D) (P i) (P j) := by unfold orientDet; ring
  have e6 : orientDet (P j) (P i) (P E) = -orientDet (P E) (P i) (P j) := by unfold orientDet; ring
  rw [e1, e2, e3] at h1
  rw [e4, e5, e6] at h4
  rcases lt_or_ge 0 (orientDet (P D) (P E) (P i)) with h5 | h5
  · exact h1 ⟨h5, by linarith, h⟩
  · have h6 : orientDet (P D) (P E) (P j) < 0 := by
      by_contra h7
      have := mul_nonpos_of_nonpos_of_nonneg h5 (not_lt.1 h7)
      linarith
    exact h4 ⟨by linarith, h, by linarith⟩

/-- The places on the parabola from the two families of exponents: positive for the points on the right side and
negative for those on the left. -/
def placeOf {I : Type} (right : I → Prop) [DecidablePred right] (p : {i // right i} → ℝ) (q : {i // ¬ right i} → ℝ)
    (i : I) : ℝ :=
  if h : right i then 2 ^ p ⟨i, h⟩ else -(2 ^ (-q ⟨i, h⟩))

/-- The signs seen from the point `(0, 2 ^ k)`, in terms of the exponents. -/
theorem view_pos {I : Type} (right : I → Prop) [DecidablePred right] (p : {i // right i} → ℝ)
    (q : {i // ¬ right i} → ℝ) (k : ℝ) (i j : I)
    (h1 : ∀ (hi : right i) (hj : right j), p ⟨i, hi⟩ < p ⟨j, hj⟩)
    (h2 : ∀ (hi : ¬ right i) (hj : ¬ right j), q ⟨i, hi⟩ < q ⟨j, hj⟩)
    (h3 : ∀ (hi : right i) (hj : ¬ right j), q ⟨j, hj⟩ + k < p ⟨i, hi⟩)
    (h4 : ∀ (hi : ¬ right i) (hj : right j), p ⟨j, hj⟩ < q ⟨i, hi⟩ + k) :
    0 < (placeOf right p q j - placeOf right p q i) *
      (placeOf right p q i * placeOf right p q j + 2 ^ k) := by
  have two : (1 : ℝ) < 2 := by norm_num
  have pos : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos (by norm_num) x
  unfold placeOf
  by_cases hi : right i <;> by_cases hj : right j
  · rw [dite_eq_left hi, dite_eq_left hj]
    have := Real.rpow_lt_rpow_of_exponent_lt two (h1 hi hj)
    have := mul_pos (pos (p ⟨i, hi⟩)) (pos (p ⟨j, hj⟩))
    exact mul_pos (by linarith) (by linarith [pos k])
  · rw [dite_eq_left hi, dite_eq_right hj]
    have e : (2 : ℝ) ^ p ⟨i, hi⟩ * -(2 ^ (-q ⟨j, hj⟩)) = -(2 ^ (p ⟨i, hi⟩ - q ⟨j, hj⟩)) := by
      rw [mul_neg, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
    rw [e]
    have := Real.rpow_lt_rpow_of_exponent_lt two (by linarith [h3 hi hj] : k < p ⟨i, hi⟩ - q ⟨j, hj⟩)
    exact mul_pos_of_neg_of_neg (by linarith [pos (p ⟨i, hi⟩), pos (-q ⟨j, hj⟩)]) (by linarith)
  · rw [dite_eq_right hi, dite_eq_left hj]
    have e : -((2 : ℝ) ^ (-q ⟨i, hi⟩)) * 2 ^ p ⟨j, hj⟩ = -(2 ^ (p ⟨j, hj⟩ - q ⟨i, hi⟩)) := by
      rw [neg_mul, ← Real.rpow_add (by norm_num), sub_eq_add_neg, add_comm]
    rw [e]
    have := Real.rpow_lt_rpow_of_exponent_lt two (by linarith [h4 hi hj] : p ⟨j, hj⟩ - q ⟨i, hi⟩ < k)
    exact mul_pos (by linarith [pos (p ⟨j, hj⟩), pos (-q ⟨i, hi⟩)]) (by linarith)
  · rw [dite_eq_right hi, dite_eq_right hj]
    have := Real.rpow_lt_rpow_of_exponent_lt two (by linarith [h2 hi hj] : -q ⟨j, hj⟩ < -q ⟨i, hi⟩)
    have := mul_pos (pos (-q ⟨i, hi⟩)) (pos (-q ⟨j, hj⟩))
    exact mul_pos (by linarith) (by linarith [pos k])

/-- For two alternating real functions `f` and `g`, if positivity of `f` implies positivity of `g` on all
pairs, then `g` and `f` have the same sign at any pair where `f` is nonzero. -/
theorem sign_eq_of_pos {I : Type} {f g : I → I → ℝ} (hf : ∀ i j, f j i = -f i j) (hg : ∀ i j, g j i = -g i j)
    {i j : I} (hne : f i j ≠ 0) (h : ∀ i j, 0 < f i j → 0 < g i j) :
    SignType.sign (g i j) = SignType.sign (f i j) := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have h2 := h j i (by rw [hf]; linarith)
    rw [hg] at h2
    rw [sign_neg h1, sign_neg (by linarith)]
  · rw [sign_pos h1, sign_pos (h i j h1)]

/-- The main case of Theorem 1.2 of Dobbins and Lee: an order type with exactly two interior labels
satisfies the marked disk condition. The proof finds a realization on and above the parabola with all extreme points
on it. -/
theorem markedDisk_of_twoCenters (X : SimpleOrderType) {D E : X.Label} (h : TwoCenters X D E) :
    MarkedDisk X.markHull := by
  classical
  obtain ⟨P, hP⟩ := X.realizable
  have hfin : Finite X.Label := X.finite
  let I := Others X D E
  have hdet : ∀ {i j k : X.Label}, i ≠ j → i ≠ k → j ≠ k → orientDet (P i) (P j) (P k) ≠ 0 :=
    fun h1 h2 h3 => hP.det_ne_zero X.simple h1 h2 h3
  have hI : ∀ i : I, (i : X.Label) ∈ X.hull := fun i => (h.hull i).2 i.2
  have hval : ∀ {i j : I}, i ≠ j → (i : X.Label) ≠ j := fun hij e => hij (Subtype.ext e)
  let S : I → ℝ := fun i => orientDet (P D) (P E) (P i)
  let A : I → I → ℝ := fun i j => orientDet (P D) (P i) (P j)
  let B : I → I → ℝ := fun i j => orientDet (P E) (P i) (P j)
  have hS : ∀ i, S i ≠ 0 := fun i => hdet h.ne i.2.1.symm i.2.2.symm
  have hA : ∀ {i j}, i ≠ j → A i j ≠ 0 := fun {i j} hij => hdet i.2.1.symm j.2.1.symm (hval hij)
  have hB : ∀ {i j}, i ≠ j → B i j ≠ 0 := fun {i j} hij => hdet i.2.2.symm j.2.2.symm (hval hij)
  have hAs : ∀ i j, A j i = -A i j := fun i j => orientDet_swap _ _ _
  have hBs : ∀ i j, B j i = -B i j := fun i j => orientDet_swap _ _ _
  have hself : ∀ {f : I → I → ℝ}, (∀ i j, f j i = -f i j) → ∀ i j, 0 < f i j → i ≠ j := by
    rintro f hf i _ h0 rfl
    have := hf i i
    linarith
  have hAB : ∀ i j, B i j = A i j - S j + S i := fun i j => by
    simp only [A, B, S]; unfold orientDet; ring
  have eD : ∀ i : I, orientDet (P D) (P i) (P E) = -S i := fun i => orientDet_swap _ _ _
  have eE : ∀ i : I, orientDet (P E) (P i) (P D) = S i := fun i => by
    simp only [S]; unfold orientDet; ring
  have nD : ∀ i : I, orientDet (P D) (P i) (P E) ≠ 0 := fun i => by rw [eD]; exact neg_ne_zero.2 (hS i)
  have nE : ∀ i : I, orientDet (P E) (P i) (P D) ≠ 0 := fun i => by rw [eE]; exact hS i
  let a : I → ℝ := fun i => slopeAt (P D) (P E) (P i)
  let e : I → ℝ := fun i => slopeAt (P E) (P D) (P i)
  have ha : ∀ i j, a i < a j ↔ 0 < A i j * (S i * S j) := fun i j => by
    have := slopeAt_lt_iff (nD i) (nD j)
    rw [eD, eD, neg_mul_neg] at this
    exact this
  have he : ∀ i j, e i < e j ↔ 0 < B i j * (S i * S j) := fun i j => by
    have := slopeAt_lt_iff (nE i) (nE j)
    rw [eE, eE] at this
    exact this
  let right : I → Prop := fun i => S i < 0
  have hsame : ∀ {i j}, 0 < S i * S j → (0 < A i j ↔ 0 < B i j) := by
    intro i j hs
    have hs' : 0 < S j * S i := by rw [mul_comm]; exact hs
    constructor
    · intro h0
      exact lt_of_le_of_ne (same_order hP (hI i) (hI j) hs h0) (hB (hself hAs i j h0)).symm
    · intro h0
      by_contra h1
      have hne := hself hBs i j h0
      have h2 : 0 < A j i := by rw [hAs]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) (hA hne))
      have h3 : 0 ≤ B j i := same_order hP (hI j) (hI i) hs' h2
      rw [hBs] at h3
      linarith
  have hae : ∀ i j, 0 < S i * S j → (a i < a j ↔ e i < e j) := fun i j hs => by
    rw [ha, he, mul_pos_iff_of_pos_right hs, mul_pos_iff_of_pos_right hs, hsame hs]
  have hleft : ∀ {i}, ¬ right i → 0 < S i := fun {i} hi => lt_of_le_of_ne (not_lt.1 hi) (hS i).symm
  have hane : ∀ i j, i ≠ j → a i ≠ a j := fun i j hij h0 =>
    hA hij (orientDet_eq_zero_of_slopeAt_eq (nD i) (nD j) h0)
  have hene : ∀ i j, i ≠ j → e i ≠ e j := fun i j hij h0 =>
    hB hij (orientDet_eq_zero_of_slopeAt_eq (nE i) (nE j) h0)
  have hRL : ∀ {i l : I}, right i → ¬ right l → i ≠ l := fun hi hl h0 => hl (h0 ▸ hi)
  obtain ⟨p, q, c1, c2, c3, c4, c5, c6⟩ := exists_unit_shift (R := {i // right i}) (L := {i // ¬ right i})
    (fun i => a i) (fun i => e i) (fun i => a i) (fun i => e i)
    (fun i j => hae i j (mul_pos_of_neg_of_neg i.2 j.2)) (fun i j => hae i j (mul_pos (hleft i.2) (hleft j.2)))
    (fun i l => hane _ _ (hRL i.2 l.2)) (fun i l => hene _ _ (hRL i.2 l.2)) (by
      intro i l h0
      have hi : S i < 0 := i.2
      have hl := hleft l.2
      have hn : S (l : I) * S (i : I) < 0 := mul_neg_of_pos_of_neg hl hi
      rw [he] at h0
      rw [ha]
      have h1 : B l i < 0 := by
        by_contra h2
        have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h2) hn.le
        linarith
      have h2 := hAB l i
      exact mul_pos_of_neg_of_neg (by linarith) hn)
  let x : I → ℝ := placeOf right p q
  let Q : I → Plane := fun i => (x i, x i ^ 2)
  -- the signs seen from the two centers
  have hsignS : ∀ i, SignType.sign (orientDet ((0, 1) : Plane) (0, 2) (Q i)) = SignType.sign (S i) := by
    intro i
    have h0 : orientDet ((0, 1) : Plane) (0, 2) (Q i) = -x i := by simp only [Q]; unfold orientDet; ring
    rw [h0]
    by_cases hi : right i
    · have : 0 < x i := by
        simp only [x, placeOf, dite_eq_left hi]; exact Real.rpow_pos_of_pos (by norm_num) _
      have hi' : S i < 0 := hi
      rw [sign_neg hi', sign_neg (by linarith)]
    · have : x i < 0 := by
        simp only [x, placeOf, dite_eq_right hi]
        exact neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
      rw [sign_pos (hleft hi), sign_pos (by linarith)]
  have eQ1 : ∀ i j, orientDet ((0, 1) : Plane) (Q i) (Q j) = (x j - x i) * (x i * x j + 2 ^ (0 : ℝ)) := fun i j => by
    simp only [Q, Real.rpow_zero]; unfold orientDet; ring
  have eQ2 : ∀ i j, orientDet ((0, 2) : Plane) (Q i) (Q j) = (x j - x i) * (x i * x j + 2 ^ (1 : ℝ)) := fun i j => by
    simp only [Q, Real.rpow_one]; unfold orientDet; ring
  have hsignA : ∀ i j, i ≠ j →
      SignType.sign (orientDet ((0, 1) : Plane) (Q i) (Q j)) = SignType.sign (A i j) := by
    intro i j hij
    refine sign_eq_of_pos (g := fun i j => orientDet ((0, 1) : Plane) (Q i) (Q j)) hAs
      (fun i j => orientDet_swap _ _ _) (hA hij) fun i j h0 => ?_
    show 0 < orientDet ((0, 1) : Plane) (Q i) (Q j)
    rw [eQ1]
    refine view_pos right p q 0 i j (fun hi hj => c1 _ _ ?_) (fun hi hj => c2 _ _ ?_) (fun hi hj => ?_)
      (fun hi hj => ?_)
    · exact (ha i j).2 (mul_pos h0 (mul_pos_of_neg_of_neg hi hj))
    · exact (ha i j).2 (mul_pos h0 (mul_pos (hleft hi) (hleft hj)))
    · rw [add_zero]
      refine c3 ⟨i, hi⟩ ⟨j, hj⟩ ((ha j i).2 ?_)
      rw [hAs i j]
      exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (hleft hj) hi)
    · rw [add_zero]
      refine c4 ⟨j, hj⟩ ⟨i, hi⟩ ((ha j i).2 ?_)
      rw [hAs i j]
      exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hj (hleft hi))
  have hsignB : ∀ i j, i ≠ j →
      SignType.sign (orientDet ((0, 2) : Plane) (Q i) (Q j)) = SignType.sign (B i j) := by
    intro i j hij
    refine sign_eq_of_pos (g := fun i j => orientDet ((0, 2) : Plane) (Q i) (Q j)) hBs
      (fun i j => orientDet_swap _ _ _) (hB hij) fun i j h0 => ?_
    show 0 < orientDet ((0, 2) : Plane) (Q i) (Q j)
    rw [eQ2]
    refine view_pos right p q 1 i j (fun hi hj => c1 _ _ ?_) (fun hi hj => c2 _ _ ?_) (fun hi hj => ?_)
      (fun hi hj => ?_)
    · have hs := mul_pos_of_neg_of_neg hi hj
      exact (hae i j hs).2 ((he i j).2 (mul_pos h0 hs))
    · have hs := mul_pos (hleft hi) (hleft hj)
      exact (hae i j hs).2 ((he i j).2 (mul_pos h0 hs))
    · refine c5 ⟨i, hi⟩ ⟨j, hj⟩ ((he j i).2 ?_)
      rw [hBs i j]
      exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (hleft hj) hi)
    · refine c6 ⟨j, hj⟩ ⟨i, hi⟩ ((he j i).2 ?_)
      rw [hBs i j]
      exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hj (hleft hi))
  have hQne : ∀ {i j}, i ≠ j → orientDet ((0, 1) : Plane) (Q i) (Q j) ≠ 0 := fun {i j} hij => by
    rw [← sign_ne_zero, hsignA i j hij, sign_ne_zero]; exact hA hij
  have hxne : ∀ {i j}, i ≠ j → x i ≠ x j := fun {i j} hij h0 => hQne hij (by rw [eQ1, h0]; ring)
  -- the signs of the other triples
  have hsignT : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      SignType.sign (orientDet (Q i) (Q j) (Q k)) = SignType.sign (orientDet (P i) (P j) (P k)) := by
    intro i j k hij hik hjk
    have hout : ∀ u v w : I, v ≠ u → Outside ((0, 1) : Plane) (Q u) (Q v) (Q w) := fun u v w huv =>
      outside_parabola (by norm_num) le_rfl le_rfl (hxne huv)
    have hsrc : ∀ u v w : I, Outside (P D) (P u) (P v) (P w) := fun u v w =>
      outside_of_mem_hull hP (hI u) _ _ _
    have hT : orientDet (Q i) (Q j) (Q k) ≠ 0 := by
      have h0 : orientDet (Q i) (Q j) (Q k) = (x j - x i) * (x k - x i) * (x k - x j) := by
        simp only [Q]; unfold orientDet; ring
      rw [h0]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hxne hij.symm)) (sub_ne_zero.2 (hxne hik.symm)))
        (sub_ne_zero.2 (hxne hjk.symm))
    rw [sign_eq_majority (D := ((0, 1) : Plane)) (hQne hij) (hQne hjk) (hQne hik.symm) hT (hout _ _ _ hij.symm)
      (hout _ _ _ hik.symm) (hout _ _ _ hij) (hout _ _ _ hjk.symm) (hout _ _ _ hik) (hout _ _ _ hjk),
      sign_eq_majority (D := P D) (hA hij) (hA hjk) (hA hik.symm) (hdet (hval hij) (hval hik) (hval hjk))
      (hsrc _ _ _) (hsrc _ _ _) (hsrc _ _ _) (hsrc _ _ _) (hsrc _ _ _) (hsrc _ _ _),
      hsignA i j hij, hsignA j k hjk, hsignA k i hik.symm]
  -- the whole configuration
  let R : X.Label → Plane := fun v => if hv : v ≠ D ∧ v ≠ E then Q ⟨v, hv⟩ else if v = D then (0, 1) else (0, 2)
  have hRD : R D = (0, 1) := (dite_eq_right fun h0 => h0.1 rfl).trans (ite_eq_left rfl)
  have hRE : R E = (0, 2) := (dite_eq_right fun h0 => h0.2 rfl).trans (ite_eq_right h.ne.symm)
  have hRI : ∀ i : I, R i = Q i := fun i => dite_eq_left i.2
  let s : Fin 2 ⊕ I → X.Label := Sum.elim ![D, E] Subtype.val
  have hs : ∀ v, ∃ u, s u = v := by
    intro v
    by_cases hv : v ≠ D ∧ v ≠ E
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
    · by_cases hv' : v = D
      · exact ⟨Sum.inl 0, hv'.symm⟩
      · have : v = E := by by_contra h0; exact hv ⟨hv', h0⟩
        exact ⟨Sum.inl 1, this.symm⟩
  have hflip : ∀ p q r : Plane, orientDet p q r = -orientDet q p r := fun p q r => by unfold orientDet; ring
  have key := Alternating.ext_sum (alternating_sign fun u => R (s u)) (alternating_sign fun u => P (s u))
    (fun a b c hab hac hbc => by omega)
    (fun a b i hab => by
      have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
      show SignType.sign (orientDet (R (s (Sum.inl a))) (R (s (Sum.inl b))) (R i)) =
        SignType.sign (orientDet (P (s (Sum.inl a))) (P (s (Sum.inl b))) (P i))
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show SignType.sign (orientDet (R D) (R E) (R i)) = SignType.sign (orientDet (P D) (P E) (P i))
        rw [hRD, hRE, hRI]; exact hsignS i
      · show SignType.sign (orientDet (R E) (R D) (R i)) = SignType.sign (orientDet (P E) (P D) (P i))
        rw [hRD, hRE, hRI, hflip, hflip (P E), Left.sign_neg, Left.sign_neg]
        exact congrArg _ (hsignS i))
    (fun a i j hij => by
      have ha' : a = 0 ∨ a = 1 := by omega
      rcases ha' with rfl | rfl
      · show SignType.sign (orientDet (R D) (R i) (R j)) = SignType.sign (orientDet (P D) (P i) (P j))
        rw [hRD, hRI, hRI]; exact hsignA i j hij
      · show SignType.sign (orientDet (R E) (R i) (R j)) = SignType.sign (orientDet (P E) (P i) (P j))
        rw [hRE, hRI, hRI]; exact hsignB i j hij)
    (fun i j k hij hik hjk => by
      show SignType.sign (orientDet (R i) (R j) (R k)) = SignType.sign (orientDet (P i) (P j) (P k))
      rw [hRI, hRI, hRI]; exact hsignT i j k hij hik hjk)
  have hsign : ∀ i j k, SignType.sign (orientDet (R i) (R j) (R k)) = X.sign i j k := by
    intro i j k
    obtain ⟨u, rfl⟩ := hs i
    obtain ⟨v, rfl⟩ := hs j
    obtain ⟨w, rfl⟩ := hs k
    exact (key u v w).trans (hP.2 _ _ _)
  have hinj : Function.Injective R := by
    intro u v huv
    by_cases hu : u ≠ D ∧ u ≠ E <;> by_cases hv : v ≠ D ∧ v ≠ E
    · have h1 : R u = Q ⟨u, hu⟩ := hRI ⟨u, hu⟩
      have h2 : R v = Q ⟨v, hv⟩ := hRI ⟨v, hv⟩
      rw [h1, h2] at huv
      by_contra hne
      exact hxne (i := ⟨u, hu⟩) (j := ⟨v, hv⟩) (fun h0 => hne (congrArg Subtype.val h0)) (congrArg Prod.fst huv)
    · exfalso
      have h1 : R u = Q ⟨u, hu⟩ := hRI ⟨u, hu⟩
      have h2 : (R v).1 = 0 ∧ 0 < (R v).2 := by
        simp only [R, dite_eq_right hv]; split_ifs <;> norm_num
      rw [← huv, h1] at h2
      have h3 : (0 : ℝ) < x ⟨u, hu⟩ ^ 2 := h2.2
      have h4 : x ⟨u, hu⟩ = 0 := h2.1
      rw [h4] at h3
      norm_num at h3
    · exfalso
      have h1 : R v = Q ⟨v, hv⟩ := hRI ⟨v, hv⟩
      have h2 : (R u).1 = 0 ∧ 0 < (R u).2 := by
        simp only [R, dite_eq_right hu]; split_ifs <;> norm_num
      rw [huv, h1] at h2
      have h3 : (0 : ℝ) < x ⟨v, hv⟩ ^ 2 := h2.2
      have h4 : x ⟨v, hv⟩ = 0 := h2.1
      rw [h4] at h3
      norm_num at h3
    · have hcase : ∀ w, ¬ (w ≠ D ∧ w ≠ E) → w = D ∨ w = E := fun w hw => by
        by_contra h0; exact hw (not_or.1 h0)
      rcases hcase u hu with rfl | rfl <;> rcases hcase v hv with rfl | rfl
      · rfl
      · rw [hRD, hRE] at huv; norm_num at huv
      · rw [hRD, hRE] at huv; norm_num at huv
      · rfl
  refine markedDisk_of_parabola X.markHull R ⟨hinj, hsign⟩ (fun v => ?_) fun v hv => ?_
  · by_cases hv : v ≠ D ∧ v ≠ E
    · have h1 : R v = Q ⟨v, hv⟩ := hRI ⟨v, hv⟩
      rw [h1]
    · have h1 : R v = (0, 1) ∨ R v = (0, 2) := by
        by_cases h0 : v = D
        · rw [h0]; exact Or.inl hRD
        · exact Or.inr ((dite_eq_right hv).trans (ite_eq_right h0))
      rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  · have h1 : R v = Q ⟨v, (h.hull v).1 hv⟩ := hRI ⟨v, (h.hull v).1 hv⟩
    rw [h1]

end

end NoUniformDegreeBoundCurvesThroughExtremePoints
