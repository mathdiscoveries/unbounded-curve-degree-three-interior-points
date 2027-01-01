/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Hull

/-!
# From the parabola to the circle

A projective map takes the region on and above the parabola `y = x^2` into the closed unit disk and the parabola
into the unit circle, and it keeps the sign of every orientation determinant. So a realization above the
parabola with all marked points on it gives the marked disk condition. The file also has the rules for signs
that change under a swap and stay the same under a rotation of the three labels.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

/-- The projective map from the closed region above the parabola to the closed unit disk. -/
def diskMap (p : Plane) : Plane := (2 * p.1 / (1 + p.2), (p.2 - 1) / (1 + p.2))

theorem orientDet_diskMap {p q r : Plane} (hp : 0 < 1 + p.2) (hq : 0 < 1 + q.2) (hr : 0 < 1 + r.2) :
    orientDet (diskMap p) (diskMap q) (diskMap r) =
      4 / ((1 + p.2) * (1 + q.2) * (1 + r.2)) * orientDet p q r := by
  have h1 := hp.ne'
  have h2 := hq.ne'
  have h3 := hr.ne'
  unfold orientDet diskMap
  field_simp
  ring

theorem sign_orientDet_diskMap {p q r : Plane} (hp : 0 < 1 + p.2) (hq : 0 < 1 + q.2) (hr : 0 < 1 + r.2) :
    SignType.sign (orientDet (diskMap p) (diskMap q) (diskMap r)) = SignType.sign (orientDet p q r) := by
  rw [orientDet_diskMap hp hq hr, sign_mul, sign_pos (by positivity), one_mul]

theorem diskMap_injOn {p q : Plane} (hp : 0 < 1 + p.2) (hq : 0 < 1 + q.2) (h : diskMap p = diskMap q) :
    p = q := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [diskMap] at e1 e2
  rw [div_eq_div_iff hp.ne' hq.ne'] at e1 e2
  have h2 : p.2 = q.2 := by linarith
  rw [h2] at e1
  have h1 : p.1 = q.1 := by
    have := mul_right_cancel₀ hq.ne' e1
    linarith
  exact Prod.ext h1 h2

theorem diskMap_normSq {p : Plane} (hp : 0 < 1 + p.2) :
    (diskMap p).1 ^ 2 + (diskMap p).2 ^ 2 = 1 - 4 * (p.2 - p.1 ^ 2) / (1 + p.2) ^ 2 := by
  have h1 := hp.ne'
  unfold diskMap
  field_simp
  ring

/-- A realization on and above the parabola with the marked points on the parabola gives the marked disk
condition. -/
theorem markedDisk_of_parabola (Y : MarkedOrderType) (P : Y.Label → Plane) (hP : Realizes Y.sign P)
    (habove : ∀ v, (P v).1 ^ 2 ≤ (P v).2) (hmark : ∀ v ∈ Y.marks, (P v).2 = (P v).1 ^ 2) : MarkedDisk Y := by
  have hpos : ∀ v, 0 < 1 + (P v).2 := fun v => by
    have := habove v
    have := sq_nonneg (P v).1
    linarith
  refine ⟨fun v => diskMap (P v), ⟨fun v w h => hP.1 (diskMap_injOn (hpos v) (hpos w) h), fun i j k => ?_⟩,
    (0, 0), 1, one_pos, fun v => ?_, fun v hv => ?_⟩
  · rw [sign_orientDet_diskMap (hpos i) (hpos j) (hpos k)]
    exact hP.2 i j k
  · simp only [sub_zero]
    rw [diskMap_normSq (hpos v)]
    have : 0 ≤ 4 * ((P v).2 - (P v).1 ^ 2) / (1 + (P v).2) ^ 2 := by
      have h1 : 0 ≤ (P v).2 - (P v).1 ^ 2 := sub_nonneg.2 (habove v)
      positivity
    linarith
  · simp only [sub_zero]
    rw [diskMap_normSq (hpos v), hmark v hv]
    simp

/-! ## Alternating signs -/

/-- The sign of a triple changes under a swap of two labels and is invariant under rotation. -/
structure Alternating {V : Type} (χ : V → V → V → SignType) : Prop where
  swap : ∀ i j k, χ i k j = -χ i j k
  rotate : ∀ i j k, χ j k i = χ i j k

theorem alternating_sign {V : Type} (P : V → Plane) :
    Alternating fun i j k => SignType.sign (orientDet (P i) (P j) (P k)) where
  swap i j k := by rw [orientDet_swap, Left.sign_neg]
  rotate i j k := by rw [orientDet_rotate]

theorem Realizes.alternating {V : Type} {χ : V → V → V → SignType} {P : V → Plane} (hP : Realizes χ P) :
    Alternating χ := by
  have := alternating_sign P
  have h : (fun i j k => SignType.sign (orientDet (P i) (P j) (P k))) = χ := by
    funext i j k; exact hP.2 i j k
  rwa [h] at this

namespace Alternating

variable {V : Type} {χ χ' : V → V → V → SignType}

theorem self_neg_eq_zero : ∀ s : SignType, s = -s → s = 0 := by decide

theorem right_eq (h : Alternating χ) (i j : V) : χ i j j = 0 := self_neg_eq_zero _ (h.swap i j j)

theorem left_eq (h : Alternating χ) (i j : V) : χ i i j = 0 := by
  rw [← h.rotate i i j, ← h.rotate i j i]; exact h.right_eq j i

theorem outer_eq (h : Alternating χ) (i j : V) : χ i j i = 0 := by rw [← h.rotate]; exact h.right_eq j i

/-- Two alternating sign functions agree if they agree on all triples of distinct labels. -/
theorem ext_distinct (h : Alternating χ) (h' : Alternating χ')
    (heq : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → χ i j k = χ' i j k) (i j k : V) : χ i j k = χ' i j k := by
  by_cases h1 : i = j
  · subst h1; rw [h.left_eq, h'.left_eq]
  by_cases h2 : i = k
  · subst h2; rw [h.outer_eq, h'.outer_eq]
  by_cases h3 : j = k
  · subst h3; rw [h.right_eq, h'.right_eq]
  exact heq i j k h1 h2 h3

/-- For labels of two kinds it is enough to compare triples in which the labels of the first kind come first. -/
theorem ext_sum {C I : Type} {χ χ' : C ⊕ I → C ⊕ I → C ⊕ I → SignType} (h : Alternating χ) (h' : Alternating χ')
    (h3 : ∀ a b c : C, a ≠ b → a ≠ c → b ≠ c →
      χ (.inl a) (.inl b) (.inl c) = χ' (.inl a) (.inl b) (.inl c))
    (h2 : ∀ (a b : C) (i : I), a ≠ b → χ (.inl a) (.inl b) (.inr i) = χ' (.inl a) (.inl b) (.inr i))
    (h1 : ∀ (a : C) (i j : I), i ≠ j → χ (.inl a) (.inr i) (.inr j) = χ' (.inl a) (.inr i) (.inr j))
    (h0 : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      χ (.inr i) (.inr j) (.inr k) = χ' (.inr i) (.inr j) (.inr k)) (u v w : C ⊕ I) :
    χ u v w = χ' u v w := by
  refine h.ext_distinct h' (fun u v w huv huw hvw => ?_) u v w
  rcases u with a | i <;> rcases v with b | j <;> rcases w with c | k
  · exact h3 a b c (fun e => huv (e ▸ rfl)) (fun e => huw (e ▸ rfl)) fun e => hvw (e ▸ rfl)
  · exact h2 a b k fun e => huv (e ▸ rfl)
  · rw [← h.rotate, ← h.rotate, ← h'.rotate (.inl a), ← h'.rotate]
    exact h2 c a j fun e => huw (e ▸ rfl)
  · exact h1 a j k fun e => hvw (e ▸ rfl)
  · rw [← h.rotate, ← h'.rotate]
    exact h2 b c i fun e => hvw (e ▸ rfl)
  · rw [← h.rotate, ← h'.rotate]
    exact h1 b k i fun e => huw (e ▸ rfl)
  · rw [← h.rotate, ← h.rotate, ← h'.rotate (.inr i), ← h'.rotate]
    exact h1 c i j fun e => huv (e ▸ rfl)
  · exact h0 i j k (fun e => huv (e ▸ rfl)) (fun e => huw (e ▸ rfl)) fun e => hvw (e ▸ rfl)

/-- For labels of two kinds, a sign is nonzero on distinct labels if it is so on triples in which the labels of
the first kind come first. -/
theorem ne_zero_sum {C I : Type} {χ : C ⊕ I → C ⊕ I → C ⊕ I → SignType} (h : Alternating χ)
    (h3 : ∀ a b c : C, a ≠ b → a ≠ c → b ≠ c → χ (.inl a) (.inl b) (.inl c) ≠ 0)
    (h2 : ∀ (a b : C) (i : I), a ≠ b → χ (.inl a) (.inl b) (.inr i) ≠ 0)
    (h1 : ∀ (a : C) (i j : I), i ≠ j → χ (.inl a) (.inr i) (.inr j) ≠ 0)
    (h0 : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → χ (.inr i) (.inr j) (.inr k) ≠ 0) (u v w : C ⊕ I)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : χ u v w ≠ 0 := by
  rcases u with a | i <;> rcases v with b | j <;> rcases w with c | k
  · exact h3 a b c (fun e => huv (e ▸ rfl)) (fun e => huw (e ▸ rfl)) fun e => hvw (e ▸ rfl)
  · exact h2 a b k fun e => huv (e ▸ rfl)
  · rw [← h.rotate, ← h.rotate]
    exact h2 c a j fun e => huw (e ▸ rfl)
  · exact h1 a j k fun e => hvw (e ▸ rfl)
  · rw [← h.rotate]
    exact h2 b c i fun e => hvw (e ▸ rfl)
  · rw [← h.rotate]
    exact h1 b k i fun e => huw (e ▸ rfl)
  · rw [← h.rotate, ← h.rotate]
    exact h1 c i j fun e => huv (e ▸ rfl)
  · exact h0 i j k (fun e => huv (e ▸ rfl)) (fun e => huw (e ▸ rfl)) fun e => hvw (e ▸ rfl)

end Alternating

/-- A label lies inside a triangle as soon as it sees the three corners in positive order. -/
theorem insideTriangle_of_views {V : Type} {χ : V → V → V → SignType} {P : V → Plane} (hP : Realizes χ P)
    {v a b c : V} (h1 : χ v a b = 1) (h2 : χ v b c = 1) (h3 : χ v c a = 1) : InsideTriangle χ v := by
  have hχ := hP.alternating
  have hne : ∀ x y, χ v x y = 1 → x ≠ v ∧ y ≠ v := by
    intro x y h
    constructor
    · rintro rfl; rw [hχ.left_eq] at h; exact absurd h (by decide)
    · rintro rfl; rw [hχ.outer_eq] at h; exact absurd h (by decide)
  have e1 : χ a v c = 1 := by rw [← hχ.rotate a v c]; exact h3
  have e2 : χ a b v = 1 := by rw [← hχ.rotate a b v, ← hχ.rotate b v a]; exact h1
  refine ⟨a, b, c, (hne a b h1).1, (hne a b h1).2, (hne b c h2).2, ?_, h2, e1, e2⟩
  rw [hP.sign_eq_one] at h2 e1 e2 ⊢
  rw [← orientDet_add (P a) (P b) (P c) (P v)]
  linarith

end NoUniformDegreeBoundCurvesThroughExtremePoints
