/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

/-!
# Two circuits in the graph of ties

The clusters of one row are the vertices of two circuits of length `4 L + 8` in the hexagonal graph with vertices
`X (i, j)` and `Y (i, j)`, in which `Y v` is joined to `X v`, `X (v + (1, 0))` and `X (v + (0, 1))` by edges of
colors `0`, `1` and `2`, one color for each center. The second circuit is the mirror image of the first one, and
for `L ≥ 1` the two have exactly the edge from `X (0, 0)` to `Y (0, 0)` in common. Odd places of a circuit are
vertices of kind `X`, even places are of kind `Y`. The file proves that the circuits are closed walks along edges of
the given colors and, for `L ≥ 1`, that consecutive colors differ and that the graph has no other edges between these
vertices.
-/

@[expose] public section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

/-- The two coordinates of the vertex at place `k` of the first circuit. -/
def firstCoord (L k : ℕ) : ℤ × ℤ :=
  if k = 0 then (0, 0) else if k = 1 then (1, 0)
  else if k ≤ 2 * L + 2 then ((((k + k % 2) / 2 : ℕ) : ℤ), 1 - ((k / 2 : ℕ) : ℤ))
  else if k = 2 * L + 3 then ((L : ℤ) + 1, -(L : ℤ))
  else if k = 2 * L + 4 then ((L : ℤ) + 1, -(L : ℤ) - 1)
  else if k < 4 * L + 8 then
    ((((4 * L + 7 - k) / 2 : ℕ) : ℤ), -(((4 * L + 8 - k) / 2 : ℕ) : ℤ))
  else (0, 0)

/-- The coordinates of the vertex at place `k` of circuit `c`; `false` is the first circuit and `true` its
mirror image. -/
def coord (L : ℕ) (c : Bool) (k : ℕ) : ℤ × ℤ := if c then (firstCoord L k).swap else firstCoord L k

/-- The color of the edge from place `k` to place `k + 1` of the first circuit. -/
def firstColor (L k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 0
  else if k ≤ 2 * L + 1 then 1 + k % 2
  else if k = 2 * L + 2 then 0 else if k = 2 * L + 3 then 2 else if k = 2 * L + 4 then 0
  else if k ≤ 4 * L + 6 then 2 - k % 2 else 0

/-- The color of the edge from place `k` to place `k + 1` of circuit `c`; the mirror image exchanges the colors
`1` and `2`. -/
def color (L : ℕ) (c : Bool) (k : ℕ) : Fin 3 :=
  if c then (if firstColor L k = 0 then 0 else if firstColor L k = 1 then 2 else 1)
  else if firstColor L k = 0 then 0 else if firstColor L k = 1 then 1 else 2

theorem coord_le (L : ℕ) (c : Bool) (k : ℕ) : |(coord L c k).1| ≤ L + 1 ∧ |(coord L c k).2| ≤ L + 1 := by
  have h : |(firstCoord L k).1| ≤ L + 1 ∧ |(firstCoord L k).2| ≤ L + 1 := by
    unfold firstCoord
    split_ifs <;> constructor <;> rw [abs_le] <;> constructor <;> dsimp only <;> omega
  cases c
  · exact h
  · exact h.symm

theorem firstColor_le (L k : ℕ) : firstColor L k ≤ 2 := by unfold firstColor; split_ifs <;> omega

/-- The list of all places of the first circuit: `Place L k p q e` says that place `k` has coordinates `(p, q)`
and that the edge to the next place has color `e`. The parameter `h` counts along the two long sides. -/
inductive Place (L : ℕ) : ℕ → ℤ → ℤ → ℕ → Prop
  | start : Place L 0 0 0 1
  | turn : Place L 1 1 0 0
  | outEven (h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ L) : Place L (2 * h) h (1 - h) 1
  | outOdd (h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ L) : Place L (2 * h + 1) (h + 1) (1 - h) 2
  | end₁ : Place L (2 * L + 2) (L + 1) (-L) 0
  | end₂ : Place L (2 * L + 3) (L + 1) (-L) 2
  | end₃ : Place L (2 * L + 4) (L + 1) (-L - 1) 0
  | end₄ : Place L (2 * L + 5) (L + 1) (-L - 1) 1
  | backEven (h : ℕ) (h2 : h ≤ L) : Place L (4 * L + 6 - 2 * h) h (-h - 1) 2
  | backOdd (h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ L) : Place L (4 * L + 7 - 2 * h) h (-h) 1
  | last : Place L (4 * L + 7) 0 0 0

theorem place (L k : ℕ) (hk : k < 4 * L + 8) :
    Place L k (firstCoord L k).1 (firstCoord L k).2 (firstColor L k) := by
  have key : ∀ p q e, Place L k p q e → firstCoord L k = (p, q) ∧ firstColor L k = e := by
    intro p q e h
    unfold firstCoord firstColor
    cases h
    case start =>
      constructor
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_left (by omega)]
    case turn =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    case outEven =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Prod.mk.injEq]; constructor <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
    case outOdd =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Prod.mk.injEq]; constructor <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
    case end₁ =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Prod.mk.injEq]; constructor <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    case end₂ =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
    case end₃ =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    case end₄ =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Prod.mk.injEq]; constructor <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
    case backEven =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Prod.mk.injEq]; constructor <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
    case backOdd =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Prod.mk.injEq]; constructor <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
    case last =>
      constructor
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [Prod.mk.injEq]; constructor <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hex : ∃ p q e, Place L k p q e := by
    by_cases h0 : k = 0
    · subst h0; exact ⟨_, _, _, .start⟩
    by_cases h1 : k = 1
    · subst h1; exact ⟨_, _, _, .turn⟩
    by_cases h2 : k ≤ 2 * L + 1
    · rcases Nat.mod_two_eq_zero_or_one k with h | h
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
        exact ⟨_, _, _, .outEven m (by omega) (by omega)⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        exact ⟨_, _, _, .outOdd m (by omega) (by omega)⟩
    by_cases h3 : k = 2 * L + 2
    · subst h3; exact ⟨_, _, _, .end₁⟩
    by_cases h4 : k = 2 * L + 3
    · subst h4; exact ⟨_, _, _, .end₂⟩
    by_cases h5 : k = 2 * L + 4
    · subst h5; exact ⟨_, _, _, .end₃⟩
    by_cases h6 : k = 2 * L + 5
    · subst h6; exact ⟨_, _, _, .end₄⟩
    by_cases h7 : k = 4 * L + 7
    · subst h7; exact ⟨_, _, _, .last⟩
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · obtain ⟨m, hm, rfl⟩ : ∃ m, m ≤ L ∧ k = 4 * L + 6 - 2 * m := ⟨(4 * L + 6 - k) / 2, by omega, by omega⟩
      exact ⟨_, _, _, .backEven m hm⟩
    · obtain ⟨m, hm, hm', rfl⟩ : ∃ m, 1 ≤ m ∧ m ≤ L ∧ k = 4 * L + 7 - 2 * m :=
        ⟨(4 * L + 7 - k) / 2, by omega, by omega, by omega⟩
      exact ⟨_, _, _, .backOdd m hm hm'⟩
  obtain ⟨p, q, e, h⟩ := hex
  obtain ⟨h1, h2⟩ := key p q e h
  rw [h1, h2]; exact h

/-- The first coordinate of the difference along an edge of color `e` of the first circuit. -/
def step₁ (e : ℕ) : ℤ := if e = 1 then 1 else 0
/-- The second coordinate of the difference along an edge of color `e` of the first circuit. -/
def step₂ (e : ℕ) : ℤ := if e = 2 then 1 else 0

theorem firstCoord_last (L : ℕ) : firstCoord L (4 * L + 8) = (0, 0) := by
  unfold firstCoord; split_ifs <;> first | rfl | omega

/-- Every step of the first circuit runs along an edge of the given color. -/
theorem firstCoord_succ (L k : ℕ) (hk : k < 4 * L + 8) :
    (k % 2 = 1 → (firstCoord L k).1 = (firstCoord L (k + 1)).1 + step₁ (firstColor L k) ∧
      (firstCoord L k).2 = (firstCoord L (k + 1)).2 + step₂ (firstColor L k)) ∧
    (k % 2 = 0 → (firstCoord L (k + 1)).1 = (firstCoord L k).1 + step₁ (firstColor L k) ∧
      (firstCoord L (k + 1)).2 = (firstCoord L k).2 + step₂ (firstColor L k)) := by
  have h1 := place L k hk
  rcases Nat.lt_or_ge (k + 1) (4 * L + 8) with hk' | hk'
  · have h2 := place L (k + 1) hk'
    generalize (firstCoord L k).1 = p at *
    generalize (firstCoord L k).2 = q at *
    generalize (firstCoord L (k + 1)).1 = p' at *
    generalize (firstCoord L (k + 1)).2 = q' at *
    generalize firstColor L k = e at *
    generalize firstColor L (k + 1) = e' at *
    generalize hm : k + 1 = m at *
    cases h1 <;> cases h2 <;> first | (exfalso; omega) | (simp only [step₁, step₂]; norm_num <;> omega)
  · have hk2 : k + 1 = 4 * L + 8 := by omega
    rw [hk2, firstCoord_last]
    generalize (firstCoord L k).1 = p at *
    generalize (firstCoord L k).2 = q at *
    generalize firstColor L k = e at *
    cases h1 <;> first | (exfalso; omega) | (simp only [step₁, step₂]; norm_num <;> omega)

/-- Consecutive edges of the first circuit have different colors. -/
theorem firstColor_succ (L k : ℕ) (hL : 1 ≤ L) (hk : k + 1 < 4 * L + 8) : firstColor L (k + 1) ≠ firstColor L k := by
  have h1 := place L k (by omega)
  have h2 := place L (k + 1) hk
  generalize (firstCoord L k).1 = p at *
  generalize (firstCoord L k).2 = q at *
  generalize (firstCoord L (k + 1)).1 = p' at *
  generalize (firstCoord L (k + 1)).2 = q' at *
  generalize firstColor L k = e at *
  generalize firstColor L (k + 1) = e' at *
  generalize hm : k + 1 = m at *
  cases h1 <;> cases h2 <;> omega

/-- The vertices of the first circuit are distinct. -/
theorem firstCoord_inj (L k k' : ℕ) (hL : 1 ≤ L) (hk : k < 4 * L + 8)
    (hk' : k' < 4 * L + 8) (hp : k % 2 = k' % 2)
    (h1 : (firstCoord L k).1 = (firstCoord L k').1) (h2 : (firstCoord L k).2 = (firstCoord L k').2) :
    k = k' := by
  have h3 := place L k hk
  have h4 := place L k' hk'
  generalize (firstCoord L k).1 = p at *
  generalize (firstCoord L k).2 = q at *
  generalize (firstCoord L k').1 = p' at *
  generalize (firstCoord L k').2 = q' at *
  generalize firstColor L k = e at *
  generalize firstColor L k' = e' at *
  cases h3 <;> cases h4 <;> first | rfl | omega

/-- The two circuits have only the places `0` and `4 L + 7` in common. -/
theorem firstCoord_swap_inj (L k k' : ℕ) (hL : 1 ≤ L) (hk : k < 4 * L + 8)
    (hk' : k' < 4 * L + 8) (hp : k % 2 = k' % 2)
    (h1 : (firstCoord L k).1 = (firstCoord L k').2) (h2 : (firstCoord L k).2 = (firstCoord L k').1) :
    k = k' ∧ (k = 0 ∨ k = 4 * L + 7) := by
  have h3 := place L k hk
  have h4 := place L k' hk'
  generalize (firstCoord L k).1 = p at *
  generalize (firstCoord L k).2 = q at *
  generalize (firstCoord L k').1 = p' at *
  generalize (firstCoord L k').2 = q' at *
  generalize firstColor L k = e at *
  generalize firstColor L k' = e' at *
  cases h3 <;> cases h4 <;> omega

/-- The graph has no edges between vertices of the first circuit other than the edges of the circuit. -/
theorem firstCoord_edge (L k k' : ℕ) (hL : 1 ≤ L) (hk : k < 4 * L + 8)
    (hk' : k' < 4 * L + 8) (hp : k % 2 = 1) (hp' : k' % 2 = 0)
    (e : ℕ) (he : e ≤ 2) (h1 : (firstCoord L k).1 = (firstCoord L k').1 + step₁ e)
    (h2 : (firstCoord L k).2 = (firstCoord L k').2 + step₂ e) :
    (k + 1 = k' ∧ firstColor L k = e) ∨ (k = k' + 1 ∧ firstColor L k' = e) ∨
      (k = 4 * L + 7 ∧ k' = 0 ∧ e = 0) := by
  have h3 := place L k hk
  have h4 := place L k' hk'
  generalize (firstCoord L k).1 = p at *
  generalize (firstCoord L k).2 = q at *
  generalize (firstCoord L k').1 = p' at *
  generalize (firstCoord L k').2 = q' at *
  generalize firstColor L k = c at *
  generalize firstColor L k' = c' at *
  have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases he' with rfl | rfl | rfl <;> simp only [step₁, step₂] at h1 h2 <;> norm_num at h1 h2 <;>
    cases h3 <;> cases h4 <;> omega

/-- The graph has no edges between the two circuits other than those that belong to one of the circuits. Here
`k` is a place of the first circuit and `k'` one of the mirror image. -/
theorem firstCoord_edge_swap (L k k' : ℕ) (hL : 1 ≤ L) (hk : k < 4 * L + 8)
    (hk' : k' < 4 * L + 8) (hp : k % 2 = 1) (hp' : k' % 2 = 0)
    (e : ℕ) (he : e ≤ 2) (h1 : (firstCoord L k).1 = (firstCoord L k').2 + step₁ e)
    (h2 : (firstCoord L k).2 = (firstCoord L k').1 + step₂ e) :
    (k = 1 ∧ k' = 0 ∧ e = 1) ∨ (k = 4 * L + 7 ∧ k' = 4 * L + 6 ∧ e = 1) ∨
      (k = 4 * L + 7 ∧ k' = 0 ∧ e = 0) := by
  have h3 := place L k hk
  have h4 := place L k' hk'
  generalize (firstCoord L k).1 = p at *
  generalize (firstCoord L k).2 = q at *
  generalize (firstCoord L k').1 = p' at *
  generalize (firstCoord L k').2 = q' at *
  generalize firstColor L k = c at *
  generalize firstColor L k' = c' at *
  have he' : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases he' with rfl | rfl | rfl <;> simp only [step₁, step₂] at h1 h2 <;> norm_num at h1 h2 <;>
    cases h3 <;> cases h4 <;> omega

/-! ## Both circuits -/

/-- The first coordinate of the difference along an edge of a given color. -/
def edge₁ (D : Fin 3) : ℤ := if D = 1 then 1 else 0
/-- The second coordinate of the difference along an edge of a given color. -/
def edge₂ (D : Fin 3) : ℤ := if D = 2 then 1 else 0

theorem color_false (L k : ℕ) : edge₁ (color L false k) = step₁ (firstColor L k) ∧
    edge₂ (color L false k) = step₂ (firstColor L k) := by
  have h := firstColor_le L k
  unfold color
  generalize firstColor L k = e at *
  interval_cases e <;> decide

theorem color_true (L k : ℕ) : edge₁ (color L true k) = step₂ (firstColor L k) ∧
    edge₂ (color L true k) = step₁ (firstColor L k) := by
  have h := firstColor_le L k
  unfold color
  generalize firstColor L k = e at *
  interval_cases e <;> decide

theorem coord_succ (L : ℕ) (c : Bool) (k : ℕ) (hk : k < 4 * L + 8) :
    (k % 2 = 1 → (coord L c k).1 = (coord L c (k + 1)).1 + edge₁ (color L c k) ∧
      (coord L c k).2 = (coord L c (k + 1)).2 + edge₂ (color L c k)) ∧
    (k % 2 = 0 → (coord L c (k + 1)).1 = (coord L c k).1 + edge₁ (color L c k) ∧
      (coord L c (k + 1)).2 = (coord L c k).2 + edge₂ (color L c k)) := by
  obtain ⟨h1, h2⟩ := firstCoord_succ L k hk
  cases c
  · rw [(color_false L k).1, (color_false L k).2]
    exact ⟨h1, h2⟩
  · rw [(color_true L k).1, (color_true L k).2]
    exact ⟨fun h => (h1 h).symm, fun h => (h2 h).symm⟩

theorem color_succ (L : ℕ) (hL : 1 ≤ L) (c : Bool) (k : ℕ) (hk : k + 1 < 4 * L + 8) :
    color L c (k + 1) ≠ color L c k := by
  have h := firstColor_succ L k hL hk
  have h1 := firstColor_le L k
  have h2 := firstColor_le L (k + 1)
  unfold color
  generalize firstColor L k = e at *
  generalize firstColor L (k + 1) = e' at *
  interval_cases e <;> interval_cases e' <;> cases c <;> first | exact absurd rfl h | decide

theorem color_zero (L : ℕ) (c : Bool) : color L c 0 = if c then 2 else 1 := by
  cases c <;> simp [color, firstColor]

theorem color_one (L : ℕ) (c : Bool) : color L c 1 = 0 := by
  cases c <;> simp [color, firstColor]

theorem color_last (L : ℕ) (c : Bool) : color L c (4 * L + 7) = 0 := by
  have h : firstColor L (4 * L + 7) = 0 := by unfold firstColor; split_ifs <;> omega
  cases c <;> simp [color, h]

theorem coord_zero (L : ℕ) (c : Bool) : coord L c 0 = (0, 0) := by cases c <;> simp [coord, firstCoord]

theorem coord_length (L : ℕ) (c : Bool) : coord L c (4 * L + 8) = (0, 0) := by
  cases c <;> simp [coord, firstCoord_last]

/-- Two places of the same parity have the same vertex only if they are equal, or if they are the common places
of the two circuits. -/
theorem coord_inj {L : ℕ} (hL : 1 ≤ L) {c c' : Bool} {k k' : ℕ} (hk : k < 4 * L + 8) (hk' : k' < 4 * L + 8)
    (hp : k % 2 = k' % 2) (h : coord L c k = coord L c' k') :
    k = k' ∧ (c = c' ∨ k = 0 ∨ k = 4 * L + 7) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases c <;> cases c'
  · exact ⟨firstCoord_inj L k k' hL hk hk' hp h1 h2, Or.inl rfl⟩
  · obtain ⟨h3, h4⟩ := firstCoord_swap_inj L k k' hL hk hk' hp h1 h2
    exact ⟨h3, Or.inr h4⟩
  · obtain ⟨h3, h4⟩ := firstCoord_swap_inj L k k' hL hk hk' hp h2 h1
    exact ⟨h3, Or.inr h4⟩
  · exact ⟨firstCoord_inj L k k' hL hk hk' hp h2 h1, Or.inl rfl⟩

/-- Every edge between a vertex of kind `X` at place `k` and a vertex of kind `Y` at place `k'` belongs to one of
the circuits. -/
theorem coord_edge {L : ℕ} (hL : 1 ≤ L) {c c' : Bool} {k k' : ℕ} (hk : k < 4 * L + 8) (hk' : k' < 4 * L + 8)
    (hp : k % 2 = 1) (hp' : k' % 2 = 0) {D : Fin 3} (h1 : (coord L c k).1 = (coord L c' k').1 + edge₁ D)
    (h2 : (coord L c k).2 = (coord L c' k').2 + edge₂ D) :
    ∃ c'', (c = c'' ∨ k = 4 * L + 7) ∧ (c' = c'' ∨ k' = 0) ∧
      ((k + 1 = k' ∧ color L c'' k = D) ∨ (k = k' + 1 ∧ color L c'' k' = D) ∨
        (k = 4 * L + 7 ∧ k' = 0 ∧ D = 0)) := by
  have hD : D = 0 ∨ D = 1 ∨ D = 2 := (by decide : ∀ D : Fin 3, D = 0 ∨ D = 1 ∨ D = 2) D
  have hmain : ∀ c k k', k < 4 * L + 8 → k' < 4 * L + 8 → k % 2 = 1 → k' % 2 = 0 →
      (coord L c k).1 = (coord L c k').1 + edge₁ D → (coord L c k).2 = (coord L c k').2 + edge₂ D →
      (k + 1 = k' ∧ color L c k = D) ∨ (k = k' + 1 ∧ color L c k' = D) ∨
        (k = 4 * L + 7 ∧ k' = 0 ∧ D = 0) := by
    intro c k k' hk hk' hp hp' h1 h2
    cases c
    · rcases hD with rfl | rfl | rfl
      · rcases firstCoord_edge L k k' hL hk hk' hp hp' 0 (by omega) h1 h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | h
        · exact Or.inl ⟨h, by simp [color, h']⟩
        · exact Or.inr (Or.inl ⟨h, by simp [color, h']⟩)
        · exact Or.inr (Or.inr ⟨h.1, h.2.1, rfl⟩)
      · rcases firstCoord_edge L k k' hL hk hk' hp hp' 1 (by omega) h1 h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | h
        · exact Or.inl ⟨h, by simp [color, h']⟩
        · exact Or.inr (Or.inl ⟨h, by simp [color, h']⟩)
        · omega
      · rcases firstCoord_edge L k k' hL hk hk' hp hp' 2 (by omega) h1 h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | h
        · exact Or.inl ⟨h, by simp [color, h']⟩
        · exact Or.inr (Or.inl ⟨h, by simp [color, h']⟩)
        · omega
    · rcases hD with rfl | rfl | rfl
      · rcases firstCoord_edge L k k' hL hk hk' hp hp' 0 (by omega) h2 h1 with ⟨h, h'⟩ | ⟨h, h'⟩ | h
        · exact Or.inl ⟨h, by simp [color, h']⟩
        · exact Or.inr (Or.inl ⟨h, by simp [color, h']⟩)
        · exact Or.inr (Or.inr ⟨h.1, h.2.1, rfl⟩)
      · rcases firstCoord_edge L k k' hL hk hk' hp hp' 2 (by omega) h2 h1 with ⟨h, h'⟩ | ⟨h, h'⟩ | h
        · exact Or.inl ⟨h, by simp [color, h']⟩
        · exact Or.inr (Or.inl ⟨h, by simp [color, h']⟩)
        · omega
      · rcases firstCoord_edge L k k' hL hk hk' hp hp' 1 (by omega) h2 h1 with ⟨h, h'⟩ | ⟨h, h'⟩ | h
        · exact Or.inl ⟨h, by simp [color, h']⟩
        · exact Or.inr (Or.inl ⟨h, by simp [color, h']⟩)
        · omega
  have hlast : firstColor L (4 * L + 6) = 2 := by
    unfold firstColor
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  by_cases hcc : c = c'
  · subst hcc
    exact ⟨c, Or.inl rfl, Or.inl rfl, hmain c k k' hk hk' hp hp' h1 h2⟩
  · cases c <;> cases c'
    · exact absurd rfl hcc
    · rcases hD with rfl | rfl | rfl
      · rcases firstCoord_edge_swap L k k' hL hk hk' hp hp' 0 (by omega) h1 h2 with h | h | h
        · omega
        · omega
        · exact ⟨false, Or.inl rfl, Or.inr h.2.1, Or.inr (Or.inr ⟨h.1, h.2.1, rfl⟩)⟩
      · rcases firstCoord_edge_swap L k k' hL hk hk' hp hp' 1 (by omega) h1 h2 with ⟨rfl, rfl, -⟩ | h | h
        · exact ⟨false, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl ⟨rfl, by simp [color, firstColor]⟩)⟩
        · obtain ⟨rfl, rfl, -⟩ := h
          exact ⟨true, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl ⟨rfl, by simp [color, hlast]⟩)⟩
        · omega
      · rcases firstCoord_edge_swap L k k' hL hk hk' hp hp' 2 (by omega) h1 h2 with h | h | h <;> omega
    · rcases hD with rfl | rfl | rfl
      · rcases firstCoord_edge_swap L k k' hL hk hk' hp hp' 0 (by omega) h2 h1 with h | h | h
        · omega
        · omega
        · exact ⟨true, Or.inl rfl, Or.inr h.2.1, Or.inr (Or.inr ⟨h.1, h.2.1, rfl⟩)⟩
      · rcases firstCoord_edge_swap L k k' hL hk hk' hp hp' 2 (by omega) h2 h1 with h | h | h <;> omega
      · rcases firstCoord_edge_swap L k k' hL hk hk' hp hp' 1 (by omega) h2 h1 with ⟨rfl, rfl, -⟩ | h | h
        · exact ⟨true, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl ⟨rfl, by simp [color, firstColor]⟩)⟩
        · obtain ⟨rfl, rfl, -⟩ := h
          exact ⟨false, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl ⟨rfl, by simp [color, hlast]⟩)⟩
        · omega
    · exact absurd rfl hcc

end NoUniformDegreeBoundCurvesThroughExtremePoints
