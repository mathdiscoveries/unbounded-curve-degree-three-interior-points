/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.ClusterType
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Circuits

/-!
# The points of the example

The example has `R` rows. In a row, each vertex of the two circuits carries one cluster, and a cluster has `q`
columns with `s` points each. The clusters are placed so that two of them on different sides of the axis are tied
at a center exactly when their vertices are joined by an edge of that color and they lie in the same row. Only
the clusters at place `1` of a circuit are shifted vertically. Some more points that are tied to no other point
are added in order to reach every sufficiently large number of extreme points.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

/-- The parameters of the example: the circuits have length `4 L + 8`, and there are `N` rows in a round, `q`
columns, `s` offsets, `R` rows in total and `E` further points. -/
structure Table where
  /-- The parameter of the length of the circuits. -/
  L : ℕ
  /-- The number of rows in a round. -/
  N : ℕ
  /-- The number of columns. -/
  q : ℕ
  /-- The number of offsets. -/
  s : ℕ
  /-- The number of rows. -/
  R : ℕ
  /-- The number of further points. -/
  E : ℕ
  one_le : 1 ≤ L
  q_pos : 0 < q
  s_pos : 0 < s
  R_pos : 0 < R

namespace Table

variable (𝒯 : Table)

/-- The length of a circuit. -/
abbrev len : ℕ := 4 * 𝒯.L + 8

/-- The weight of the second coordinate in the exponents. -/
def weight : ℤ := 2 * 𝒯.L + 4

/-- The exponent of the cluster at place `k` of circuit `c`. -/
def expo (c : Bool) (k : ℕ) : ℤ := (coord 𝒯.L c k).1 + 𝒯.weight * (coord 𝒯.L c k).2

/-- The factor of a row, which lies between `1` and `2` and increases with the row. -/
def scale (ρ : ℕ) : ℝ := 2 - 1 / ((ρ : ℝ) + 1)

/-- The abscissa of the cluster of row `ρ` at place `k` of circuit `c`. -/
def base (ρ : ℕ) (c : Bool) (k : ℕ) : ℝ :=
  if k % 2 = 1 then scale ρ * 2 ^ 𝒯.expo c k else -(scale ρ * 2 ^ 𝒯.expo c k)⁻¹

/-- The exponent of the height of a center. -/
def centerExpo (D : Fin 3) : ℤ := edge₁ D + 𝒯.weight * edge₂ D

/-- The height of a center. -/
def center (D : Fin 3) : ℝ := 2 ^ 𝒯.centerExpo D

/-- The number of columns by which a turn of circuit `c` advances in row `ρ`. -/
def advance (c : Bool) (ρ : ℕ) : ℕ := if c then 2 * (ρ % 𝒯.N) + 1 else 2

/-- The advance, measured in the units of the places inside a cluster. -/
def jump (c : Bool) (ρ : ℕ) : ℝ := (2 * 𝒯.s + 2) * 𝒯.advance c ρ

/-- The nominal place of a point inside its cluster: `k` is the place on the circuit, `j` the column and `z` the
offset. -/
def nominal (k j z : ℕ) : ℝ := (2 * 𝒯.s + 2) * j + 2 * z + (k % 2 : ℕ)

/-- The vertical shift of a cluster; it is zero except at place `1`. -/
def lift (ρ : ℕ) (c : Bool) (k : ℕ) : ℝ :=
  if k = 1 then 𝒯.jump c ρ /
    (1 / (𝒯.base ρ c 1 ^ 2 + 1) - 1 / (𝒯.base ρ c 1 ^ 2 + 𝒯.center (color 𝒯.L c 0))) else 0

/-- The place of a point inside its cluster. It is chosen so that the level at the center of the edge from place
`0` to place `1` is the nominal place. -/
def shift (ρ : ℕ) (c : Bool) (k j z : ℕ) : ℝ :=
  𝒯.nominal k j z - 𝒯.lift ρ c k / (𝒯.base ρ c k ^ 2 + 𝒯.center (color 𝒯.L c 0))

/-- The vertices of the two circuits. The two common vertices are counted to the first circuit. -/
abbrev Vertex : Type :=
  {v : Bool × Fin 𝒯.len // v.1 = true → (v.2 : ℕ) ≠ 0 ∧ (v.2 : ℕ) ≠ 4 * 𝒯.L + 7}

/-- All points of the example other than the centers. -/
abbrev Index : Type := (Fin 𝒯.R × 𝒯.Vertex × Fin 𝒯.q × Fin 𝒯.s) ⊕ Fin 𝒯.E

/-- An exponent beyond those of all clusters. -/
def far : ℤ := (𝒯.L + 1) * (𝒯.weight + 1) + 1 + 𝒯.weight

/-- The configuration of the example. -/
def config : Config 𝒯.Index where
  base := Sum.elim (fun p => 𝒯.base p.1 p.2.1.1.1 p.2.1.1.2) fun e => 2 ^ 𝒯.far + (e : ℕ)
  shift := Sum.elim (fun p => 𝒯.shift p.1 p.2.1.1.1 p.2.1.1.2 p.2.2.1 p.2.2.2) fun _ => 0
  lift := Sum.elim (fun p => 𝒯.lift p.1 p.2.1.1.1 p.2.1.1.2) fun _ => 0
  height := 𝒯.center

/-! ## Exponents and abscissas -/

theorem one_le_scale (ρ : ℕ) : 1 ≤ scale ρ := by
  unfold scale
  have : 1 / ((ρ : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
  linarith

theorem scale_lt_two (ρ : ℕ) : scale ρ < 2 := by
  unfold scale
  have : 0 < 1 / ((ρ : ℝ) + 1) := by positivity
  linarith

theorem scale_strictMono : StrictMono scale := by
  intro ρ ρ' h
  unfold scale
  have h1 : (ρ : ℝ) < ρ' := Nat.cast_lt.2 h
  have : 1 / ((ρ' : ℝ) + 1) < 1 / ((ρ : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

theorem scale_mul_lt {ρ ρ' : ℕ} {n m : ℤ} (h : n < m) : scale ρ * 2 ^ n < scale ρ' * (2 : ℝ) ^ m := by
  have h1 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ m := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [zpow_add_one₀ (by norm_num)] at h1
  have h3 := mul_lt_mul_of_pos_right (scale_lt_two ρ) h2
  have h4 := mul_le_mul_of_nonneg_right (one_le_scale ρ') (by positivity : (0 : ℝ) ≤ 2 ^ m)
  linarith

theorem scale_mul_inj {ρ ρ' : ℕ} {n m : ℤ} (h : scale ρ * 2 ^ n = scale ρ' * (2 : ℝ) ^ m) : ρ = ρ' ∧ n = m := by
  have hnm : n = m := by
    rcases lt_trichotomy n m with h1 | h1 | h1
    · exact absurd h (scale_mul_lt h1).ne
    · exact h1
    · exact absurd h (scale_mul_lt h1).ne'
  subst hnm
  exact ⟨scale_strictMono.injective (mul_right_cancel₀ (by positivity) h), rfl⟩

theorem scale_mul_pos (ρ : ℕ) (n : ℤ) : 0 < scale ρ * (2 : ℝ) ^ n :=
  mul_pos (lt_of_lt_of_le one_pos (one_le_scale ρ)) (by positivity)

variable {𝒯}

theorem base_of_odd {k : ℕ} (hk : k % 2 = 1) (ρ : ℕ) (c : Bool) :
    𝒯.base ρ c k = scale ρ * 2 ^ 𝒯.expo c k := ite_eq_left hk

theorem base_of_even {k : ℕ} (hk : k % 2 = 0) (ρ : ℕ) (c : Bool) :
    𝒯.base ρ c k = -(scale ρ * 2 ^ 𝒯.expo c k)⁻¹ := ite_eq_right (by omega)

theorem base_pos_iff (ρ : ℕ) (c : Bool) (k : ℕ) : 0 < 𝒯.base ρ c k ↔ k % 2 = 1 := by
  have := scale_mul_pos ρ (𝒯.expo c k)
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [base_of_even h]
    have h2 : 0 < (scale ρ * 2 ^ 𝒯.expo c k)⁻¹ := by positivity
    exact iff_of_false (by linarith) (by omega)
  · rw [base_of_odd h]; exact iff_of_true this h

theorem base_neg_iff (ρ : ℕ) (c : Bool) (k : ℕ) : 𝒯.base ρ c k < 0 ↔ k % 2 = 0 := by
  have := scale_mul_pos ρ (𝒯.expo c k)
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [base_of_even h]
    have h2 : 0 < (scale ρ * 2 ^ 𝒯.expo c k)⁻¹ := by positivity
    exact iff_of_true (by linarith) h
  · rw [base_of_odd h]; exact iff_of_false (by linarith) (by omega)

theorem base_ne_zero (ρ : ℕ) (c : Bool) (k : ℕ) : 𝒯.base ρ c k ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact ((base_neg_iff ρ c k).2 h).ne
  · exact ((base_pos_iff ρ c k).2 h).ne'

/-- The exponent determines small coordinates. -/
theorem eq_zero_of_weight {a b : ℤ} (ha : |a| ≤ 2 * 𝒯.L + 3) (h : a + 𝒯.weight * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have h1 : 1 ≤ |b| := Int.one_le_abs hb
    have h2 : |a| = 𝒯.weight * |b| := by
      rw [show a = -(𝒯.weight * b) by linarith, abs_neg, abs_mul, abs_of_nonneg (by unfold weight; positivity)]
    have h3 : 𝒯.weight * 1 ≤ 𝒯.weight * |b| := mul_le_mul_of_nonneg_left h1 (by unfold weight; positivity)
    unfold weight at *
    linarith
  subst hb
  exact ⟨by linarith, rfl⟩

theorem edge₁_mem (D : Fin 3) : 0 ≤ edge₁ D ∧ edge₁ D ≤ 1 := by revert D; decide

theorem expo_edge {c c' : Bool} {k k' : ℕ} {D : Fin 3} (h : 𝒯.expo c k = 𝒯.expo c' k' + 𝒯.centerExpo D) :
    (coord 𝒯.L c k).1 = (coord 𝒯.L c' k').1 + edge₁ D ∧
      (coord 𝒯.L c k).2 = (coord 𝒯.L c' k').2 + edge₂ D := by
  have h1 := abs_le.1 (coord_le 𝒯.L c k).1
  have h2 := abs_le.1 (coord_le 𝒯.L c' k').1
  have h3 := edge₁_mem D
  have key := eq_zero_of_weight (𝒯 := 𝒯) (a := (coord 𝒯.L c k).1 - (coord 𝒯.L c' k').1 - edge₁ D)
    (b := (coord 𝒯.L c k).2 - (coord 𝒯.L c' k').2 - edge₂ D) (by rw [abs_le]; constructor <;> omega)
    (by unfold expo centerExpo at h; linarith)
  omega

theorem expo_inj {c c' : Bool} {k k' : ℕ} (h : 𝒯.expo c k = 𝒯.expo c' k') :
    coord 𝒯.L c k = coord 𝒯.L c' k' := by
  have h0 : 𝒯.centerExpo 0 = 0 := by simp [centerExpo, edge₁, edge₂]
  have := expo_edge (𝒯 := 𝒯) (D := 0) (h.trans (by rw [h0, add_zero]))
  simp only [show edge₁ 0 = 0 from rfl, show edge₂ 0 = 0 from rfl, add_zero] at this
  exact Prod.ext this.1 this.2

/-- Two clusters are equal only if their rows and vertices are equal. -/
theorem base_inj {ρ ρ' : ℕ} {c c' : Bool} {k k' : ℕ} (h : 𝒯.base ρ c k = 𝒯.base ρ' c' k') :
    ρ = ρ' ∧ k % 2 = k' % 2 ∧ coord 𝒯.L c k = coord 𝒯.L c' k' := by
  have hp : k % 2 = k' % 2 := by
    have h1 := base_pos_iff (𝒯 := 𝒯) ρ c k
    have h2 := base_pos_iff (𝒯 := 𝒯) ρ' c' k'
    rw [h] at h1
    have := h1.symm.trans h2
    omega
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [base_of_even hk, base_of_even (hp ▸ hk), neg_inj, inv_inj] at h
    obtain ⟨h1, h2⟩ := scale_mul_inj h
    exact ⟨h1, hp, expo_inj h2⟩
  · rw [base_of_odd hk, base_of_odd (hp ▸ hk)] at h
    obtain ⟨h1, h2⟩ := scale_mul_inj h
    exact ⟨h1, hp, expo_inj h2⟩

/-- Two clusters on different sides are tied at a center exactly when they lie in the same row and their
exponents differ by the exponent of the center. -/
theorem base_tie_iff {ρ ρ' : ℕ} {c c' : Bool} {k k' : ℕ} (hk : k % 2 = 1) (hk' : k' % 2 = 0) (D : Fin 3) :
    𝒯.base ρ c k * 𝒯.base ρ' c' k' + 𝒯.center D = 0 ↔
      ρ = ρ' ∧ 𝒯.expo c k = 𝒯.expo c' k' + 𝒯.centerExpo D := by
  have h2 := scale_mul_pos ρ' (𝒯.expo c' k')
  rw [base_of_odd hk, base_of_even hk']
  have hiff : scale ρ * 2 ^ 𝒯.expo c k * -(scale ρ' * 2 ^ 𝒯.expo c' k')⁻¹ + 𝒯.center D = 0 ↔
      scale ρ * 2 ^ 𝒯.expo c k = scale ρ' * 2 ^ (𝒯.expo c' k' + 𝒯.centerExpo D) := by
    rw [zpow_add₀ (by norm_num), ← mul_assoc]
    unfold center
    generalize scale ρ' * 2 ^ 𝒯.expo c' k' = y at *
    generalize scale ρ * 2 ^ 𝒯.expo c k = x at *
    generalize (2 : ℝ) ^ 𝒯.centerExpo D = d at *
    have h3 := h2.ne'
    constructor
    · intro h
      have h4 : x * -y⁻¹ * y = -x := by field_simp
      have h5 : (x * -y⁻¹ + d) * y = 0 := by rw [h, zero_mul]
      linarith
    · rintro rfl
      field_simp
      ring
  rw [hiff]
  constructor
  · exact scale_mul_inj
  · rintro ⟨rfl, h⟩; rw [h]

/-! ## Levels -/

theorem center_zero : 𝒯.center 0 = 1 := by simp [center, centerExpo, edge₁, edge₂]
theorem center_one : 𝒯.center 1 = 2 := by simp [center, centerExpo, edge₁, edge₂]
theorem center_two : 𝒯.center 2 = 2 ^ 𝒯.weight := by simp [center, centerExpo, edge₁, edge₂]
theorem center_pos (D : Fin 3) : 0 < 𝒯.center D := by unfold center; positivity

theorem two_lt_center_two : 2 < 𝒯.center 2 := by
  rw [center_two]
  calc (2 : ℝ) < 2 ^ (2 : ℤ) := by norm_num
    _ ≤ 2 ^ 𝒯.weight := zpow_le_zpow_right₀ (by norm_num) (by unfold weight; omega)

theorem center_strictMono : StrictMono 𝒯.center := by
  have h := two_lt_center_two (𝒯 := 𝒯)
  intro D D' hD
  have : (D = 0 ∧ D' = 1) ∨ (D = 0 ∧ D' = 2) ∨ (D = 1 ∧ D' = 2) := by revert D D'; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [center_zero, center_one]; norm_num
  · rw [center_zero]; linarith
  · rw [center_one]; exact h

theorem one_lt_center_in (c : Bool) : 1 < 𝒯.center (color 𝒯.L c 0) := by
  rw [← center_zero (𝒯 := 𝒯)]
  apply center_strictMono
  rw [color_zero]; cases c <;> decide

/-- The level of a point of the cluster at place `k` of circuit `c` at the center `D`. -/
def lev (𝒯 : Table) (D : Fin 3) (ρ : ℕ) (c : Bool) (k j z : ℕ) : ℝ :=
  𝒯.shift ρ c k j z + 𝒯.lift ρ c k / (𝒯.base ρ c k ^ 2 + 𝒯.center D)

theorem lev_of_ne {k : ℕ} (hk : k ≠ 1) (D : Fin 3) (ρ : ℕ) (c : Bool) (j z : ℕ) :
    𝒯.lev D ρ c k j z = 𝒯.nominal k j z := by
  simp [lev, shift, lift, hk]

theorem lev_in (ρ : ℕ) (c : Bool) (k j z : ℕ) :
    𝒯.lev (color 𝒯.L c 0) ρ c k j z = 𝒯.nominal k j z := by
  simp [lev, shift]

theorem lev_out (ρ : ℕ) (c : Bool) (j z : ℕ) :
    𝒯.lev 0 ρ c 1 j z = 𝒯.nominal 1 j z + 𝒯.jump c ρ := by
  unfold lev shift lift
  rw [ite_eq_left rfl, center_zero]
  have h1 := one_lt_center_in (𝒯 := 𝒯) c
  generalize 𝒯.center (color 𝒯.L c 0) = d at *
  have hb : 0 ≤ 𝒯.base ρ c 1 ^ 2 := sq_nonneg _
  generalize 𝒯.base ρ c 1 ^ 2 = b at *
  have h2 : 1 / (b + 1) - 1 / (b + d) ≠ 0 := by
    have : 1 / (b + d) < 1 / (b + 1) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have h3 : 𝒯.jump c ρ / (1 / (b + 1) - 1 / (b + d)) * (1 / (b + 1) - 1 / (b + d)) = 𝒯.jump c ρ :=
    div_mul_cancel₀ _ h2
  generalize 𝒯.jump c ρ / (1 / (b + 1) - 1 / (b + d)) = e at *
  rw [← h3]
  ring

/-- The difference of the levels along an edge of the graph. -/
theorem lev_sub {ρ : ℕ} {c c' : Bool} {k k' : ℕ} (hk : k < 𝒯.len) (hk' : k' < 𝒯.len) (hp : k % 2 = 1)
    (hp' : k' % 2 = 0) {D : Fin 3} (h : 𝒯.expo c k = 𝒯.expo c' k' + 𝒯.centerExpo D) (j z j' z' : ℕ) :
    𝒯.lev D ρ c k j z - 𝒯.lev D ρ c' k' j' z' = 𝒯.nominal k j z - 𝒯.nominal k' j' z' +
      if k = 1 ∧ k' = 2 then 𝒯.jump c ρ else 0 := by
  obtain ⟨h1, h2⟩ := expo_edge h
  obtain ⟨e, hc, hc', hcase⟩ := coord_edge 𝒯.one_le hk hk' hp hp' h1 h2
  rw [lev_of_ne (by omega : k' ≠ 1)]
  by_cases hk1 : k = 1
  · subst hk1
    have hce : c = e := hc.resolve_right (by omega)
    subst hce
    rcases hcase with ⟨rfl, hD⟩ | ⟨h3, hD⟩ | h3
    · rw [color_one] at hD
      subst hD
      rw [lev_out, ite_eq_left ⟨rfl, rfl⟩]; ring
    · have : k' = 0 := by omega
      subst this
      subst hD
      rw [lev_in, ite_eq_right (by simp)]; ring
    · omega
  · rw [lev_of_ne hk1, ite_eq_right (fun h => hk1 h.1)]; ring

/-- Points on the two ends of an edge never have the same level: the difference is odd. -/
theorem lev_ne {ρ : ℕ} {c c' : Bool} {k k' : ℕ} (hk : k < 𝒯.len) (hk' : k' < 𝒯.len) (hp : k % 2 = 1)
    (hp' : k' % 2 = 0) {D : Fin 3} (h : 𝒯.expo c k = 𝒯.expo c' k' + 𝒯.centerExpo D) (j z j' z' : ℕ) :
    𝒯.lev D ρ c k j z ≠ 𝒯.lev D ρ c' k' j' z' := by
  intro h0
  have h1 := lev_sub (ρ := ρ) hk hk' hp hp' h j z j' z'
  rw [h0, sub_self] at h1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (if k = 1 ∧ k' = 2 then 𝒯.jump c ρ else 0) = (2 * 𝒯.s + 2) * (m : ℝ) := by
    split_ifs
    · exact ⟨𝒯.advance c ρ, rfl⟩
    · exact ⟨0, by simp⟩
  rw [hm] at h1
  unfold nominal at h1
  rw [hp, hp'] at h1
  have h2 : (0 : ℤ) = 2 * ((𝒯.s + 1) * ((j : ℤ) - j' + m) + (z - z')) + 1 := by
    have h3 : (0 : ℝ) = 2 * ((𝒯.s + 1) * ((j : ℝ) - j' + m) + (z - z')) + 1 := by
      push_cast at h1
      linarith
    exact_mod_cast h3
  omega

end Table

end NoUniformDegreeBoundCurvesThroughExtremePoints
