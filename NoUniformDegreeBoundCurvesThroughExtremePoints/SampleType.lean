/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Samples

/-!
# The order type of the example and its small restrictions

The data of the example satisfy the conditions for a small perturbation, and in the resulting order type
exactly the three centers are interior. A restriction that keeps fewer extreme points than a circuit has vertices
misses a vertex of each circuit in each row. There the circuits can be cut, and new places without vertical shifts
give the same order type. So such a restriction satisfies the marked disk condition.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

namespace Table

variable {𝒯 : Table}

theorem len_eq (𝒯 : Table) : 𝒯.len = 4 * 𝒯.L + 8 := rfl

theorem len_pos (𝒯 : Table) : 0 < 𝒯.len := Nat.succ_pos _

/-- The vertex at place `k` of circuit `c`; the places are read modulo the length. -/
def vtx (𝒯 : Table) (c : Bool) (k : ℕ) : 𝒯.Vertex :=
  if h : k % 𝒯.len = 0 ∨ k % 𝒯.len = 4 * 𝒯.L + 7 then
    ⟨(false, ⟨k % 𝒯.len, Nat.mod_lt _ 𝒯.len_pos⟩), fun h => absurd h (by simp)⟩
  else ⟨(c, ⟨k % 𝒯.len, Nat.mod_lt _ 𝒯.len_pos⟩), fun _ => not_or.1 h⟩

theorem vtx_place (c : Bool) (k : ℕ) : ((𝒯.vtx c k).1.2 : ℕ) = k % 𝒯.len := by
  unfold vtx; split_ifs <;> rfl

theorem vtx_circuit (c : Bool) (k : ℕ) :
    (𝒯.vtx c k).1.1 = c ∨ k % 𝒯.len = 0 ∨ k % 𝒯.len = 4 * 𝒯.L + 7 := by
  unfold vtx; split_ifs with h
  · exact Or.inr h
  · exact Or.inl rfl

theorem vtx_common {k : ℕ} (h : k % 𝒯.len = 0 ∨ k % 𝒯.len = 4 * 𝒯.L + 7) (c c' : Bool) :
    𝒯.vtx c k = 𝒯.vtx c' k := by
  unfold vtx; rw [dite_eq_left h, dite_eq_left h]

theorem vtx_len (c c' : Bool) : 𝒯.vtx c 𝒯.len = 𝒯.vtx c' 0 := by
  unfold vtx
  simp

theorem vtx_self (v : 𝒯.Vertex) : 𝒯.vtx v.1.1 v.1.2 = v := by
  obtain ⟨⟨c, k⟩, h⟩ := v
  have hk : (k : ℕ) % 𝒯.len = k := Nat.mod_eq_of_lt k.2
  unfold vtx
  split_ifs with h'
  · refine Subtype.ext (Prod.ext ?_ (Fin.ext hk))
    cases c
    · rfl
    · have h2 : (k : ℕ) % 𝒯.len = 0 ∨ (k : ℕ) % 𝒯.len = 4 * 𝒯.L + 7 := h'
      rw [hk] at h2
      exact absurd h2 (not_or.2 (h rfl))
  · exact Subtype.ext (Prod.ext rfl (Fin.ext hk))

theorem coord_vtx (c : Bool) {k : ℕ} (hk : k ≤ 𝒯.len) :
    coord 𝒯.L (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 = coord 𝒯.L c k := by
  rw [vtx_place]
  have hlast : ∀ c, coord 𝒯.L c (4 * 𝒯.L + 7) = (0, 0) := by
    intro c
    have h1 := (coord_succ 𝒯.L c (4 * 𝒯.L + 7) (by omega)).1 (by omega)
    rw [color_last, coord_length] at h1
    exact Prod.ext h1.1 h1.2
  rcases Nat.lt_or_ge k 𝒯.len with h | h
  · rw [Nat.mod_eq_of_lt h]
    rcases vtx_circuit (𝒯 := 𝒯) c k with h' | h'
    · rw [h']
    · rw [Nat.mod_eq_of_lt h] at h'
      rcases h' with h' | h' <;> rw [h']
      · rw [coord_zero, coord_zero]
      · rw [hlast, hlast]
  · have : k = 𝒯.len := le_antisymm hk h
    rw [this, Nat.mod_self, coord_zero, coord_length]

theorem base_vtx (ρ : ℕ) (c : Bool) {k : ℕ} (hk : k ≤ 𝒯.len) :
    𝒯.base ρ (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 = 𝒯.base ρ c k := by
  have h1 := coord_vtx (𝒯 := 𝒯) c hk
  have h2 : ((𝒯.vtx c k).1.2 : ℕ) % 2 = k % 2 := by
    rw [vtx_place]; exact Nat.mod_mod_of_dvd _ ⟨2 * 𝒯.L + 4, by unfold len; ring⟩
  unfold base expo
  rw [h1, h2]

theorem vertex_ext {v v' : 𝒯.Vertex} (hp : (v.1.2 : ℕ) % 2 = v'.1.2 % 2)
    (h : coord 𝒯.L v.1.1 v.1.2 = coord 𝒯.L v'.1.1 v'.1.2) : v = v' := by
  obtain ⟨h1, h2⟩ := coord_inj 𝒯.one_le v.1.2.2 v'.1.2.2 hp h
  refine Subtype.ext (Prod.ext ?_ (Fin.ext h1))
  rcases h2 with h2 | h2
  · exact h2
  · have e1 : v.1.1 = false := by
      by_contra h3
      have := v.2 (by simpa using h3)
      omega
    have e2 : v'.1.1 = false := by
      by_contra h3
      have := v'.2 (by simpa using h3)
      omega
    rw [e1, e2]

/-! ## Validity -/

theorem expo_abs_le (c : Bool) (k : ℕ) : |𝒯.expo c k| ≤ (𝒯.L + 1) * (𝒯.weight + 1) := by
  obtain ⟨h1, h2⟩ := coord_le 𝒯.L c k
  have hw : 0 ≤ 𝒯.weight := by unfold weight; positivity
  unfold expo
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw]
  have := mul_le_mul_of_nonneg_left h2 hw
  linarith

theorem base_lt_far (ρ : ℕ) (c : Bool) (k : ℕ) : 𝒯.base ρ c k < 2 ^ 𝒯.far := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact ((base_neg_iff ρ c k).2 h).trans (by positivity)
  · rw [base_of_odd h, ← one_mul ((2 : ℝ) ^ 𝒯.far)]
    have h1 := (abs_le.1 (expo_abs_le (𝒯 := 𝒯) c k)).2
    have hw : 0 ≤ 𝒯.weight := by unfold weight; positivity
    refine (scale_mul_lt (ρ' := 0) (m := 𝒯.far) (by unfold far; omega)).trans_eq ?_
    simp [scale]; norm_num

theorem far_no_tie (ρ : ℕ) (c : Bool) {k : ℕ} (hk : k % 2 = 0) (e : ℕ) (D : Fin 3) :
    ((2 : ℝ) ^ 𝒯.far + e) * 𝒯.base ρ c k + 𝒯.center D < 0 := by
  rw [base_of_even hk]
  have h1 := (abs_le.1 (expo_abs_le (𝒯 := 𝒯) c k)).2
  have h2 := scale_mul_pos ρ (𝒯.expo c k)
  have h3 : scale ρ * 2 ^ 𝒯.expo c k < 2 ^ ((𝒯.L + 1 : ℤ) * (𝒯.weight + 1) + 1) := by
    refine (scale_mul_lt (ρ' := 0) (Int.lt_add_one_of_le h1)).trans_eq ?_
    simp [scale]; norm_num
  have h4 : 𝒯.center D ≤ 2 ^ 𝒯.weight := by
    rw [← center_two]; exact center_strictMono.monotone (Fin.le_last D)
  have h5 : (2 : ℝ) ^ 𝒯.far = 2 ^ ((𝒯.L + 1 : ℤ) * (𝒯.weight + 1) + 1) * 2 ^ 𝒯.weight := by
    rw [← zpow_add₀ (by norm_num)]; rfl
  generalize scale ρ * 2 ^ 𝒯.expo c k = y at *
  generalize (2 : ℝ) ^ ((𝒯.L + 1 : ℤ) * (𝒯.weight + 1) + 1) = g at *
  have h6 : (0 : ℝ) < 2 ^ 𝒯.weight := by positivity
  generalize (2 : ℝ) ^ 𝒯.weight = m at *
  rw [h5]
  have h7 : 1 < g * y⁻¹ := by
    rw [← div_eq_mul_inv, one_lt_div h2]; exact h3
  have h8 : 0 ≤ (e : ℝ) * y⁻¹ := by positivity
  have h9 : m < g * y⁻¹ * m := by
    have := mul_lt_mul_of_pos_right h7 h6
    linarith
  have h10 : (g * m + e) * -y⁻¹ = -(g * y⁻¹ * m) - e * y⁻¹ := by ring
  rw [h10]
  linarith

theorem level_config (D : Fin 3) (p : Fin 𝒯.R × 𝒯.Vertex × Fin 𝒯.q × Fin 𝒯.s) :
    𝒯.config.level D (Sum.inl p) = 𝒯.lev D p.1 p.2.1.1.1 p.2.1.1.2 p.2.2.1 p.2.2.2 := rfl

theorem config_base_inj {p p' : Fin 𝒯.R × 𝒯.Vertex × Fin 𝒯.q × Fin 𝒯.s}
    (h : 𝒯.config.base (Sum.inl p) = 𝒯.config.base (Sum.inl p')) : p.1 = p'.1 ∧ p.2.1 = p'.2.1 := by
  obtain ⟨h1, h2, h3⟩ := base_inj h
  exact ⟨Fin.ext h1, vertex_ext h2 h3⟩

theorem nominal_inj {k j z j' z' : ℕ} (hz : z < 𝒯.s) (hz' : z' < 𝒯.s)
    (h : 𝒯.nominal k j z = 𝒯.nominal k j' z') : j = j' ∧ z = z' := by
  unfold nominal at h
  have h1 : (2 * 𝒯.s + 2) * j + 2 * z = (2 * 𝒯.s + 2) * j' + 2 * z' := by
    have : ((2 * 𝒯.s + 2) * j + 2 * z : ℝ) = (2 * 𝒯.s + 2) * j' + 2 * z' := by linarith
    exact_mod_cast this
  have hj : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hlt
    · have := Nat.mul_le_mul_left (2 * 𝒯.s + 2) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one, Nat.mul_add] at this
      omega
    · exact heq
    · have := Nat.mul_le_mul_left (2 * 𝒯.s + 2) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one, Nat.mul_add] at this
      omega
  subst hj
  exact ⟨rfl, by omega⟩

/-- A tie in the example is an edge of the graph in one row. -/
theorem config_tie {D : Fin 3} {i j : 𝒯.Index} (hi : 0 < 𝒯.config.base i)
    (h : 𝒯.config.base i * 𝒯.config.base j + 𝒯.config.height D = 0) :
    ∃ p p' : Fin 𝒯.R × 𝒯.Vertex × Fin 𝒯.q × Fin 𝒯.s, i = Sum.inl p ∧ j = Sum.inl p' ∧ p.1 = p'.1 ∧
      (p.2.1.1.2 : ℕ) % 2 = 1 ∧ (p'.2.1.1.2 : ℕ) % 2 = 0 ∧
      𝒯.expo p.2.1.1.1 p.2.1.1.2 = 𝒯.expo p'.2.1.1.1 p'.2.1.1.2 + 𝒯.centerExpo D := by
  have hd : 0 < 𝒯.config.height D := center_pos D
  have hj : 𝒯.config.base j < 0 := by
    by_contra hj
    have := mul_nonneg hi.le (not_lt.1 hj)
    linarith
  rcases j with p' | e'
  · have hp' := (base_neg_iff _ _ _).1 hj
    rcases i with p | e
    · have hp := (base_pos_iff _ _ _).1 hi
      obtain ⟨h1, h2⟩ := (base_tie_iff hp hp' D).1 h
      exact ⟨p, p', rfl, rfl, Fin.ext h1, hp, hp', h2⟩
    · exact absurd h (far_no_tie _ _ hp' _ D).ne
  · have : 0 < 𝒯.config.base (Sum.inr e') := by
      show (0 : ℝ) < 2 ^ 𝒯.far + (e' : ℕ)
      positivity
    exact absurd hj (by linarith)

theorem config_valid (𝒯 : Table) : 𝒯.config.Valid where
  base_ne i := by
    rcases i with p | e
    · exact base_ne_zero _ _ _
    · have : (0 : ℝ) < 2 ^ 𝒯.far + (e : ℕ) := by positivity
      exact this.ne'
  lift_eq i j h := by
    rcases i with p | e <;> rcases j with p' | e'
    · obtain ⟨h1, h2⟩ := config_base_inj h
      show 𝒯.lift p.1 p.2.1.1.1 p.2.1.1.2 = 𝒯.lift p'.1 p'.2.1.1.1 p'.2.1.1.2
      rw [h1, h2]
    · have h1 : 𝒯.base p.1 p.2.1.1.1 p.2.1.1.2 = 2 ^ 𝒯.far + (e' : ℕ) := h
      have h2 := base_lt_far (𝒯 := 𝒯) p.1 p.2.1.1.1 p.2.1.1.2
      have h3 : (0 : ℝ) ≤ (e' : ℕ) := Nat.cast_nonneg _
      linarith
    · have h1 : (2 : ℝ) ^ 𝒯.far + (e : ℕ) = 𝒯.base p'.1 p'.2.1.1.1 p'.2.1.1.2 := h
      have h2 := base_lt_far (𝒯 := 𝒯) p'.1 p'.2.1.1.1 p'.2.1.1.2
      have h3 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
      linarith
    · rfl
  lift_neg i h := by
    rcases i with p | e
    · have := (base_neg_iff _ _ _).1 h
      exact ite_eq_right (by omega)
    · rfl
  inj i j h h' := by
    rcases i with p | e <;> rcases j with p' | e'
    · obtain ⟨h1, h2⟩ := config_base_inj h
      obtain ⟨ρ, v, j, z⟩ := p
      obtain ⟨ρ', v', j', z'⟩ := p'
      dsimp only at h1 h2
      subst h1 h2
      have h3 : 𝒯.shift ρ v.1.1 v.1.2 j z = 𝒯.shift ρ v.1.1 v.1.2 j' z' := h'
      obtain ⟨h4, h5⟩ := nominal_inj z.2 z'.2 (sub_left_injective h3)
      rw [Fin.ext h4, Fin.ext h5]
    · have h1 : 𝒯.base p.1 p.2.1.1.1 p.2.1.1.2 = 2 ^ 𝒯.far + (e' : ℕ) := h
      have h2 := base_lt_far (𝒯 := 𝒯) p.1 p.2.1.1.1 p.2.1.1.2
      have h3 : (0 : ℝ) ≤ (e' : ℕ) := Nat.cast_nonneg _
      linarith
    · have h1 : (2 : ℝ) ^ 𝒯.far + (e : ℕ) = 𝒯.base p'.1 p'.2.1.1.1 p'.2.1.1.2 := h
      have h2 := base_lt_far (𝒯 := 𝒯) p'.1 p'.2.1.1.1 p'.2.1.1.2
      have h3 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
      linarith
    · have h1 : (2 : ℝ) ^ 𝒯.far + (e : ℕ) = 2 ^ 𝒯.far + (e' : ℕ) := h
      have h2 : ((e : ℕ) : ℝ) = (e' : ℕ) := by linarith
      rw [Fin.ext (Nat.cast_injective h2)]
  height_pos := center_pos
  height_mono := center_strictMono
  tie_ne D i j hi h := by
    obtain ⟨p, p', rfl, rfl, h1, h2, h3, h4⟩ := config_tie hi h
    rw [level_config, level_config, h1]
    exact lev_ne p.2.1.1.2.2 p'.2.1.1.2.2 h2 h3 h4 _ _ _ _

/-- The index of a point; all numbers are read modulo their ranges. -/
def sample (𝒯 : Table) (ρ : ℕ) (c : Bool) (k j z : ℕ) : 𝒯.Index :=
  Sum.inl (⟨ρ % 𝒯.R, Nat.mod_lt _ 𝒯.R_pos⟩, 𝒯.vtx c k, ⟨j % 𝒯.q, Nat.mod_lt _ 𝒯.q_pos⟩,
    ⟨z % 𝒯.s, Nat.mod_lt _ 𝒯.s_pos⟩)

theorem base_sample {ρ : ℕ} (hρ : ρ < 𝒯.R) (c : Bool) {k : ℕ} (hk : k ≤ 𝒯.len) (j z : ℕ) :
    𝒯.config.base (𝒯.sample ρ c k j z) = 𝒯.base ρ c k := by
  have h : 𝒯.base (ρ % 𝒯.R) (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 = 𝒯.base ρ c k := by
    rw [Nat.mod_eq_of_lt hρ, base_vtx ρ c hk]
  exact h

theorem firstCoord_corner (L : ℕ) : firstCoord L (2 * L + 4) = ((L : ℤ) + 1, -(L : ℤ) - 1) ∧
    firstCoord L (2 * L + 5) = ((L : ℤ) + 1, -(L : ℤ) - 1) := by
  constructor
  · unfold firstCoord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
  · unfold firstCoord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), Prod.mk.injEq]
    omega

/-- Exactly the points other than the centers are extreme. -/
theorem hull_config {t : ℝ} (ht : 𝒯.config.Good t) :
    (Config.orderType 𝒯.config_valid ht).hull = Set.range (Sum.inr : 𝒯.Index → Fin 3 ⊕ 𝒯.Index) := by
  have hR := 𝒯.R_pos
  let m : ℤ := (𝒯.L + 1) * (𝒯.weight - 1)
  have hw : 𝒯.weight = 2 * 𝒯.L + 4 := rfl
  have hL := 𝒯.one_le
  have hm : 𝒯.weight < 2 * m := by
    have h1 : (1 : ℤ) ≤ 𝒯.L := by exact_mod_cast hL
    have h2 : 𝒯.weight - 1 ≤ m := le_mul_of_one_le_left (by omega) (by omega)
    omega
  have hm0 : 0 < m := by omega
  obtain ⟨c1, c2⟩ := firstCoord_corner 𝒯.L
  have e1 : 𝒯.expo false (2 * 𝒯.L + 4) = -m := by
    unfold expo coord; simp only [Bool.false_eq_true, ite_false, c1, m]; ring
  have e2 : 𝒯.expo false (2 * 𝒯.L + 5) = -m := by
    unfold expo coord; simp only [Bool.false_eq_true, ite_false, c2, m]; ring
  have e3 : 𝒯.expo true (2 * 𝒯.L + 4) = m := by
    unfold expo coord; simp only [ite_true, c1, m, Prod.fst_swap, Prod.snd_swap]; ring
  have e4 : 𝒯.expo true (2 * 𝒯.L + 5) = m := by
    unfold expo coord; simp only [ite_true, c2, m, Prod.fst_swap, Prod.snd_swap]; ring
  have b1 := base_sample hR false (k := 2 * 𝒯.L + 4) (by unfold len; omega) 0 0
  have b2 := base_sample hR false (k := 2 * 𝒯.L + 5) (by unfold len; omega) 0 0
  have b3 := base_sample hR true (k := 2 * 𝒯.L + 4) (by unfold len; omega) 0 0
  have b4 := base_sample hR true (k := 2 * 𝒯.L + 5) (by unfold len; omega) 0 0
  rw [base_of_even (by omega), e1] at b1
  rw [base_of_odd (by omega), e2] at b2
  rw [base_of_even (by omega), e3] at b3
  rw [base_of_odd (by omega), e4] at b4
  have p1 := scale_mul_pos 0 (-m)
  have p2 := scale_mul_pos 0 m
  have hs : scale 0 = 1 := by simp [scale]; norm_num
  have p3 : scale 0 * (2 : ℝ) ^ (-m) < scale 0 * 2 ^ m := scale_mul_lt (by omega)
  have hprod : scale 0 * (2 : ℝ) ^ (-m) * (scale 0 * 2 ^ m) = 1 := by
    rw [hs, one_mul, one_mul, ← zpow_add₀ (by norm_num)]; simp
  have hbig : (2 : ℝ) ^ 𝒯.weight < scale 0 * 2 ^ m * (scale 0 * 2 ^ m) := by
    rw [hs, one_mul, ← zpow_add₀ (by norm_num)]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  have h0 : 𝒯.config.height 0 = 1 := center_zero
  have h2 : 𝒯.config.height 2 = 2 ^ 𝒯.weight := center_two
  generalize scale 0 * (2 : ℝ) ^ (-m) = u at *
  generalize scale 0 * (2 : ℝ) ^ m = v at *
  have hinv : u⁻¹ = v := inv_eq_of_mul_eq_one_right hprod
  have hinv' : v⁻¹ = u := by rw [← hinv, inv_inv]
  rw [hinv] at b1
  rw [hinv'] at b3
  refine Config.hull_eq_range 𝒯.config_valid ht (i₀ := 𝒯.sample 0 false (2 * 𝒯.L + 5) 0 0)
    (i₁ := 𝒯.sample 0 true (2 * 𝒯.L + 5) 0 0) (j₀ := 𝒯.sample 0 true (2 * 𝒯.L + 4) 0 0)
    (j₁ := 𝒯.sample 0 false (2 * 𝒯.L + 4) 0 0) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [b2]; exact p1
  · rw [b2, b4]; exact p3
  · rw [b1, b3]; linarith
  · rw [b3]; linarith
  · rw [b2, b3, h0]
    have : u * u < 1 := by
      calc u * u < u * v := mul_lt_mul_of_pos_left p3 p1
        _ = 1 := hprod
    linarith
  · rw [b4, b1, h2]; linarith

/-- The number of points other than the centers. -/
theorem card_index (𝒯 : Table) :
    Nat.card 𝒯.Index = 𝒯.R * (Nat.card 𝒯.Vertex * (𝒯.q * 𝒯.s)) + 𝒯.E := by
  simp [Index, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod]

theorem ncard_hull {t : ℝ} (ht : 𝒯.config.Good t) :
    (Config.orderType 𝒯.config_valid ht).hull.ncard = Nat.card 𝒯.Index := by
  rw [hull_config ht, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]

theorem ncard_interior {t : ℝ} (ht : 𝒯.config.Good t) :
    (Config.orderType 𝒯.config_valid ht).interiorLabels.ncard = 3 := by
  have h : (Config.orderType 𝒯.config_valid ht).interiorLabels =
      Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ 𝒯.Index) := by
    unfold SimpleOrderType.interiorLabels
    rw [hull_config ht]
    exact Set.isCompl_range_inl_range_inr.symm.compl_eq
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]
  simp

/-! ## Small restrictions -/

/-- The change of the places after a circuit has been cut at its place `a`: the points behind place `1` are
moved back by the jump until the cut is reached. If the cut is at place `0`, place `1` is moved forward instead. -/
def cut (a : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if a = 0 then (if k = 1 then x else 0) else if 2 ≤ k ∧ k < a then -x else 0

theorem cut_step {a k : ℕ} (x : ℝ) (h1 : a ≠ k) (h2 : a ≠ k + 1) (h0 : k = 0 → a ≠ 0) :
    cut a x k - cut a x (k + 1) = if k = 1 then x else 0 := by
  unfold cut
  by_cases ha : a = 0
  · have hk : k ≠ 0 := fun h => h0 h ha
    simp only [ha, ite_true]
    rw [ite_eq_right (by omega : ¬ k + 1 = 1), sub_zero]
  · rw [ite_eq_right ha, ite_eq_right ha]
    by_cases hk : k = 1
    · subst hk
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl]; ring
    · rw [ite_eq_right hk]
      by_cases h3 : 2 ≤ k ∧ k < a
      · rw [ite_eq_left h3, ite_eq_left (by omega), sub_self]
      · by_cases hk0 : k = 0
        · subst hk0; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
        · rw [ite_eq_right h3, ite_eq_right (by omega), sub_self]

theorem cut_zero (a : ℕ) (x : ℝ) : cut a x 0 = 0 := by simp [cut]

theorem cut_last {a : ℕ} (ha : a < 𝒯.len) (x : ℝ) : cut a x (4 * 𝒯.L + 7) = 0 := by
  have := 𝒯.len_eq
  unfold cut
  by_cases h : a = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- In each row a small set of labels misses a vertex of each circuit. -/
theorem exists_missing {t : ℝ} (ht : 𝒯.config.Good t) (U : Set (Fin 3 ⊕ 𝒯.Index))
    (hU : (U ∩ (Config.orderType 𝒯.config_valid ht).hull).ncard < 𝒯.len) (ρ : Fin 𝒯.R) (c : Bool) :
    ∃ a < 𝒯.len, ∀ j z, (Sum.inr (Sum.inl (ρ, 𝒯.vtx c a, j, z)) : Fin 3 ⊕ 𝒯.Index) ∉ U := by
  by_contra hcon
  push Not at hcon
  have : Nonempty (Fin 𝒯.q) := ⟨⟨0, 𝒯.q_pos⟩⟩
  have : Nonempty (Fin 𝒯.s) := ⟨⟨0, 𝒯.s_pos⟩⟩
  choose! j z hjz using hcon
  let f : Fin 𝒯.len → Fin 3 ⊕ 𝒯.Index := fun a => Sum.inr (Sum.inl (ρ, 𝒯.vtx c a, j a, z a))
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : 𝒯.vtx c a = 𝒯.vtx c b := by
      have := Sum.inl_injective (Sum.inr_injective hab)
      exact congrArg (fun p => p.2.1) this
    have h2 := vtx_place (𝒯 := 𝒯) c a
    rw [h1, vtx_place, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h2
    exact Fin.ext h2.symm
  have hsub : Set.range f ⊆ U ∩ (Config.orderType 𝒯.config_valid ht).hull := by
    rintro _ ⟨a, rfl⟩
    refine ⟨hjz a a.2, ?_⟩
    rw [hull_config ht]
    exact ⟨_, rfl⟩
  have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h3
  omega

/-- Lemma 9: every restriction that keeps fewer extreme points than a circuit has vertices satisfies the marked
disk condition. -/
theorem markedDisk_small {t : ℝ} (ht : 𝒯.config.Good t) (U : Set (Fin 3 ⊕ 𝒯.Index))
    (hU : (U ∩ (Config.orderType 𝒯.config_valid ht).hull).ncard < 𝒯.len) :
    MarkedDisk ((Config.orderType 𝒯.config_valid ht).markHull.restrict U) := by
  choose a ha hmiss using exists_missing ht U hU
  let φ : Fin 𝒯.R → Bool → ℕ → ℝ := fun ρ c k => cut (a ρ c) (𝒯.jump c ρ) k
  refine Config.markedDisk_restrict_of_shift 𝒯.config_valid ht U (hull_config ht)
    (Sum.elim (fun p => 𝒯.nominal p.2.1.1.2 p.2.2.1 p.2.2.2 + φ p.1 p.2.1.1.1 p.2.1.1.2) fun _ => 0) ?_ ?_
  · intro i j h
    rcases i with p | e <;> rcases j with p' | e'
    · obtain ⟨h1, h2⟩ := config_base_inj h
      show 𝒯.nominal p'.2.1.1.2 p'.2.2.1 p'.2.2.2 + φ p'.1 p'.2.1.1.1 p'.2.1.1.2 -
          (𝒯.nominal p.2.1.1.2 p.2.2.1 p.2.2.2 + φ p.1 p.2.1.1.1 p.2.1.1.2) =
        𝒯.shift p'.1 p'.2.1.1.1 p'.2.1.1.2 p'.2.2.1 p'.2.2.2 - 𝒯.shift p.1 p.2.1.1.1 p.2.1.1.2 p.2.2.1 p.2.2.2
      rw [h1, h2]
      unfold shift
      ring
    · have h1 : 𝒯.base p.1 p.2.1.1.1 p.2.1.1.2 = 2 ^ 𝒯.far + (e' : ℕ) := h
      have h2 := base_lt_far (𝒯 := 𝒯) p.1 p.2.1.1.1 p.2.1.1.2
      have h3 : (0 : ℝ) ≤ (e' : ℕ) := Nat.cast_nonneg _
      linarith
    · have h1 : (2 : ℝ) ^ 𝒯.far + (e : ℕ) = 𝒯.base p'.1 p'.2.1.1.1 p'.2.1.1.2 := h
      have h2 := base_lt_far (𝒯 := 𝒯) p'.1 p'.2.1.1.1 p'.2.1.1.2
      have h3 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
      linarith
    · rfl
  · intro D i j hi hj hpos h
    obtain ⟨p, p', rfl, rfl, h1, h2, h3, h4⟩ := config_tie hpos h
    obtain ⟨ρ, v, y, z⟩ := p
    obtain ⟨ρ', v', y', z'⟩ := p'
    dsimp only at h1 h2 h3 h4
    subst h1
    rw [level_config, level_config]
    dsimp only
    rw [lev_sub v.1.2.2 v'.1.2.2 h2 h3 h4]
    show 𝒯.nominal v.1.2 y z + φ ρ v.1.1 v.1.2 - (𝒯.nominal v'.1.2 y' z' + φ ρ v'.1.1 v'.1.2) = _
    have hmain : φ ρ v.1.1 v.1.2 - φ ρ v'.1.1 v'.1.2 =
        if (v.1.2 : ℕ) = 1 ∧ (v'.1.2 : ℕ) = 2 then 𝒯.jump v.1.1 ρ else 0 := by
      obtain ⟨h5, h6⟩ := expo_edge h4
      obtain ⟨c, hc, hc', hcase⟩ := coord_edge 𝒯.one_le v.1.2.2 v'.1.2.2 h2 h3 h5 h6
      have hv := vtx_self v
      have hv' := vtx_self v'
      have hk := v.1.2.2
      have hk' := v'.1.2.2
      -- a place that carries a point of `U` is not the cut
      have hne : ∀ c, 𝒯.vtx c v.1.2 = v → a ρ c ≠ v.1.2 := by
        intro c h7 h8
        refine hmiss ρ c y z ?_
        rw [h8, h7]; exact hi
      have hne' : ∀ c, 𝒯.vtx c v'.1.2 = v' → a ρ c ≠ v'.1.2 := by
        intro c h7 h8
        refine hmiss ρ c y' z' ?_
        rw [h8, h7]; exact hj
      generalize hkv : (v.1.2 : ℕ) = k at *
      generalize hkv' : (v'.1.2 : ℕ) = k' at *
      have hcom : ∀ {n : ℕ}, n < 𝒯.len → n = 0 ∨ n = 4 * 𝒯.L + 7 → ∀ c c', 𝒯.vtx c n = 𝒯.vtx c' n :=
        fun hn h => vtx_common (by rwa [Nat.mod_eq_of_lt hn])
      have hvc : 𝒯.vtx c k = v := by
        rcases hc with hc | hc
        · rw [← hc]; exact hv
        · rw [← hv]; exact hcom hk (Or.inr hc) _ _
      have hvc' : 𝒯.vtx c k' = v' := by
        rcases hc' with hc | hc
        · rw [← hc]; exact hv'
        · rw [← hv']; exact hcom hk' (Or.inl hc) _ _
      have n1 := hne c hvc
      have n2 := hne' c hvc'
      have e1 : φ ρ v.1.1 k = φ ρ c k := by
        rcases hc with hc | hc
        · rw [hc]
        · simp only [φ, hc, cut_last (ha _ _)]
      have e2 : φ ρ v'.1.1 k' = φ ρ c k' := by
        rcases hc' with hc | hc
        · rw [hc]
        · simp only [φ, hc, cut_zero]
      rw [e1, e2]
      rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩
      · rw [show φ ρ c k - φ ρ c (k + 1) = _ from cut_step _ n1 n2 (by omega)]
        by_cases hk1 : k = 1
        · subst hk1
          rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, hc.resolve_right (by omega)]
        · rw [ite_eq_right hk1, ite_eq_right (fun h => hk1 h.1)]
      · rw [ite_eq_right (by omega)]
        have := cut_step (𝒯.jump c ρ) n2 n1 (fun h => by rw [h] at n2; exact n2)
        rw [ite_eq_right (by omega)] at this
        show cut (a ρ c) (𝒯.jump c ρ) (k' + 1) - cut (a ρ c) (𝒯.jump c ρ) k' = 0
        linarith
      · rw [ite_eq_right (by omega)]
        simp only [φ, cut_zero, cut_last (ha _ _), sub_self]
    linarith

end Table

end NoUniformDegreeBoundCurvesThroughExtremePoints
