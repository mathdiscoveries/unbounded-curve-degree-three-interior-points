/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.SampleType
public import NoUniformDegreeBoundCurvesThroughExtremePoints.ClusterSlopes
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Rounds

/-!
# Every member of the family misses a point of each block

The family consists of plane sets with empty interior and is definable in an o-minimal expansion of the ordered real
field. In every realization of the example the slopes along the two circuits are ordered as the abstract comparison
of rounds requires. If all points of a block of rows were on one member of the family, functions from one finite
list would connect the slopes at the two ends of each vertex, and the comparison excludes this.
-/

@[expose] public section

noncomputable section

universe u v

open FirstOrder

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

namespace Table

variable {𝒯 : Table}

theorem base_tie_succ (ρ : ℕ) (c : Bool) {k : ℕ} (hk : k < 𝒯.len) :
    𝒯.base ρ c k * 𝒯.base ρ c (k + 1) + 𝒯.center (color 𝒯.L c k) = 0 := by
  obtain ⟨h1, h2⟩ := coord_succ 𝒯.L c k hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [mul_comm]
    refine (base_tie_iff (by omega) h _).2 ⟨rfl, ?_⟩
    obtain ⟨h3, h4⟩ := h2 h
    unfold expo centerExpo
    rw [h3, h4]; ring
  · refine (base_tie_iff h (by omega) _).2 ⟨rfl, ?_⟩
    obtain ⟨h3, h4⟩ := h1 h
    unfold expo centerExpo
    rw [h3, h4]; ring

/-- The level at the outgoing center: only at place `1` it differs from the nominal place. -/
theorem lev_outgoing (ρ : ℕ) (c : Bool) (k j z : ℕ) :
    𝒯.lev (color 𝒯.L c k) ρ c k j z = 𝒯.nominal k j z + if k = 1 then 𝒯.jump c ρ else 0 := by
  by_cases hk : k = 1
  · subst hk
    rw [color_one, lev_out, ite_eq_left rfl]
  · rw [lev_of_ne hk, ite_eq_right hk, add_zero]

/-- The level at the incoming center is the nominal place. -/
theorem lev_incoming (ρ : ℕ) (c : Bool) (k j z : ℕ) :
    𝒯.lev (color 𝒯.L c k) ρ c (k + 1) j z = 𝒯.nominal (k + 1) j z := by
  by_cases hk : k = 0
  · subst hk; exact lev_in ρ c 1 j z
  · exact lev_of_ne (by omega) _ _ _ _ _

theorem lev_vtx (D : Fin 3) (ρ : ℕ) (c : Bool) {k : ℕ} (hk : k ≤ 𝒯.len) (j z : ℕ) :
    𝒯.lev D ρ (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 j z = 𝒯.lev D ρ c k j z := by
  have hlen := 𝒯.len_eq
  have hnom : ∀ {n m : ℕ}, n % 2 = m % 2 → 𝒯.nominal n j z = 𝒯.nominal m j z := fun h => by
    unfold nominal; rw [h]
  rw [vtx_place]
  rcases Nat.lt_or_ge k 𝒯.len with h | h
  · rw [Nat.mod_eq_of_lt h]
    rcases vtx_circuit (𝒯 := 𝒯) c k with h' | h'
    · rw [h']
    · rw [Nat.mod_eq_of_lt h] at h'
      rw [lev_of_ne (by omega), lev_of_ne (by omega)]
  · have : k = 𝒯.len := le_antisymm hk h
    rw [this, Nat.mod_self, lev_of_ne (by omega), lev_of_ne (by omega)]
    exact hnom (by omega)

theorem level_sample (D : Fin 3) {ρ : ℕ} (hρ : ρ < 𝒯.R) (c : Bool) {k : ℕ} (hk : k ≤ 𝒯.len) {j z : ℕ}
    (hj : j < 𝒯.q) (hz : z < 𝒯.s) :
    𝒯.config.level D (𝒯.sample ρ c k j z) = 𝒯.lev D ρ c k j z := by
  have h : 𝒯.lev D (ρ % 𝒯.R) (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 (j % 𝒯.q) (z % 𝒯.s) = 𝒯.lev D ρ c k j z := by
    rw [Nat.mod_eq_of_lt hρ, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hz, lev_vtx D ρ c hk]
  exact h

theorem shift_sample {ρ : ℕ} (hρ : ρ < 𝒯.R) (c : Bool) (k : ℕ) {j z : ℕ}
    (hj : j < 𝒯.q) (hz : z < 𝒯.s) :
    𝒯.config.shift (𝒯.sample ρ c k j z) = 𝒯.shift ρ (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 j z := by
  have h : 𝒯.shift (ρ % 𝒯.R) (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 (j % 𝒯.q) (z % 𝒯.s) =
      𝒯.shift ρ (𝒯.vtx c k).1.1 (𝒯.vtx c k).1.2 j z := by
    rw [Nat.mod_eq_of_lt hρ, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hz]
  exact h

theorem sample_inj {ρ ρ' j j' z z' : ℕ} {c : Bool} {k : ℕ} (hρ : ρ < 𝒯.R) (hρ' : ρ' < 𝒯.R) (hj : j < 𝒯.q)
    (hj' : j' < 𝒯.q) (hz : z < 𝒯.s) (hz' : z' < 𝒯.s) (h : 𝒯.sample ρ c k j z = 𝒯.sample ρ' c k j' z') :
    ρ = ρ' ∧ j = j' ∧ z = z' := by
  have h0 := Sum.inl_injective h
  have h1 := congrArg (fun p => (p.1 : ℕ)) h0
  have h2 := congrArg (fun p => (p.2.2.1 : ℕ)) h0
  have h3 := congrArg (fun p => (p.2.2.2 : ℕ)) h0
  dsimp only at h1 h2 h3
  rw [Nat.mod_eq_of_lt hρ, Nat.mod_eq_of_lt hρ'] at h1
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
  rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz'] at h3
  exact ⟨h1, h2, h3⟩

theorem nominal_lt_column {k j j' z z' : ℕ} (hj : j < j') (hz : z < 𝒯.s) :
    𝒯.nominal k j z < 𝒯.nominal k j' z' := by
  unfold nominal
  have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hj
  have h2 : (z : ℝ) + 1 ≤ 𝒯.s := by exact_mod_cast hz
  have h3 : (0 : ℝ) ≤ z' := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 𝒯.s + 2)
  linarith

theorem nominal_lt_offset {k j z z' : ℕ} (hz : z < z') : 𝒯.nominal k j z < 𝒯.nominal k j z' := by
  unfold nominal
  have h1 : (z : ℝ) < z' := by exact_mod_cast hz
  linarith

/-- The comparison of nominal places along an edge: the advance of the column makes up for the jump, and the
order is the one of the offsets. -/
theorem nominal_step (c : Bool) (ρ : ℕ) {k j z z' : ℕ} (h : z < z') :
    𝒯.nominal k j z + (if k = 1 then 𝒯.jump c ρ else 0) <
      𝒯.nominal (k + 1) (j + if k = 1 then 𝒯.advance c ρ else 0) z' ∧
    𝒯.nominal (k + 1) (j + if k = 1 then 𝒯.advance c ρ else 0) z <
      𝒯.nominal k j z' + (if k = 1 then 𝒯.jump c ρ else 0) := by
  have h1 : (z : ℝ) + 1 ≤ z' := by exact_mod_cast h
  have h2 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
  have h3 : (0 : ℝ) ≤ (k % 2 : ℕ) := Nat.cast_nonneg _
  have h4 : (((k + 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : (k + 1) % 2 ≤ 1)
  have h5 : (0 : ℝ) ≤ ((k + 1) % 2 : ℕ) := Nat.cast_nonneg _
  unfold nominal jump
  split_ifs
  · push_cast
    push_cast at h2 h3 h4 h5
    constructor <;> linarith
  · push_cast
    push_cast at h2 h3 h4 h5
    constructor <;> linarith

/-- The center of the edge that enters place `k`; place `0` is entered by the last edge, of color `0`. -/
def incoming (𝒯 : Table) (c : Bool) : ℕ → Fin 3
  | 0 => 0
  | k + 1 => color 𝒯.L c k

theorem incoming_ne (c : Bool) {k : ℕ} (hk : k < 𝒯.len) : 𝒯.incoming c k ≠ color 𝒯.L c k := by
  cases k with
  | zero =>
    have h : 𝒯.incoming c 0 = 0 := rfl
    rw [color_zero, h]; cases c <;> decide
  | succ k => exact (color_succ 𝒯.L 𝒯.one_le c k hk).symm

/-- In every realization, the slopes along the two circuits in a block of rows have the order that the abstract
comparison of rounds needs. -/
theorem measured {t : ℝ} {ht : 𝒯.config.Good t} {P : Fin 3 ⊕ 𝒯.Index → Plane}
    (hP : Realizes (Config.orderType 𝒯.config_valid ht).sign P) {ρ₀ R' : ℕ} (hρ₀ : 𝒯.N ∣ ρ₀)
    (hR' : ρ₀ + R' ≤ 𝒯.R) :
    Measured 𝒯.len R' 𝒯.q 𝒯.s (fun c ρ => if c then 2 * (ρ % 𝒯.N) + 1 else 2)
      (fun ρ j z => centerSlope (fun D => P (Sum.inl D)) 0 (P (Sum.inr (𝒯.sample (ρ₀ + ρ) false 0 j z))))
      (fun c k ρ j z => centerSlope (fun D => P (Sum.inl D)) (𝒯.incoming c k)
        (P (Sum.inr (𝒯.sample (ρ₀ + ρ) c k j z))))
      (fun c k ρ j z => centerSlope (fun D => P (Sum.inl D)) (color 𝒯.L c k)
        (P (Sum.inr (𝒯.sample (ρ₀ + ρ) c k j z)))) := by
  have hadv : ∀ c ρ, (if c then 2 * (ρ % 𝒯.N) + 1 else 2) = 𝒯.advance c (ρ₀ + ρ) := by
    intro c ρ
    obtain ⟨m, rfl⟩ := hρ₀
    unfold advance
    rw [Nat.mul_add_mod]
  have hlen := 𝒯.len_eq
  have hself : ∀ (x : ℝ), x ≠ 0 → 0 < x * x := fun x hx => mul_self_pos.2 hx
  constructor
  · intro c ρ j z
    have h : 𝒯.sample (ρ₀ + ρ) c 0 j z = 𝒯.sample (ρ₀ + ρ) false 0 j z := by
      unfold sample; rw [vtx_common (by simp) c false]
    simp only [h, incoming]
  · intro c ρ j z
    have h : 𝒯.sample (ρ₀ + ρ) c 𝒯.len j z = 𝒯.sample (ρ₀ + ρ) false 0 j z := by
      unfold sample; rw [vtx_len c false]
    have h' : 𝒯.incoming c 𝒯.len = 0 := color_last 𝒯.L c
    simp only [h, h']
  · intro ρ ρ' j j' z z' hρ hρ' hj hj' hz hz'
    have b1 := base_sample (𝒯 := 𝒯) (ρ := ρ₀ + ρ) (by omega) false (k := 0) (Nat.zero_le _) j z
    have b2 := base_sample (𝒯 := 𝒯) (ρ := ρ₀ + ρ') (by omega) false (k := 0) (Nat.zero_le _) j' z'
    have n1 := (base_neg_iff (𝒯 := 𝒯) (ρ₀ + ρ) false 0).2 rfl
    have n2 := (base_neg_iff (𝒯 := 𝒯) (ρ₀ + ρ') false 0).2 rfl
    refine Config.slope_lt_same hP 0 (by rw [b1, b2]; exact mul_pos_of_neg_of_neg n1 n2) (Or.inl ?_)
    rw [b1, b2, base_of_even rfl, base_of_even rfl]
    have h1 : scale (ρ₀ + ρ) < scale (ρ₀ + ρ') := scale_strictMono (by omega)
    have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 ^ 𝒯.expo false 0)
    have h3 := scale_mul_pos (ρ₀ + ρ) (𝒯.expo false 0)
    exact neg_lt_neg (inv_strictAnti₀ h3 h2)
  · intro ρ j j' z z' hρ hj hj' hz hz'
    have b1 := base_sample (𝒯 := 𝒯) (ρ := ρ₀ + ρ) (by omega) false (k := 0) (Nat.zero_le _) j z
    have b2 := base_sample (𝒯 := 𝒯) (ρ := ρ₀ + ρ) (by omega) false (k := 0) (Nat.zero_le _) j' z'
    refine Config.slope_lt_same hP 0 (by rw [b1, b2]; exact hself _ (base_ne_zero _ _ _))
      (Or.inr ⟨by rw [b1, b2], ?_⟩)
    rw [shift_sample (by omega) _ _ (by omega) hz, shift_sample (by omega) _ _ hj' hz']
    exact sub_lt_sub_right (nominal_lt_column hj hz) _
  · intro ρ j z z' hρ hj hz hz'
    have b1 := base_sample (𝒯 := 𝒯) (ρ := ρ₀ + ρ) (by omega) false (k := 0) (Nat.zero_le _) j z
    have b2 := base_sample (𝒯 := 𝒯) (ρ := ρ₀ + ρ) (by omega) false (k := 0) (Nat.zero_le _) j z'
    refine Config.slope_lt_same hP 0 (by rw [b1, b2]; exact hself _ (base_ne_zero _ _ _))
      (Or.inr ⟨by rw [b1, b2], ?_⟩)
    rw [shift_sample (by omega) _ _ hj (by omega), shift_sample (by omega) _ _ hj hz']
    exact sub_lt_sub_right (nominal_lt_offset hz) _
  · intro c k ρ j z z' hk hρ hq hz hz'
    rw [hadv] at hq ⊢
    refine Config.slope_lt_tie hP (color 𝒯.L c k) ?_ ?_
    · rw [base_sample (by omega) c hk.le, base_sample (by omega) c hk]
      exact base_tie_succ _ c hk
    · rw [level_sample _ (by omega) c hk.le (by omega) (by omega), level_sample _ (by omega) c hk hq hz',
        lev_outgoing, lev_incoming]
      exact (nominal_step c (ρ₀ + ρ) hz).1
  · intro c k ρ j z z' hk hρ hq hz hz'
    rw [hadv] at hq ⊢
    refine Config.slope_lt_tie hP (color 𝒯.L c k) ?_ ?_
    · rw [mul_comm, base_sample (by omega) c hk.le, base_sample (by omega) c hk]
      exact base_tie_succ _ c hk
    · rw [level_sample _ (by omega) c hk.le (by omega) hz', level_sample _ (by omega) c hk hq (by omega),
        lev_outgoing, lev_incoming]
      exact (nominal_step c (ρ₀ + ρ) hz).2

end Table

/-- For a family of plane sets with empty interior that is definable in an o-minimal expansion of the ordered real
field, and for a length of the circuits, there are parameters such that, in every realization of an example with
these parameters, no member of the family contains all points of one block of consecutive rows. -/
theorem exists_block {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    (hL : IsOMinimalRealFieldExpansion L) {m : ℕ} {T : Set (Fin m → ℝ)} {S : Set ((Fin m → ℝ) × Plane)}
    (hS : IsDefinableFamily L S) (hST : ∀ z ∈ S, z.1 ∈ T)
    (hint : ∀ a ∈ T, interior {p : Plane | (a, p) ∈ S} = ∅) (n : ℕ) :
    ∃ N J s : ℕ, 0 < N ∧ 0 < s ∧ ∀ 𝒯 : Table, 𝒯.L = n → 𝒯.N = N → 𝒯.q = 4 * N → 𝒯.s = s →
      ∀ (t : ℝ) (ht : 𝒯.config.Good t) (P : Fin 3 ⊕ 𝒯.Index → Plane),
      Realizes (Config.orderType 𝒯.config_valid ht).sign P → ∀ ρ₀, N ∣ ρ₀ → ρ₀ + (J + 1) * N ≤ 𝒯.R →
      ∀ a, ∃ ρ < (J + 1) * N, ∃ c k j z, (a, P (Sum.inr (𝒯.sample (ρ₀ + ρ) c k j z))) ∉ S := by
  obtain ⟨ι, κ, _, _, h, hm, hd, hlist⟩ := exists_slope_list hL hS hST hint
  obtain ⟨N, J, s, hN, hs, hblock⟩ := exists_block_size hL hm hd (4 * n + 8) (by omega)
  refine ⟨N, J, s, hN, hs, fun 𝒯 e1 e2 e3 e4 t ht P hP ρ₀ hρ₀ hR a => ?_⟩
  by_contra hcon
  push Not at hcon
  subst e1 e2 e4
  have hmeas := Table.measured hP hρ₀ hR
  rw [e3] at hmeas
  refine hblock _ _ _ hmeas fun c k hk => ?_
  have hP0 : (fun D => P (Sum.inl D)) (𝒯.incoming c k) ≠ (fun D => P (Sum.inl D)) (color 𝒯.L c k) :=
    fun he => Table.incoming_ne c hk (Sum.inl_injective (hP.1 he))
  let V := Fin ((J + 1) * 𝒯.N) × Fin (4 * 𝒯.N) × Fin 𝒯.s
  let f : V → 𝒯.Index := fun p => 𝒯.sample (ρ₀ + p.1) c k p.2.1 p.2.2
  have hq : ∀ x : Fin (4 * 𝒯.N), (x : ℕ) < 𝒯.q := fun x => by rw [e3]; exact x.2
  have hbase : ∀ p : V, 𝒯.config.base (f p) = 𝒯.base (ρ₀ + p.1) c k := fun p =>
    Table.base_sample (by have := p.1.2; omega) c hk.le _ _
  obtain ⟨θ, hθ⟩ := hlist (fun D => P (Sum.inl D)) a (𝒯.incoming c k) (color 𝒯.L c k) hP0 V Finset.univ
    (fun p => P (Sum.inr (f p))) (fun p _ => hcon p.1 p.1.2 c k p.2.1 p.2.2)
    (fun p _ => Config.partner_ne_zero hP _ _) (fun p _ => Config.partner_ne_zero hP _ _) (by
      intro p _ p' _ hne
      have hf : f p ≠ f p' := by
        intro he
        obtain ⟨h1, h2, h3⟩ := Table.sample_inj (by have := p.1.2; omega) (by have := p'.1.2; omega)
          (hq _) (hq _) p.2.2.2 p'.2.2.2 he
        exact hne (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
      have hpos : 0 < 𝒯.config.base (f p) * 𝒯.config.base (f p') := by
        rw [hbase, hbase]
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
        · exact mul_pos_of_neg_of_neg ((Table.base_neg_iff _ _ _).2 h0) ((Table.base_neg_iff _ _ _).2 h0)
        · exact mul_pos ((Table.base_pos_iff _ _ _).2 h0) ((Table.base_pos_iff _ _ _).2 h0)
      have hpos' : 0 < 𝒯.config.base (f p') * 𝒯.config.base (f p) := by rw [mul_comm]; exact hpos
      rcases lt_trichotomy (𝒯.config.base (f p)) (𝒯.config.base (f p')) with hlt | heq | hlt
      · exact Or.inl ⟨Config.slope_lt_same hP _ hpos (Or.inl hlt), Config.slope_lt_same hP _ hpos (Or.inl hlt)⟩
      · rcases lt_trichotomy (𝒯.config.shift (f p)) (𝒯.config.shift (f p')) with hlt | heq' | hlt
        · exact Or.inl ⟨Config.slope_lt_same hP _ hpos (Or.inr ⟨heq, hlt⟩),
            Config.slope_lt_same hP _ hpos (Or.inr ⟨heq, hlt⟩)⟩
        · exact absurd (𝒯.config_valid.inj _ _ heq heq') hf
        · exact Or.inr ⟨Config.slope_lt_same hP _ hpos' (Or.inr ⟨heq.symm, hlt⟩),
            Config.slope_lt_same hP _ hpos' (Or.inr ⟨heq.symm, hlt⟩)⟩
      · exact Or.inr ⟨Config.slope_lt_same hP _ hpos' (Or.inl hlt),
          Config.slope_lt_same hP _ hpos' (Or.inl hlt)⟩)
  exact ⟨θ, fun ρ hρ j hj z hz => hθ (⟨ρ, hρ⟩, ⟨j, hj⟩, ⟨z, hz⟩) (Finset.mem_univ _)⟩

end NoUniformDegreeBoundCurvesThroughExtremePoints
