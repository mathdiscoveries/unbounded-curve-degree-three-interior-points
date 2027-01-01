/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.SampleSlopes

/-!
# The obstruction for a definable family

The family consists of plane sets with empty interior and is definable in an o-minimal expansion of the ordered
real field. Many disjoint blocks of rows and a few further points give an example with any sufficiently large
number of extreme points. Every member of the family misses a point of each block, hence a fixed fraction of all
extreme points, and the small restrictions satisfy the marked disk condition.
-/

@[expose] public section

universe u v

open FirstOrder

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

theorem exists_orderTypes_of_family {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    (hL : IsOMinimalRealFieldExpansion L) (r : ℕ) (hr : 1 ≤ r) {m : ℕ} {T : Set (Fin m → ℝ)}
    {S : Set ((Fin m → ℝ) × Plane)} (hS : IsDefinableFamily L S) (hST : ∀ z ∈ S, z.1 ∈ T)
    (hint : ∀ a ∈ T, interior {p : Plane | (a, p) ∈ S} = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, 0 < H ∧ ∀ h : ℕ, H ≤ h → ∃ X : SimpleOrderType,
      X.hull.ncard = h ∧ X.interiorLabels.ncard = 3 ∧
      (∀ P : X.Label → Plane, Realizes X.sign P → ∀ a ∈ T,
        (({v ∈ X.hull | (a, P v) ∈ S}.ncard : ℕ) : ℝ) ≤ (1 - ε) * h) ∧
      ∀ U : Set X.Label, (U ∩ X.hull).ncard ≤ r → MarkedDisk (X.markHull.restrict U) := by
  classical
  obtain ⟨N, J, s, hN, hs, hblock⟩ := exists_block hL hS hST hint r
  let 𝒯₀ : Table := ⟨r, N, 4 * N, s, 1, 0, hr, by omega, hs, one_pos⟩
  let c : ℕ := Nat.card 𝒯₀.Vertex
  have hc : 0 < c := by
    have : Nonempty 𝒯₀.Vertex := ⟨𝒯₀.vtx false 0⟩
    exact Nat.card_pos
  let R₀ := (J + 1) * N
  have hR₀ : 0 < R₀ := Nat.mul_pos (Nat.succ_pos _) hN
  let H := R₀ * (c * (4 * N * s))
  have hH : 0 < H := by positivity
  refine ⟨1 / (2 * H), by positivity, H, hH, fun h hh => ?_⟩
  let B := h / H
  have hB : 0 < B := Nat.div_pos hh hH
  let 𝒯 : Table := ⟨r, N, 4 * N, s, B * R₀, h % H, hr, by omega, hs, Nat.mul_pos hB hR₀⟩
  obtain ⟨t, ht⟩ := 𝒯.config_valid.exists_good
  have hcard : Nat.card 𝒯.Index = h := by
    rw [Table.card_index]
    show B * R₀ * (c * (4 * N * s)) + h % H = h
    rw [mul_assoc]
    exact Nat.div_add_mod' h H
  refine ⟨Config.orderType 𝒯.config_valid ht, (Table.ncard_hull ht).trans hcard, Table.ncard_interior ht,
    fun P hP a _ => ?_, fun U hU => Table.markedDisk_small ht U (by have := 𝒯.len_eq; have : 𝒯.L = r := rfl; omega)⟩
  let X := Config.orderType 𝒯.config_valid ht
  have hmiss : ∀ b : Fin B, ∃ ρ₁ < R₀, ∃ i : 𝒯.Index, (a, P (Sum.inr i)) ∉ S ∧
      ∃ c k j z, i = 𝒯.sample (b * R₀ + ρ₁) c k j z := by
    intro b
    have hb : (b : ℕ) * R₀ + R₀ ≤ B * R₀ := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ b.2
    obtain ⟨ρ, hρ, c, k, j, z, h⟩ := hblock 𝒯 rfl rfl rfl rfl t ht P hP (b * R₀)
      (Dvd.dvd.mul_left (Dvd.intro_left _ rfl) _) hb a
    exact ⟨ρ, hρ, _, h, c, k, j, z, rfl⟩
  choose ρ hρ i hi hsample using hmiss
  have hinj : Function.Injective i := by
    intro b b' hbb
    obtain ⟨c, k, j, z, h1⟩ := hsample b
    obtain ⟨c', k', j', z', h2⟩ := hsample b'
    rw [h1, h2] at hbb
    have h3 : ((b : ℕ) * R₀ + ρ b) % (B * R₀) = (b' * R₀ + ρ b') % (B * R₀) :=
      congrArg (fun p : Fin 𝒯.R × 𝒯.Vertex × Fin 𝒯.q × Fin 𝒯.s => (p.1 : ℕ)) (Sum.inl_injective hbb)
    have hlt : ∀ b : Fin B, (b : ℕ) * R₀ + ρ b < B * R₀ := fun b =>
      calc (b : ℕ) * R₀ + ρ b < b * R₀ + R₀ := by have := hρ b; omega
        _ = (b + 1) * R₀ := (Nat.succ_mul _ _).symm
        _ ≤ B * R₀ := Nat.mul_le_mul_right _ b.2
    rw [Nat.mod_eq_of_lt (hlt b), Nat.mod_eq_of_lt (hlt b')] at h3
    have hdiv : ∀ b : Fin B, ((b : ℕ) * R₀ + ρ b) / R₀ = b := fun b => by
      rw [mul_comm, Nat.mul_add_div hR₀, Nat.div_eq_of_lt (hρ b), add_zero]
    refine Fin.ext ?_
    rw [← hdiv b, h3, hdiv b']
  have hbad : B ≤ {v ∈ X.hull | (a, P v) ∉ S}.ncard := by
    have h1 : Set.range (fun b => (Sum.inr (i b) : Fin 3 ⊕ 𝒯.Index)) ⊆ {v ∈ X.hull | (a, P v) ∉ S} := by
      rintro _ ⟨b, rfl⟩
      refine ⟨?_, hi b⟩
      have h3 : (Sum.inr (i b) : Fin 3 ⊕ 𝒯.Index) ∈ Set.range (Sum.inr : 𝒯.Index → Fin 3 ⊕ 𝒯.Index) := ⟨_, rfl⟩
      rwa [← Table.hull_config ht] at h3
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite (α := Fin 3 ⊕ 𝒯.Index) _)
    have h4 : Function.Injective fun b => (Sum.inr (i b) : Fin 3 ⊕ 𝒯.Index) := Sum.inr_injective.comp hinj
    rwa [← Set.image_univ, Set.ncard_image_of_injective _ h4, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  have hsum : {v ∈ X.hull | (a, P v) ∈ S}.ncard + {v ∈ X.hull | (a, P v) ∉ S}.ncard = h := by
    rw [← hcard, ← Table.ncard_hull ht, ← Set.ncard_union_eq]
    · congr 1
      ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      tauto
    · rw [Set.disjoint_left]
      exact fun v h1 h2 => h2.2 h1.2
  have h1 : (({v ∈ X.hull | (a, P v) ∈ S}.ncard : ℕ) : ℝ) + B ≤ h := by
    exact_mod_cast (by omega : {v ∈ X.hull | (a, P v) ∈ S}.ncard + B ≤ h)
  have h2 : (h : ℝ) ≤ 2 * B * H := by
    have h3 : h < (B + 1) * H := by
      have := Nat.lt_div_mul_add hH (a := h)
      rw [Nat.succ_mul]; exact this
    have h4 : (B + 1) * H ≤ 2 * B * H := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast (h3.trans_le h4).le
  have h3 : 1 / (2 * (H : ℝ)) * h ≤ B := by
    have h4 : (0 : ℝ) < H := by exact_mod_cast hH
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h4 : (({v ∈ X.hull | (a, P v) ∈ S}.ncard : ℕ) : ℝ) ≤ (1 - 1 / (2 * (H : ℝ))) * h := by
    rw [sub_mul, one_mul]; linarith
  exact h4

end NoUniformDegreeBoundCurvesThroughExtremePoints
