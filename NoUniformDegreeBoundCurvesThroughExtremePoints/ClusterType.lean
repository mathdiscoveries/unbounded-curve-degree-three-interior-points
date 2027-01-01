/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Perturbation
public import NoUniformDegreeBoundCurvesThroughExtremePoints.ParabolaDisk
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Examples

/-!
# The order type of a configuration of clusters

For valid finite data and sufficiently small positive `t`, a configuration of clusters is simple, all points other
than the centers are extreme, and its signs depend only on the data; under the chord hypotheses of `hull_eq_range`,
all three centers are interior so the extreme points are exactly the noncenters. If this holds and a restriction has
the same signs as a configuration without vertical shifts, all its marked points can be placed on the parabola,
which gives the marked disk condition.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set Filter Topology

namespace Config

variable {I : Type} (𝒞 : Config I)

/-- The value `t` of the perturbation is so small that all signs are the ones given by the data. -/
structure Good (t : ℝ) : Prop where
  pos : 0 < t
  small : (t ^ 2) ^ 2 < 𝒞.height 2
  three : SignType.sign (orientDet (𝒞.pos t (Sum.inl 0)) (𝒞.pos t (Sum.inl 1)) (𝒞.pos t (Sum.inl 2))) = -1
  two : ∀ D D' : Fin 3, D < D' → ∀ i, SignType.sign (orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inl D'))
    (𝒞.pos t (Sum.inr i))) = -SignType.sign (𝒞.base i)
  one : ∀ D i j, i ≠ j → SignType.sign (orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i))
    (𝒞.pos t (Sum.inr j))) = 𝒞.view D i j
  zero : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → SignType.sign (orientDet (𝒞.pos t (Sum.inr i))
    (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k))) = 𝒞.side i j * 𝒞.side i k * 𝒞.side j k
  above : ∀ i v, v ≠ Sum.inr i → 0 < (𝒞.pos t v).2 - (𝒞.pos t (Sum.inr i)).2 -
    2 * 𝒞.abscissa t i * ((𝒞.pos t v).1 - (𝒞.pos t (Sum.inr i)).1)

variable {𝒞}

theorem Valid.exists_good [Finite I] (h𝒞 : 𝒞.Valid) : ∃ t, 𝒞.Good t := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t ^ 2) ^ 2 < 𝒞.height 2 := by
    have hc : Continuous fun t : ℝ => (t ^ 2) ^ 2 := by fun_prop
    have : ∀ᶠ t in 𝓝 (0 : ℝ), (t ^ 2) ^ 2 < 𝒞.height 2 :=
      hc.continuousAt.eventually (Iio_mem_nhds (by simpa using h𝒞.height_pos 2))
    exact this.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ D D' : Fin 3, D < D' → ∀ i, SignType.sign
      (orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inl D')) (𝒞.pos t (Sum.inr i))) =
        -SignType.sign (𝒞.base i) :=
    eventually_all.2 fun D => eventually_all.2 fun D' => eventually_all.2 fun hD => eventually_all.2 fun i =>
      eventually_sign_centers h𝒞 hD i
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ D i j, i ≠ j → SignType.sign
      (orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j))) = 𝒞.view D i j :=
    eventually_all.2 fun D => eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
      eventually_sign_view h𝒞 D hij
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k → SignType.sign
      (orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k))) =
        𝒞.side i j * 𝒞.side i k * 𝒞.side j k :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => eventually_all.2 fun hij =>
      eventually_all.2 fun hik => eventually_all.2 fun hjk => eventually_sign_side h𝒞 hij hik hjk
  have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i v, v ≠ Sum.inr i → 0 < (𝒞.pos t v).2 - (𝒞.pos t (Sum.inr i)).2 -
      2 * 𝒞.abscissa t i * ((𝒞.pos t v).1 - (𝒞.pos t (Sum.inr i)).1) :=
    eventually_all.2 fun i => eventually_all.2 fun v => eventually_all.2 fun hv => eventually_above h𝒞 i v hv
  obtain ⟨t, k1, k2, k3, k4, k5, k6⟩ := (h1.and (h2.and (h3.and (h4.and (h5.and self_mem_nhdsWithin))))).exists
  exact ⟨t, k6, k1, sign_three_centers h𝒞 k6, k2, k3, k4, k5⟩

theorem Good.ne_zero (h𝒞 : 𝒞.Valid) {t : ℝ} (ht : 𝒞.Good t) (u v w : Fin 3 ⊕ I) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : orientDet (𝒞.pos t u) (𝒞.pos t v) (𝒞.pos t w) ≠ 0 := by
  rw [← sign_ne_zero]
  have halt := alternating_sign (𝒞.pos t)
  refine halt.ne_zero_sum ?_ ?_ ?_ ?_ u v w huv huw hvw
  · have h012 := ht.three
    have h0 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
        (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) := by decide
    intro a b c hab hac hbc
    have e1 := halt.rotate (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
    have e2 := halt.rotate (Sum.inl 1) (Sum.inl 2) (Sum.inl 0)
    have e3 := halt.swap (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
    have e4 := halt.rotate (Sum.inl 0) (Sum.inl 2) (Sum.inl 1)
    have e5 := halt.rotate (Sum.inl 2) (Sum.inl 1) (Sum.inl 0)
    simp only [h012] at e1 e2 e3 e4 e5
    rcases h0 a b c hab hac hbc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [h012]; decide
    · rw [e1]; decide
    · rw [e2, e1]; decide
    · rw [e3]; decide
    · rw [e4, e3]; decide
    · rw [e5, e4, e3]; decide
  · intro a b i hab
    rcases lt_or_gt_of_ne hab with h | h
    · rw [ht.two a b h i, ← Left.sign_neg]
      exact sign_ne_zero.2 (neg_ne_zero.2 (h𝒞.base_ne i))
    · have e1 := halt.swap (Sum.inr i) (Sum.inl a) (Sum.inl b)
      have e2 := halt.rotate (Sum.inr i) (Sum.inl a) (Sum.inl b)
      have e3 := halt.rotate (Sum.inr i) (Sum.inl b) (Sum.inl a)
      have hneg : ∀ s : SignType, -s ≠ 0 → s ≠ 0 := by decide
      rw [e2]
      apply hneg
      rw [← e1, ← e3, ht.two b a h i, ← Left.sign_neg]
      exact sign_ne_zero.2 (neg_ne_zero.2 (h𝒞.base_ne i))
  · intro a i j hij
    rw [ht.one a i j hij]
    exact h𝒞.view_ne_zero a hij
  · intro i j k hij hik hjk
    rw [ht.zero i j k hij hik hjk]
    exact mul_ne_zero (mul_ne_zero (h𝒞.side_ne_zero hij) (h𝒞.side_ne_zero hik)) (h𝒞.side_ne_zero hjk)

theorem Good.injective (h𝒞 : 𝒞.Valid) {t : ℝ} (ht : 𝒞.Good t) : Function.Injective (𝒞.pos t) := by
  intro u v huv
  by_contra hne
  obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin 3 ⊕ I, u ≠ w ∧ v ≠ w := by
    have h3 : ∀ a b : Fin 3, ∃ c, a ≠ c ∧ b ≠ c := by decide
    let f : Fin 3 ⊕ I → Fin 3 := Sum.elim id fun _ => 0
    obtain ⟨c, h1, h2⟩ := h3 (f u) (f v)
    exact ⟨Sum.inl c, fun h => h1 (by rw [h]; rfl), fun h => h2 (by rw [h]; rfl)⟩
  refine ht.ne_zero h𝒞 u v w hne hw1 hw2 ?_
  rw [huv]; unfold orientDet; ring

/-- The order type of the configuration for one good value of the perturbation. -/
abbrev orderType [Finite I] {t : ℝ} (h𝒞 : 𝒞.Valid) (ht : 𝒞.Good t) : SimpleOrderType :=
  ofPoints (𝒞.pos t) (ht.injective h𝒞) (ht.ne_zero h𝒞)

theorem realizes_orderType [Finite I] {t : ℝ} (h𝒞 : 𝒞.Valid) (ht : 𝒞.Good t) :
    Realizes (orderType h𝒞 ht).sign (𝒞.pos t) := ⟨ht.injective h𝒞, fun _ _ _ => rfl⟩

/-- Every point other than the centers is extreme. -/
theorem inr_mem_hull [Finite I] {t : ℝ} (h𝒞 : 𝒞.Valid) (ht : 𝒞.Good t) (i : I) :
    (Sum.inr i : Fin 3 ⊕ I) ∈ (orderType h𝒞 ht).hull := by
  rw [mem_hull_iff _ _ (realizes_orderType h𝒞 ht), mem_extremePoints_iff (ht.injective h𝒞)]
  intro hmem
  have hlin : IsLinearMap ℝ fun p : Plane => p.2 - 2 * 𝒞.abscissa t i * p.1 :=
    ⟨fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have hconv := convex_halfSpace_gt hlin
    ((𝒞.pos t (Sum.inr i)).2 - 2 * 𝒞.abscissa t i * (𝒞.pos t (Sum.inr i)).1)
  have h := convexHull_min (s := 𝒞.pos t '' {(Sum.inr i : Fin 3 ⊕ I)}ᶜ) (by
    rintro _ ⟨v, hv, rfl⟩
    have := ht.above i v hv
    simp only [mem_ofPred_eq]
    linarith) hconv hmem
  exact lt_irrefl _ h

/-- A center is interior if two points on each side of the axis span chords that pass below and above it. -/
theorem inl_notMem_hull [Finite I] {t : ℝ} (h𝒞 : 𝒞.Valid) (ht : 𝒞.Good t) (D : Fin 3) {i₀ i₁ j₀ j₁ : I}
    (h1 : 0 < 𝒞.base i₀) (h2 : 𝒞.base i₀ < 𝒞.base i₁) (h3 : 𝒞.base j₁ < 𝒞.base j₀) (h4 : 𝒞.base j₀ < 0)
    (h5 : 0 < 𝒞.base i₀ * 𝒞.base j₀ + 𝒞.height D) (h6 : 𝒞.base i₁ * 𝒞.base j₁ + 𝒞.height D < 0) :
    (Sum.inl D : Fin 3 ⊕ I) ∉ (orderType h𝒞 ht).hull := by
  rw [mem_hull_iff_not_insideTriangle, not_not]
  have hP := realizes_orderType h𝒞 ht
  have hd := h𝒞.height_pos D
  have hview : ∀ i j : I, 𝒞.base i ≠ 𝒞.base j →
      0 < (𝒞.base j - 𝒞.base i) * (𝒞.base i * 𝒞.base j + 𝒞.height D) →
      (orderType h𝒞 ht).sign (Sum.inl D) (Sum.inr i) (Sum.inr j) = 1 := by
    intro i j hij hpos
    have hne : i ≠ j := fun h => hij (by rw [h])
    refine (ht.one D i j hne).trans ?_
    rw [view, ite_eq_right hij, ite_eq_right (right_ne_zero_of_mul hpos.ne'), sign_pos hpos]
  have a1 := hview i₀ i₁ h2.ne (mul_pos (by linarith) (by nlinarith))
  have a2 := hview i₁ j₁ (by linarith : 𝒞.base j₁ < 𝒞.base i₁).ne' (mul_pos_of_neg_of_neg (by linarith) h6)
  have a3 := hview j₁ j₀ h3.ne (mul_pos (by linarith) (by nlinarith))
  have a4 := hview j₀ i₀ (by linarith : 𝒞.base j₀ < 𝒞.base i₀).ne (mul_pos (by linarith) (by linarith))
  have hji : j₀ ≠ i₁ := fun h => by rw [h] at h4; linarith
  have hne := (orderType h𝒞 ht).simple (Sum.inl D) (Sum.inr j₀) (Sum.inr i₁) (by simp) (by simp)
    (fun h => hji (Sum.inr_injective h))
  have h3s : ∀ s : SignType, s ≠ 0 → s = 1 ∨ -s = 1 := by decide
  rcases h3s _ hne with h | h
  · exact insideTriangle_of_views hP h a2 a3
  · rw [← hP.alternating.swap] at h
    exact insideTriangle_of_views hP a4 a1 h

/-- With such chords for every center the extreme points are exactly the points other than the centers. -/
theorem hull_eq_range [Finite I] {t : ℝ} (h𝒞 : 𝒞.Valid) (ht : 𝒞.Good t) {i₀ i₁ j₀ j₁ : I}
    (h1 : 0 < 𝒞.base i₀) (h2 : 𝒞.base i₀ < 𝒞.base i₁) (h3 : 𝒞.base j₁ < 𝒞.base j₀) (h4 : 𝒞.base j₀ < 0)
    (h5 : 0 < 𝒞.base i₀ * 𝒞.base j₀ + 𝒞.height 0) (h6 : 𝒞.base i₁ * 𝒞.base j₁ + 𝒞.height 2 < 0) :
    (orderType h𝒞 ht).hull = Set.range (Sum.inr : I → Fin 3 ⊕ I) := by
  ext v
  rcases v with D | i
  · refine iff_of_false (inl_notMem_hull h𝒞 ht D h1 h2 h3 h4 ?_ ?_) (by simp)
    · have := h𝒞.height_mono.monotone (Fin.zero_le D)
      linarith
    · have := h𝒞.height_mono.monotone (Fin.le_last D)
      have h7 : 𝒞.height D ≤ 𝒞.height 2 := this
      linarith
  · exact iff_of_true (inr_mem_hull h𝒞 ht i) ⟨i, rfl⟩

/-- Suppose the extreme points of a configuration are exactly the points other than the centers, and the points of a
restriction other than the centers have, with other places inside the clusters and without vertical shifts, the
same orders from left to right and at the three centers. Then the restriction satisfies the marked disk
condition. -/
theorem markedDisk_restrict [Finite I] {t : ℝ} (h𝒞 : 𝒞.Valid) (ht : 𝒞.Good t) (U : Set (Fin 3 ⊕ I))
    (hhull : (orderType h𝒞 ht).hull = Set.range (Sum.inr : I → Fin 3 ⊕ I))
    (𝒞' : Config {i : I // Sum.inr i ∈ U}) (h𝒞' : 𝒞'.Valid) (hlift : ∀ i, 𝒞'.lift i = 0)
    (hbase : ∀ i, 𝒞'.base i = 𝒞.base i) (hside : ∀ i j, 𝒞'.side i j = 𝒞.side i j)
    (hview : ∀ D i j, 𝒞'.view D i j = 𝒞.view D i j) :
    MarkedDisk ((orderType h𝒞 ht).markHull.restrict U) := by
  obtain ⟨t', ht'⟩ := h𝒞'.exists_good
  have key : ∀ u v w : Fin 3 ⊕ {i : I // Sum.inr i ∈ U},
      SignType.sign (orientDet (𝒞'.pos t' u) (𝒞'.pos t' v) (𝒞'.pos t' w)) =
      SignType.sign (orientDet (𝒞.pos t (Sum.map id Subtype.val u)) (𝒞.pos t (Sum.map id Subtype.val v))
        (𝒞.pos t (Sum.map id Subtype.val w))) := by
    have halt := alternating_sign (𝒞'.pos t')
    have halt' := alternating_sign fun u : Fin 3 ⊕ {i : I // Sum.inr i ∈ U} =>
      𝒞.pos t (Sum.map id Subtype.val u)
    have hval : ∀ i j : {i : I // Sum.inr i ∈ U}, i ≠ j → (i : I) ≠ j := fun i j h h' => h (Subtype.ext h')
    refine halt.ext_sum halt' ?_ ?_ ?_ ?_
    · have h0 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
          (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
          (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) := by decide
      intro a b c hab hac hbc
      have h012 := ht.three
      have h012' := ht'.three
      have e1 := halt.rotate (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
      have e2 := halt.rotate (Sum.inl 1) (Sum.inl 2) (Sum.inl 0)
      have e3 := halt.swap (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
      have e4 := halt.rotate (Sum.inl 0) (Sum.inl 2) (Sum.inl 1)
      have e5 := halt.rotate (Sum.inl 2) (Sum.inl 1) (Sum.inl 0)
      have f1 := halt'.rotate (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
      have f2 := halt'.rotate (Sum.inl 1) (Sum.inl 2) (Sum.inl 0)
      have f3 := halt'.swap (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
      have f4 := halt'.rotate (Sum.inl 0) (Sum.inl 2) (Sum.inl 1)
      have f5 := halt'.rotate (Sum.inl 2) (Sum.inl 1) (Sum.inl 0)
      simp only [Sum.map_inl, id_eq, h012, h012'] at e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 ⊢
      rcases h0 a b c hab hac hbc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [h012, h012']
      · rw [e1, f1]
      · rw [e2, f2, e1, f1]
      · rw [e3, f3]
      · rw [e4, f4, e3, f3]
      · rw [e5, f5, e4, f4, e3, f3]
    · intro a b i hab
      simp only [Sum.map_inl, Sum.map_inr, id_eq]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [ht'.two a b h i, ht.two a b h i, hbase]
      · have hflip : ∀ p q r : Plane, orientDet p q r = -orientDet q p r := fun p q r => by
          unfold orientDet; ring
        rw [hflip, hflip (𝒞.pos t (Sum.inl a)), Left.sign_neg, Left.sign_neg, ht'.two b a h i, ht.two b a h i,
          hbase]
    · intro a i j hij
      simp only [Sum.map_inl, Sum.map_inr, id_eq]
      rw [ht'.one a i j hij, ht.one a i j (hval i j hij), hview]
    · intro i j k hij hik hjk
      simp only [Sum.map_inr]
      rw [ht'.zero i j k hij hik hjk, ht.zero i j k (hval i j hij) (hval i k hik) (hval j k hjk), hside, hside,
        hside]
  let e : U → Fin 3 ⊕ {i : I // Sum.inr i ∈ U} := fun u => match u with
    | ⟨Sum.inl D, _⟩ => Sum.inl D
    | ⟨Sum.inr i, h⟩ => Sum.inr ⟨i, h⟩
  have he : ∀ u, Sum.map id Subtype.val (e u) = (u : Fin 3 ⊕ I) := by
    rintro ⟨D | i, h⟩ <;> rfl
  have heinj : Function.Injective e := fun u v h => Subtype.ext (by rw [← he u, ← he v, h])
  refine markedDisk_of_parabola _ (fun u : U => 𝒞'.pos t' (e u))
    ⟨fun u v h => heinj (ht'.injective h𝒞' h), fun u v w => ?_⟩ ?_ ?_
  · refine (key _ _ _).trans ?_
    have h1 := he u
    have h2 := he v
    have h3 := he w
    rw [h1, h2, h3]
    rfl
  · rintro ⟨D | i, h⟩
    · simp only [e, pos]
      split_ifs with hD
      · subst hD; exact ht'.small.le
      · have := h𝒞'.height_pos D
        simpa using this.le
    · simp only [e, pos, hlift, mul_zero, add_zero, le_refl]
  · rintro ⟨D | i, h⟩ hv
    · have hv' : (Sum.inl D : Fin 3 ⊕ I) ∈ (orderType h𝒞 ht).hull := hv
      rw [hhull] at hv'
      simp at hv'
    · simp only [e, pos, hlift, mul_zero, add_zero]

/-- The same conclusion, again if the extreme points are exactly the points other than the centers, from a table of
new places: points of one cluster keep their differences, and tied points have the same difference of places as they
had of levels. -/
theorem markedDisk_restrict_of_shift [Finite I] {t : ℝ} (h𝒞 : 𝒞.Valid) (ht : 𝒞.Good t) (U : Set (Fin 3 ⊕ I))
    (hhull : (orderType h𝒞 ht).hull = Set.range (Sum.inr : I → Fin 3 ⊕ I)) (w : I → ℝ)
    (hw : ∀ i j, 𝒞.base i = 𝒞.base j → w j - w i = 𝒞.shift j - 𝒞.shift i)
    (htie : ∀ D i j, Sum.inr i ∈ U → Sum.inr j ∈ U → 0 < 𝒞.base i →
      𝒞.base i * 𝒞.base j + 𝒞.height D = 0 → w i - w j = 𝒞.level D i - 𝒞.level D j) :
    MarkedDisk ((orderType h𝒞 ht).markHull.restrict U) := by
  have htie' : ∀ D i j, Sum.inr i ∈ U → Sum.inr j ∈ U →
      𝒞.base i * 𝒞.base j + 𝒞.height D = 0 → w i - w j = 𝒞.level D i - 𝒞.level D j := by
    intro D i j hi hj h
    rcases lt_or_gt_of_ne (h𝒞.base_ne i) with hneg | hpos
    · have hj' : 0 < 𝒞.base j := by
        by_contra hj'
        have := mul_nonneg_of_nonpos_of_nonpos hneg.le (not_lt.1 hj')
        linarith [h𝒞.height_pos D]
      have := htie D j i hj hi hj' (by rw [mul_comm]; exact h)
      linarith
    · exact htie D i j hi hj hpos h
  let 𝒞' : Config {i : I // Sum.inr i ∈ U} := ⟨fun i => 𝒞.base i, fun i => w i, fun _ => 0, 𝒞.height⟩
  have hlev : ∀ D i, 𝒞'.level D i = w i := fun D i => by simp [𝒞', level]
  refine markedDisk_restrict h𝒞 ht U hhull 𝒞' ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · refine ⟨fun i => h𝒞.base_ne i, fun _ _ _ => rfl, fun _ _ => rfl, fun i j h h' => ?_, h𝒞.height_pos,
      h𝒞.height_mono, fun D i j hi h => ?_⟩
    · refine Subtype.ext (h𝒞.inj i j h ?_)
      have h1 := hw i j h
      have h2 : w i = w j := h'
      linarith
    · rw [hlev, hlev]
      have h1 := h𝒞.tie_ne D i j hi h
      have h2 := htie D i j i.2 j.2 hi h
      intro h3
      exact h1 (by linarith)
  · intro i j
    show (if 𝒞.base i = 𝒞.base j then SignType.sign (w j - w i) else _) = _
    unfold side
    split_ifs with h
    · rw [hw _ _ h]
    · rfl
  · intro D i j
    show (if 𝒞.base i = 𝒞.base j then SignType.sign (w j - w i) else
      if 𝒞.base i * 𝒞.base j + 𝒞.height D = 0 then SignType.sign (𝒞'.level D i - 𝒞'.level D j) else _) = _
    unfold view
    split_ifs with h h'
    · rw [hw _ _ h]
    · rw [hlev, hlev, htie' D i j i.2 j.2 h']
    · rfl

end Config

end NoUniformDegreeBoundCurvesThroughExtremePoints
