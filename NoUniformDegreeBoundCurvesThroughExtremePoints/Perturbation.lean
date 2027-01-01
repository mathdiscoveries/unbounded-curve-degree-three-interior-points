/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Hull
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Sign

/-!
# Clusters of points near a parabola and three points on its axis

A configuration has three centers, at first on the axis of the parabola `y = x^2`, and finitely many further
points in clusters near points of the parabola. A small positive number `t` moves the points inside each
cluster apart, lifts whole clusters off the parabola, and moves the third center off the axis. For a valid configuration (`Config.Valid`), every
orientation determinant of three distinct labels is then a power of `t` times a continuous function of `t`
with a nonzero value at zero, so its sign for sufficiently small positive `t` is read off from the data. The written proof moves two clusters of each row
by homotheties. Here they are translated vertically, which has the same effect on the order of the slopes.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set Filter Topology

/-- The data of a configuration: for each point other than the centers the abscissa of its cluster, its
horizontal place inside the cluster in relative units, and the vertical shift of its cluster; and the heights
of the three centers. -/
structure Config (I : Type) where
  /-- The abscissa of the cluster of a point. -/
  base : I → ℝ
  /-- The place of a point inside its cluster. -/
  shift : I → ℝ
  /-- The vertical shift of the cluster of a point. -/
  lift : I → ℝ
  /-- The heights of the three centers. -/
  height : Fin 3 → ℝ

namespace Config

variable {I : Type} (𝒞 : Config I)

/-- The place that a point takes in the order of the slopes at the center `D` when it is compared with a point
on the same line through the first position of that center. -/
def level (D : Fin 3) (i : I) : ℝ := 𝒞.shift i + 𝒞.lift i / (𝒞.base i ^ 2 + 𝒞.height D)

/-- The conditions under which all signs are nonzero for small positive values of the perturbation. -/
structure Valid : Prop where
  base_ne : ∀ i, 𝒞.base i ≠ 0
  lift_eq : ∀ i j, 𝒞.base i = 𝒞.base j → 𝒞.lift i = 𝒞.lift j
  lift_neg : ∀ i, 𝒞.base i < 0 → 𝒞.lift i = 0
  inj : ∀ i j, 𝒞.base i = 𝒞.base j → 𝒞.shift i = 𝒞.shift j → i = j
  height_pos : ∀ D, 0 < 𝒞.height D
  height_mono : StrictMono 𝒞.height
  tie_ne : ∀ D i j, 0 < 𝒞.base i → 𝒞.base i * 𝒞.base j + 𝒞.height D = 0 → 𝒞.level D i ≠ 𝒞.level D j

/-- The abscissa of a point for the value `t` of the perturbation. -/
def abscissa (t : ℝ) (i : I) : ℝ := 𝒞.base i + t * (|𝒞.base i| * 𝒞.shift i)

/-- The positions of all points for the value `t` of the perturbation. -/
def pos (t : ℝ) : Fin 3 ⊕ I → Plane
  | Sum.inl D => (if D = 2 then t ^ 2 else 0, 𝒞.height D)
  | Sum.inr i => (𝒞.abscissa t i, 𝒞.abscissa t i ^ 2 + t * 𝒞.lift i)

/-- The sign of the order of two points from left to right. -/
def side (i j : I) : SignType :=
  if 𝒞.base i = 𝒞.base j then SignType.sign (𝒞.shift j - 𝒞.shift i)
  else SignType.sign (𝒞.base j - 𝒞.base i)

/-- The sign of the triple of the center `D` and two other points. -/
def view (D : Fin 3) (i j : I) : SignType :=
  if 𝒞.base i = 𝒞.base j then SignType.sign (𝒞.shift j - 𝒞.shift i)
  else if 𝒞.base i * 𝒞.base j + 𝒞.height D = 0 then SignType.sign (𝒞.level D i - 𝒞.level D j)
  else SignType.sign ((𝒞.base j - 𝒞.base i) * (𝒞.base i * 𝒞.base j + 𝒞.height D))

/-- A function that is a power of `t` times a continuous function with a nonzero value at zero has the sign of that
value for small positive `t`. -/
theorem eventually_sign {f g : ℝ → ℝ} (n : ℕ) (hf : ∀ t, f t = t ^ n * g t) (hg : Continuous g)
    (h0 : g 0 ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), SignType.sign (f t) = SignType.sign (g 0) := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), SignType.sign (g t) = SignType.sign (g 0) := by
    have hc : ContinuousAt (fun t => SignType.sign (g t)) 0 :=
      (continuousAt_sign_of_ne_zero h0).comp hg.continuousAt
    have : ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (g t) = SignType.sign (g 0) :=
      hc.eventually (isOpen_discrete {SignType.sign (g 0)} |>.mem_nhds rfl)
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with t ht htpos
  have hp : 0 < t ^ n := pow_pos htpos n
  rw [hf, sign_mul, sign_pos hp, one_mul, ht]

variable {𝒞}

theorem continuous_abscissa (i : I) : Continuous fun t => 𝒞.abscissa t i := by
  unfold abscissa; fun_prop

theorem abscissa_zero (i : I) : 𝒞.abscissa 0 i = 𝒞.base i := by simp [abscissa]

theorem abscissa_sub_of_eq {i j : I} (h : 𝒞.base i = 𝒞.base j) (t : ℝ) :
    𝒞.abscissa t j - 𝒞.abscissa t i = t * (|𝒞.base i| * (𝒞.shift j - 𝒞.shift i)) := by
  unfold abscissa; rw [← h]; ring

theorem Valid.shift_ne (h𝒞 : 𝒞.Valid) {i j : I} (hij : i ≠ j) (h : 𝒞.base i = 𝒞.base j) :
    𝒞.shift j - 𝒞.shift i ≠ 0 := fun h0 => hij (h𝒞.inj i j h (by linarith))

theorem Valid.side_ne_zero (h𝒞 : 𝒞.Valid) {i j : I} (hij : i ≠ j) : 𝒞.side i j ≠ 0 := by
  unfold side
  split_ifs with h
  · exact sign_ne_zero.2 (h𝒞.shift_ne hij h)
  · exact sign_ne_zero.2 (sub_ne_zero.2 (Ne.symm h))

/-- The value of the tie coefficient, in terms of the levels of the two points. -/
theorem tie_coefficient (h𝒞 : 𝒞.Valid) {D : Fin 3} {i j : I} (hi : 0 < 𝒞.base i)
    (ht : 𝒞.base i * 𝒞.base j + 𝒞.height D = 0) :
    (𝒞.base j - 𝒞.base i) * (𝒞.base i * (|𝒞.base j| * 𝒞.shift j) + |𝒞.base i| * 𝒞.shift i * 𝒞.base j) +
      (𝒞.base i * 𝒞.lift j - 𝒞.base j * 𝒞.lift i) =
    (𝒞.base i - 𝒞.base j) * 𝒞.height D * (𝒞.level D i - 𝒞.level D j) ∧
      0 < (𝒞.base i - 𝒞.base j) * 𝒞.height D := by
  have hd := h𝒞.height_pos D
  have hj : 𝒞.base j < 0 := by
    by_contra h
    have := mul_nonneg hi.le (not_lt.1 h)
    linarith
  have hD : 𝒞.height D = -(𝒞.base i * 𝒞.base j) := by linarith
  have hsub : 0 < 𝒞.base i - 𝒞.base j := by linarith
  refine ⟨?_, mul_pos hsub hd⟩
  unfold level
  rw [abs_of_pos hi, abs_of_neg hj, h𝒞.lift_neg j hj, hD]
  have e1 : 𝒞.base i ^ 2 + -(𝒞.base i * 𝒞.base j) = 𝒞.base i * (𝒞.base i - 𝒞.base j) := by ring
  rw [e1]
  have h1 := hi.ne'
  have h2 := hsub.ne'
  field_simp
  ring

theorem Valid.view_ne_zero (h𝒞 : 𝒞.Valid) (D : Fin 3) {i j : I} (hij : i ≠ j) : 𝒞.view D i j ≠ 0 := by
  unfold view
  split_ifs with h h'
  · exact sign_ne_zero.2 (h𝒞.shift_ne hij h)
  · refine sign_ne_zero.2 (sub_ne_zero.2 ?_)
    rcases lt_or_gt_of_ne (h𝒞.base_ne i) with hi | hi
    · have hj : 0 < 𝒞.base j := by
        by_contra hj
        have := mul_nonneg_of_nonpos_of_nonpos hi.le (not_lt.1 hj)
        linarith [h𝒞.height_pos D]
      exact (h𝒞.tie_ne D j i hj (by rw [mul_comm]; exact h')).symm
    · exact h𝒞.tie_ne D i j hi h'
  · exact sign_ne_zero.2 (mul_ne_zero (sub_ne_zero.2 (Ne.symm h)) h')

/-- The signs of triples of points other than the centers. -/
theorem eventually_sign_side (h𝒞 : 𝒞.Valid) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      SignType.sign (orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k))) =
        𝒞.side i j * 𝒞.side i k * 𝒞.side j k := by
  have hdet : ∀ t, orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k)) =
      (𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.abscissa t k - 𝒞.abscissa t i) *
        (𝒞.abscissa t k - 𝒞.abscissa t j) +
      t * ((𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.lift k - 𝒞.lift i) -
        (𝒞.abscissa t k - 𝒞.abscissa t i) * (𝒞.lift j - 𝒞.lift i)) := fun t => by
    simp only [pos]; unfold orientDet; ring
  have hci := continuous_abscissa (𝒞 := 𝒞) i
  have hcj := continuous_abscissa (𝒞 := 𝒞) j
  have hck := continuous_abscissa (𝒞 := 𝒞) k
  have habs : ∀ i, 0 < |𝒞.base i| := fun i => abs_pos.2 (h𝒞.base_ne i)
  -- two points in one cluster and the third elsewhere
  have hpair : ∀ i j k : I, i ≠ j → 𝒞.base i = 𝒞.base j → 𝒞.base i ≠ 𝒞.base k →
      Continuous (fun t => 𝒞.abscissa t i) → Continuous (fun t => 𝒞.abscissa t j) →
      Continuous (fun t => 𝒞.abscissa t k) → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      SignType.sign (orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k))) =
        SignType.sign (𝒞.shift j - 𝒞.shift i) := by
    intro i j k hij h hk hci hcj hck
    have h1 := eventually_sign (f := fun t =>
      orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k))) (g := fun t =>
      (|𝒞.base i| * (𝒞.shift j - 𝒞.shift i)) * ((𝒞.abscissa t k - 𝒞.abscissa t i) *
        (𝒞.abscissa t k - 𝒞.abscissa t j) + t * (𝒞.lift k - 𝒞.lift i))) 1 (fun t => by
        have e := abscissa_sub_of_eq h t
        have e2 : orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k)) =
            (𝒞.abscissa t j - 𝒞.abscissa t i) * ((𝒞.abscissa t k - 𝒞.abscissa t i) *
              (𝒞.abscissa t k - 𝒞.abscissa t j) + t * (𝒞.lift k - 𝒞.lift i)) := by
          simp only [pos, ← h𝒞.lift_eq i j h]; unfold orientDet; ring
        rw [e2, e]; ring) (by fun_prop) (by
        simp only [abscissa_zero, ← h, zero_mul, add_zero]
        exact mul_ne_zero (mul_ne_zero (habs i).ne' (h𝒞.shift_ne hij h))
          (mul_ne_zero (sub_ne_zero.2 hk.symm) (sub_ne_zero.2 hk.symm)))
    filter_upwards [h1] with t ht
    rw [ht]
    simp only [abscissa_zero, ← h, zero_mul, add_zero, sign_mul, sign_pos (habs i), one_mul]
    have hs : SignType.sign (𝒞.base k - 𝒞.base i) * SignType.sign (𝒞.base k - 𝒞.base i) = 1 := by
      rw [← sign_mul]
      exact sign_pos (mul_self_pos.2 (sub_ne_zero.2 hk.symm))
    rw [hs, mul_one]
  have hsq : ∀ s : SignType, s ≠ 0 → s * s = 1 := by decide
  have hanti : ∀ i j : I, SignType.sign (𝒞.base j - 𝒞.base i) = -SignType.sign (𝒞.base i - 𝒞.base j) :=
    fun i j => by rw [← Left.sign_neg, neg_sub]
  by_cases h1 : 𝒞.base i = 𝒞.base j
  · by_cases h2 : 𝒞.base i = 𝒞.base k
    · -- all in one cluster
      have h3 : 𝒞.base j = 𝒞.base k := h1 ▸ h2
      have key := eventually_sign (f := fun t =>
        orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k))) (g := fun _ =>
        (|𝒞.base i| * (𝒞.shift j - 𝒞.shift i)) * (|𝒞.base i| * (𝒞.shift k - 𝒞.shift i)) *
          (|𝒞.base i| * (𝒞.shift k - 𝒞.shift j))) 3 (fun t => by
          have e3 := abscissa_sub_of_eq h3 t
          rw [← h1] at e3
          simp only [hdet, abscissa_sub_of_eq h1 t, abscissa_sub_of_eq h2 t, e3, ← h𝒞.lift_eq i j h1,
            ← h𝒞.lift_eq i k h2]
          ring) continuous_const (mul_ne_zero (mul_ne_zero (mul_ne_zero (habs i).ne' (h𝒞.shift_ne hij h1))
            (mul_ne_zero (habs i).ne' (h𝒞.shift_ne hik h2))) (mul_ne_zero (habs i).ne' (h𝒞.shift_ne hjk h3)))
      filter_upwards [key] with t ht
      rw [ht]
      simp only [sign_mul, sign_pos (habs i), one_mul, side, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    · filter_upwards [hpair i j k hij h1 h2 hci hcj hck] with t ht
      have h3 : 𝒞.base j ≠ 𝒞.base k := fun h => h2 (h1.trans h)
      have s1 : 𝒞.side i j = SignType.sign (𝒞.shift j - 𝒞.shift i) := ite_eq_left h1
      have s2 : 𝒞.side i k = SignType.sign (𝒞.base k - 𝒞.base i) := ite_eq_right h2
      have s3 : 𝒞.side j k = SignType.sign (𝒞.base k - 𝒞.base i) := by rw [side, ite_eq_right h3, h1]
      rw [ht, s1, s2, s3, mul_assoc, hsq _ (sign_ne_zero.2 (sub_ne_zero.2 (Ne.symm h2))), mul_one]
  · by_cases h2 : 𝒞.base i = 𝒞.base k
    · have h3 : 𝒞.base j ≠ 𝒞.base k := fun h => h1 (h2.trans h.symm)
      filter_upwards [hpair k i j hik.symm h2.symm (Ne.symm h3) hck hci hcj] with t ht
      have s1 : 𝒞.side i j = SignType.sign (𝒞.base j - 𝒞.base i) := ite_eq_right h1
      have s2 : 𝒞.side i k = SignType.sign (𝒞.shift k - 𝒞.shift i) := ite_eq_left h2
      have s3 : 𝒞.side j k = SignType.sign (𝒞.base i - 𝒞.base j) := by rw [side, ite_eq_right h3, h2]
      rw [orientDet_rotate (𝒞.pos t (Sum.inr k)), ht, s1, s2, s3]
      rw [hanti j i, ← neg_sub (𝒞.shift k), Left.sign_neg]
      generalize hs : SignType.sign (𝒞.base j - 𝒞.base i) = s
      have : s ≠ 0 := hs ▸ sign_ne_zero.2 (sub_ne_zero.2 (Ne.symm h1))
      generalize SignType.sign (𝒞.shift k - 𝒞.shift i) = u
      clear hs
      revert s u
      decide
    · by_cases h3 : 𝒞.base j = 𝒞.base k
      · filter_upwards [hpair j k i hjk h3 (Ne.symm h1) hcj hck hci] with t ht
        rw [orientDet_rotate] at ht
        have s1 : 𝒞.side i j = SignType.sign (𝒞.base j - 𝒞.base i) := ite_eq_right h1
        have s2 : 𝒞.side i k = SignType.sign (𝒞.base j - 𝒞.base i) := by rw [side, ite_eq_right h2, h3]
        have s3 : 𝒞.side j k = SignType.sign (𝒞.shift k - 𝒞.shift j) := ite_eq_left h3
        rw [ht, s1, s2, s3, hsq _ (sign_ne_zero.2 (sub_ne_zero.2 (Ne.symm h1))), one_mul]
      · have key := eventually_sign (f := fun t =>
          orientDet (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) (𝒞.pos t (Sum.inr k))) (g := fun t =>
          (𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.abscissa t k - 𝒞.abscissa t i) *
            (𝒞.abscissa t k - 𝒞.abscissa t j) +
          t * ((𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.lift k - 𝒞.lift i) -
            (𝒞.abscissa t k - 𝒞.abscissa t i) * (𝒞.lift j - 𝒞.lift i))) 0
          (fun t => by rw [hdet]; ring) (by fun_prop) (by
          simp only [abscissa_zero, zero_mul, add_zero]
          exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) (sub_ne_zero.2 (Ne.symm h2)))
            (sub_ne_zero.2 (Ne.symm h3)))
        filter_upwards [key] with t ht
        rw [ht]
        simp only [abscissa_zero, zero_mul, add_zero, sign_mul, side, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- The signs of triples with one center. -/
theorem eventually_sign_view (h𝒞 : 𝒞.Valid) (D : Fin 3) {i j : I} (hij : i ≠ j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      SignType.sign (orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j))) =
        𝒞.view D i j := by
  let δ : ℝ → ℝ := fun t => if D = 2 then t else 0
  have hδ : Continuous δ := by
    by_cases hD : D = 2
    · simp only [δ, ite_eq_left hD]; exact continuous_id
    · simp only [δ, ite_eq_right hD]; exact continuous_const
  have hδ0 : δ 0 = 0 := by simp [δ]
  have hδt : ∀ t, (if D = 2 then t ^ 2 else 0 : ℝ) = t * δ t := fun t => by
    by_cases hD : D = 2 <;> simp [δ, hD, sq]
  have hdet : ∀ t, orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) =
      (𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.abscissa t i * 𝒞.abscissa t j + 𝒞.height D) +
      t * (𝒞.abscissa t i * 𝒞.lift j - 𝒞.abscissa t j * 𝒞.lift i +
        δ t * ((𝒞.abscissa t i ^ 2 + t * 𝒞.lift i) - (𝒞.abscissa t j ^ 2 + t * 𝒞.lift j))) := fun t => by
    simp only [pos, hδt]; unfold orientDet; ring
  have hci := continuous_abscissa (𝒞 := 𝒞) i
  have hcj := continuous_abscissa (𝒞 := 𝒞) j
  have habs : 0 < |𝒞.base i| := abs_pos.2 (h𝒞.base_ne i)
  by_cases h1 : 𝒞.base i = 𝒞.base j
  · have hpos : 0 < 𝒞.base i * 𝒞.base i + 𝒞.height D :=
      add_pos (mul_self_pos.2 (h𝒞.base_ne i)) (h𝒞.height_pos D)
    have key := eventually_sign (f := fun t =>
      orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j))) (g := fun t =>
      (|𝒞.base i| * (𝒞.shift j - 𝒞.shift i)) * (𝒞.abscissa t i * 𝒞.abscissa t j + 𝒞.height D -
        t * 𝒞.lift i - t * δ t * (𝒞.abscissa t i + 𝒞.abscissa t j))) 1 (fun t => by
        have e := abscissa_sub_of_eq h1 t
        have e2 : orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j)) =
            (𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.abscissa t i * 𝒞.abscissa t j + 𝒞.height D -
              t * 𝒞.lift i - t * δ t * (𝒞.abscissa t i + 𝒞.abscissa t j)) := by
          rw [hdet, ← h𝒞.lift_eq i j h1]; ring
        rw [e2, e]; ring) (by fun_prop) (by
        simp only [abscissa_zero, ← h1, zero_mul, sub_zero]
        exact mul_ne_zero (mul_ne_zero habs.ne' (h𝒞.shift_ne hij h1)) hpos.ne')
    filter_upwards [key] with t ht
    rw [ht]
    simp only [abscissa_zero, ← h1, zero_mul, sub_zero, sign_mul, sign_pos habs, sign_pos hpos, one_mul,
      mul_one, view, ite_true]
  · by_cases h2 : 𝒞.base i * 𝒞.base j + 𝒞.height D = 0
    · have key := eventually_sign (f := fun t =>
        orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j))) (g := fun t =>
        (𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.base i * (|𝒞.base j| * 𝒞.shift j) +
          |𝒞.base i| * 𝒞.shift i * 𝒞.base j + t * (|𝒞.base i| * 𝒞.shift i * (|𝒞.base j| * 𝒞.shift j))) +
        (𝒞.abscissa t i * 𝒞.lift j - 𝒞.abscissa t j * 𝒞.lift i +
          δ t * ((𝒞.abscissa t i ^ 2 + t * 𝒞.lift i) - (𝒞.abscissa t j ^ 2 + t * 𝒞.lift j)))) 1 (fun t => by
          have e : 𝒞.abscissa t i * 𝒞.abscissa t j + 𝒞.height D = t * (𝒞.base i * (|𝒞.base j| * 𝒞.shift j) +
              |𝒞.base i| * 𝒞.shift i * 𝒞.base j +
              t * (|𝒞.base i| * 𝒞.shift i * (|𝒞.base j| * 𝒞.shift j))) := by
            unfold abscissa; linear_combination h2
          rw [hdet, e]; ring) (by fun_prop) (by
          simp only [abscissa_zero, zero_mul, add_zero, hδ0]
          rcases lt_or_gt_of_ne (h𝒞.base_ne i) with hi | hi
          · have hj : 0 < 𝒞.base j := by
              by_contra hj
              have := mul_nonneg_of_nonpos_of_nonpos hi.le (not_lt.1 hj)
              linarith [h𝒞.height_pos D]
            obtain ⟨c1, c2⟩ := tie_coefficient h𝒞 (D := D) hj (by rw [mul_comm]; exact h2)
            have hne := mul_ne_zero c2.ne' (sub_ne_zero.2 (h𝒞.tie_ne D j i hj (by rw [mul_comm]; exact h2)))
            rw [← c1] at hne
            intro h0
            exact hne (by linear_combination -h0)
          · obtain ⟨c1, c2⟩ := tie_coefficient h𝒞 (D := D) hi h2
            rw [c1]
            exact mul_ne_zero c2.ne' (sub_ne_zero.2 (h𝒞.tie_ne D i j hi h2)))
      filter_upwards [key] with t ht
      rw [ht]
      simp only [abscissa_zero, zero_mul, add_zero, hδ0, view, ite_eq_right h1, ite_eq_left h2]
      rcases lt_or_gt_of_ne (h𝒞.base_ne i) with hi | hi
      · have hj : 0 < 𝒞.base j := by
          by_contra hj
          have := mul_nonneg_of_nonpos_of_nonpos hi.le (not_lt.1 hj)
          linarith [h𝒞.height_pos D]
        obtain ⟨c1, c2⟩ := tie_coefficient h𝒞 (D := D) hj (by rw [mul_comm]; exact h2)
        rw [show (𝒞.base j - 𝒞.base i) * (𝒞.base i * (|𝒞.base j| * 𝒞.shift j) +
            |𝒞.base i| * 𝒞.shift i * 𝒞.base j) + (𝒞.base i * 𝒞.lift j - 𝒞.base j * 𝒞.lift i) =
            (𝒞.base j - 𝒞.base i) * 𝒞.height D * (𝒞.level D i - 𝒞.level D j) by
          linear_combination -c1, sign_mul, sign_pos c2, one_mul]
      · obtain ⟨c1, c2⟩ := tie_coefficient h𝒞 (D := D) hi h2
        rw [c1, sign_mul, sign_pos c2, one_mul]
    · have key := eventually_sign (f := fun t =>
        orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inr i)) (𝒞.pos t (Sum.inr j))) (g := fun t =>
        (𝒞.abscissa t j - 𝒞.abscissa t i) * (𝒞.abscissa t i * 𝒞.abscissa t j + 𝒞.height D) +
        t * (𝒞.abscissa t i * 𝒞.lift j - 𝒞.abscissa t j * 𝒞.lift i +
          δ t * ((𝒞.abscissa t i ^ 2 + t * 𝒞.lift i) - (𝒞.abscissa t j ^ 2 + t * 𝒞.lift j)))) 0
        (fun t => by rw [hdet]; ring) (by fun_prop) (by
        simp only [abscissa_zero, zero_mul, add_zero]
        exact mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) h2)
      filter_upwards [key] with t ht
      rw [ht]
      simp only [abscissa_zero, zero_mul, add_zero, view, ite_eq_right h1, ite_eq_right h2]

/-- The signs of triples with two centers. -/
theorem eventually_sign_centers (h𝒞 : 𝒞.Valid) {D D' : Fin 3} (hD : D < D') (i : I) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      SignType.sign (orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inl D')) (𝒞.pos t (Sum.inr i))) =
        -SignType.sign (𝒞.base i) := by
  have hne : D ≠ 2 := fun h => absurd hD (by rw [h]; exact not_lt.2 (Fin.le_last D'))
  have hc := continuous_abscissa (𝒞 := 𝒞) i
  have hpos : 0 < 𝒞.height D' - 𝒞.height D := sub_pos.2 (h𝒞.height_mono hD)
  have hδ : Continuous fun t : ℝ => (if D' = 2 then t ^ 2 else 0 : ℝ) := by
    split_ifs <;> fun_prop
  have key := eventually_sign (f := fun t =>
    orientDet (𝒞.pos t (Sum.inl D)) (𝒞.pos t (Sum.inl D')) (𝒞.pos t (Sum.inr i))) (g := fun t =>
    (if D' = 2 then t ^ 2 else 0) * (𝒞.abscissa t i ^ 2 + t * 𝒞.lift i - 𝒞.height D) -
      (𝒞.height D' - 𝒞.height D) * 𝒞.abscissa t i) 0
    (fun t => by simp only [pos, ite_eq_right hne]; unfold orientDet; ring) (by fun_prop) (by
      simp only [abscissa_zero]
      simpa using ⟨hpos.ne', h𝒞.base_ne i⟩)
  filter_upwards [key] with t ht
  rw [ht]
  have : (if D' = 2 then (0 : ℝ) ^ 2 else 0) = 0 := by simp
  simp only [abscissa_zero, this, zero_mul, zero_sub, Left.sign_neg, sign_mul, sign_pos hpos, one_mul]

/-- The three centers turn clockwise. -/
theorem sign_three_centers (h𝒞 : 𝒞.Valid) {t : ℝ} (ht : 0 < t) :
    SignType.sign (orientDet (𝒞.pos t (Sum.inl 0)) (𝒞.pos t (Sum.inl 1)) (𝒞.pos t (Sum.inl 2))) = -1 := by
  have h01 : 0 < 𝒞.height 1 - 𝒞.height 0 := sub_pos.2 (h𝒞.height_mono (by decide))
  rw [sign_eq_neg_one_iff]
  have : orientDet (𝒞.pos t (Sum.inl 0)) (𝒞.pos t (Sum.inl 1)) (𝒞.pos t (Sum.inl 2)) =
      -((𝒞.height 1 - 𝒞.height 0) * t ^ 2) := by
    simp [pos, orientDet]
  rw [this, neg_neg_iff_pos]
  positivity

/-- For a valid configuration, a chosen noncenter `Sum.inr i`, and any other point `v ≠ Sum.inr i`, for
sufficiently small positive `t` the point `v` lies strictly above this tangent-like line through `Sum.inr i`. -/
theorem eventually_above (h𝒞 : 𝒞.Valid) (i : I) (v : Fin 3 ⊕ I) (hv : v ≠ Sum.inr i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (𝒞.pos t v).2 - (𝒞.pos t (Sum.inr i)).2 -
      2 * 𝒞.abscissa t i * ((𝒞.pos t v).1 - (𝒞.pos t (Sum.inr i)).1) := by
  have hci := continuous_abscissa (𝒞 := 𝒞) i
  rcases v with D | j
  · have hδ : Continuous fun t : ℝ => (if D = 2 then t ^ 2 else 0 : ℝ) := by split_ifs <;> fun_prop
    have key := eventually_sign (f := fun t => (𝒞.pos t (Sum.inl D)).2 - (𝒞.pos t (Sum.inr i)).2 -
      2 * 𝒞.abscissa t i * ((𝒞.pos t (Sum.inl D)).1 - (𝒞.pos t (Sum.inr i)).1)) (g := fun t =>
      𝒞.height D + 𝒞.abscissa t i ^ 2 - t * 𝒞.lift i - 2 * 𝒞.abscissa t i * (if D = 2 then t ^ 2 else 0)) 0
      (fun t => by simp only [pos]; ring) (by fun_prop) (by
        have h1 := h𝒞.height_pos D
        have h2 := sq_nonneg (𝒞.base i)
        have : (if D = 2 then (0 : ℝ) ^ 2 else 0) = 0 := by simp
        simp only [abscissa_zero, this]
        nlinarith)
    filter_upwards [key] with t ht
    rw [← sign_eq_one_iff, ht, sign_eq_one_iff]
    have h1 := h𝒞.height_pos D
    have h2 := sq_nonneg (𝒞.base i)
    have : (if D = 2 then (0 : ℝ) ^ 2 else 0) = 0 := by simp
    simp only [abscissa_zero, this]
    nlinarith
  · have hij : i ≠ j := fun h => hv (by rw [h])
    have hcj := continuous_abscissa (𝒞 := 𝒞) j
    have hval : ∀ t, (𝒞.pos t (Sum.inr j)).2 - (𝒞.pos t (Sum.inr i)).2 -
        2 * 𝒞.abscissa t i * ((𝒞.pos t (Sum.inr j)).1 - (𝒞.pos t (Sum.inr i)).1) =
        (𝒞.abscissa t j - 𝒞.abscissa t i) ^ 2 + t * (𝒞.lift j - 𝒞.lift i) := fun t => by
      simp only [pos]; ring
    by_cases h : 𝒞.base i = 𝒞.base j
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htp : (0 : ℝ) < t := ht
      rw [hval, h𝒞.lift_eq i j h, sub_self, mul_zero, add_zero, abscissa_sub_of_eq h]
      have : t * (|𝒞.base i| * (𝒞.shift j - 𝒞.shift i)) ≠ 0 :=
        mul_ne_zero htp.ne' (mul_ne_zero (abs_pos.2 (h𝒞.base_ne i)).ne' (h𝒞.shift_ne hij h))
      positivity
    · have hpos : 0 < (𝒞.base j - 𝒞.base i) ^ 2 := by
        have := sub_ne_zero.2 (Ne.symm h)
        positivity
      have key := eventually_sign (f := fun t => (𝒞.pos t (Sum.inr j)).2 - (𝒞.pos t (Sum.inr i)).2 -
        2 * 𝒞.abscissa t i * ((𝒞.pos t (Sum.inr j)).1 - (𝒞.pos t (Sum.inr i)).1)) (g := fun t =>
        (𝒞.abscissa t j - 𝒞.abscissa t i) ^ 2 + t * (𝒞.lift j - 𝒞.lift i)) 0
        (fun t => by rw [hval]; ring) (by fun_prop) (by
          simp only [abscissa_zero, zero_mul, add_zero]; exact hpos.ne')
      filter_upwards [key] with t ht
      rw [← sign_eq_one_iff, ht, sign_eq_one_iff]
      simpa only [abscissa_zero, zero_mul, add_zero] using hpos

end Config

end NoUniformDegreeBoundCurvesThroughExtremePoints
