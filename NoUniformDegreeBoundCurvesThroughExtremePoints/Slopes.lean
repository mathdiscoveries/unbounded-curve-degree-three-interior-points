/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.MonotoneLists

/-!
# Slopes at the three interior points

A point seen from an interior point `D` has a slope with respect to the direction from `D` to another interior
point. The order of these slopes is determined by the signs of the order type, which is the first assertion of
Lemma 1 of the written proof. The second assertion is that the pairs of slopes at two interior points of the
points of a plane set with empty interior again form a set with empty interior. Together with the lists of
nondecreasing functions this gives, for a family of plane sets with empty interior that is definable in an
o-minimal expansion of the ordered real field, a fixed finite list of definable families of nondecreasing
functions, instantiated by a parameter choice for each member of the family, each placement of the three
interior points, and each finite sample of points whose slopes at two distinct interior points increase
together.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set

universe u v

/-- The slope of the line through `D` and `P` with respect to the direction from `D` to `E`: the cotangent of
the angle from `P - D` to `E - D`. -/
def slopeAt (D E P : Plane) : ℝ :=
  ((P.1 - D.1) * (E.1 - D.1) + (P.2 - D.2) * (E.2 - D.2)) / orientDet D P E

/-- The difference of two slopes at `D` in terms of the determinant of the two points with `D`. -/
theorem slopeAt_sub {D E P Q : Plane} (hP : orientDet D P E ≠ 0) (hQ : orientDet D Q E ≠ 0) :
    slopeAt D E Q - slopeAt D E P =
      ((E.1 - D.1) ^ 2 + (E.2 - D.2) ^ 2) * orientDet D P Q / (orientDet D P E * orientDet D Q E) := by
  unfold slopeAt
  rw [div_sub_div _ _ hQ hP, div_eq_div_iff (mul_ne_zero hQ hP) (mul_ne_zero hP hQ)]
  unfold orientDet
  ring

theorem normSq_pos {D E P : Plane} (hP : orientDet D P E ≠ 0) :
    0 < (E.1 - D.1) ^ 2 + (E.2 - D.2) ^ 2 := by
  by_contra h
  have h1 : E.1 - D.1 = 0 := by nlinarith [sq_nonneg (E.1 - D.1), sq_nonneg (E.2 - D.2)]
  have h2 : E.2 - D.2 = 0 := by nlinarith [sq_nonneg (E.1 - D.1), sq_nonneg (E.2 - D.2)]
  exact hP (by unfold orientDet; rw [h1, h2]; ring)

/-- The order of two slopes at `D` is given by three signs of the order type. -/
theorem slopeAt_lt_iff {D E P Q : Plane} (hP : orientDet D P E ≠ 0) (hQ : orientDet D Q E ≠ 0) :
    slopeAt D E P < slopeAt D E Q ↔ 0 < orientDet D P Q * (orientDet D P E * orientDet D Q E) := by
  rw [← sub_pos, slopeAt_sub hP hQ]
  have hn := normSq_pos hP
  have hne : orientDet D P E * orientDet D Q E ≠ 0 := mul_ne_zero hP hQ
  rw [div_pos_iff_of_ne_zero_aux hne, mul_assoc]
  exact ⟨fun h => pos_of_mul_pos_of_pos_left h hn.le, fun h => mul_pos hn h⟩
where
  div_pos_iff_of_ne_zero_aux {a b : ℝ} (hb : b ≠ 0) : 0 < a / b ↔ 0 < a * b := by
    have : a * b = a / b * b ^ 2 := by field_simp
    rw [this]
    have hb2 : 0 < b ^ 2 := by positivity
    exact ⟨fun h => mul_pos h hb2, fun h => pos_of_mul_pos_of_pos_right h hb2.le⟩
  pos_of_mul_pos_of_pos_right {a b : ℝ} (h : 0 < a * b) (hb : 0 ≤ b) : 0 < a := by
    by_contra ha
    exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 ha) hb))
  pos_of_mul_pos_of_pos_left {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
    by_contra hb
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.1 hb)))

/-- Two points with equal slopes at `D` lie on one line through `D`. -/
theorem orientDet_eq_zero_of_slopeAt_eq {D E P Q : Plane} (hP : orientDet D P E ≠ 0)
    (hQ : orientDet D Q E ≠ 0) (h : slopeAt D E P = slopeAt D E Q) : orientDet D P Q = 0 := by
  have h1 := slopeAt_sub hP hQ
  rw [h, sub_self, eq_comm, div_eq_zero_iff, or_iff_left (mul_ne_zero hP hQ), mul_eq_zero] at h1
  exact h1.resolve_left (normSq_pos hP).ne'

theorem continuous_orientDet {f g k : Plane → Plane} (hf : Continuous f) (hg : Continuous g)
    (hk : Continuous k) : Continuous fun P => orientDet (f P) (g P) (k P) := by
  unfold orientDet
  fun_prop

/-- The second part of Lemma 1: the pairs of slopes at `D` and `D'` of the points of a set with empty interior
form a set with empty interior. -/
theorem interior_slopes_eq_empty {A : Set Plane} (hA : interior A = ∅) {D E D' E' : Plane} (hD : D ≠ D') :
    interior {p : ℝ × ℝ | ∃ P ∈ A, orientDet D P E ≠ 0 ∧ orientDet D' P E' ≠ 0 ∧
      slopeAt D E P = p.1 ∧ slopeAt D' E' P = p.2} = ∅ := by
  set I := {p : ℝ × ℝ | ∃ P ∈ A, orientDet D P E ≠ 0 ∧ orientDet D' P E' ≠ 0 ∧
      slopeAt D E P = p.1 ∧ slopeAt D' E' P = p.2} with hI
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨P₀, hP₀A, h1, h2, h3, h4⟩ : p ∈ I := interior_subset hp
  have hc1 : Continuous fun P : Plane => orientDet D P E :=
    continuous_orientDet continuous_const continuous_id continuous_const
  have hc2 : Continuous fun P : Plane => orientDet D' P E' :=
    continuous_orientDet continuous_const continuous_id continuous_const
  have hs1 : ∀ P : Plane, orientDet D P E ≠ 0 → ContinuousAt (slopeAt D E) P := fun P hP => by
    unfold slopeAt
    exact ContinuousAt.div (by fun_prop) hc1.continuousAt hP
  have hs2 : ∀ P : Plane, orientDet D' P E' ≠ 0 → ContinuousAt (slopeAt D' E') P := fun P hP => by
    unfold slopeAt
    exact ContinuousAt.div (by fun_prop) hc2.continuousAt hP
  let G : Plane → Prop := fun P => orientDet D P E ≠ 0 ∧ orientDet D' P E' ≠ 0 ∧
    (slopeAt D E P, slopeAt D' E' P) ∈ interior I
  have hopen : ∀ P, G P → ∀ᶠ Q in nhds P, G Q := by
    rintro P ⟨g1, g2, g3⟩
    exact (hc1.continuousAt.eventually_ne g1).and ((hc2.continuousAt.eventually_ne g2).and
      (((hs1 P g1).prodMk (hs2 P g2)).eventually (isOpen_interior.mem_nhds g3)))
  have hG₀ : G P₀ := ⟨h1, h2, by rw [h3, h4]; exact hp⟩
  -- a nearby point off the line through the two centers
  obtain ⟨P₁, hG₁, hline⟩ : ∃ P, G P ∧ orientDet D D' P ≠ 0 := by
    by_cases h0 : orientDet D D' P₀ = 0
    · let γ : ℝ → Plane := fun t => (P₀.1 - t * (D'.2 - D.2), P₀.2 + t * (D'.1 - D.1))
      have hγ : Continuous γ := by fun_prop
      have hγ0 : γ 0 = P₀ := by simp [γ]
      have hev : ∀ᶠ t in nhds (0 : ℝ), G (γ t) := by
        have := hγ.continuousAt (x := 0)
        rw [ContinuousAt, hγ0] at this
        exact this.eventually (hopen P₀ hG₀)
      have hev' : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, G (γ t) ∧ t ≠ 0 :=
        (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      obtain ⟨t, ht, ht0⟩ := hev'.exists
      refine ⟨γ t, ht, ?_⟩
      have hval : orientDet D D' (γ t) = orientDet D D' P₀ + t * ((D'.1 - D.1) ^ 2 + (D'.2 - D.2) ^ 2) := by
        simp only [γ]; unfold orientDet; ring
      rw [hval, h0, zero_add]
      refine mul_ne_zero ht0 fun hs => hD ?_
      have e1 : D'.1 - D.1 = 0 := by nlinarith [sq_nonneg (D'.1 - D.1), sq_nonneg (D'.2 - D.2)]
      have e2 : D'.2 - D.2 = 0 := by nlinarith [sq_nonneg (D'.1 - D.1), sq_nonneg (D'.2 - D.2)]
      exact Prod.ext (by linarith) (by linarith)
    · exact ⟨P₀, hG₀, h0⟩
  have hcl : Continuous fun P : Plane => orientDet D D' P :=
    continuous_orientDet continuous_const continuous_const continuous_id
  have hmem : P₁ ∈ interior A := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hopen P₁ hG₁, hcl.continuousAt.eventually_ne hline] with P hP hPl
    obtain ⟨g1, g2, g3⟩ := hP
    obtain ⟨Q, hQA, q1, q2, q3, q4⟩ : (slopeAt D E P, slopeAt D' E' P) ∈ I := interior_subset g3
    have e1 := orientDet_eq_zero_of_slopeAt_eq g1 q1 q3.symm
    have e2 := orientDet_eq_zero_of_slopeAt_eq g2 q2 q4.symm
    have : P = Q := by
      unfold orientDet at e1 e2 hPl
      have k1 : (Q.1 - P.1) * ((D'.1 - D.1) * (P.2 - D.2) - (D'.2 - D.2) * (P.1 - D.1)) = 0 := by
        linear_combination (P.1 - D'.1) * e1 - (P.1 - D.1) * e2
      have k2 : (Q.2 - P.2) * ((D'.1 - D.1) * (P.2 - D.2) - (D'.2 - D.2) * (P.1 - D.1)) = 0 := by
        linear_combination (P.2 - D'.2) * e1 - (P.2 - D.2) * e2
      have l1 := (mul_eq_zero.1 k1).resolve_right hPl
      have l2 := (mul_eq_zero.1 k2).resolve_right hPl
      exact Prod.ext (by linarith) (by linarith)
    rwa [this]
  rw [hA] at hmem
  exact hmem

/-- The interior point that gives the reference direction at each of the three interior points. -/
def partner : Fin 3 → Fin 3 := ![1, 0, 1]

/-- The slope of `P` at the interior point number `D` for the three interior points `c`. -/
def centerSlope (c : Fin 3 → Plane) (D : Fin 3) (P : Plane) : ℝ := slopeAt (c D) (c (partner D)) P

/-- Lemmas 1 and 2 combined: for a family of plane sets with empty interior that is definable in an o-minimal
expansion of the ordered real field there is one finite list of definable families of nondecreasing functions that
serves every member of the family, all positions of three interior points and all finite sets of points with
increasing slopes at two of them. -/
theorem exists_slope_list {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    (hL : IsOMinimalRealFieldExpansion L) {m : ℕ} {T : Set (Fin m → ℝ)} {S : Set ((Fin m → ℝ) × Plane)}
    (hS : IsDefinableFamily L S) (hST : ∀ z ∈ S, z.1 ∈ T)
    (hint : ∀ a ∈ T, interior {p : Plane | (a, p) ∈ S} = ∅) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (h : ι → (κ → ℝ) → ℝ → ℝ),
      (∀ i θ, Monotone (h i θ)) ∧ (∀ i, DefFun L fun v : Option κ → ℝ => h i (v ∘ some) (v none)) ∧
      ∀ (c : Fin 3 → Plane) (a : Fin m → ℝ) (D D' : Fin 3), c D ≠ c D' →
      ∀ (V : Type) (F : Finset V) (P : V → Plane), (∀ i ∈ F, (a, P i) ∈ S) →
        (∀ i ∈ F, orientDet (c D) (P i) (c (partner D)) ≠ 0) →
        (∀ i ∈ F, orientDet (c D') (P i) (c (partner D')) ≠ 0) →
        (∀ i ∈ F, ∀ j ∈ F, i ≠ j →
          (centerSlope c D (P i) < centerSlope c D (P j) ∧ centerSlope c D' (P i) < centerSlope c D' (P j)) ∨
          (centerSlope c D (P j) < centerSlope c D (P i) ∧ centerSlope c D' (P j) < centerSlope c D' (P i))) →
        ∃ θ, ∀ i ∈ F, ∃ k, h k θ (centerSlope c D (P i)) = centerSlope c D' (P i) := by
  classical
  let α := Fin m ⊕ Fin 3 × Bool
  let par : (α → ℝ) → Fin m → ℝ := fun b i => b (Sum.inl i)
  let cen : (α → ℝ) → Fin 3 → Plane := fun b D => (b (Sum.inr (D, false)), b (Sum.inr (D, true)))
  let E : Fin 3 × Fin 3 → (α → ℝ) → ℝ → ℝ → Prop := fun q b x y =>
    cen b q.1 ≠ cen b q.2 ∧ ∃ P ∈ {P : Plane | (par b, P) ∈ S}, orientDet (cen b q.1) P (cen b (partner q.1)) ≠ 0 ∧
      orientDet (cen b q.2) P (cen b (partner q.2)) ≠ 0 ∧
      slopeAt (cen b q.1) (cen b (partner q.1)) P = x ∧ slopeAt (cen b q.2) (cen b (partner q.2)) P = y
  have hSint : ∀ a, interior {p : Plane | (a, p) ∈ S} = ∅ := fun a => by
    by_cases ha : a ∈ T
    · exact hint a ha
    · have : {p : Plane | (a, p) ∈ S} = ∅ := eq_empty_of_forall_notMem fun p hp => ha (hST _ hp)
      rw [this, interior_empty]
  have hEint : ∀ q b, interior {p : ℝ × ℝ | E q b p.1 p.2} = ∅ := fun q b => by
    by_cases hc : cen b q.1 = cen b q.2
    · have : {p : ℝ × ℝ | E q b p.1 p.2} = ∅ := eq_empty_of_forall_notMem fun p hp => hp.1 hc
      rw [this, interior_empty]
    · refine subset_eq_empty (interior_mono fun p hp => hp.2) (interior_slopes_eq_empty (hSint (par b)) hc)
  have hEdef : ∀ q, Def L fun v : Option (Option α) → ℝ =>
      E q (fun a => v (some (some a))) (v (some none)) (v none) := by
    intro q
    let β := Option (Option (Option (Option α)))
    let lift : (β → ℝ) → α → ℝ := fun v a => v (some (some (some (some a))))
    have hvar : ∀ a : α, DefFun L fun v : β → ℝ => lift v a := fun a => .var _
    have hdet : ∀ D, DefFun L fun v : β → ℝ =>
        orientDet (cen (lift v) D) (v (some none), v none) (cen (lift v) (partner D)) := by
      intro D
      unfold orientDet
      exact hL.sub (hL.mul (hL.sub (.var _) (hvar _)) (hL.sub (hvar _) (hvar _)))
        (hL.mul (hL.sub (.var _) (hvar _)) (hL.sub (hvar _) (hvar _)))
    have hdot : ∀ D, DefFun L fun v : β → ℝ =>
        ((v (some none) - (cen (lift v) D).1) * ((cen (lift v) (partner D)).1 - (cen (lift v) D).1) +
          (v none - (cen (lift v) D).2) * ((cen (lift v) (partner D)).2 - (cen (lift v) D).2)) := by
      intro D
      exact hL.add (hL.mul (hL.sub (.var _) (hvar _)) (hL.sub (hvar _) (hvar _)))
        (hL.mul (hL.sub (.var _) (hvar _)) (hL.sub (hvar _) (hvar _)))
    have hSd : Def L fun v : β → ℝ => (par (lift v), ((v (some none), v none) : Plane)) ∈ S := by
      have h0 : Def L fun x : Fin m ⊕ Fin 2 → ℝ =>
          ((fun i => x (Sum.inl i)), ((x (Sum.inr 0), x (Sum.inr 1)) : Plane)) ∈ S := hS
      exact Def.preimage (α := β) h0 (Sum.elim (fun i => some (some (some (some (Sum.inl i)))))
        ![some none, none])
    have hne : Def L fun v : Option (Option α) → ℝ =>
        cen (fun a => v (some (some a))) q.1 ≠ cen (fun a => v (some (some a))) q.2 := by
      refine (((DefFun.eq (.var (some (some (Sum.inr (q.1, false))))) (.var (some (some (Sum.inr (q.2, false)))))).and
        (DefFun.eq (.var (some (some (Sum.inr (q.1, true)))))
          (.var (some (some (Sum.inr (q.2, true))))))).not).congr fun v => ?_
      simp [cen, Prod.ext_iff]
    refine hne.and ?_
    let Body : (α → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop := fun b x y s t =>
      (par b, ((s, t) : Plane)) ∈ S ∧ orientDet (cen b q.1) (s, t) (cen b (partner q.1)) ≠ 0 ∧
        orientDet (cen b q.2) (s, t) (cen b (partner q.2)) ≠ 0 ∧
        ((s - (cen b q.1).1) * ((cen b (partner q.1)).1 - (cen b q.1).1) +
          (t - (cen b q.1).2) * ((cen b (partner q.1)).2 - (cen b q.1).2)) =
          x * orientDet (cen b q.1) (s, t) (cen b (partner q.1)) ∧
        ((s - (cen b q.2).1) * ((cen b (partner q.2)).1 - (cen b q.2).1) +
          (t - (cen b q.2).2) * ((cen b (partner q.2)).2 - (cen b q.2).2)) =
          y * orientDet (cen b q.2) (s, t) (cen b (partner q.2))
    have hBody : Def L fun v : β → ℝ =>
        Body (lift v) (v (some (some (some none)))) (v (some (some none))) (v (some none)) (v none) :=
      hSd.and ((DefFun.eq (hdet q.1) (.const 0)).not.and ((DefFun.eq (hdet q.2) (.const 0)).not.and
        ((DefFun.eq (hdot q.1) (hL.mul (.var (some (some (some none)))) (hdet q.1))).and
          (DefFun.eq (hdot q.2) (hL.mul (.var (some (some none))) (hdet q.2))))))
    refine (Def.ex (p := fun (v : Option (Option α) → ℝ) s =>
        ∃ t, Body (fun a => v (some (some a))) (v (some none)) (v none) s t)
      (Def.ex (p := fun (w : Option (Option (Option α)) → ℝ) t =>
        Body (fun a => w (some (some (some a)))) (w (some (some none))) (w (some none)) (w none) t)
        hBody)).congr fun v => ?_
    constructor
    · rintro ⟨s, t, h1, h2, h3, h4, h5⟩
      exact ⟨(s, t), h1, h2, h3, (div_eq_iff h2).2 h4, (div_eq_iff h3).2 h5⟩
    · rintro ⟨⟨s, t⟩, h1, h2, h3, h4, h5⟩
      exact ⟨s, t, h1, h2, h3, (div_eq_iff h2).1 h4, (div_eq_iff h3).1 h5⟩
  obtain ⟨ι, κ, hι, hκ, h, hm, hd, hs⟩ := HasMonotoneList.of_cover (E := fun b x y => ∃ q, E q b x y)
    (fun q => hL.hasMonotoneList (hEdef q) (hEint q)) fun b x y h => h
  refine ⟨ι, κ, hι, hκ, h, hm, hd, fun c a D D' hDD' V F P hPS hP1 hP2 hinc => ?_⟩
  let b : α → ℝ := Sum.elim a fun q => if q.2 then (c q.1).2 else (c q.1).1
  have hcen : cen b = c := by funext D; simp [cen, b]
  obtain ⟨θ, hθ⟩ := hs b (F.image fun i => (centerSlope c D (P i), centerSlope c D' (P i))) (by
    intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    exact hinc i hi j hj fun hij => hpq (by rw [hij])) (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨(D, D'), ?_⟩
    simp only [E, hcen]
    exact ⟨hDD', P i, hPS i hi, hP1 i hi, hP2 i hi, rfl, rfl⟩)
  exact ⟨θ, fun i hi => hθ _ (Finset.mem_image_of_mem _ hi)⟩

end NoUniformDegreeBoundCurvesThroughExtremePoints
