/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Hull
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Two small order types and polynomials of degree at most one

The triangle has three extreme labels and no interior label. The wheel is a triangle together with one point
inside it. They are used to test the definitions. The triangle also gives the lower bound `2 ≤ d_k`, which the
proof of `degreeBound_eq` uses.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

/-- The order type of a finite configuration of distinct points of which no three are collinear. -/
abbrev ofPoints {V : Type} [Finite V] (P : V → Plane) (hinj : Function.Injective P)
    (h : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k → orientDet (P i) (P j) (P k) ≠ 0) : SimpleOrderType where
  Label := V
  finite := inferInstance
  sign := fun i j k => SignType.sign (orientDet (P i) (P j) (P k))
  simple := fun i j k hij hik hjk => by rw [Ne, sign_eq_zero_iff]; exact h i j k hij hik hjk
  realizable := ⟨P, hinj, fun _ _ _ => rfl⟩

/-- Three points of the unit circle. -/
def trianglePoints : Fin 3 → Plane := ![(1, 0), (0, 1), (-1, 0)]

/-- The same three points and the point `(0, 1/2)` inside their triangle. -/
def wheelPoints : Fin 4 → Plane := ![(1, 0), (0, 1), (-1, 0), (0, 1 / 2)]

theorem trianglePoints_det (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orientDet (trianglePoints i) (trianglePoints j) (trianglePoints k) ≠ 0 := by
  revert hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [orientDet, trianglePoints]

theorem wheelPoints_det (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orientDet (wheelPoints i) (wheelPoints j) (wheelPoints k) ≠ 0 := by
  revert hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [orientDet, wheelPoints]

theorem trianglePoints_injective : Function.Injective trianglePoints := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [trianglePoints]

theorem wheelPoints_injective : Function.Injective wheelPoints := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [wheelPoints]

/-- The order type of three points. -/
abbrev triangle : SimpleOrderType := ofPoints trianglePoints trianglePoints_injective trianglePoints_det

/-- The order type of a triangle with one point inside it, the label `3`. -/
abbrev wheel : SimpleOrderType := ofPoints wheelPoints wheelPoints_injective wheelPoints_det

theorem triangle_realizes : Realizes triangle.sign trianglePoints :=
  ⟨trianglePoints_injective, fun _ _ _ => rfl⟩

theorem wheel_realizes : Realizes wheel.sign wheelPoints := ⟨wheelPoints_injective, fun _ _ _ => rfl⟩

theorem triangle_hull : triangle.hull = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro v
  rw [mem_hull_iff_not_insideTriangle]
  rintro ⟨i, j, k, hi, hj, hk, h, -, -, -⟩
  have hd : ∀ v i j k : Fin 3, i ≠ v → j ≠ v → k ≠ v → i = j ∨ i = k ∨ j = k := by decide
  have h' := (triangle_realizes.sign_eq_one i j k).1 h
  rcases hd v i j k hi hj hk with e | e | e
  all_goals
    subst e
    simp only [orientDet] at h'
    ring_nf at h'
    exact lt_irrefl _ h'

theorem triangle_interior : triangle.interiorLabels = ∅ := by
  rw [SimpleOrderType.interiorLabels, triangle_hull, Set.compl_univ]

theorem wheel_centre_inside : InsideTriangle wheel.sign (3 : Fin 4) := by
  refine ⟨(0 : Fin 4), (1 : Fin 4), (2 : Fin 4), by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
    rw [wheel_realizes.sign_eq_one] <;> norm_num [orientDet, wheelPoints]

theorem wheel_centre : (3 : Fin 4) ∉ wheel.hull := by
  rw [mem_hull_iff_not_insideTriangle, not_not]
  exact wheel_centre_inside

/-- The corner `(1, 0)` of the wheel maximizes `x + y / 4`, so it is not in a triangle of the others. -/
theorem wheel_corner : (0 : Fin 4) ∈ wheel.hull := by
  rw [mem_hull_iff wheel wheelPoints wheel_realizes, mem_extremePoints_iff wheelPoints_injective]
  intro h
  have hconv : Convex ℝ {p : Plane | p.1 ≤ 0} := convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear 0
  have := convexHull_min (s := wheelPoints '' {(0 : Fin 4)}ᶜ) ?_ hconv h
  · norm_num [wheelPoints] at this
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : w ≠ (0 : Fin 4) := hw
    revert hw'
    change Fin 4 at w
    fin_cases w <;> norm_num [wheelPoints]

theorem triangle_markedDisk : MarkedDisk triangle.markHull := by
  have h : ∀ v : Fin 3, ((trianglePoints v).1 - 0) ^ 2 + ((trianglePoints v).2 - 0) ^ 2 = 1 ^ 2 := by
    intro v
    fin_cases v <;> norm_num [trianglePoints]
  exact ⟨trianglePoints, triangle_realizes, (0, 0), 1, one_pos, fun v => (h v).le, fun v _ => h v⟩

/-- A marked label inside a triangle of marked labels cannot lie on the same circle. -/
theorem not_markedDisk_of_insideTriangle (Y : MarkedOrderType) (hY : Y.marks = Set.univ) {v : Y.Label}
    (hv : InsideTriangle Y.sign v) : ¬ MarkedDisk Y := by
  rintro ⟨P, hP, c, ρ, -, -, hc⟩
  obtain ⟨i, j, k, hi, hj, hk, h0, h1, h2, h3⟩ := hv
  rw [hP.sign_eq_one] at h0 h1 h2 h3
  have ci := hc i (hY ▸ Set.mem_univ _)
  have cj := hc j (hY ▸ Set.mem_univ _)
  have ck := hc k (hY ▸ Set.mem_univ _)
  have cv := hc v (hY ▸ Set.mem_univ _)
  have hs := orientDet_smul (P i) (P j) (P k) (P v)
  have ha := orientDet_add (P i) (P j) (P k) (P v)
  have e1 := congrArg Prod.fst hs
  have e2 := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  generalize orientDet (P v) (P j) (P k) = a at *
  generalize orientDet (P i) (P v) (P k) = b at *
  generalize orientDet (P i) (P j) (P v) = d at *
  generalize orientDet (P i) (P j) (P k) = D at *
  subst ha
  have key : a * (((P i).1 - (P v).1) ^ 2 + ((P i).2 - (P v).2) ^ 2) +
      b * (((P j).1 - (P v).1) ^ 2 + ((P j).2 - (P v).2) ^ 2) +
      d * (((P k).1 - (P v).1) ^ 2 + ((P k).2 - (P v).2) ^ 2) = 0 := by
    linear_combination a * ci + b * cj + d * ck - (a + b + d) * cv + (2 * c.1 - 2 * (P v).1) * e1 +
      (2 * c.2 - 2 * (P v).2) * e2
  have hzero : a * (((P i).1 - (P v).1) ^ 2 + ((P i).2 - (P v).2) ^ 2) = 0 := by
    have t1 : 0 ≤ a * (((P i).1 - (P v).1) ^ 2 + ((P i).2 - (P v).2) ^ 2) := by positivity
    have t2 : 0 ≤ b * (((P j).1 - (P v).1) ^ 2 + ((P j).2 - (P v).2) ^ 2) := by positivity
    have t3 : 0 ≤ d * (((P k).1 - (P v).1) ^ 2 + ((P k).2 - (P v).2) ^ 2) := by positivity
    linarith only [key, t1, t2, t3]
  have hq := (mul_eq_zero.1 hzero).resolve_left h1.ne'
  have x1 := sq_nonneg ((P i).1 - (P v).1)
  have x2 := sq_nonneg ((P i).2 - (P v).2)
  apply hi
  apply hP.1
  ext
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith only [hq, x1, x2]))
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith only [hq, x1, x2]))

/-- The wheel without its corner `0`, as a set of labels. -/
def withoutCorner : Set wheel.markHull.Label := {(0 : Fin 4)}ᶜ

theorem one_mem_withoutCorner : (1 : Fin 4) ∈ withoutCorner := by
  have : (1 : Fin 4) ≠ 0 := by decide
  exact this

theorem three_mem_withoutCorner : (3 : Fin 4) ∈ withoutCorner := by
  have : (3 : Fin 4) ≠ 0 := by decide
  exact this

theorem zero_notMem_withoutCorner : ¬ (0 : Fin 4) ∈ withoutCorner := fun h => h rfl

/-- The wheel with all four labels marked. -/
def wheelAllMarked : MarkedOrderType where
  Label := Fin 4
  finite := inferInstance
  sign := wheel.sign
  marks := Set.univ

/-! ## Polynomials of degree at most one -/

theorem eval_of_totalDegree_le_one {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ 1) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x f = f.coeff 0 + f.coeff (Finsupp.single 0 1) * x 0 +
      f.coeff (Finsupp.single 1 1) * x 1 := by
  classical
  have hsub : f.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
    intro s hs
    have h1 := (MvPolynomial.le_totalDegree hs).trans hf
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    have h2 : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left; ext t; fin_cases t <;> simp [a, b]
    · right; left; ext t; fin_cases t <;> simp [a, b]
    · right; right; ext t; fin_cases t <;> simp [a, b]
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; simpa using DFunLike.congr_fun h 0
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; simpa using DFunLike.congr_fun h 1
  have h12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; simpa using DFunLike.congr_fun h 0
  rw [MvPolynomial.eval_eq', Finset.sum_subset hsub (fun s _ hs => by
    rw [MvPolynomial.notMem_support_iff.1 hs, zero_mul])]
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
  simp [Fin.prod_univ_two]
  ring

theorem eq_zero_of_totalDegree_le_one {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ 1)
    (h0 : f.coeff 0 = 0) (h1 : f.coeff (Finsupp.single 0 1) = 0) (h2 : f.coeff (Finsupp.single 1 1) = 0) :
    f = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_of_totalDegree_le_one hf, h0, h1, h2]
  simp

/-- A polynomial of degree at most one that vanishes at three points in general position is zero. -/
theorem eq_zero_of_three_zeros {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ 1) {p q r : Plane}
    (hD : orientDet p q r ≠ 0) (hp : p ∈ zeroSet f) (hq : q ∈ zeroSet f) (hr : r ∈ zeroSet f) : f = 0 := by
  have ep : MvPolynomial.eval ![p.1, p.2] f = 0 := hp
  have eq : MvPolynomial.eval ![q.1, q.2] f = 0 := hq
  have er : MvPolynomial.eval ![r.1, r.2] f = 0 := hr
  rw [eval_of_totalDegree_le_one hf] at ep eq er
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ep eq er
  have h1 : f.coeff (Finsupp.single 0 1) = 0 := by
    apply (mul_eq_zero.1 (?_ : f.coeff (Finsupp.single 0 1) * orientDet p q r = 0)).resolve_right hD
    unfold orientDet
    linear_combination (r.2 - p.2) * (eq - ep) - (q.2 - p.2) * (er - ep)
  have h2 : f.coeff (Finsupp.single 1 1) = 0 := by
    apply (mul_eq_zero.1 (?_ : f.coeff (Finsupp.single 1 1) * orientDet p q r = 0)).resolve_right hD
    unfold orientDet
    linear_combination (q.1 - p.1) * (er - ep) - (r.1 - p.1) * (eq - ep)
  refine eq_zero_of_totalDegree_le_one hf ?_ h1 h2
  rw [h1, h2] at ep
  linarith

theorem triangle_not_markedDegree_one : ¬ MarkedDegree 1 triangle.markHull := by
  rintro ⟨P, hP, f, hf, hd, hz⟩
  have hm : ∀ v : Fin 3, P v ∈ zeroSet f := fun v => hz v (by
    change v ∈ triangle.hull
    rw [triangle_hull]
    exact Set.mem_univ v)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  exact hf (eq_zero_of_three_zeros hd
    (Realizes.det_ne_zero hP triangle.simple h01 h02 h12) (hm 0) (hm 1) (hm 2))

/-- For `p ≠ q`, the polynomial whose zero set is the line through `p` and `q`; for `p = q`, the zero
polynomial. -/
def lineThrough (p q : Plane) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (q.1 - p.1) * (MvPolynomial.X 1 - MvPolynomial.C p.2) -
    MvPolynomial.C (q.2 - p.2) * (MvPolynomial.X 0 - MvPolynomial.C p.1)

theorem eval_lineThrough (p q r : Plane) :
    MvPolynomial.eval ![r.1, r.2] (lineThrough p q) = orientDet p q r := by
  simp [lineThrough, orientDet]

theorem lineThrough_degree (p q : Plane) : (lineThrough p q).totalDegree ≤ 1 := by
  have h : ∀ (a b : ℝ) (i : Fin 2),
      (MvPolynomial.C a * (MvPolynomial.X i - MvPolynomial.C b) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    intro a b i
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    simp
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (h _ _ _) (h _ _ _))

theorem triangle_restrict_markedDegree_one (U : Set triangle.Label) (hU : U ≠ Set.univ) :
    MarkedDegree 1 (triangle.markHull.restrict U) := by
  obtain ⟨m, hm⟩ := (Set.ne_univ_iff_exists_notMem U).1 hU
  change Fin 3 at m
  obtain ⟨a, b, hab, ham, hbm, hall⟩ : ∃ a b : Fin 3, a ≠ b ∧ a ≠ m ∧ b ≠ m ∧ 
      ∀ w : Fin 3, w ≠ m → w = a ∨ w = b :=
    (by decide : ∀ m : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ m ∧ b ≠ m ∧ ∀ w : Fin 3, w ≠ m → w = a ∨ w = b) m
  refine ⟨fun v => trianglePoints v.1, ⟨fun v w h => Subtype.ext (trianglePoints_injective h),
    fun _ _ _ => rfl⟩, lineThrough (trianglePoints a) (trianglePoints b), ?_, lineThrough_degree _ _, ?_⟩
  · intro h
    have := eval_lineThrough (trianglePoints a) (trianglePoints b) (trianglePoints m)
    rw [h, map_zero] at this
    exact trianglePoints_det a b m hab ham hbm this.symm
  · rintro ⟨w, hw⟩ -
    change MvPolynomial.eval _ _ = 0
    rw [eval_lineThrough]
    change orientDet _ _ (trianglePoints w) = 0
    rcases hall w (fun h => hm (h ▸ hw)) with h | h <;> rw [h] <;> unfold orientDet <;> ring

theorem two_le_degreeBound (k : ℕ) : 2 ≤ degreeBound k := by
  apply le_sInf
  rintro _ ⟨d, rfl, hd⟩
  by_contra hlt
  have hd1 : d ≤ 1 := by
    have : (d : ℕ∞) < (2 : ℕ) := not_le.1 hlt
    have := Nat.cast_lt.1 this
    omega
  obtain ⟨P, hP, f, hf, hdeg, hz⟩ := hd triangle (by rw [triangle_interior, Set.ncard_empty]; exact Nat.zero_le _)
  exact triangle_not_markedDegree_one ⟨P, hP, f, hf, hdeg.trans hd1, hz⟩

end NoUniformDegreeBoundCurvesThroughExtremePoints
