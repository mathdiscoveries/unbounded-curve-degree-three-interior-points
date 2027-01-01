/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Defs
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Semialgebraic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.MetricSpace.Perfect

/-!
# Plane algebraic curves of bounded degree as one definable family

The zero sets of all nonzero polynomials of degree at most `d` in two variables form one semialgebraic family,
with the vectors of coefficients as parameters. The zero set of a nonzero polynomial has empty interior.
-/

@[expose] public section

noncomputable section

universe u v

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open MvPolynomial Set SPLP.RealElimination

/-- The zero set of a nonzero polynomial has empty interior in the plane. -/
theorem interior_zeroSet {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) : interior (zeroSet f) = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  have hinf : ∀ i : Fin 2, ((![u, v] : Fin 2 → Set ℝ) i).Infinite := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show u.Infinite
      exact infinite_of_mem_nhds p.1 hu
    · show v.Infinite
      exact infinite_of_mem_nhds p.2 hv
  apply hf
  refine MvPolynomial.funext_set (![u, v] : Fin 2 → Set ℝ) hinf fun x hx => ?_
  have h0 : x 0 ∈ u := hx 0 (mem_univ _)
  have h1 : x 1 ∈ v := hx 1 (mem_univ _)
  have h4 : ((x 0, x 1) : Plane) ∈ zeroSet f := huv (mk_mem_prod h0 h1)
  have h2 : MvPolynomial.eval ![x 0, x 1] f = 0 := h4
  have h3 : ![x 0, x 1] = x := by
    funext i
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [h3] at h2
  rw [h2, map_zero]

/-- The zero sets of the nonzero polynomials of degree at most `d` are members of one definable family of sets
with empty interior, in the language of all semialgebraic sets. -/
theorem exists_curve_family (d : ℕ) :
    ∃ (m : ℕ) (T : Set (Fin m → ℝ)) (S : Set ((Fin m → ℝ) × Plane)),
      IsDefinableFamily semialgebraicLanguage.{u, v} S ∧ (∀ z ∈ S, z.1 ∈ T) ∧
      (∀ a ∈ T, interior {p : Plane | (a, p) ∈ S} = ∅) ∧
      ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ d →
        ∃ a ∈ T, ∀ p : Plane, (a, p) ∈ S ↔ p ∈ zeroSet f := by
  classical
  have hfin : {e : Fin 2 →₀ ℕ | e.degree ≤ d}.Finite := Finsupp.finite_of_degree_le d
  let F := hfin.toFinset
  let e : Fin F.card ≃ F := F.equivFin.symm
  let poly : (Fin F.card → ℝ) → MvPolynomial (Fin 2) ℝ := fun a => ∑ i, monomial (e i : Fin 2 →₀ ℕ) (a i)
  have hcoeff : ∀ a i, (poly a).coeff (e i : Fin 2 →₀ ℕ) = a i := by
    intro a i
    simp only [poly, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right]
      exact fun h => hj (e.injective (Subtype.ext h))
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : ∀ f : MvPolynomial (Fin 2) ℝ, f.totalDegree ≤ d →
      poly (fun i => f.coeff (e i : Fin 2 →₀ ℕ)) = f := by
    intro f hf
    ext n
    by_cases hn : n ∈ F
    · have := hcoeff (fun i => f.coeff (e i : Fin 2 →₀ ℕ)) (e.symm ⟨n, hn⟩)
      simpa using this
    · have h1 : f.coeff n = 0 := by
        by_contra h
        refine hn (hfin.mem_toFinset.2 ?_)
        have h2 := le_totalDegree (mem_support_iff.2 h)
        show n.degree ≤ d
        exact (le_of_eq (Finsupp.degree_apply n)).trans (h2.trans hf)
      rw [h1]
      simp only [poly, coeff_sum, coeff_monomial]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hn ?_
      rw [← h]; exact (e i).2
  let T : Set (Fin F.card → ℝ) := {a | ∑ i, a i ^ 2 ≠ 0}
  have hT : ∀ a : Fin F.card → ℝ, poly a ≠ 0 ↔ a ∈ T := by
    intro a
    have h1 : ∑ i, a i ^ 2 = 0 ↔ ∀ i, a i = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
      simp
    show _ ↔ ¬ _
    rw [h1, not_iff_not]
    constructor
    · intro h i; rw [← hcoeff a i, h]; rfl
    · intro h
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h i, monomial_zero]
  refine ⟨F.card, T, {z | z.1 ∈ T ∧ z.2 ∈ zeroSet (poly z.1)}, ?_, fun z hz => hz.1, fun a ha => ?_,
    fun f hf hd => ⟨fun i => f.coeff (e i : Fin 2 →₀ ℕ), ?_, fun p => ?_⟩⟩
  · refine definable_of_hasSignRepresentation ?_
    let g₁ : MvPolynomial (Fin F.card ⊕ Fin 2) ℝ := ∑ i, X (Sum.inl i) ^ 2
    let g₂ : MvPolynomial (Fin F.card ⊕ Fin 2) ℝ :=
      ∑ i, X (Sum.inl i) * (X (Sum.inr 0) ^ (e i : Fin 2 →₀ ℕ) 0 * X (Sum.inr 1) ^ (e i : Fin 2 →₀ ℕ) 1)
    convert ((HasSignRepresentation.zero g₁).compl).inter (HasSignRepresentation.zero g₂) using 1
    ext x
    have h1 : MvPolynomial.eval x g₁ = ∑ i, x (Sum.inl i) ^ 2 := by simp [g₁]
    have h2 : MvPolynomial.eval x g₂ =
        MvPolynomial.eval ![x (Sum.inr 0), x (Sum.inr 1)] (poly fun i => x (Sum.inl i)) := by
      simp only [g₂, poly, map_sum, map_mul, map_pow, eval_X, eval_monomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rfl
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, h1, h2]
    rfl
  · have h : {p : Plane | (a, p) ∈ {z : (Fin F.card → ℝ) × Plane | z.1 ∈ T ∧ z.2 ∈ zeroSet (poly z.1)}} =
        zeroSet (poly a) := by
      ext p; exact and_iff_right ha
    rw [h]
    exact interior_zeroSet ((hT a).2 ha)
  · rw [← hT, hsurj f hd]; exact hf
  · show _ ∧ _ ↔ _
    dsimp only
    rw [hsurj f hd, and_iff_right]
    rw [← hT, hsurj f hd]; exact hf

end NoUniformDegreeBoundCurvesThroughExtremePoints
