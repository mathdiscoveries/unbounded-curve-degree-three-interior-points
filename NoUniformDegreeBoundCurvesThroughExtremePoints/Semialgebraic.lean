/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.Defs
public import NoUniformDegreeBoundCurvesThroughExtremePoints.RealElimination.PolynomialCoordinateProjection
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The semialgebraic sets form an o-minimal expansion of the ordered real field

The language has one relation symbol for every semialgebraic subset of `ℝ^n`, for each `n`, and no function
symbols. By the Tarski-Seidenberg theorem every set that is definable in it with real parameters is
semialgebraic, and a semialgebraic set of real numbers is a union of finitely many intervals and points.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open SPLP.RealElimination FirstOrder

/-- The finite Boolean combinations of polynomial sign conditions, as the interface of the copied proof of the
Tarski-Seidenberg theorem expects them. -/
def signDomain (ι : Type) : PolynomialSignDomain ι where
  holds := HasSignRepresentation
  univ := ⟨Empty, inferInstance, fun e => e.elim, fun _ => True, fun _ => by simp⟩
  inter := HasSignRepresentation.inter
  compl := HasSignRepresentation.compl
  zero := HasSignRepresentation.zero
  positive := HasSignRepresentation.positive

theorem HasSignRepresentation.preimage {ι κ : Type} {S : Set (κ → ℝ)} (hS : HasSignRepresentation S)
    (p : κ → MvPolynomial ι ℝ) :
    HasSignRepresentation {x : ι → ℝ | (fun j => MvPolynomial.eval x (p j)) ∈ S} := by
  obtain ⟨τ, hτ, q, Φ, h⟩ := hS
  refine ⟨τ, hτ, fun t => MvPolynomial.bind₁ p (q t), Φ, fun x => ?_⟩
  have e : ∀ t, MvPolynomial.eval x (MvPolynomial.bind₁ p (q t)) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (p j)) (q t) := by
    intro t
    exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) x p (q t)
  simp only [e]
  exact h _

theorem HasSignRepresentation.reindex {ι κ : Type} {S : Set (κ → ℝ)} (hS : HasSignRepresentation S)
    (f : κ → ι) : HasSignRepresentation {x : ι → ℝ | (fun j => x (f j)) ∈ S} := by
  simpa using HasSignRepresentation.preimage hS (fun j => MvPolynomial.X (f j))

/-- Projection along one bound variable, for the shape of the variables in Mathlib's formulas. -/
theorem HasSignRepresentation.exists_snoc {α : Type} [Finite α] {n : ℕ} {S : Set (α ⊕ Fin (n + 1) → ℝ)}
    (hS : HasSignRepresentation S) :
    HasSignRepresentation {x : α ⊕ Fin n → ℝ |
      ∃ t : ℝ, Sum.elim (fun a => x (Sum.inl a)) (Fin.snoc (fun i => x (Sum.inr i)) t) ∈ S} := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (α ⊕ Fin n)
  let f : α ⊕ Fin (n + 1) → Fin (k + 1) :=
    Sum.elim (fun a => (e (Sum.inl a)).castSucc)
      (Fin.snoc (α := fun _ => Fin (k + 1)) (fun i => (e (Sum.inr i)).castSucc) (Fin.last k))
  have h1 : HasSignRepresentation ((fun (z : Fin (k + 1) → ℝ) (i : Fin k) => z i.castSucc) ''
      {z : Fin (k + 1) → ℝ | (fun j => z (f j)) ∈ S}) :=
    signRepresentation_project (signDomain (Fin k)) (HasSignRepresentation.reindex hS f)
  have h := HasSignRepresentation.reindex h1 e.symm
  convert h using 1
  ext x
  have key : ∀ z : Fin (k + 1) → ℝ, (∀ s, z (e s).castSucc = x s) →
      (fun j => z (f j)) =
        Sum.elim (fun a => x (Sum.inl a)) (Fin.snoc (fun i => x (Sum.inr i)) (z (Fin.last k))) := by
    intro z hz
    funext j
    rcases j with a | i
    · exact hz _
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [f]
      · simp [f, hz]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Fin.snoc (fun i => x (e.symm i)) t, ?_, ?_⟩
    · change (fun j => _) ∈ S
      rw [key _ (fun s => by simp), Fin.snoc_last]
      exact ht
    · funext i
      simp
  · rintro ⟨z, hz, hzx⟩
    refine ⟨z (Fin.last k), ?_⟩
    have hz' : (fun j => z (f j)) ∈ S := hz
    rwa [key z (fun s => by simpa using congrFun hzx (e s))] at hz'

/-! ## The language -/

/-- The language with a relation symbol for every semialgebraic set, in any universes. -/
def semialgebraicLanguage.{u, v} : FirstOrder.Language.{u, v} where
  Functions := fun _ => PEmpty.{u + 1}
  Relations := fun n => ULift.{v} {s : Set (Fin n → ℝ) // HasSignRepresentation s}

/-- Every relation symbol is read as its own set. -/
instance semialgebraicStructure.{u, v} : semialgebraicLanguage.{u, v}.Structure ℝ where
  funMap := fun f _ => PEmpty.elim f
  RelMap := fun r x => x ∈ r.down.1

universe u v

theorem definable_of_hasSignRepresentation {α : Type} [Finite α] {s : Set (α → ℝ)}
    (hs : HasSignRepresentation s) :
    (Set.univ : Set ℝ).Definable semialgebraicLanguage.{u, v} s := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h0 : (∅ : Set ℝ).Definable semialgebraicLanguage.{u, v}
      {x : Fin n → ℝ | (fun a => x (e a)) ∈ s} := by
    rw [Set.empty_definable_iff]
    let r : semialgebraicLanguage.{u, v}.Relations n :=
      ⟨⟨_, HasSignRepresentation.reindex hs e⟩⟩
    refine ⟨r.formula (fun i => Language.Term.var i), ?_⟩
    ext x
    exact Iff.rfl
  have h1 := (h0.mono (Set.empty_subset Set.univ)).preimage_comp e.symm
  convert h1 using 1
  ext x
  simp [Function.comp_def]

/-- A term without function symbols other than the parameters is a variable or a constant. -/
theorem term_realize_polynomial {ι : Type}
    (t : (semialgebraicLanguage.{u, v}[[(Set.univ : Set ℝ)]]).Term ι) :
    ∃ p : MvPolynomial ι ℝ, ∀ x : ι → ℝ, t.realize x = MvPolynomial.eval x p := by
  induction t with
  | var i => exact ⟨MvPolynomial.X i, fun x => by simp⟩
  | @func l f ts _ =>
    rcases f with f | f
    · exact PEmpty.elim f
    · cases l with
      | zero =>
        refine ⟨MvPolynomial.C (Language.Structure.funMap (M := ℝ)
          (L := semialgebraicLanguage.{u, v}[[(Set.univ : Set ℝ)]]) (Sum.inr f) Fin.elim0), fun x => ?_⟩
        refine Eq.trans ?_ (MvPolynomial.eval_C _).symm
        exact congrArg (Language.Structure.funMap (M := ℝ)
          (L := semialgebraicLanguage.{u, v}[[(Set.univ : Set ℝ)]]) (Sum.inr f)) (Subsingleton.elim _ _)
      | succ l =>
        cases l with
        | zero => exact PEmpty.elim f
        | succ l => exact PEmpty.elim f

theorem boundedFormula_hasSignRepresentation {α : Type} [Finite α] {n : ℕ}
    (φ : (semialgebraicLanguage.{u, v}[[(Set.univ : Set ℝ)]]).BoundedFormula α n) :
    HasSignRepresentation {x : α ⊕ Fin n → ℝ |
      φ.Realize (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i))} := by
  have elim_eq : ∀ {n : ℕ} (x : α ⊕ Fin n → ℝ),
      Sum.elim (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i)) = x := by
    intro n x; funext j; rcases j with a | i <;> rfl
  induction φ with
  | falsum =>
    exact (signDomain _).empty
  | equal t₁ t₂ =>
    obtain ⟨p, hp⟩ := term_realize_polynomial t₁
    obtain ⟨q, hq⟩ := term_realize_polynomial t₂
    convert HasSignRepresentation.zero (p - q) using 1
    ext x
    simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize, elim_eq, hp, hq, map_sub, sub_eq_zero]
  | @rel n l R ts =>
    rcases R with r | r
    · choose p hp using fun i => term_realize_polynomial (ts i)
      convert HasSignRepresentation.preimage r.down.2 p using 1
      ext x
      simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize, elim_eq, hp]
      rfl
    · exact Empty.elim r
  | imp φ ψ hφ hψ =>
    convert (hφ.compl).union hψ using 1
    ext x
    simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize, Set.mem_union, Set.mem_compl_iff,
      imp_iff_not_or]
  | all φ hφ =>
    convert (HasSignRepresentation.exists_snoc hφ.compl).compl using 1
    ext x
    simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize, Set.mem_compl_iff, not_exists, not_not,
      Sum.elim_inl, Sum.elim_inr]

theorem hasSignRepresentation_of_definable {α : Type} [Finite α] {s : Set (α → ℝ)}
    (hs : (Set.univ : Set ℝ).Definable semialgebraicLanguage.{u, v} s) : HasSignRepresentation s := by
  obtain ⟨φ, rfl⟩ := hs
  have h := HasSignRepresentation.reindex (boundedFormula_hasSignRepresentation φ)
    (Sum.elim id Fin.elim0 : α ⊕ Fin 0 → α)
  convert h using 1
  ext x
  change φ.Realize x ↔ _
  rw [Language.Formula.Realize]
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, id_eq]
  rw [iff_iff_eq]
  congr 1
  exact Subsingleton.elim _ _

/-! ## Semialgebraic sets of real numbers -/

/-- Between consecutive zeros of the polynomials in its description, a semialgebraic set of real numbers
contains all points or none. -/
theorem isFiniteUnionOfIntervals_of_hasSignRepresentation {S : Set (Fin 1 → ℝ)}
    (hS : HasSignRepresentation S) : IsFiniteUnionOfIntervals {t : ℝ | (fun _ => t) ∈ S} := by
  classical
  obtain ⟨κ, hκ, p, Φ, h⟩ := hS
  let q : κ → Polynomial ℝ := fun i => MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (p i)
  have hq : ∀ i t, (q i).eval t = MvPolynomial.eval (fun _ => t) (p i) := by
    intro i t
    have := MvPolynomial.hom_eval₂ (p i) Polynomial.C (Polynomial.evalRingHom t) (fun _ : Fin 1 => Polynomial.X)
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at this
    refine this.trans ?_
    have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
    rw [hc]
    rfl
  let F := familyProduct q
  have hF : F ≠ 0 := familyProduct_ne_zero q
  let Z : Finset ℝ := F.roots.toFinset
  have hZ : ∀ t, t ∉ Z → F.eval t ≠ 0 := by
    intro t ht h0
    exact ht (by simp only [Z, Multiset.mem_toFinset]; exact (Polynomial.mem_roots hF).2 h0)
  let s : Set ℝ := {t : ℝ | (fun _ => t) ∈ S}
  let I : Finset ℝ → Set ℝ := fun A => {t | t ∉ Z ∧ Z.filter (· < t) = A}
  have hI : ∀ A, (I A).OrdConnected := by
    intro A
    rw [Set.ordConnected_def]
    rintro a ⟨haZ, haA⟩ b ⟨hbZ, hbA⟩ c ⟨hac, hcb⟩
    have hcA : Z.filter (· < c) = A := by
      apply le_antisymm
      · rw [← hbA]
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans_le hcb⟩
      · rw [← haA]
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans_le hac⟩
    refine ⟨fun hc => ?_, hcA⟩
    have hca : c ≠ b := fun e => hbZ (e ▸ hc)
    have : c ∈ Z.filter (· < b) := Finset.mem_filter.2 ⟨hc, lt_of_le_of_ne hcb hca⟩
    rw [hbA, ← hcA, Finset.mem_filter] at this
    exact lt_irrefl _ this.2
  have hconst : ∀ A, ∀ a ∈ I A, ∀ b ∈ I A, a ∈ s → b ∈ s := by
    intro A a ha b hb has
    have e := family_signs_constant_on (hI A).isPreconnected q (fun t ht => hZ t ht.1) ha hb
    have h1 := (h _).1 has
    refine (h _).2 ?_
    have e' : (fun i => SignType.sign (MvPolynomial.eval (fun _ => b) (p i))) =
        fun i => SignType.sign (MvPolynomial.eval (fun _ => a) (p i)) := by
      funext i
      rw [← hq, ← hq]
      exact (e i).symm
    rw [e']
    exact h1
  refine ⟨(fun z => {z}) '' {z | z ∈ Z ∧ z ∈ s} ∪ I '' {A | A ∈ Z.powerset ∧ I A ⊆ s}, ?_, ?_, ?_⟩
  · exact ((Z.finite_toSet.subset fun z hz => hz.1).image _).union
      ((Z.powerset.finite_toSet.subset fun A hA => hA.1).image _)
  · rintro _ (⟨z, -, rfl⟩ | ⟨A, -, rfl⟩)
    · exact Set.ordConnected_singleton
    · exact hI A
  · ext t
    constructor
    · intro ht
      by_cases htZ : t ∈ Z
      · exact ⟨{t}, Or.inl ⟨t, ⟨htZ, ht⟩, rfl⟩, rfl⟩
      · refine ⟨I (Z.filter (· < t)), Or.inr ⟨_, ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩, rfl⟩,
          htZ, rfl⟩
        exact fun b hb => hconst _ t ⟨htZ, rfl⟩ b hb ht
    · rintro ⟨_, ⟨z, hz, rfl⟩ | ⟨A, hA, rfl⟩, ht⟩
      · rw [Set.mem_singleton_iff.1 ht]; exact hz.2
      · exact hA.2 ht

theorem semialgebraic_isOMinimal : IsOMinimalRealFieldExpansion semialgebraicLanguage.{u, v} where
  definable_add := definable_of_hasSignRepresentation (by
    convert HasSignRepresentation.zero
      (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) using 1
    ext x
    simp [sub_eq_zero])
  definable_mul := definable_of_hasSignRepresentation (by
    convert HasSignRepresentation.zero
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) using 1
    ext x
    simp [sub_eq_zero])
  definable_lt := definable_of_hasSignRepresentation (by
    convert HasSignRepresentation.positive
      (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) using 1
    ext x
    simp)
  ominimal := fun s hs =>
    isFiniteUnionOfIntervals_of_hasSignRepresentation (hasSignRepresentation_of_definable hs)

end NoUniformDegreeBoundCurvesThroughExtremePoints
