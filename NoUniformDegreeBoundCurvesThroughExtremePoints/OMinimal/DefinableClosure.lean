/-
Copyright the authors of the file named below, and (c) 2026 Tyler B. Hughes for the changes.
Released under Apache 2.0 license as described in the file LICENSE.

Copied from https://github.com/google-deepmind/formal-papers, commit
829bf655c57354b315b04986a4be2a6d4e7388a4, file PaperLib/ModelTheory/Stability/DefinableClosure.lean
(Apache License 2.0).
Notice of modifications: changed imports, module header and proof steps for Lean and Mathlib v4.35.0, and
unused parts left out.
-/
module

public import Mathlib.Order.Closure
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Definable closure

The closure operator that sends a set of parameters to the set of all elements definable from it.
-/

@[expose] public section

open Set FirstOrder

namespace FirstOrder.Language

/-! ### 1. Pigeonhole Fiber-Cardinality Formulas and Tuple Definability Helpers -/

section FiberAndDefinability

/- Explicit universe variables parameterize symbol and carrier universes independently. -/
universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma definable_pi_of_finite {α : Type*} [Finite α] {A : Set M} {D : α → Set M}
    (hD : ∀ i, A.Definable₁ L (D i)) : A.Definable L {v : α → M | ∀ i, v i ∈ D i} := by
  have hcoord : ∀ i : α, A.Definable L {v : α → M | v i ∈ D i} := fun i ↦ by
    simpa [Set.Definable₁] using (hD i).preimage_comp (fun _ : Fin 1 ↦ i)
  convert Set.definable_iInter_of_finite hcoord using 1; ext v; simp

private lemma definable_realize_swap {α β : Type*} (A : Set M) (φ : L.Formula (β ⊕ α)) :
    A.Definable L {w : α ⊕ β → M | φ.Realize (Sum.elim (w ∘ Sum.inr) (w ∘ Sum.inl))} := by
  refine (Set.empty_definable_iff.mpr ⟨φ.relabel Sum.swap, Set.ext fun w ↦ ?_⟩).mono
    (empty_subset A)
  simp only [Set.mem_ofPred, Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ by cases x <;> rfl))

private lemma definable_of_forall_singleton_definable {α : Type*} {A B : Set M} (hBfin : B.Finite)
    (hB : ∀ b ∈ B, A.Definable₁ L ({b} : Set M)) {S : Set (α → M)} (hS : B.Definable L S) :
    A.Definable L S := by
  have : Finite B := hBfin.to_subtype
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hS
  have hU := definable_pi_of_finite fun b : B ↦ hB b.val b.property
  convert Set.Definable.exists_of_finite
    ((hU.preimage_comp Sum.inr).inter (definable_realize_swap A φ)) using 1
  ext v; simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Set.mem_singleton_iff, ← funext_iff]
  exact ⟨fun hv ↦ ⟨(↑), rfl, hv⟩, fun ⟨_, h, hv⟩ ↦ h ▸ hv⟩

end FiberAndDefinability

/-! ### 2. Definable and Algebraic Closure Operators and Elementary Invariance -/

section ClosureOperators

/- Explicit universe variables parameterize symbol and carrier universes independently. -/
universe u v w w'

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- Model-theoretic definable closure `L.dcl M : ClosureOperator (Set M)`, sending `A ⊆ M` to
`{x : M | A.Definable₁ L {x}}`. -/
def dcl : ClosureOperator (Set M) :=
  ClosureOperator.mk' (fun A ↦ {x : M | A.Definable₁ L {x}})
    (fun _ _ hAB _ hx ↦ Set.Definable.mono hx hAB)
    (fun _ _ hx ↦ Set.Definable.singleton_of_mem L hx)
    (fun _ _ hx ↦ by
      obtain ⟨B, hB, hxB⟩ := Set.definable_iff_finitely_definable.mp hx
      exact definable_of_forall_singleton_definable B.finite_toSet (fun _ hb ↦ hB hb) hxB)

variable {L M}

/-- Membership `x ∈ L.dcl M A` holds if and only if `{x}` is `A`-definable in `M`. -/
@[simp, grind =] theorem mem_dcl_iff {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔ A.Definable₁ L {x} := Iff.rfl

end ClosureOperators

end FirstOrder.Language
