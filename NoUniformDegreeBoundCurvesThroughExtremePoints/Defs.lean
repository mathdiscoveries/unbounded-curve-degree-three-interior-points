/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Sign.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Definitions

Order types of finite point configurations in the plane, their extreme and interior labels, marked
restrictions, the disk condition and the degree condition, minimal failures, the least sufficient degree, and
o-minimal expansions of the ordered real field. The text of the definitions is the same as in
`Challenge.lean`.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

/-! ## Order types -/

/-- The real plane, as pairs of coordinates. -/
abbrev Plane : Type := ℝ × ℝ

/-- The determinant `det (q - p, r - p)`, twice the oriented area of the triangle `p`, `q`, `r`. It is zero
exactly when the three points lie on a common line. -/
def orientDet (p q r : Plane) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- The points `P v` are a realization of the sign function `χ`: they are distinct, and for all labels `i`, `j`,
`k` the sign of `det (P j - P i, P k - P i)` is `χ i j k`. For repeated labels the determinant is zero, so
there the condition only says that `χ` is zero. -/
def Realizes {V : Type} (χ : V → V → V → SignType) (P : V → Plane) : Prop :=
  Function.Injective P ∧ ∀ i j k : V, SignType.sign (orientDet (P i) (P j) (P k)) = χ i j k

/-- A simple realizable planar order type on a finite set of labels: a sign for every ordered triple of labels,
nonzero for distinct labels, that comes from some configuration of distinct points in the plane. The nonzero
signs say that no three points of a realization are collinear. -/
structure SimpleOrderType where
  /-- The labels. -/
  Label : Type
  /-- There are finitely many labels. -/
  finite : Finite Label
  /-- The sign of the oriented area for every ordered triple of labels. -/
  sign : Label → Label → Label → SignType
  /-- No three points are collinear. -/
  simple : ∀ i j k : Label, i ≠ j → i ≠ k → j ≠ k → sign i j k ≠ 0
  /-- Some configuration in the plane has these signs. -/
  realizable : ∃ P : Label → Plane, Realizes sign P

/-- A finite set of labels with a sign for every ordered triple and a set of marked labels. Restrictions of an
order type are of this form: the marks are the surviving original extreme labels, which can be fewer than the
extreme labels of the restriction. -/
structure MarkedOrderType where
  /-- The labels. -/
  Label : Type
  /-- There are finitely many labels. -/
  finite : Finite Label
  /-- The sign of the oriented area for every ordered triple of labels. -/
  sign : Label → Label → Label → SignType
  /-- The marked labels. -/
  marks : Set Label

/-- The restriction to the labels in `U`, with the induced signs and with just the marks that lie in `U`. -/
def MarkedOrderType.restrict (Y : MarkedOrderType) (U : Set Y.Label) : MarkedOrderType where
  Label := U
  finite := @Subtype.finite Y.Label Y.finite (fun v => v ∈ U)
  sign := fun i j k => Y.sign i j k
  marks := {v | (v : Y.Label) ∈ Y.marks}

/-- The extreme labels of an order type: in every realization the point is a vertex of the convex hull of the
configuration. The theorem `mem_hull_iff` states that one realization decides this. -/
def SimpleOrderType.hull (X : SimpleOrderType) : Set X.Label :=
  {v | ∀ P : X.Label → Plane, Realizes X.sign P →
    P v ∈ (convexHull ℝ (Set.range P)).extremePoints ℝ}

/-- The interior labels: all labels that are not extreme. -/
def SimpleOrderType.interiorLabels (X : SimpleOrderType) : Set X.Label := (X.hull)ᶜ

/-- The order type with exactly its extreme labels marked. -/
def SimpleOrderType.markHull (X : SimpleOrderType) : MarkedOrderType where
  Label := X.Label
  finite := X.finite
  sign := X.sign
  marks := X.hull

/-! ## The two conditions on marked labels -/

/-- The marked disk condition: some realization lies in a closed Euclidean disk with centre `c` and radius
`ρ > 0`, and every marked point lies on the boundary circle. -/
def MarkedDisk (Y : MarkedOrderType) : Prop :=
  ∃ P : Y.Label → Plane, Realizes Y.sign P ∧ ∃ (c : Plane) (ρ : ℝ), 0 < ρ ∧
    (∀ v, ((P v).1 - c.1) ^ 2 + ((P v).2 - c.2) ^ 2 ≤ ρ ^ 2) ∧
    ∀ v ∈ Y.marks, ((P v).1 - c.1) ^ 2 + ((P v).2 - c.2) ^ 2 = ρ ^ 2

/-- The zero set in the plane of a real polynomial in two variables. -/
def zeroSet (f : MvPolynomial (Fin 2) ℝ) : Set Plane :=
  {p | MvPolynomial.eval ![p.1, p.2] f = 0}

/-- The degree-`d` condition: in some realization all marked points lie on the zero set of one nonzero real
polynomial of total degree at most `d`. Nothing is asked of the other points. -/
def MarkedDegree (d : ℕ) (Y : MarkedOrderType) : Prop :=
  ∃ P : Y.Label → Plane, Realizes Y.sign P ∧ ∃ f : MvPolynomial (Fin 2) ℝ,
    f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ v ∈ Y.marks, P v ∈ zeroSet f

/-- The order type `X` is a minimal failure of the condition `Q`: with its extreme labels marked it fails `Q`,
and its restriction to any proper subset of the labels, with the surviving marks, satisfies `Q`. For
`Q = MarkedDisk` this is minimal uninscribability. -/
def IsMinimalFailure (Q : MarkedOrderType → Prop) (X : SimpleOrderType) : Prop :=
  ¬ Q X.markHull ∧ ∀ U : Set X.Label, U ≠ Set.univ → Q (X.markHull.restrict U)

/-- The number `d_k`: the least `d` such that every simple realizable planar order type with at most `k`
interior labels satisfies the degree-`d` condition, and `⊤` if there is no such `d`. The realization and the
polynomial may depend on the order type. -/
def degreeBound (k : ℕ) : ℕ∞ :=
  sInf {D : ℕ∞ | ∃ d : ℕ, D = d ∧
    ∀ X : SimpleOrderType, X.interiorLabels.ncard ≤ k → MarkedDegree d X.markHull}

/-! ## Definable families -/

/-- The set `s` is a union of finitely many intervals. An interval is an order-connected set of real numbers, so
it may be open, closed or half-open, bounded or not, and single points and the empty set are included. -/
def IsFiniteUnionOfIntervals (s : Set ℝ) : Prop :=
  ∃ F : Set (Set ℝ), F.Finite ∧ (∀ I ∈ F, I.OrdConnected) ∧ s = ⋃₀ F

/-- The first-order structure on `ℝ` for the language `L` is an o-minimal expansion of the ordered real field:
the graphs of addition and multiplication and the order relation are definable, and every definable set of real
numbers is a union of finitely many intervals and points. Definable always means definable with real
parameters. -/
structure IsOMinimalRealFieldExpansion.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] : Prop where
  definable_add : (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 + x 1 = x 2}
  definable_mul : (Set.univ : Set ℝ).Definable L {x : Fin 3 → ℝ | x 0 * x 1 = x 2}
  definable_lt : (Set.univ : Set ℝ).Definable L {x : Fin 2 → ℝ | x 0 < x 1}
  ominimal : ∀ s : Set ℝ, (Set.univ : Set ℝ).Definable₁ L s → IsFiniteUnionOfIntervals s

/-- The set `S` of pairs of a parameter in `ℝ^m` and a point of the plane is definable with real parameters, as a
set of points with `m + 2` real coordinates. Its fibers are then a definable family of plane sets. -/
def IsDefinableFamily.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] {m : ℕ}
    (S : Set ((Fin m → ℝ) × Plane)) : Prop :=
  (Set.univ : Set ℝ).Definable L
    {x : Fin m ⊕ Fin 2 → ℝ | ((fun i => x (Sum.inl i)), (x (Sum.inr 0), x (Sum.inr 1))) ∈ S}

end NoUniformDegreeBoundCurvesThroughExtremePoints
