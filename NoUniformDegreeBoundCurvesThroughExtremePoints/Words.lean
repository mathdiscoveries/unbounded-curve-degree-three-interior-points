/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# A comparison of words read from two starting points

This is Lemma 4 of the written proof. Rows of letters are given, the row of size `m` holding `2m - 1` letters of
a first finite alphabet and `m` letters of a second one. In a bounded number of rows there are two starting
points for which the full word at the first is a subsequence of the shortened word at the second. The infinite
version uses Higman's lemma from Mathlib. The bound follows by passing to a limit along an ultrafilter, which
here replaces the finitely branching tree of the written proof.
-/

@[expose] public section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Filter

/-- The word of length `k` that reads the letters `f a, f (a + 1), …`. -/
def readWord {P : Type} (f : ℕ → P) (a k : ℕ) : List P := (List.range' a k).map f

theorem readWord_add {P : Type} (f : ℕ → P) (a j k : ℕ) :
    readWord f a (j + k) = readWord f a j ++ readWord f (a + j) k := by
  rw [readWord, readWord, readWord, ← List.map_append, List.range'_append_1]

theorem readWord_congr {P : Type} {f g : ℕ → P} {a k : ℕ} (h : ∀ i, i < a + k → f i = g i) :
    readWord f a k = readWord g a k := by
  refine List.map_congr_left fun i hi => h i ?_
  rw [List.mem_range'_1] at hi
  exact hi.2

theorem readWord_sublist {P : Type} (f : ℕ → P) {a k b j : ℕ} (h1 : b ≤ a) (h2 : a + k ≤ b + j) :
    (readWord f a k).Sublist (readWord f b j) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨d, rfl⟩ : ∃ d, j = c + (k + d) := ⟨j - c - k, by omega⟩
  rw [readWord_add, readWord_add]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- Higman's lemma for words over a finite alphabet. -/
theorem wellQuasiOrdered_sublist (P : Type) [Finite P] :
    WellQuasiOrdered (fun a b : List P => a.Sublist b) := by
  have h1 : (Set.univ : Set P).PartiallyWellOrderedOn (· = ·) := Set.finite_univ.partiallyWellOrderedOn
  have h2 := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· = ·) h1
  intro f
  obtain ⟨m, n, hmn, h⟩ := h2 (fun n => ⟨f n, fun x _ => Set.mem_univ x⟩)
  refine ⟨m, n, hmn, ?_⟩
  obtain ⟨l, hl, hs⟩ := List.sublistForall₂_iff.1 h
  rw [List.forall₂_eq_eq_eq] at hl
  subst hl
  exact hs

/-- In a sequence of a well-quasi-ordered type every term lies above one of finitely many terms. -/
theorem WellQuasiOrdered.exists_finite_basis {α : Type*} {r : α → α → Prop} (h : WellQuasiOrdered r)
    (x : ℕ → α) : ∃ K : ℕ, ∀ i, ∃ j < K, r (x j) (x i) := by
  by_contra hcon
  push Not at hcon
  choose g hg using hcon
  let c : ℕ → ℕ := fun k => Nat.rec (g 0) (fun _ i => g (i + 1 + g 0)) k
  let b : ℕ → ℕ := fun k => Nat.rec 0 (fun _ K => K + g K + 1) k
  have hb : ∀ k, b (k + 1) = b k + g (b k) + 1 := fun k => rfl
  have hmono : StrictMono b := strictMono_nat_of_lt_succ fun k => by rw [hb]; omega
  obtain ⟨m, n, hmn, hr⟩ := h fun k => x (g (b k))
  refine hg (b n) (g (b m)) ?_ hr
  have h1 : b (m + 1) ≤ b n := hmono.monotone hmn
  rw [hb] at h1
  omega

/-- The infinite version of the lemma. -/
theorem exists_two_starts_of_rows {P Q : Type} [Finite P] [Finite Q] (p : ℕ → ℕ → P) (q : ℕ → ℕ → Q) :
    ∃ m n s t, 1 ≤ m ∧ m < n ∧ s < m ∧ t < n ∧ q m s = q n t ∧
      (readWord (p m) s m).Sublist (readWord (p n) t (n - 1)) := by
  have hQ : WellQuasiOrdered (fun a b : Q => a = b) := Finite.wellQuasiOrdered _
  have hP := wellQuasiOrdered_sublist P
  have : IsPreorder (List P) (fun a b => a.Sublist b) :=
    { refl := List.Sublist.refl, trans := fun _ _ _ => List.Sublist.trans }
  have : IsPreorder Q (fun a b => a = b) := { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans }
  have hwqo := hQ.prod (hP.prod hP)
  let T : ℕ → ℕ → Q × List P × List P := fun m s => (q m s, readWord (p m) s (m - s), readWord (p m) m s)
  let x : ℕ → Q × List P × List P := fun k => T (k.unpair.1 + k.unpair.2 + 1) k.unpair.1
  obtain ⟨K, hK⟩ := WellQuasiOrdered.exists_finite_basis hwqo x
  obtain ⟨B, hB⟩ : ∃ B, ∀ j < K, j.unpair.1 + j.unpair.2 + 1 < B := by
    refine ⟨(Finset.range K).sup (fun j => j.unpair.1 + j.unpair.2 + 1) + 1, fun j hj => ?_⟩
    exact Nat.lt_succ_of_le
      (Finset.le_sup (f := fun j => j.unpair.1 + j.unpair.2 + 1) (Finset.mem_range.2 hj))
  let n := K + B + 1
  have hx : ∀ t : Fin n, x (Nat.pair t (n - 1 - t)) = T n t := by
    intro t
    have := t.2
    simp only [x, Nat.unpair_pair]
    congr 1
    omega
  have hrep : ∀ t : Fin n, ∃ j : Fin K, (x j).1 = (T n t).1 ∧ (x j).2.1.Sublist (T n t).2.1 ∧
      (x j).2.2.Sublist (T n t).2.2 := fun t => by
    obtain ⟨j, hj, hr⟩ := hK (Nat.pair t (n - 1 - t))
    rw [hx] at hr
    exact ⟨⟨j, hj⟩, hr⟩
  choose rep hrep using hrep
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt rep (by simp [n]; omega)
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  have h1 := hrep t₁
  have h2 := hrep t₂
  rw [← heq] at h2
  have hbd := hB _ (rep t₁).2
  set j : ℕ := (rep t₁ : ℕ) with hj
  set s := j.unpair.1
  set m := j.unpair.1 + j.unpair.2 + 1 with hm
  have hlt' : (t₁ : ℕ) < t₂ := hlt
  have ht₂ := t₂.2
  refine ⟨m, n, s, t₂, by omega, by omega, by omega, t₂.2, h2.1, ?_⟩
  have e2 : readWord (p m) s m = readWord (p m) s (m - s) ++ readWord (p m) m s := by
    have h := readWord_add (p m) s (m - s) s
    rwa [show m - s + s = m by omega, show s + (m - s) = m by omega] at h
  have e3 : readWord (p n) t₂ (n - 1) = readWord (p n) t₂ (n - t₂) ++ readWord (p n) n (t₂ - 1) := by
    rw [show n - 1 = (n - t₂) + (t₂ - 1) by omega, readWord_add,
      show (t₂ : ℕ) + (n - t₂) = n by omega]
  rw [e2, e3]
  exact List.Sublist.append h2.2.1 (h1.2.2.trans (readWord_sublist _ le_rfl (by omega)))

/-- Lemma 4 of the written proof, with a bound on the number of rows. -/
theorem exists_two_starts (P Q : Type) [Finite P] [Finite Q] :
    ∃ N : ℕ, ∀ (p : ℕ → ℕ → P) (q : ℕ → ℕ → Q), ∃ m n s t, 1 ≤ m ∧ m < n ∧ n ≤ N ∧ s < m ∧ t < n ∧
      q m s = q n t ∧ (readWord (p m) s m).Sublist (readWord (p n) t (n - 1)) := by
  by_contra hcon
  push Not at hcon
  choose p q hpq using hcon
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hlim : ∀ {α : Type} [Finite α] (f : ℕ → α), ∃ a, ∀ᶠ N in (U : Filter ℕ), f N = a := by
    intro α _ f
    obtain ⟨a, ha⟩ := (U.map f).eq_pure_of_finite
    refine ⟨a, ?_⟩
    have : ({a} : Set α) ∈ U.map f := by rw [ha]; exact Set.mem_singleton a
    exact this
  choose p' hp' using fun m j => hlim fun N => p N m j
  choose q' hq' using fun m j => hlim fun N => q N m j
  obtain ⟨m, n, s, t, h1, h2, h3, h4, h5, h6⟩ := exists_two_starts_of_rows p' q'
  have hge : ∀ᶠ N in (U : Filter ℕ), n ≤ N :=
    (Nat.hyperfilter_le_atTop : (U : Filter ℕ) ≤ atTop) (eventually_ge_atTop n)
  have hall : ∀ a, ∀ᶠ N in (U : Filter ℕ), ∀ i < 2 * n, p N a i = p' a i := fun a =>
    (eventually_all_finite (Set.finite_lt_nat (2 * n))).2 fun i _ => hp' a i
  obtain ⟨N, hN, e1, e2, e3, e4⟩ :=
    (hge.and ((hall m).and ((hall n).and ((hq' m s).and (hq' n t))))).exists
  refine hpq N m n s t h1 h2 hN h3 h4 (by rw [e3, e4, h5]) ?_
  rw [readWord_congr (g := p' m) fun i hi => e1 i (by omega),
    readWord_congr (g := p' n) fun i hi => e2 i (by omega)]
  exact h6

end NoUniformDegreeBoundCurvesThroughExtremePoints
