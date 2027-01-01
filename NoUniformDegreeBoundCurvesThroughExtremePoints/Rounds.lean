/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NoUniformDegreeBoundCurvesThroughExtremePoints.MonotoneLists
public import NoUniformDegreeBoundCurvesThroughExtremePoints.Words
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Finite.List

/-!
# Why one member of the family misses a point of every block

This file holds the combinatorial heart of the proof, Lemmas 6, 7 and 8 of the written proof, in a form without
geometry. Definability refers throughout to an o-minimal expansion of the ordered real field. Going once around a
circuit composes `ℓ` nondecreasing functions, one for each step. The two circuits give the letters of two finite
alphabets. The advances of the columns make the full word of a row exceed the letter of the second circuit, while
the shortened word stays below it. By the comparison of words the same word is long at one row and short at a later
one, so a definable condition changes in every round, which is impossible for too many rounds.
-/

@[expose] public section

noncomputable section

namespace NoUniformDegreeBoundCurvesThroughExtremePoints

open Set

universe u v

section Runs

variable {ι Θ : Type} (h : ι → Θ → ℝ → ℝ) {ℓ : ℕ} [NeZero ℓ]

/-- The value after the first `k` steps around a circuit, where step `k` applies the function with index `f k`
and parameters `θ k`. -/
def run (θ : Fin ℓ → Θ) (f : Fin ℓ → ι) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => h (f (Fin.ofNat ℓ k)) (θ (Fin.ofNat ℓ k)) (run θ f k x)

/-- The action of a word: its letters are applied from left to right, each for one full turn. -/
def runWord (θ : Fin ℓ → Θ) : List (Fin ℓ → ι) → ℝ → ℝ
  | [], x => x
  | f :: W, x => runWord θ W (run h θ f ℓ x)

variable {h}

theorem run_mono (hm : ∀ i θ, Monotone (h i θ)) (θ : Fin ℓ → Θ) (f : Fin ℓ → ι) (k : ℕ) :
    Monotone (run h θ f k) := by
  induction k with
  | zero => exact monotone_id
  | succ k ih => exact (hm _ _).comp ih

end Runs

/-- Whether the word `W` of the first circuit takes `x` above the letter `g` of the second circuit. -/
def Exceeds {ι Θ : Type} (h : ι → Θ → ℝ → ℝ) {ℓ : ℕ} [NeZero ℓ] (W : List (Fin ℓ → ι)) (g : Fin ℓ → ι)
    (θ : Bool → Fin ℓ → Θ) (x : ℝ) : Prop :=
  run h (θ true) g ℓ x < runWord h (θ false) W x

/-- The comparisons of the words up to a given length with the letters form finitely many definable conditions,
so they change a bounded number of times. -/
theorem exists_rounds {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] (hL : IsOMinimalRealFieldExpansion L)
    {ι κ : Type} [Finite ι] [Finite κ] {h : ι → (κ → ℝ) → ℝ → ℝ}
    (hd : ∀ i, DefFun L fun v : Option κ → ℝ => h i (v ∘ some) (v none)) (ℓ : ℕ) [NeZero ℓ] (N : ℕ) :
    ∃ J : ℕ, ∀ (θ : Bool → Fin ℓ → κ → ℝ) (lo hi : ℕ → ℝ), (∀ k ≤ J, lo k < hi k) →
      (∀ k < J, hi k < lo (k + 1)) →
      ∃ k ≤ J, ∀ (W : List (Fin ℓ → ι)) (g : Fin ℓ → ι), W.length ≤ N →
        (Exceeds h W g θ (lo k) ↔ Exceeds h W g θ (hi k)) := by
  let α := Bool × Fin ℓ × κ
  have hrun : ∀ (c : Bool) (f : Fin ℓ → ι) (k : ℕ) (y : (Option α → ℝ) → ℝ), DefFun L y →
      DefFun L fun v => run h (fun s t => v (some (c, s, t))) f k (y v) := by
    intro c f k y hy
    induction k with
    | zero => exact hy
    | succ k ih =>
      refine (hd (f (Fin.ofNat ℓ k))).subst (F := fun (v : Option α → ℝ) j => j.elim
        (run h (fun s t => v (some (c, s, t))) f k (y v)) fun t => v (some (c, Fin.ofNat ℓ k, t))) fun j => ?_
      cases j with
      | none => exact ih
      | some t => exact .var _
  have hword : ∀ (W : List (Fin ℓ → ι)) (y : (Option α → ℝ) → ℝ), DefFun L y →
      DefFun L fun v => runWord h (fun s t => v (some (false, s, t))) W (y v) := by
    intro W
    induction W with
    | nil => exact fun y hy => hy
    | cons f W ih => exact fun y hy => ih _ (hrun false f ℓ y hy)
  have hfin : Finite {W : List (Fin ℓ → ι) // W.length ≤ N} := (List.finite_length_le (Fin ℓ → ι) N).to_subtype
  obtain ⟨J, hJ⟩ := hL.exists_alternation_bound (α := α)
    (ι := {W : List (Fin ℓ → ι) // W.length ≤ N} × (Fin ℓ → ι))
    (Z := fun i b x => Exceeds h i.1.1 i.2 (fun c s t => b (c, s, t)) x)
    fun i => hL.lt (hrun true i.2 ℓ _ (.var none)) (hword i.1.1 _ (.var none))
  refine ⟨J, fun θ lo hi h1 h2 => ?_⟩
  obtain ⟨k, hk, hall⟩ := hJ (fun c => θ c.1 c.2.1 c.2.2) lo hi h1 h2
  exact ⟨k, hk, fun W g hW => hall (⟨W, hW⟩, g)⟩

/-- The column of step `k` of a turn that starts in column `j` and advances by `a` on its second edge. -/
def turnColumn (j a k : ℕ) : ℕ := if k ≤ 1 then j else j + a

/-- The measurements that a block of points gives along the two circuits: `inn c k` and `out c k` are the
slopes at the centers of the incoming and the outgoing edge of vertex `k` of circuit `c`, in row `ρ`, column `j`
and at offset `z`. The number `a c ρ` is the advance of the circuit in that row. -/
structure Measured (ℓ R q s : ℕ) (a : Bool → ℕ → ℕ) (x : ℕ → ℕ → ℕ → ℝ)
    (inn out : Bool → ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  start : ∀ c ρ j z, inn c 0 ρ j z = x ρ j z
  finish : ∀ c ρ j z, inn c ℓ ρ j z = x ρ j z
  row : ∀ ρ ρ' j j' z z', ρ < ρ' → ρ' < R → j < q → j' < q → z < s → z' < s → x ρ j z < x ρ' j' z'
  column : ∀ ρ j j' z z', ρ < R → j < j' → j' < q → z < s → z' < s → x ρ j z < x ρ j' z'
  offset : ∀ ρ j z z', ρ < R → j < q → z < z' → z' < s → x ρ j z < x ρ j z'
  above : ∀ c k ρ j z z', k < ℓ → ρ < R → j + (if k = 1 then a c ρ else 0) < q → z < z' → z' < s →
    out c k ρ j z < inn c (k + 1) ρ (j + if k = 1 then a c ρ else 0) z'
  below : ∀ c k ρ j z z', k < ℓ → ρ < R → j + (if k = 1 then a c ρ else 0) < q → z' < z → z < s →
    inn c (k + 1) ρ (j + if k = 1 then a c ρ else 0) z' < out c k ρ j z

/-- Lemma 7, the comparison for one turn: from the middle of an interval of offsets in one column the turn ends
strictly inside the corresponding longer interval of the advanced column. -/
theorem Measured.run_bounds {ι Θ : Type} {h : ι → Θ → ℝ → ℝ} (hm : ∀ i θ, Monotone (h i θ)) {ℓ R q s : ℕ}
    [NeZero ℓ] {a : Bool → ℕ → ℕ} {x inn out} (hX : Measured ℓ R q s a x inn out) {θ : Fin ℓ → Θ}
    {c : Bool} {ρ j M : ℕ} (hρ : ρ < R) (hj : j + a c ρ < q) {e : ℕ → ℕ} (he : ∀ i i', i < i' → i' < M → e i < e i')
    (hes : ∀ i < M, e i < s) {f : Fin ℓ → ι}
    (hf : ∀ k (hk : k < ℓ), ∀ i < M, h (f ⟨k, hk⟩) (θ ⟨k, hk⟩) (inn c k ρ (turnColumn j (a c ρ) k) (e i)) =
      out c k ρ (turnColumn j (a c ρ) k) (e i)) {i : ℕ} (hi : ℓ ≤ i) (hi' : i + ℓ < M) (hℓ : 2 ≤ ℓ) :
    x ρ (j + a c ρ) (e (i - ℓ)) < run h θ f ℓ (x ρ j (e i)) ∧
      run h θ f ℓ (x ρ j (e i)) < x ρ (j + a c ρ) (e (i + ℓ)) := by
  have hcol : ∀ k, turnColumn j (a c ρ) (k + 1) = turnColumn j (a c ρ) k + if k = 1 then a c ρ else 0 := by
    intro k
    unfold turnColumn
    rcases k with _ | _ | k <;> simp
  have hcolq : ∀ k, turnColumn j (a c ρ) k < q := fun k => by unfold turnColumn; split_ifs <;> omega
  have key : ∀ k, 1 ≤ k → k ≤ ℓ →
      inn c k ρ (turnColumn j (a c ρ) k) (e (i - k)) < run h θ f k (x ρ j (e i)) ∧
      run h θ f k (x ρ j (e i)) < inn c k ρ (turnColumn j (a c ρ) k) (e (i + k)) := by
    have hstep : ∀ k, k < ℓ → inn c k ρ (turnColumn j (a c ρ) k) (e (i - k)) ≤ run h θ f k (x ρ j (e i)) →
        run h θ f k (x ρ j (e i)) ≤ inn c k ρ (turnColumn j (a c ρ) k) (e (i + k)) →
        inn c (k + 1) ρ (turnColumn j (a c ρ) (k + 1)) (e (i - (k + 1))) < run h θ f (k + 1) (x ρ j (e i)) ∧
        run h θ f (k + 1) (x ρ j (e i)) < inn c (k + 1) ρ (turnColumn j (a c ρ) (k + 1)) (e (i + (k + 1))) := by
      intro k hk h1 h2
      have hofk : Fin.ofNat ℓ k = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      have hrun : run h θ f (k + 1) (x ρ j (e i)) = h (f ⟨k, hk⟩) (θ ⟨k, hk⟩) (run h θ f k (x ρ j (e i))) := by
        rw [run, hofk]
      have hq := hcolq (k + 1)
      rw [hcol] at hq
      rw [hrun, hcol]
      constructor
      · refine lt_of_lt_of_le ?_ (hm _ _ h1)
        rw [hf k hk _ (by omega)]
        exact hX.below c k ρ _ _ _ hk hρ hq (he _ _ (by omega) (by omega)) (hes _ (by omega))
      · refine lt_of_le_of_lt (hm _ _ h2) ?_
        rw [hf k hk _ (by omega)]
        exact hX.above c k ρ _ _ _ hk hρ hq (he _ _ (by omega) (by omega)) (hes _ (by omega))
    intro k hk1 hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · refine hstep 0 (by omega) ?_ ?_ <;> simp [run, hX.start, turnColumn]
      · obtain ⟨h1, h2⟩ := ih hpos (by omega)
        exact hstep k (by omega) h1.le h2.le
  have := key ℓ (by omega) le_rfl
  rw [hX.finish, hX.finish] at this
  have hlast : turnColumn j (a c ρ) ℓ = j + a c ρ := by unfold turnColumn; rw [ite_eq_right (by omega)]
  rwa [hlast] at this

/-- Lemmas 6, 7 and 8 of the written proof without geometry. For a finite list of definable families of
nondecreasing functions and circuits of a given length there are numbers `N` of rows in a round, `J + 1` of
rounds and `s` of offsets, for which the slopes measured along the two circuits cannot all be connected by
functions from the list with one choice of parameters for each vertex. -/
theorem exists_block_size {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    (hL : IsOMinimalRealFieldExpansion L) {ι κ : Type} [Finite ι] [Finite κ] {h : ι → (κ → ℝ) → ℝ → ℝ}
    (hm : ∀ i θ, Monotone (h i θ)) (hd : ∀ i, DefFun L fun v : Option κ → ℝ => h i (v ∘ some) (v none))
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ N J s : ℕ, 0 < N ∧ 0 < s ∧ ∀ (x : ℕ → ℕ → ℕ → ℝ) (inn out : Bool → ℕ → ℕ → ℕ → ℕ → ℝ),
      Measured ℓ ((J + 1) * N) (4 * N) s (fun c ρ => if c then 2 * (ρ % N) + 1 else 2) x inn out →
      ¬ ∀ c, ∀ k < ℓ, ∃ θ, ∀ ρ < (J + 1) * N, ∀ j < 4 * N, ∀ z < s,
        ∃ i, h i θ (inn c k ρ j z) = out c k ρ j z := by
  classical
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨N₀, hN₀⟩ := exists_two_starts (Fin ℓ → ι) (Fin ℓ → ι)
  let N := N₀ + 1
  obtain ⟨J, hJ⟩ := exists_rounds hL hd ℓ N
  cases nonempty_fintype ι
  let M := 2 * ℓ * N + 1
  let Color := Bool × Fin ℓ × Fin (4 * N) → ι
  let s := Fintype.card Color * M + 1
  refine ⟨N, J, s, Nat.succ_pos _, Nat.succ_pos _, fun x inn out hX hlist => ?_⟩
  have hNpos : 0 < N := Nat.succ_pos _
  set R := (J + 1) * N with hR
  have hRpos : 0 < R := Nat.mul_pos (Nat.succ_pos _) hNpos
  choose! θ' hθ' using hlist
  let θ : Bool → Fin ℓ → κ → ℝ := fun c k => θ' c k
  have hθ : ∀ c (k : Fin ℓ), ∀ ρ < R, ∀ j < 4 * N, ∀ z < s,
      ∃ i, h i (θ c k) (inn c k ρ j z) = out c k ρ j z := fun c k => hθ' c k k.2
  have i₀ : ι := (hθ true ⟨0, by omega⟩ 0 hRpos 0 (by omega) 0 (Nat.succ_pos _)).choose
  -- the function index serving a sample
  have hι : Nonempty ι := ⟨i₀⟩
  let idx : Bool → Fin ℓ → ℕ → ℕ → ℕ → ι := fun c k ρ j z =>
    if hc : ∃ i, h i (θ c k) (inn c k ρ j z) = out c k ρ j z then hc.choose else i₀
  have hidx : ∀ c k, ∀ ρ < R, ∀ j < 4 * N, ∀ z < s,
      h (idx c k ρ j z) (θ c k) (inn c k ρ j z) = out c k ρ j z := fun c k ρ hρ j hj z hz => by
    have hc := hθ c k ρ hρ j hj z hz
    simp only [idx, dite_eq_left hc]
    exact hc.choose_spec
  -- common offsets in each row
  have hsel : ∀ ρ, ∃ (e : ℕ → ℕ) (col : Color), (∀ i i', i < i' → i' < M → e i < e i') ∧ (∀ i < M, e i < s) ∧
      ∀ i < M, ∀ c k (j : Fin (4 * N)), idx c k ρ j (e i) = col (c, k, j) := by
    intro ρ
    let color : Fin s → Color := fun z t => idx t.1 t.2.1 ρ t.2.2 z
    obtain ⟨col, hcol⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := M) color (by simp [s])
    let e := (Finset.univ.filter fun z => color z = col).orderEmbOfCardLe hcol.le
    refine ⟨fun i => if hi : i < M then e ⟨i, hi⟩ else 0, col, fun i i' hii hi' => ?_, fun i hi => ?_,
      fun i hi c k j => ?_⟩
    · simp only [dite_eq_left hi', dite_eq_left (hii.trans hi')]
      exact e.strictMono (by exact hii)
    · simp only [dite_eq_left hi]; exact (e ⟨i, hi⟩).2
    · simp only [dite_eq_left hi]
      have := (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ hcol.le ⟨i, hi⟩)).2
      exact congrFun this (c, k, j)
  choose e col hemono hes hecol using hsel
  let clip : ℕ → Fin (4 * N) := fun j => Fin.ofNat (4 * N) j
  have hclip : ∀ j (hj : j < 4 * N), clip j = ⟨j, hj⟩ := fun j hj => Fin.ext (Nat.mod_eq_of_lt hj)
  let adv : Bool → ℕ → ℕ := fun c ρ => if c then 2 * (ρ % N) + 1 else 2
  let letter : Bool → ℕ → ℕ → Fin ℓ → ι := fun c ρ j k => col ρ (c, k, clip (turnColumn j (adv c ρ) k))
  have hbound : ∀ c, ∀ ρ < R, ∀ j, j + adv c ρ < 4 * N → ∀ i, ℓ ≤ i → i + ℓ < M →
      x ρ (j + adv c ρ) (e ρ (i - ℓ)) < run h (θ c) (letter c ρ j) ℓ (x ρ j (e ρ i)) ∧
      run h (θ c) (letter c ρ j) ℓ (x ρ j (e ρ i)) < x ρ (j + adv c ρ) (e ρ (i + ℓ)) := by
    intro c ρ hρ j hj i hi hi'
    refine hX.run_bounds hm hρ hj (hemono ρ) (hes ρ) (fun k hk i hi => ?_) hi hi' hℓ
    have hq : turnColumn j (adv c ρ) k < 4 * N := by unfold turnColumn; split_ifs <;> omega
    have := hidx c ⟨k, hk⟩ ρ hρ _ hq (e ρ i) (hes ρ i hi)
    rw [← this]
    simp only [letter]
    rw [hclip _ hq, ← hecol ρ i hi]
  let I := ℓ * N
  have hMI : M = 2 * (ℓ * N) + 1 := by simp only [M]; ring
  -- the shortened words and their subsequences stay below
  have hupper : ∀ ρ < R, ∀ k p i y (W : List (Fin ℓ → ι)), W.Sublist (readWord (fun j => letter false ρ (2 * j)) p k) →
      2 * (p + k) < 4 * N → ℓ ≤ i → i + k * ℓ < M → y ≤ x ρ (2 * p) (e ρ i) →
      runWord h (θ false) W y ≤ x ρ (2 * (p + k)) (e ρ (i + k * ℓ)) := by
    intro ρ hρ k
    induction k with
    | zero =>
      intro p i y W hW _ _ _ hy
      have : W = [] := List.sublist_nil.1 hW
      subst this
      simpa [runWord] using hy
    | succ k ih =>
      intro p i y W hW hp hi hik hy
      have hread : readWord (fun j => letter false ρ (2 * j)) p (k + 1) =
          letter false ρ (2 * p) :: readWord (fun j => letter false ρ (2 * j)) (p + 1) k := by
        simp [readWord, List.range'_succ]
      have hik' : i + ℓ + k * ℓ = i + (k + 1) * ℓ := by ring
      have hpk : p + 1 + k = p + (k + 1) := by ring
      have hnext : ∀ y', y' ≤ x ρ (2 * (p + 1)) (e ρ (i + ℓ)) → ∀ W',
          W'.Sublist (readWord (fun j => letter false ρ (2 * j)) (p + 1) k) →
          runWord h (θ false) W' y' ≤ x ρ (2 * (p + (k + 1))) (e ρ (i + (k + 1) * ℓ)) := by
        intro y' hy' W' hW'
        have := ih (p + 1) (i + ℓ) y' W' hW' (by omega) (by omega) (by omega) hy'
        rwa [hpk, hik'] at this
      have hkℓ : 0 ≤ k * ℓ := Nat.zero_le _
      rw [hread] at hW
      rcases List.sublist_cons_iff.1 hW with hW | ⟨W', rfl, hW'⟩
      · refine hnext y (hy.trans ?_) W hW
        exact (hX.column ρ _ _ _ _ hρ (by omega) (by omega) (hes ρ _ (by omega)) (hes ρ _ (by omega))).le
      · rw [runWord]
        refine hnext _ ?_ W' hW'
        refine (run_mono hm _ _ _ hy).trans ?_
        have := (hbound false ρ hρ (2 * p) (by simp only [adv]; simp; omega) i hi (by omega)).2
        exact this.le
  -- the full words reach further
  have hlower : ∀ ρ < R, ∀ k p i y, 2 * (p + k) < 4 * N → k * ℓ ≤ i → i + ℓ < M → x ρ (2 * p) (e ρ i) ≤ y →
      x ρ (2 * (p + k)) (e ρ (i - k * ℓ)) ≤
        runWord h (θ false) (readWord (fun j => letter false ρ (2 * j)) p k) y := by
    intro ρ hρ k
    induction k with
    | zero => intro p i y _ _ _ hy; simpa [runWord, readWord] using hy
    | succ k ih =>
      intro p i y hp hi hiM hy
      have hread : readWord (fun j => letter false ρ (2 * j)) p (k + 1) =
          letter false ρ (2 * p) :: readWord (fun j => letter false ρ (2 * j)) (p + 1) k := by
        simp [readWord, List.range'_succ]
      have hs : (k + 1) * ℓ = k * ℓ + ℓ := by ring
      rw [hread, runWord]
      have h1 := (hbound false ρ hρ (2 * p) (by simp only [adv]; simp; omega) i (by omega) hiM).1
      have := ih (p + 1) (i - ℓ) _ (by omega) (by omega) (by omega)
        (h1.le.trans (run_mono hm _ _ _ hy))
      rwa [show p + 1 + k = p + (k + 1) by ring, show i - ℓ - k * ℓ = i - (k + 1) * ℓ by omega] at this
  -- one round
  have hround : ∀ r ≤ J, ∃ ρ ρ' j j' W g, r * N ≤ ρ ∧ ρ < ρ' ∧ ρ' < (r + 1) * N ∧ j < 4 * N ∧ j' < 4 * N ∧
      W.length ≤ N ∧ Exceeds h W g θ (x ρ j (e ρ I)) ∧ ¬ Exceeds h W g θ (x ρ' j' (e ρ' I)) := by
    intro r hr
    have hrR : (r + 1) * N ≤ R := Nat.mul_le_mul_right _ (by omega)
    let row : ℕ → ℕ := fun m => r * N + (m - 1)
    obtain ⟨m, n, p, t, h1, h2, h3, h4, h5, h6, h7⟩ := hN₀
      (fun m j => letter false (row m) (2 * j)) (fun m j => letter true (row m) (2 * j))
    have hrow : ∀ m, 1 ≤ m → m ≤ N₀ → row m < R ∧ row m % N = m - 1 ∧ row m < (r + 1) * N := by
      intro m hm1 hm2
      have hlt : m - 1 < N := by omega
      have h0 : (r + 1) * N = r * N + N := by ring
      refine ⟨by simp only [row]; omega, ?_, by simp only [row]; omega⟩
      simp only [row]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    obtain ⟨hm1, hm2, hm3⟩ := hrow m h1 (by omega)
    obtain ⟨hn1, hn2, hn3⟩ := hrow n (by omega) h3
    have hadvm : adv true (row m) = 2 * m - 1 := by simp only [adv, if_true, hm2]; omega
    have hadvn : adv true (row n) = 2 * n - 1 := by simp only [adv, if_true, hn2]; omega
    have hNN : ∀ k ≤ N, k * ℓ ≤ I := fun k hk => by
      simp only [I]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk
    have hℓI : ℓ ≤ I := by simpa using hNN 1 hNpos
    refine ⟨row m, row n, 2 * p, 2 * t, readWord (fun j => letter false (row m) (2 * j)) p m,
      letter true (row m) (2 * p), Nat.le_add_right _ _, by simp only [row]; omega, hn3, by omega, by omega,
      by simp [readWord]; omega, ?_, ?_⟩
    · have hfull := hlower (row m) hm1 m p I _ (by omega) (hNN m (by omega)) (by omega) le_rfl
      have hg := (hbound true (row m) hm1 (2 * p) (by omega) I hℓI (by omega)).2
      refine lt_of_lt_of_le (hg.trans ?_) hfull
      exact hX.column _ _ _ _ _ hm1 (by omega) (by omega) (hes _ _ (by omega)) (hes _ _ (by omega))
    · refine not_lt.2 ?_
      have hnk := hNN (n - 1) (by omega)
      have hshort := hupper (row n) hn1 (n - 1) t I _ _ h7 (by omega) hℓI (by omega) le_rfl
      have hg := (hbound true (row n) hn1 (2 * t) (by omega) I hℓI (by omega)).1
      have h6' : letter true (row m) (2 * p) = letter true (row n) (2 * t) := h6
      rw [h6']
      refine (hshort.trans_lt (lt_trans ?_ hg)).le
      exact hX.column _ _ _ _ _ hn1 (by omega) (by omega) (hes _ _ (by omega)) (hes _ _ (by omega))
  choose! ρ ρ' j j' W g hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 using hround
  have hrR : ∀ r ≤ J, (r + 1) * N ≤ R := fun r hr => Nat.mul_le_mul_right _ (by omega)
  have hIM : I < M := by omega
  obtain ⟨r, hr, hall⟩ := hJ θ (fun r => x (ρ r) (j r) (e (ρ r) I)) (fun r => x (ρ' r) (j' r) (e (ρ' r) I))
    (fun r hr => hX.row _ _ _ _ _ _ (hr2 r hr) ((hr3 r hr).trans_le (hrR r hr)) (hr4 r hr) (hr5 r hr)
      (hes _ _ hIM) (hes _ _ hIM))
    (fun r hr => hX.row _ _ _ _ _ _ ((hr3 r hr.le).trans_le (hr1 (r + 1) hr))
      (((hr2 (r + 1) hr).trans (hr3 (r + 1) hr)).trans_le (hrR (r + 1) hr)) (hr5 r hr.le) (hr4 (r + 1) hr)
      (hes _ _ hIM) (hes _ _ hIM))
  exact hr8 r hr ((hall (W r) (g r) (hr6 r hr)).1 (hr7 r hr))

end NoUniformDegreeBoundCurvesThroughExtremePoints
