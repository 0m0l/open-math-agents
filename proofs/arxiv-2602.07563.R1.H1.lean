import OMAReductions.R_arxiv_2602_07563_R1
import Mathlib

/-!
Proof of Wästlund's Theorem 8 (`arxiv-2602.07563.R1.H1`): for `2 ≤ k ≤ m, n` and `‖z‖ < m * n / k`,
`momentGF k m n z` is computed by the division-free triangular recursion `(41)`.
We introduce an auxiliary unlimited-capacity ghost row of exponential rate `h > 0`, establish
(A) the row-deletion / ghost-merging identity via Bellman-Ford duals and exponential minimum merging,
and (B) the column-addition identity via conditioning on the minimum unused edge of the last column.
For fixed `M = m + h` (`h ∈ {0, ..., M}`), combining (A) and (B) yields a degree-`k` polynomial
identity in `h` whose coefficients in the Newton basis `h^{k-j} ∏_{t<j}(M - t - h)` are literally
the recursion `(41)` for all real `z ≤ 0`. Power-series coefficient matching at `0⁻` and Tonelli's
theorem extend the identity to the full open disk `‖z‖ < m * n / k`.
-/

namespace OMA.P_arxiv_2602_07563_R1_H1

open MeasureTheory Complex Set Filter Topology Polynomial OMA.S_arxiv_2602_07563 OMA.R_arxiv_2602_07563_R1
open scoped BigOperators

noncomputable section

/- ### Section 1: Ghost-allowed k-matchings and Bellman-Ford duality -/

/-- A canonical `k`-matching on `m` ordinary rows, `n` columns, and an unlimited-capacity ghost row.
`toFun c = none` means column `c` is unmatched; `some none` means matched to the ghost row;
`some (some r)` means matched to ordinary row `r`. -/
private structure GMatch (k m n : ℕ) where
  toFun : Fin n → Option (Option (Fin m))
  card_eq : (Finset.univ.filter fun c => (toFun c).isSome).card = k
  row_inj : ∀ c₁ c₂ r, toFun c₁ = some (some r) → toFun c₂ = some (some r) → c₁ = c₂

private lemma GMatch.ext {k m n : ℕ} {M₁ M₂ : GMatch k m n} (h : M₁.toFun = M₂.toFun) : M₁ = M₂ := by
  cases M₁; cases M₂; cases h; rfl

private instance (k m n : ℕ) : DecidableEq (GMatch k m n) := fun M₁ M₂ =>
  decidable_of_iff (M₁.toFun = M₂.toFun) ⟨fun h => GMatch.ext h, fun h => congrArg GMatch.toFun h⟩

private instance (k m n : ℕ) : Fintype (GMatch k m n) :=
  Fintype.ofInjective GMatch.toFun (fun _ _ h => GMatch.ext h)

private lemma gmatch_nonempty {k m n : ℕ} (hkn : k ≤ n) : Nonempty (GMatch k m n) := by
  refine ⟨⟨fun c => if c.val < k then some none else none, ?_, ?_⟩⟩
  · have hfilt : (Finset.univ.filter fun c : Fin n => (if c.val < k then some (none : Option (Fin m)) else none).isSome) =
        Finset.univ.filter fun c : Fin n => c.val < k := by
      ext c; by_cases hc : c.val < k <;> simp [hc]
    rw [hfilt]
    have hcard : (Finset.univ.filter fun c : Fin n => c.val < k).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩) ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c₁ _ c₂ _ h; exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
      · intro i _; exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  · intro c₁ c₂ r h1; split_ifs at h1; exact absurd h1 (by simp)

private def gcost {k m n : ℕ} (M : GMatch k m n) (A : Costs m n) (a : Fin n → ℝ) : ℝ :=
  ∑ c : Fin n, match M.toFun c with
    | none => 0
    | some none => a c
    | some (some r) => A r c

private def ghostCount {k m n : ℕ} (M : GMatch k m n) : ℕ :=
  (Finset.univ.filter fun c => M.toFun c = some none).card

private def usedRows {k m n : ℕ} (M : GMatch k m n) : Finset (Fin m) :=
  Finset.univ.filter fun r => ∃ c : Fin n, M.toFun c = some (some r)

private lemma ghostCount_add_usedRows_card {k m n : ℕ} (M : GMatch k m n) :
    ghostCount M + (usedRows M).card = k := by
  have hdisj : Disjoint (Finset.univ.filter fun c => M.toFun c = some none)
      (Finset.univ.filter fun c => ∃ r, M.toFun c = some (some r)) := by
    rw [Finset.disjoint_filter]; intro c _ h1 ⟨r, h2⟩; rw [h1] at h2; simp at h2
  have hunion : (Finset.univ.filter fun c => M.toFun c = some none) ∪
      (Finset.univ.filter fun c => ∃ r, M.toFun c = some (some r)) =
      Finset.univ.filter fun c => (M.toFun c).isSome := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases M.toFun c with
    | none => simp
    | some x => cases x with | none => simp | some r => simp
  have hbij : (usedRows M).card = (Finset.univ.filter fun c => ∃ r, M.toFun c = some (some r)).card := by
    symm
    refine Finset.card_bij (fun c hc => (Finset.mem_filter.mp hc).2.choose) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, (Finset.mem_filter.mp hc).2.choose_spec⟩⟩
    · intro c₁ hc₁ c₂ hc₂ h
      have h1 := (Finset.mem_filter.mp hc₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp hc₂).2.choose_spec
      rw [← h] at h2
      exact M.row_inj c₁ c₂ _ h1 h2
    · intro r hr
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hr).2
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hc⟩⟩, ?_⟩
      have hmem : c ∈ Finset.univ.filter fun c' => ∃ r', M.toFun c' = some (some r') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨r, hc⟩⟩
      have hspec := (Finset.mem_filter.mp hmem).2.choose_spec
      exact Option.some.inj (Option.some.inj (hspec.symm.trans hc))
  rw [ghostCount, hbij, ← Finset.card_union_of_disjoint hdisj, hunion, M.card_eq]

private def gMinCost {m n : ℕ} (k : ℕ) (hkn : k ≤ n) (A : Costs m n) (a : Fin n → ℝ) : ℝ :=
  haveI := gmatch_nonempty (m := m) hkn
  Finset.univ.inf' Finset.univ_nonempty (fun M : GMatch k m n => gcost M A a)

private lemma gMinCost_le {k m n : ℕ} (hkn : k ≤ n) (A : Costs m n) (a : Fin n → ℝ)
    (M : GMatch k m n) : gMinCost k hkn A a ≤ gcost M A a :=
  Finset.inf'_le _ (Finset.mem_univ M)

private lemma exists_gMatch_eq_gMinCost {k m n : ℕ} (hkn : k ≤ n) (A : Costs m n) (a : Fin n → ℝ) :
    ∃ M : GMatch k m n, gcost M A a = gMinCost k hkn A a := by
  have : Nonempty (GMatch k m n) := gmatch_nonempty (m := m) hkn
  obtain ⟨M, _, hM⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun M : GMatch k m n => gcost M A a)
  exact ⟨M, hM.symm⟩

private lemma gcost_nonneg {k m n : ℕ} (M : GMatch k m n) {A : Costs m n} {a : Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (ha : ∀ j, 0 ≤ a j) : 0 ≤ gcost M A a := by
  refine Finset.sum_nonneg (fun c _ => ?_)
  cases M.toFun c with
  | none => exact le_refl 0
  | some x => cases x with | none => exact ha c | some r => exact hA r c

private lemma gMinCost_nonneg {k m n : ℕ} (hkn : k ≤ n) {A : Costs m n} {a : Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (ha : ∀ j, 0 ≤ a j) : 0 ≤ gMinCost k hkn A a := by
  obtain ⟨M, hM⟩ := exists_gMatch_eq_gMinCost hkn A a
  rw [← hM]; exact gcost_nonneg M hA ha

/- ### Bellman-Ford duals and Lemma 1 combinatorial equivalence -/

/-- Vertices of the residual graph for `M* : GMatch k m n`:
`src` (ghost/unmatched-row hub), `snk` (cardinality hub), `row r`, `col c`. -/
private inductive RVert (m n : ℕ)
  | src : RVert m n
  | snk : RVert m n
  | row : Fin m → RVert m n
  | col : Fin n → RVert m n
  deriving DecidableEq

private instance (m n : ℕ) : Fintype (RVert m n) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin m ⊕ Fin n)
    { toFun := fun x => match x with
        | Sum.inl () => RVert.src
        | Sum.inr (Sum.inl ()) => RVert.snk
        | Sum.inr (Sum.inr (Sum.inl r)) => RVert.row r
        | Sum.inr (Sum.inr (Sum.inr c)) => RVert.col c
      invFun := fun v => match v with
        | RVert.src => Sum.inl ()
        | RVert.snk => Sum.inr (Sum.inl ())
        | RVert.row r => Sum.inr (Sum.inr (Sum.inl r))
        | RVert.col c => Sum.inr (Sum.inr (Sum.inr c))
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | r | c <;> rfl
      right_inv := fun v => by cases v <;> rfl }

private instance (m n : ℕ) : Nonempty (RVert m n) := ⟨RVert.src⟩

/-- Directed edges and their weights in the residual graph of `M*` on `(A, a)`. -/
private def rEdge {k m n : ℕ} (M : GMatch k m n) (A : Costs m n) (a : Fin n → ℝ) :
    RVert m n → RVert m n → Option ℝ
  | RVert.row _, RVert.src => some 0
  | RVert.src, RVert.row r => if r ∉ usedRows M then some 0 else none
  | RVert.row r, RVert.col c => some (A r c)
  | RVert.col c, RVert.row r => if M.toFun c = some (some r) then some (-A r c) else none
  | RVert.src, RVert.col c => some (a c)
  | RVert.col c, RVert.src => if M.toFun c = some none then some (-a c) else none
  | RVert.snk, RVert.col _ => some 0
  | RVert.col c, RVert.snk => if M.toFun c = none then some 0 else none
  | _, _ => none

/-- A walk in the residual graph represented as a nonempty list of vertices. -/
private def isValidWalk {k m n : ℕ} (M : GMatch k m n) (A : Costs m n) (a : Fin n → ℝ) :
    List (RVert m n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => (rEdge M A a u v).isSome ∧ isValidWalk M A a (v :: rest)

private def walkWeight {k m n : ℕ} (M : GMatch k m n) (A : Costs m n) (a : Fin n → ℝ) :
    List (RVert m n) → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => (rEdge M A a u v).getD 0 + walkWeight M A a (v :: rest)

private lemma isValidWalk_append {k m n : ℕ} (M : GMatch k m n) (A : Costs m n) (a : Fin n → ℝ)
    {l₁ l₂ : List (RVert m n)} {x : RVert m n}
    (h₁ : isValidWalk M A a (l₁ ++ [x])) (h₂ : isValidWalk M A a (x :: l₂)) :
    isValidWalk M A a (l₁ ++ x :: l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons u t ih =>
    cases t with
    | nil => exact ⟨h₁.1, h₂⟩
    | cons v rest => exact ⟨h₁.1, ih h₁.2⟩

private lemma walkWeight_append {k m n : ℕ} (M : GMatch k m n) (A : Costs m n) (a : Fin n → ℝ)
    (l₁ l₂ : List (RVert m n)) (x : RVert m n) :
    walkWeight M A a (l₁ ++ x :: l₂) =
      walkWeight M A a (l₁ ++ [x]) + walkWeight M A a (x :: l₂) := by
  induction l₁ with
  | nil => simp [walkWeight]
  | cons u t ih =>
    cases t with
    | nil => simp [walkWeight]
    | cons v rest =>
      simp only [List.cons_append, walkWeight]
      change (rEdge M A a u v).getD 0 + walkWeight M A a ((v :: rest) ++ x :: l₂) =
        (rEdge M A a u v).getD 0 + walkWeight M A a ((v :: rest) ++ [x]) + walkWeight M A a (x :: l₂)
      rw [ih]; ring

/-- Every simple directed cycle (a valid walk `v₀ :: rest ++ [v₀]` whose prefix `v₀ :: rest`
has no duplicates) has nonnegative total weight when `M` is optimal! -/
private lemma simple_cycle_weight_nonneg {k m n : ℕ} {M : GMatch k m n}
    {A : Costs m n} {a : Fin n → ℝ}
    (hopt : ∀ M' : GMatch k m n, gcost M A a ≤ gcost M' A a)
    {v₀ : RVert m n} {rest : List (RVert m n)}
    (hval : isValidWalk M A a (v₀ :: rest ++ [v₀]))
    (hnodup : (v₀ :: rest).Nodup) :
    0 ≤ walkWeight M A a (v₀ :: rest ++ [v₀]) := by
  -- Let `cyc = v₀ :: rest` of length `L = cyc.length ≥ 1`.
  -- For `i : Fin L`, the i-th edge is `cyc[i] → cyc[(i+1) % L]`.
  let cyc : List (RVert m n) := v₀ :: rest
  let L : ℕ := cyc.length
  have hL : 0 < L := by simp [L, cyc]
  -- Extract edge validity and weight sum over `i : Fin L`
  have hcyc_aux : ∀ (l : List (RVert m n)) (endv : RVert m n),
      isValidWalk M A a (l ++ [endv]) →
      (∀ (i : ℕ) (hi : i < l.length),
        let u := l[i]
        let v := if h : i + 1 < l.length then l[i + 1] else endv
        (rEdge M A a u v).isSome) ∧
      walkWeight M A a (l ++ [endv]) =
        ∑ i : Fin l.length,
          (rEdge M A a l[i.val] (if h : i.val + 1 < l.length then l[i.val + 1] else endv)).getD 0 := by
    intro l endv
    induction l with
    | nil => intro _; exact ⟨fun i hi => by simp at hi, by simp [walkWeight]⟩
    | cons u t ih =>
      intro hv
      cases t with
      | nil =>
        refine ⟨fun i hi => ?_, ?_⟩
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simpa using hv.1
        · simp [walkWeight]
      | cons w r =>
        obtain ⟨h1, h2⟩ := ih hv.2
        refine ⟨fun i hi => ?_, ?_⟩
        · cases i with
          | zero => simpa using hv.1
          | succ j =>
            have hj : j < (w :: r).length := by simp at hi ⊢; omega
            simpa [hj] using h1 j hj
        · simp only [List.cons_append, walkWeight]
          change (rEdge M A a u w).getD 0 + walkWeight M A a ((w :: r) ++ [endv]) =
            ∑ i : Fin ((w :: r).length + 1),
              (rEdge M A a (u :: w :: r)[i.val]
                (if h : i.val + 1 < (u :: w :: r).length then (u :: w :: r)[i.val + 1] else endv)).getD 0
          rw [h2, Fin.sum_univ_succ]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
  obtain ⟨hedge_ok, hwt_sum⟩ := hcyc_aux cyc v₀ hval
  -- Define cyclic successor/predecessor on `Fin L`
  let next (i : Fin L) : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
  let prev (i : Fin L) : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩
  have hnext_prev : ∀ i : Fin L, next (prev i) = i := by
    intro i; ext
    show ((i.val + L - 1) % L + 1) % L = i.val
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add]
      have : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.sub_add_cancel hL, Nat.mod_self]
    · have hsub : i.val + L - 1 = (i.val - 1) + L := by omega
      have hlt1 : i.val - 1 < L := by omega
      have hge1 : 1 ≤ i.val := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, Nat.sub_add_cancel hge1,
        Nat.mod_eq_of_lt hi]
  have hprev_next : ∀ i : Fin L, prev (next i) = i := by
    intro i; ext
    show ((i.val + 1) % L + L - 1) % L = i.val
    have hi := i.isLt
    by_cases hlast : i.val + 1 = L
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [this, show i.val + 1 + L - 1 = i.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hnext_elem : ∀ i : Fin L,
      cyc[(next i).val] = if h : i.val + 1 < L then cyc[i.val + 1] else v₀ := by
    intro i
    by_cases h : i.val + 1 < L
    · simp only [h, ↓reduceDIte, next, Nat.mod_eq_of_lt h]
    · have hlast : i.val + 1 = L := by have := i.isLt; omega
      simp only [next, hlast, Nat.mod_self]
      simp [cyc]
  have hedge : ∀ i : Fin L, (rEdge M A a cyc[i.val] cyc[(next i).val]).isSome := by
    intro i; rw [hnext_elem i]; exact hedge_ok i.val i.isLt
  have hwt_eq : walkWeight M A a (v₀ :: rest ++ [v₀]) =
      ∑ i : Fin L, (rEdge M A a cyc[i.val] cyc[(next i).val]).getD 0 := by
    rw [hwt_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hnext_elem i]
  have hcyc_inj : ∀ i j : Fin L, cyc[i.val] = cyc[j.val] → i = j := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  -- Abstract `cyc[i.val]` as an opaque function `g : Fin L → RVert m n` for fast elaboration
  have hmain : ∀ (g : Fin L → RVert m n),
      (∀ i : Fin L, (rEdge M A a (g i) (g (next i))).isSome) →
      Function.Injective g →
      0 ≤ ∑ i : Fin L, (rEdge M A a (g i) (g (next i))).getD 0 := by
    intro g hedge hcyc_inj
    -- Define updated matching `M'` on columns:
    let f' : Fin n → Option (Option (Fin m)) := fun c =>
      if h : ∃ i : Fin L, g i = RVert.col c then
        match g (prev h.choose) with
        | RVert.row r => some (some r)
        | RVert.src => some none
        | _ => none
      else M.toFun c
    have hcol_in : ∀ (i : Fin L) (c : Fin n), g i = RVert.col c →
        (∃ r, g (prev i) = RVert.row r ∧ rEdge M A a (g (prev i)) (g i) = some (A r c)) ∨
        (g (prev i) = RVert.src ∧ rEdge M A a (g (prev i)) (g i) = some (a c)) ∨
        (g (prev i) = RVert.snk ∧ rEdge M A a (g (prev i)) (g i) = some 0) := by
      intro i c hi
      have he := hedge (prev i)
      rw [hnext_prev, hi] at he
      generalize hp : g (prev i) = vp
      rw [hp] at he
      cases vp with
      | row r => left; exact ⟨r, rfl, by rw [hi]; rfl⟩
      | src => right; left; exact ⟨rfl, by rw [hi]; rfl⟩
      | snk => right; right; exact ⟨rfl, by rw [hi]; rfl⟩
      | col c' => simp [rEdge] at he
    have hcol_out : ∀ (i : Fin L) (c : Fin n), g i = RVert.col c →
        (∃ r, g (next i) = RVert.row r ∧ M.toFun c = some (some r) ∧
          rEdge M A a (g i) (g (next i)) = some (-A r c)) ∨
        (g (next i) = RVert.src ∧ M.toFun c = some none ∧
          rEdge M A a (g i) (g (next i)) = some (-a c)) ∨
        (g (next i) = RVert.snk ∧ M.toFun c = none ∧
          rEdge M A a (g i) (g (next i)) = some 0) := by
      intro i c hi
      have he := hedge i
      rw [hi] at he
      generalize hn : g (next i) = vn
      rw [hn] at he
      cases vn with
      | row r =>
        simp only [rEdge] at he
        split_ifs at he with hm
        · left; exact ⟨r, rfl, hm, by rw [hi]; simp [rEdge, hm]⟩
        · simp at he
      | src =>
        simp only [rEdge] at he
        split_ifs at he with hm
        · right; left; exact ⟨rfl, hm, by rw [hi]; simp [rEdge, hm]⟩
        · simp at he
      | snk =>
        simp only [rEdge] at he
        split_ifs at he with hm
        · right; right; exact ⟨rfl, hm, by rw [hi]; simp [rEdge, hm]⟩
        · simp at he
      | col c' => simp [rEdge] at he
    have hf'_in : ∀ (i : Fin L) (c : Fin n), g i = RVert.col c →
        f' c = match g (prev i) with
          | RVert.row r => some (some r)
          | RVert.src => some none
          | _ => none := by
      intro i c hi
      have hex : ∃ j : Fin L, g j = RVert.col c := ⟨i, hi⟩
      simp only [f', hex, ↓reduceDIte]
      have hch : hex.choose = i := hcyc_inj (hex.choose_spec.trans hi.symm)
      rw [hch]
    have hf'_inj : ∀ c₁ c₂ r, f' c₁ = some (some r) → f' c₂ = some (some r) → c₁ = c₂ := by
      intro c₁ c₂ r h1 h2
      have hmem_row : ∀ c, f' c = some (some r) →
          (∃ i : Fin L, g i = RVert.row r ∧ g (next i) = RVert.col c) ∨
          ((¬ ∃ j : Fin L, g j = RVert.col c) ∧ M.toFun c = some (some r)) := by
        intro c hc
        by_cases hex : ∃ j : Fin L, g j = RVert.col c
        · obtain ⟨j, hj⟩ := hex
          rw [hf'_in j c hj] at hc
          generalize hp : g (prev j) = vp at hc
          cases vp with
          | row r' =>
            have hrr : r' = r := Option.some.inj (Option.some.inj hc)
            subst hrr
            left; exact ⟨prev j, hp, by rw [hnext_prev]; exact hj⟩
          | src => simp at hc
          | snk => simp at hc
          | col _ => simp at hc
        · simp only [f', hex, ↓reduceDIte] at hc
          right; exact ⟨hex, hc⟩
      rcases hmem_row c₁ h1 with ⟨i₁, hr₁, hn₁⟩ | ⟨hnot₁, hm₁⟩
      · rcases hmem_row c₂ h2 with ⟨i₂, hr₂, hn₂⟩ | ⟨hnot₂, hm₂⟩
        · have hi12 : i₁ = i₂ := hcyc_inj (hr₁.trans hr₂.symm)
          rw [hi12] at hn₁
          exact RVert.col.inj (hn₁.symm.trans hn₂)
        · have he := hedge (prev i₁)
          rw [hnext_prev, hr₁] at he
          generalize hp : g (prev i₁) = vp
          rw [hp] at he
          cases vp with
          | src =>
            simp only [rEdge] at he
            by_cases hru : r ∈ usedRows M
            · simp [hru] at he
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c₂, hm₂⟩⟩) hru
          | col c' =>
            simp only [rEdge] at he
            split_ifs at he with hmc'
            · have hcc : c' = c₂ := M.row_inj c' c₂ r hmc' hm₂
              subst hcc; exfalso; exact hnot₂ ⟨prev i₁, hp⟩
            · simp at he
          | snk => simp [rEdge] at he
          | row _ => simp [rEdge] at he
      · rcases hmem_row c₂ h2 with ⟨i₂, hr₂, hn₂⟩ | ⟨_, hm₂⟩
        · have he := hedge (prev i₂)
          rw [hnext_prev, hr₂] at he
          generalize hp : g (prev i₂) = vp
          rw [hp] at he
          cases vp with
          | src =>
            simp only [rEdge] at he
            by_cases hru : r ∈ usedRows M
            · simp [hru] at he
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c₁, hm₁⟩⟩) hru
          | col c' =>
            simp only [rEdge] at he
            split_ifs at he with hmc'
            · have hcc : c' = c₁ := M.row_inj c' c₁ r hmc' hm₁
              subst hcc; exfalso; exact hnot₁ ⟨prev i₂, hp⟩
            · simp at he
          | snk => simp [rEdge] at he
          | row _ => simp [rEdge] at he
        · exact M.row_inj c₁ c₂ r hm₁ hm₂
    have hf'_card : (Finset.univ.filter fun c => (f' c).isSome).card = k := by
      rw [← M.card_eq]
      suffices hnone : (Finset.univ.filter fun c => f' c = none).card =
          (Finset.univ.filter fun c => M.toFun c = none).card by
        have h1 : (Finset.univ.filter fun c => (f' c).isSome).card +
            (Finset.univ.filter fun c => f' c = none).card = n := by
          rw [← Finset.card_union_of_disjoint, show _ ∪ _ = Finset.univ by
            ext c; simp; cases f' c <;> simp, Finset.card_fin]
          rw [Finset.disjoint_filter]; intro c _ h1 h2; rw [h2] at h1; simp at h1
        have h2 : (Finset.univ.filter fun c => (M.toFun c).isSome).card +
            (Finset.univ.filter fun c => M.toFun c = none).card = n := by
          rw [← Finset.card_union_of_disjoint, show _ ∪ _ = Finset.univ by
            ext c; simp; cases M.toFun c <;> simp, Finset.card_fin]
          rw [Finset.disjoint_filter]; intro c _ h1 h2; rw [h2] at h1; simp at h1
        omega
      let inC : Finset (Fin n) := Finset.univ.filter fun c => ∃ i : Fin L, g i = RVert.col c
      have hsplit : ∀ f : Fin n → Option (Option (Fin m)),
          (Finset.univ.filter fun c => f c = none).card =
          (inC.filter fun c => f c = none).card + (inCᶜ.filter fun c => f c = none).card := by
        intro f
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext c; by_cases hc : c ∈ inC <;> simp [hc]
        · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_right
      rw [hsplit f', hsplit M.toFun]
      have hout_eq : (inCᶜ.filter fun c => f' c = none) = (inCᶜ.filter fun c => M.toFun c = none) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_compl, inC, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hnot, h⟩ <;> refine ⟨hnot, ?_⟩ <;> simpa [f', hnot] using h
      rw [hout_eq]; congr 1
      by_cases hsnk : ∃ i₀ : Fin L, g i₀ = RVert.snk
      · obtain ⟨i₀, hi₀⟩ := hsnk
        have he_out := hedge i₀
        rw [hi₀] at he_out
        generalize hco : g (next i₀) = vco
        rw [hco] at he_out
        cases vco with
        | col c_in =>
          have he_in := hedge (prev i₀)
          rw [hnext_prev, hi₀] at he_in
          generalize hci : g (prev i₀) = vci
          rw [hci] at he_in
          cases vci with
          | col c_out =>
            have hset1 : (inC.filter fun c => f' c = none) = {c_in} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_singleton, inC, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨i, hi⟩, hfn⟩
                rw [hf'_in i c hi] at hfn
                rcases hcol_in i c hi with ⟨r, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
                · rw [hp] at hfn; simp at hfn
                · rw [hp] at hfn; simp at hfn
                · have hpi : prev i = i₀ := hcyc_inj (hp.trans hi₀.symm)
                  have hii : i = next i₀ := by rw [← hpi, hnext_prev]
                  rw [hii, hco] at hi; exact RVert.col.inj hi.symm
              · rintro rfl
                refine ⟨⟨next i₀, hco⟩, ?_⟩
                rw [hf'_in (next i₀) _ hco, hprev_next, hi₀]
            have hset2 : (inC.filter fun c => M.toFun c = none) = {c_out} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_singleton, inC, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨i, hi⟩, hmn⟩
                rcases hcol_out i c hi with ⟨r, _, hmr, _⟩ | ⟨_, hmg, _⟩ | ⟨hn, _, _⟩
                · rw [hmn] at hmr; simp at hmr
                · rw [hmn] at hmg; simp at hmg
                · have hni : next i = i₀ := hcyc_inj (hn.trans hi₀.symm)
                  have hii : i = prev i₀ := by rw [← hni, hprev_next]
                  rw [hii, hci] at hi; exact RVert.col.inj hi.symm
              · rintro rfl
                refine ⟨⟨prev i₀, hci⟩, ?_⟩
                rcases hcol_out (prev i₀) _ hci with ⟨r, hn, _, _⟩ | ⟨hn, _, _⟩ | ⟨_, hmn, _⟩
                · rw [hnext_prev, hi₀] at hn; cases hn
                · rw [hnext_prev, hi₀] at hn; cases hn
                · exact hmn
            rw [hset1, hset2, Finset.card_singleton, Finset.card_singleton]
          | src => simp [rEdge] at he_in
          | snk => simp [rEdge] at he_in
          | row _ => simp [rEdge] at he_in
        | src => simp [rEdge] at he_out
        | snk => simp [rEdge] at he_out
        | row _ => simp [rEdge] at he_out
      · have hset1 : (inC.filter fun c => f' c = none) = ∅ := by
          ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, inC,
            Finset.mem_univ, true_and]
          rintro ⟨i, hi⟩ hfn
          rw [hf'_in i c hi] at hfn
          rcases hcol_in i c hi with ⟨r, hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
          · rw [hp] at hfn; simp at hfn
          · rw [hp] at hfn; simp at hfn
          · exact hsnk ⟨prev i, hp⟩
        have hset2 : (inC.filter fun c => M.toFun c = none) = ∅ := by
          ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, inC,
            Finset.mem_univ, true_and]
          rintro ⟨i, hi⟩ hmn
          rcases hcol_out i c hi with ⟨r, _, hmr, _⟩ | ⟨_, hmg, _⟩ | ⟨hn, _, _⟩
          · rw [hmn] at hmr; simp at hmr
          · rw [hmn] at hmg; simp at hmg
          · exact hsnk ⟨next i, hn⟩
        rw [hset1, hset2]
    let M' : GMatch k m n := ⟨f', hf'_card, hf'_inj⟩
    have hcost_diff : (∑ i : Fin L, (rEdge M A a (g i) (g (next i))).getD 0) =
        gcost M' A a - gcost M A a := by
      let term (f : Fin n → Option (Option (Fin m))) (c : Fin n) : ℝ :=
        match f c with | none => 0 | some none => a c | some (some r) => A r c
      have hw_decomp : ∀ i : Fin L,
          (rEdge M A a (g i) (g (next i))).getD 0 =
          (match g (next i) with | RVert.col c => term f' c | _ => 0) -
          (match g i with | RVert.col c => term M.toFun c | _ => 0) := by
        intro i
        cases hu : g i with
        | col c =>
          rcases hcol_out i c hu with ⟨r, hn, hmr, hre⟩ | ⟨hn, hmg, hre⟩ | ⟨hn, hmn, hre⟩
          · rw [hu] at hre; rw [hre, hn]; simp [term, hmr]
          · rw [hu] at hre; rw [hre, hn]; simp [term, hmg]
          · rw [hu] at hre; rw [hre, hn]; simp [term, hmn]
        | row r =>
          cases hv : g (next i) with
          | col c =>
            have h1 := hf'_in (next i) c hv
            rw [hprev_next, hu] at h1
            simp [rEdge, term, h1]
          | src => simp [rEdge]
          | snk => have he := hedge i; rw [hu, hv] at he; simp [rEdge] at he
          | row r' => have he := hedge i; rw [hu, hv] at he; simp [rEdge] at he
        | src =>
          cases hv : g (next i) with
          | col c =>
            have h1 := hf'_in (next i) c hv
            rw [hprev_next, hu] at h1
            simp [rEdge, term, h1]
          | row r =>
            have he := hedge i; rw [hu, hv] at he; simp only [rEdge] at he
            by_cases hru : r ∈ usedRows M
            · simp [hru] at he
            · simp [rEdge, hru]
          | src => have he := hedge i; rw [hu, hv] at he; simp [rEdge] at he
          | snk => have he := hedge i; rw [hu, hv] at he; simp [rEdge] at he
        | snk =>
          cases hv : g (next i) with
          | col c =>
            have h1 := hf'_in (next i) c hv
            rw [hprev_next, hu] at h1
            simp [rEdge, term, h1]
          | row _ => have he := hedge i; rw [hu, hv] at he; simp [rEdge] at he
          | src => have he := hedge i; rw [hu, hv] at he; simp [rEdge] at he
          | snk => have he := hedge i; rw [hu, hv] at he; simp [rEdge] at he
      simp_rw [hw_decomp, Finset.sum_sub_distrib]
      have hshift : (∑ i : Fin L, match g (next i) with | RVert.col c => term f' c | _ => 0) =
          ∑ i : Fin L, match g i with | RVert.col c => term f' c | _ => 0 := by
        refine Fintype.sum_equiv ⟨next, prev, hprev_next, hnext_prev⟩ _ _ (fun _ => rfl)
      rw [hshift, ← Finset.sum_sub_distrib]
      let inC : Finset (Fin n) := Finset.univ.filter fun c => ∃ i : Fin L, g i = RVert.col c
      have hsum_inC : (∑ i : Fin L,
          ((match g i with | RVert.col c => term f' c | _ => 0) -
           (match g i with | RVert.col c => term M.toFun c | _ => 0))) =
          ∑ c ∈ inC, (term f' c - term M.toFun c) := by
        have hflt : (∑ i : Fin L,
            ((match g i with | RVert.col c => term f' c | _ => 0) -
             (match g i with | RVert.col c => term M.toFun c | _ => 0))) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin L => ∃ c, g i = RVert.col c),
              ((match g i with | RVert.col c => term f' c | _ => 0) -
               (match g i with | RVert.col c => term M.toFun c | _ => 0)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases hci : g i with
          | col c => exact absurd ⟨c, hci⟩ hi
          | src => simp
          | snk => simp
          | row _ => simp
        rw [hflt]
        refine Finset.sum_bij (fun i hi => (Finset.mem_filter.mp hi).2.choose) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, (Finset.mem_filter.mp hi).2.choose_spec⟩⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hi₂).2.choose_spec
          rw [heq] at h1
          exact hcyc_inj (h1.trans h2.symm)
        · intro c hc
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hi⟩⟩, ?_⟩
          have hmem : i ∈ Finset.univ.filter fun j : Fin L => ∃ c', g j = RVert.col c' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨c, hi⟩⟩
          have hsp := (Finset.mem_filter.mp hmem).2.choose_spec
          exact RVert.col.inj (hsp.symm.trans hi)
        · intro i hi
          have hsp := (Finset.mem_filter.mp hi).2.choose_spec
          generalize (Finset.mem_filter.mp hi).2.choose = c₀ at hsp ⊢
          rw [hsp]
      rw [hsum_inC]
      have hdiff_full : gcost M' A a - gcost M A a = ∑ c : Fin n, (term f' c - term M.toFun c) := by
        simp only [gcost, M', term, Finset.sum_sub_distrib]
      rw [hdiff_full]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
      simp only [inC, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [term, f', hc, ↓reduceDIte, sub_self]
    rw [hcost_diff]
    linarith [hopt M']
  rw [hwt_eq]
  exact hmain (fun i => cyc[i.val]) hedge (fun i j hij => hcyc_inj i j hij)

/-- Any valid walk in the residual graph of an optimal matching `M` can be shortened to a
nodup walk with the same endpoints and `≤` weight. -/
private lemma exists_nodup_walk_le {k m n : ℕ} {M : GMatch k m n}
    {A : Costs m n} {a : Fin n → ℝ}
    (hopt : ∀ M' : GMatch k m n, gcost M A a ≤ gcost M' A a) :
    ∀ (N : ℕ) (w : List (RVert m n)), w.length ≤ N → isValidWalk M A a w →
      ∃ w' : List (RVert m n), w'.Nodup ∧ isValidWalk M A a w' ∧
        w'.head? = w.head? ∧ w'.getLast? = w.getLast? ∧
        walkWeight M A a w' ≤ walkWeight M A a w := by
  intro N
  induction N with
  | zero =>
    intro w hlen hval
    cases w with
    | nil => simp [isValidWalk] at hval
    | cons _ _ => simp at hlen
  | succ N ih =>
    intro w hlen hval
    by_cases hnd : w.Nodup
    · exact ⟨w, hnd, hval, rfl, rfl, le_refl _⟩
    · -- Since `¬ w.Nodup`, find a minimal duplicate (innermost simple cycle)
      -- Pick a pair `i < j` with `w[i] = w[j]` and minimal `j - i`!
      have hex : ∃ p : Fin w.length × Fin w.length, p.1.val < p.2.val ∧ w[p.1.val] = w[p.2.val] := by
        by_contra hnone
        push Not at hnone
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact absurd hij (hnone (i, j) hlt)
        · exact Fin.ext heq
        · exact absurd hij.symm (hnone (j, i) hgt)
      let S : Finset (Fin w.length × Fin w.length) :=
        Finset.univ.filter fun p => p.1.val < p.2.val ∧ w[p.1.val] = w[p.2.val]
      have hSne : S.Nonempty := by
        obtain ⟨p, hp⟩ := hex; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      obtain ⟨⟨i, j⟩, hmem, hmin⟩ := S.exists_min_image (fun p => p.2.val - p.1.val) hSne
      obtain ⟨hij, hwij⟩ := (Finset.mem_filter.mp hmem).2
      dsimp only at hij hwij hmin
      have hij_lt : i.val < j.val := hij
      have hj_lt : j.val < w.length := j.isLt
      -- Split `w = pref ++ [x] ++ mid ++ [x] ++ suf` where `x = w[i] = w[j]`
      let x : RVert m n := w[i.val]
      let pref : List (RVert m n) := w.take i.val
      let mid : List (RVert m n) := (w.drop (i.val + 1)).take (j.val - i.val - 1)
      let suf : List (RVert m n) := w.drop (j.val + 1)
      have hw_split : w = pref ++ x :: (mid ++ x :: suf) := by
        have h1 : w = w.take i.val ++ w.drop i.val := (List.take_append_drop i.val w).symm
        have h2 : w.drop i.val = x :: w.drop (i.val + 1) := List.drop_eq_getElem_cons i.isLt
        have h3 : w.drop (i.val + 1) = mid ++ (w.drop (i.val + 1)).drop (j.val - i.val - 1) :=
          (List.take_append_drop _ _).symm
        have h4 : (w.drop (i.val + 1)).drop (j.val - i.val - 1) = w.drop j.val := by
          rw [List.drop_drop]; congr 1; omega
        have h5 : w.drop j.val = w[j.val] :: w.drop (j.val + 1) := List.drop_eq_getElem_cons j.isLt
        rw [h1, h2, h3, h4, h5, ← hwij]
      -- Extract validity and weight of the cycle `x :: mid ++ [x]` and shortened walk `pref ++ x :: suf`
      have hvalid_split : ∀ (a₁ a₂ : List (RVert m n)) (y : RVert m n),
          isValidWalk M A a (a₁ ++ y :: a₂) →
          isValidWalk M A a (a₁ ++ [y]) ∧ isValidWalk M A a (y :: a₂) := by
        intro a₁ a₂ y
        induction a₁ with
        | nil => intro h; exact ⟨trivial, h⟩
        | cons u t ih1 =>
          intro h
          cases t with
          | nil => exact ⟨⟨h.1, trivial⟩, h.2⟩
          | cons v r =>
            obtain ⟨hl, hr⟩ := ih1 h.2
            exact ⟨⟨h.1, hl⟩, hr⟩
      rw [hw_split] at hval
      obtain ⟨hpref, hrest⟩ := hvalid_split pref (mid ++ x :: suf) x hval
      have hrest' : isValidWalk M A a ((x :: mid) ++ x :: suf) := hrest
      obtain ⟨hcyc_val, hsuf⟩ := hvalid_split (x :: mid) suf x hrest'
      have hcyc_nodup : (x :: mid).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a₁ a₂ ha
        have hlen_cm : (x :: mid).length = j.val - i.val := by
          simp only [List.length_cons, mid, List.length_take, List.length_drop]
          omega
        have hget : ∀ (t : ℕ) (ht : t < (x :: mid).length), (x :: mid)[t] = w[i.val + t]'(by omega) := by
          intro t ht
          cases t with
          | zero => simp [x]
          | succ s =>
            simp only [List.getElem_cons_succ, mid, List.getElem_take, List.getElem_drop]
            congr 1; omega
        dsimp only at ha
        rw [hget a₁.val a₁.isLt, hget a₂.val a₂.isLt] at ha
        by_contra hne
        rcases lt_trichotomy a₁.val a₂.val with hlt | heq | hgt
        · let p₁ : Fin w.length := ⟨i.val + a₁.val, by omega⟩
          let p₂ : Fin w.length := ⟨i.val + a₂.val, by omega⟩
          have hpS : (p₁, p₂) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p₁, p₂]; omega, ha⟩
          have hle := hmin (p₁, p₂) hpS
          dsimp [p₁, p₂] at hle; omega
        · exact hne (Fin.ext heq)
        · let p₁ : Fin w.length := ⟨i.val + a₂.val, by omega⟩
          let p₂ : Fin w.length := ⟨i.val + a₁.val, by omega⟩
          have hpS : (p₁, p₂) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p₁, p₂]; omega, ha.symm⟩
          have hle := hmin (p₁, p₂) hpS
          dsimp [p₁, p₂] at hle; omega
      have hcyc_nn : 0 ≤ walkWeight M A a (x :: mid ++ [x]) :=
        simple_cycle_weight_nonneg hopt hcyc_val hcyc_nodup
      let w_short : List (RVert m n) := pref ++ x :: suf
      have hw_short_val : isValidWalk M A a w_short := isValidWalk_append M A a hpref hsuf
      have hw_short_len : w_short.length ≤ N := by
        have h1 : w.length = pref.length + 1 + mid.length + 1 + suf.length := by
          conv_lhs => rw [hw_split]
          simp; omega
        have h2 : w_short.length = pref.length + 1 + suf.length := by simp [w_short]; omega
        omega
      have hw_short_wt : walkWeight M A a w_short ≤ walkWeight M A a w := by
        rw [hw_split, walkWeight_append M A a pref (mid ++ x :: suf) x]
        have h1 : walkWeight M A a (x :: (mid ++ x :: suf)) =
            walkWeight M A a ((x :: mid) ++ x :: suf) := rfl
        rw [h1, walkWeight_append M A a (x :: mid) suf x, walkWeight_append M A a pref suf x]
        linarith
      have hhead : w_short.head? = w.head? := by
        rw [hw_split]; dsimp only [w_short]
        generalize pref = P; cases P <;> simp
      have hlast : w_short.getLast? = w.getLast? := by
        rw [hw_split]; dsimp only [w_short]
        have hne1 : (x :: suf) ≠ [] := List.cons_ne_nil _ _
        have hne2 : (x :: (mid ++ x :: suf)) ≠ [] := List.cons_ne_nil _ _
        have hne3 : (mid ++ x :: suf) ≠ [] := by simp
        rw [List.getLast?_append_of_ne_nil _ hne1, List.getLast?_append_of_ne_nil _ hne2,
          List.getLast?_cons_of_ne_nil hne3, List.getLast?_append_of_ne_nil _ hne1]
      obtain ⟨w', hnd', hval', hh', hl', hwt'⟩ := ih w_short hw_short_len hw_short_val
      exact ⟨w', hnd', hval', hh'.trans hhead, hl'.trans hlast, hwt'.trans hw_short_wt⟩

/-- Existence of Bellman-Ford dual potentials `p : RVert m n → ℝ` for any optimal `M : GMatch k m n`. -/
private lemma exists_dual_potentials {k m n : ℕ} {M : GMatch k m n}
    {A : Costs m n} {a : Fin n → ℝ}
    (hopt : ∀ M' : GMatch k m n, gcost M A a ≤ gcost M' A a) :
    ∃ p : RVert m n → ℝ,
      p RVert.src = 0 ∧
      (∀ u v : RVert m n, ∀ w : ℝ, rEdge M A a u v = some w → p v ≤ p u + w) := by
  -- Define Bellman-Ford DP `d t v` = minimum weight of a valid walk of length ≤ t + 1 ending at `v`.
  let d : ℕ → RVert m n → ℝ := Nat.rec (fun _ => 0) fun _ prev v =>
    min (prev v) (Finset.univ.inf' Finset.univ_nonempty fun u : RVert m n =>
      match rEdge M A a u v with | some w => prev u + w | none => prev v)
  have hd_step : ∀ t u v w, rEdge M A a u v = some w → d (t + 1) v ≤ d t u + w := by
    intro t u v w huv
    dsimp only [d]
    refine le_trans (min_le_right _ _) ?_
    calc Finset.univ.inf' _ _ ≤ (match rEdge M A a u v with | some w => d t u + w | none => d t v) :=
          Finset.inf'_le _ (Finset.mem_univ u)
      _ = d t u + w := by rw [huv]
  have hd_antitone : ∀ t v, d (t + 1) v ≤ d t v := fun t v => min_le_left _ _
  have hd_le_walk : ∀ (t : ℕ) (w : List (RVert m n)) (v : RVert m n),
      w.length ≤ t + 1 → isValidWalk M A a w → w.getLast? = some v →
      d t v ≤ walkWeight M A a w := by
    intro t
    induction t with
    | zero =>
      intro w v hlen hval hlast
      cases w with
      | nil => simp [isValidWalk] at hval
      | cons u r =>
        cases r with
        | nil => simp [d, walkWeight]
        | cons _ _ => simp at hlen
    | succ t ih =>
      intro w v hlen hval hlast
      cases w with
      | nil => simp [isValidWalk] at hval
      | cons u r =>
        cases r with
        | nil =>
          have huv : u = v := Option.some.inj (by simpa using hlast)
          subst huv
          exact le_trans (hd_antitone t u) (ih [u] u (by simp) trivial (by simp))
        | cons x rest =>
          -- Peel the LAST edge `(y, v)` off `w`
          have hne : (u :: x :: rest) ≠ [] := List.cons_ne_nil _ _
          have hdl := List.dropLast_append_getLast hne
          have hlast_eq : (u :: x :: rest).getLast hne = v := by
            rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, hlast]
          let pref := (u :: x :: rest).dropLast
          have hpref_ne : pref ≠ [] := by
            simp [pref]
          obtain ⟨y, hy⟩ : ∃ y, pref.getLast? = some y :=
            ⟨pref.getLast hpref_ne, List.getLast?_eq_getLast_of_ne_nil hpref_ne⟩
          have hw_eq : u :: x :: rest = pref ++ [v] := by rw [← hlast_eq]; exact hdl.symm
          -- Split `pref = p₀ ++ [y]`
          let p₀ := pref.dropLast
          have hp_eq : pref = p₀ ++ [y] := by
            have h1 := List.dropLast_append_getLast hpref_ne
            have h2 : pref.getLast hpref_ne = y := by
              rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hpref_ne, hy]
            rw [← h2]; exact h1.symm
          have hw_eq2 : u :: x :: rest = p₀ ++ y :: [v] := by rw [hw_eq, hp_eq]; simp
          have hsplit : ∀ (a₁ : List (RVert m n)) (y v : RVert m n),
              isValidWalk M A a (a₁ ++ y :: [v]) →
              isValidWalk M A a (a₁ ++ [y]) ∧ (rEdge M A a y v).isSome := by
            intro a₁ y v
            induction a₁ with
            | nil => intro h; exact ⟨trivial, h.1⟩
            | cons z r ih1 =>
              intro h
              cases r with
              | nil => exact ⟨⟨h.1, trivial⟩, h.2.1⟩
              | cons z' r' =>
                obtain ⟨h1, h2⟩ := ih1 h.2
                exact ⟨⟨h.1, h1⟩, h2⟩
          rw [hw_eq2] at hval
          obtain ⟨hpref_val, hyv_some⟩ := hsplit p₀ y v hval
          obtain ⟨w_yv, hw_yv⟩ := Option.isSome_iff_exists.mp hyv_some
          have hpref_len : (p₀ ++ [y]).length ≤ t + 1 := by
            rw [← hp_eq]; simp only [pref, List.length_dropLast, List.length_cons] at hlen ⊢; omega
          have hih := ih (p₀ ++ [y]) y hpref_len hpref_val (by simp)
          have hwt : walkWeight M A a (u :: x :: rest) = walkWeight M A a (p₀ ++ [y]) + w_yv := by
            rw [hw_eq2, walkWeight_append M A a p₀ [v] y]
            simp [walkWeight, hw_yv]
          rw [hwt]
          linarith [hd_step t y v w_yv hw_yv]
  have hd_achieved : ∀ t v, ∃ w : List (RVert m n),
      w.length ≤ t + 1 ∧ isValidWalk M A a w ∧ w.getLast? = some v ∧
      walkWeight M A a w = d t v := by
    intro t
    induction t with
    | zero => intro v; exact ⟨[v], by simp, trivial, by simp, by simp [d, walkWeight]⟩
    | succ t ih =>
      intro v
      dsimp only [d]
      rcases min_cases (d t v) (Finset.univ.inf' Finset.univ_nonempty fun u : RVert m n =>
        match rEdge M A a u v with | some w => d t u + w | none => d t v) with ⟨heq, _⟩ | ⟨heq, _⟩
      · obtain ⟨w, hlen, hval, hlast, hwt⟩ := ih v
        exact ⟨w, by omega, hval, hlast, by rw [heq, hwt]⟩
      · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u : RVert m n =>
          match rEdge M A a u v with | some w => d t u + w | none => d t v)
        cases huv : rEdge M A a u v with
        | none =>
          rw [huv] at hu
          obtain ⟨w, hlen, hval, hlast, hwt⟩ := ih v
          exact ⟨w, by omega, hval, hlast, by linarith⟩
        | some w_uv =>
          rw [huv] at hu
          obtain ⟨w, hlen, hval, hlast, hwt⟩ := ih u
          have hne : w ≠ [] := by intro h; rw [h] at hval; exact hval
          have hu_eq : w.getLast hne = u := by
            rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, hlast]
          have hw_eq : w = w.dropLast ++ [u] := by rw [← hu_eq]; exact (List.dropLast_append_getLast hne).symm
          refine ⟨w.dropLast ++ u :: [v], ?_, ?_, by simp, ?_⟩
          · have : (w.dropLast ++ u :: [v]).length = w.length + 1 := by
              conv_rhs => rw [hw_eq]
              simp
            omega
          · exact isValidWalk_append M A a (hw_eq ▸ hval) ⟨by simp [huv], trivial⟩
          · rw [walkWeight_append M A a w.dropLast [v] u, ← hw_eq, hwt]
            simp only [walkWeight, huv, Option.getD_some, add_zero]
            linarith
  -- At `N = Fintype.card (RVert m n)`, `d (N + 1) v = d N v`!
  let N := Fintype.card (RVert m n)
  have hconv : ∀ v, d (N + 1) v = d N v := by
    intro v
    apply le_antisymm (hd_antitone N v)
    obtain ⟨w, hlen, hval, hlast, hwt⟩ := hd_achieved (N + 1) v
    obtain ⟨w', hnd', hval', _, hlast', hwt'⟩ := exists_nodup_walk_le hopt (N + 2) w (by omega) hval
    have hlen' : w'.length ≤ N := by
      have := hnd'.length_le_card; simpa [N] using this
    have hle := hd_le_walk N w' v (by omega) hval' (hlast'.trans hlast)
    linarith
  refine ⟨fun v => d N v - d N RVert.src, sub_self _, ?_⟩
  intro u v w huv
  have h1 := hd_step N u v w huv
  rw [hconv v] at h1
  linarith

/-- Helper: restrict a matching `M : GMatch k (m + 1) n` that does not use row `Fin.last m`
to a matching in `GMatch k m n`. -/
private def dropLastRowMatch {k m n : ℕ} (M : GMatch k (m + 1) n)
    (_hlast : Fin.last m ∉ usedRows M) : GMatch k m n where
  toFun c := match M.toFun c with
    | none => none
    | some none => some none
    | some (some r) => if hr : r.val < m then some (some ⟨r.val, hr⟩) else some none
  card_eq := by
    have heq : (Finset.univ.filter fun c : Fin n =>
        (match M.toFun c with
          | none => none
          | some none => some none
          | some (some r) => if hr : r.val < m then some (some (⟨r.val, hr⟩ : Fin m)) else some none).isSome) =
        Finset.univ.filter fun c : Fin n => (M.toFun c).isSome := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases M.toFun c with
      | none => simp
      | some x => cases x with | none => simp | some r => dsimp only; split_ifs <;> simp
    rw [heq, M.card_eq]
  row_inj := by
    intro c₁ c₂ r h1 h2
    cases hm1 : M.toFun c₁ with
    | none => rw [hm1] at h1; simp at h1
    | some x₁ =>
      cases x₁ with
      | none => rw [hm1] at h1; simp at h1
      | some r₁ =>
        rw [hm1] at h1; dsimp only at h1; split_ifs at h1 with hr1
        · cases hm2 : M.toFun c₂ with
          | none => rw [hm2] at h2; simp at h2
          | some x₂ =>
            cases x₂ with
            | none => rw [hm2] at h2; simp at h2
            | some r₂ =>
              rw [hm2] at h2; dsimp only at h2; split_ifs at h2 with hr2
              · have hr1v : r₁.val = r.val := congrArg Fin.val (Option.some.inj (Option.some.inj h1))
                have hr2v : r₂.val = r.val := congrArg Fin.val (Option.some.inj (Option.some.inj h2))
                have hr12 : r₁ = r₂ := Fin.ext (hr1v.trans hr2v.symm)
                rw [hr12] at hm1
                exact M.row_inj c₁ c₂ r₂ hm1 hm2
              · simp at h2
        · simp at h1

private def liftRowMatch {k m n : ℕ} (M : GMatch k m n) : GMatch k (m + 1) n where
  toFun c := match M.toFun c with
    | none => none
    | some none => some none
    | some (some r) => some (some r.castSucc)
  card_eq := by
    have heq : (Finset.univ.filter fun c : Fin n =>
        (match M.toFun c with
          | none => none
          | some none => some none
          | some (some r) => some (some r.castSucc)).isSome) =
        Finset.univ.filter fun c : Fin n => (M.toFun c).isSome := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases M.toFun c with | none => simp | some x => cases x with | none => simp | some r => simp
    rw [heq, M.card_eq]
  row_inj := by
    intro c₁ c₂ r h1 h2
    cases hm1 : M.toFun c₁ with
    | none => rw [hm1] at h1; simp at h1
    | some x₁ =>
      cases x₁ with
      | none => rw [hm1] at h1; simp at h1
      | some r₁ =>
        rw [hm1] at h1; dsimp only at h1
        cases hm2 : M.toFun c₂ with
        | none => rw [hm2] at h2; simp at h2
        | some x₂ =>
          cases x₂ with
          | none => rw [hm2] at h2; simp at h2
          | some r₂ =>
            rw [hm2] at h2; dsimp only at h2
            have hr1 : r₁.castSucc = r := Option.some.inj (Option.some.inj h1)
            have hr2 : r₂.castSucc = r := Option.some.inj (Option.some.inj h2)
            have hr12 : r₁ = r₂ := Fin.castSucc_inj.mp (hr1.trans hr2.symm)
            rw [hr12] at hm1
            exact M.row_inj c₁ c₂ r₂ hm1 hm2

private lemma liftRowMatch_not_last {k m n : ℕ} (M : GMatch k m n) :
    Fin.last m ∉ usedRows (liftRowMatch M) := by
  intro h
  obtain ⟨c, hc⟩ := (Finset.mem_filter.mp h).2
  simp only [liftRowMatch] at hc
  cases hm : M.toFun c with
  | none => rw [hm] at hc; simp at hc
  | some x =>
    cases x with
    | none => rw [hm] at hc; simp at hc
    | some r =>
      rw [hm] at hc; dsimp only at hc
      have := Option.some.inj (Option.some.inj hc)
      exact Fin.castSucc_ne_last r this

private lemma ghostCount_liftRowMatch {k m n : ℕ} (M : GMatch k m n) :
    ghostCount (liftRowMatch M) = ghostCount M := by
  unfold ghostCount; congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (match M.toFun c with
      | none => none
      | some none => some none
      | some (some r) => some (some r.castSucc)) = some none ↔ M.toFun c = some none
  cases M.toFun c with
  | none => simp
  | some x => cases x with | none => simp | some r => simp

private lemma lift_dropLastRowMatch {k m n : ℕ} (M : GMatch k (m + 1) n)
    (hlast : Fin.last m ∉ usedRows M) :
    liftRowMatch (dropLastRowMatch M hlast) = M := by
  apply GMatch.ext; funext c; simp only [liftRowMatch, dropLastRowMatch]
  cases hm : M.toFun c with
  | none => rfl
  | some x =>
    cases x with
    | none => rfl
    | some r =>
      have hr : r.val < m := by
        have hne : r ≠ Fin.last m := fun heq => hlast (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, heq ▸ hm⟩⟩)
        have hlt := r.isLt
        have : r.val ≠ m := fun hv => hne (Fin.ext hv)
        omega
      simp [hr]

private lemma drop_liftRowMatch {k m n : ℕ} (M : GMatch k m n) :
    dropLastRowMatch (liftRowMatch M) (liftRowMatch_not_last M) = M := by
  apply GMatch.ext; funext c; simp only [dropLastRowMatch, liftRowMatch]
  cases hm : M.toFun c with
  | none => rfl
  | some x => cases x with | none => rfl | some r => simp [r.isLt]

/-- Split `A : Costs (m + 1) n` into its first `m` rows `A'` and last row `b`. -/
private def initRows {m n : ℕ} (A : Costs (m + 1) n) : Costs m n :=
  fun r c => A r.castSucc c

private def lastRow {m n : ℕ} (A : Costs (m + 1) n) : Fin n → ℝ :=
  fun c => A (Fin.last m) c

private lemma gcost_liftRowMatch {k m n : ℕ} (M : GMatch k m n) (A : Costs (m + 1) n)
    (a : Fin n → ℝ) :
    gcost (liftRowMatch M) A a = gcost M (initRows A) a := by
  simp only [gcost, liftRowMatch, initRows]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases M.toFun c with | none => rfl | some x => cases x with | none => rfl | some r => rfl

/-- **Key Combinatorial Equivalence for Lemma 1 (Row-Deletion / Ghost-Merging)**:
Away from ties `a c = b c`, a matching `M : GMatch k m n` lifts to the unique optimal
matching of `(A, a)` (not using `Fin.last m`) iff `M` is the unique optimal matching of
`(initRows A, fun c => min (a c) (lastRow A c))` AND `a c < lastRow A c` for every ghost edge `c` of `M`. -/
private lemma opt_unmatched_last_iff_merged {k m n : ℕ} (M : GMatch k m n)
    (A : Costs (m + 1) n) (a : Fin n → ℝ)
    (hno_tie : ∀ c : Fin n, a c ≠ lastRow A c)
    (hno_tie_g : ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ →
      gcost M₁ (initRows A) (fun c => min (a c) (lastRow A c)) ≠
      gcost M₂ (initRows A) (fun c => min (a c) (lastRow A c))) :
    (∀ M' : GMatch k (m + 1) n, M' ≠ liftRowMatch M →
      gcost (liftRowMatch M) A a < gcost M' A a) ↔
    ((∀ M'' : GMatch k m n, M'' ≠ M →
      gcost M (initRows A) (fun c => min (a c) (lastRow A c)) <
      gcost M'' (initRows A) (fun c => min (a c) (lastRow A c))) ∧
     (∀ c : Fin n, M.toFun c = some none → a c < lastRow A c)) := by
  let g : Fin n → ℝ := fun c => min (a c) (lastRow A c)
  constructor
  · intro hopt1
    have hle1 : ∀ M' : GMatch k (m + 1) n, gcost (liftRowMatch M) A a ≤ gcost M' A a := by
      intro M'
      by_cases h : M' = liftRowMatch M
      · rw [h]
      · exact (hopt1 M' h).le
    obtain ⟨p, hp0, hpedge⟩ := exists_dual_potentials hle1
    -- Row `Fin.last m` is not used by `liftRowMatch M`, so `p (row (last m)) = 0`!
    have hplast : p (RVert.row (Fin.last m)) = 0 := by
      have h1 : p (RVert.row (Fin.last m)) ≤ p RVert.src + 0 :=
        hpedge RVert.src (RVert.row (Fin.last m)) 0 (by simp [rEdge, liftRowMatch_not_last M])
      have h2 : p RVert.src ≤ p (RVert.row (Fin.last m)) + 0 :=
        hpedge (RVert.row (Fin.last m)) RVert.src 0 (by simp [rEdge])
      linarith
    -- For every column `c`, `p (col c) ≤ min (a c) (lastRow A c) = g c`!
    have hpcol_le_g : ∀ c : Fin n, p (RVert.col c) ≤ g c := by
      intro c
      have ha_le : p (RVert.col c) ≤ a c := by
        have := hpedge RVert.src (RVert.col c) (a c) (by simp [rEdge])
        linarith
      have hb_le : p (RVert.col c) ≤ lastRow A c := by
        have := hpedge (RVert.row (Fin.last m)) (RVert.col c) (A (Fin.last m) c) (by simp [rEdge])
        change p (RVert.col c) ≤ A (Fin.last m) c
        linarith
      exact le_min ha_le hb_le
    -- For every ghost column `c` of `M`, `p (col c) = a c`, hence `a c ≤ lastRow A c`, hence `<`!
    have hghost_lt : ∀ c : Fin n, M.toFun c = some none → a c < lastRow A c := by
      intro c hc
      have hlift_c : (liftRowMatch M).toFun c = some none := by simp [liftRowMatch, hc]
      have h1 : p RVert.src ≤ p (RVert.col c) + (-a c) :=
        hpedge (RVert.col c) RVert.src (-a c) (by simp [rEdge, hlift_c])
      have h2 := hpcol_le_g c
      have hle : a c ≤ lastRow A c := by
        have : p (RVert.col c) ≤ lastRow A c := le_trans h2 (min_le_right _ _)
        linarith
      exact lt_of_le_of_ne hle (hno_tie c)
    -- Therefore `gcost M (initRows A) g = gcost (liftRowMatch M) A a`!
    have hcost_M : gcost M (initRows A) g = gcost (liftRowMatch M) A a := by
      rw [gcost_liftRowMatch]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases hc : M.toFun c with
      | none => rfl
      | some x =>
        cases x with
        | none => simp [g, min_eq_left (hghost_lt c hc).le]
        | some r => rfl
    refine ⟨?_, hghost_lt⟩
    -- Prove strict optimality of `M` in Graph 2 `(initRows A, g)`!
    intro M'' hne
    -- First show `gcost M (initRows A) g ≤ gcost M'' (initRows A) g` via duals `p`!
    have hduality : gcost (liftRowMatch M) A a ≤ gcost M'' (initRows A) g := by
      -- For every `c`, edge weight in `M''` ≥ `p (col c) - (row potential if ordinary else 0)`
      have hcol_lb : ∀ c : Fin n,
          (match M''.toFun c with
            | none => 0
            | some none => g c
            | some (some r) => initRows A r c) ≥
          (match M''.toFun c with
            | none => 0
            | some none => p (RVert.col c)
            | some (some r) => p (RVert.col c) - p (RVert.row r.castSucc)) := by
        intro c
        cases M''.toFun c with
        | none => exact le_refl 0
        | some x =>
          cases x with
          | none => exact hpcol_le_g c
          | some r =>
            have := hpedge (RVert.row r.castSucc) (RVert.col c) (A r.castSucc c) (by simp [rEdge])
            change p (RVert.col c) - p (RVert.row r.castSucc) ≤ A r.castSucc c
            linarith
      -- For `liftRowMatch M`, exact equality holds for every `c`!
      have hcol_eq : ∀ c : Fin n,
          (match (liftRowMatch M).toFun c with
            | none => 0
            | some none => a c
            | some (some r) => A r c) =
          (match (liftRowMatch M).toFun c with
            | none => 0
            | some none => p (RVert.col c)
            | some (some r) => p (RVert.col c) - p (RVert.row r)) := by
        intro c
        cases hc : (liftRowMatch M).toFun c with
        | none => rfl
        | some x =>
          cases x with
          | none =>
            have h1 := hpedge RVert.src (RVert.col c) (a c) (by simp [rEdge])
            have h2 := hpedge (RVert.col c) RVert.src (-a c) (by simp [rEdge, hc])
            linarith
          | some r =>
            have h1 := hpedge (RVert.row r) (RVert.col c) (A r c) (by simp [rEdge])
            have h2 := hpedge (RVert.col c) (RVert.row r) (-A r c) (by simp [rEdge, hc])
            linarith
      -- Rewrite the RHS sum of `p (col c)` and `- p (row r)`!
      have hrow_ge0 : ∀ r : Fin (m + 1), 0 ≤ p (RVert.row r) := fun r => by
        have := hpedge (RVert.row r) RVert.src 0 (by simp [rEdge]); linarith
      have hrow_unused : ∀ r : Fin (m + 1), r ∉ usedRows (liftRowMatch M) → p (RVert.row r) = 0 := by
        intro r hr
        have h1 := hpedge RVert.src (RVert.row r) 0 (by simp [rEdge, hr])
        linarith [hrow_ge0 r]
      have hcol_le_snk : ∀ c : Fin n, p (RVert.col c) ≤ p RVert.snk := fun c => by
        have := hpedge RVert.snk (RVert.col c) 0 (by simp [rEdge]); linarith
      have hcol_unused : ∀ c : Fin n, (liftRowMatch M).toFun c = none → p (RVert.col c) = p RVert.snk := by
        intro c hc
        have := hpedge (RVert.col c) RVert.snk 0 (by simp [rEdge, hc])
        linarith [hcol_le_snk c]
      -- Sum over all columns for `M''`:
      have hsum_M'' : (∑ c : Fin n, match M''.toFun c with
            | none => 0
            | some none => p (RVert.col c)
            | some (some r) => p (RVert.col c) - p (RVert.row r.castSucc)) =
          (∑ c ∈ Finset.univ.filter (fun c => (M''.toFun c).isSome), p (RVert.col c)) -
          (∑ r ∈ usedRows (liftRowMatch M''), p (RVert.row r)) := by
        have hsplit : ∀ c : Fin n,
            (match M''.toFun c with
              | none => 0
              | some none => p (RVert.col c)
              | some (some r) => p (RVert.col c) - p (RVert.row r.castSucc)) =
            (if (M''.toFun c).isSome then p (RVert.col c) else 0) -
            (match M''.toFun c with
              | some (some r) => p (RVert.row r.castSucc)
              | _ => 0) := by
          intro c; cases M''.toFun c with | none => simp | some x => cases x with | none => simp | some r => simp
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1
        have hflt : (∑ c : Fin n, match M''.toFun c with | some (some r) => p (RVert.row r.castSucc) | _ => 0) =
            ∑ c ∈ Finset.univ.filter (fun c : Fin n => ∃ r, M''.toFun c = some (some r)),
              (match M''.toFun c with | some (some r) => p (RVert.row r.castSucc) | _ => 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          cases hm : M''.toFun c with
          | none => rfl
          | some x => cases x with | none => rfl | some r => exact absurd ⟨r, hm⟩ hc
        rw [hflt]
        refine Finset.sum_bij (fun c hc => ((Finset.mem_filter.mp hc).2.choose).castSucc) ?_ ?_ ?_ ?_
        · intro c hc
          have hsp := (Finset.mem_filter.mp hc).2.choose_spec
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, by
            dsimp [liftRowMatch]
            generalize (Finset.mem_filter.mp hc).2.choose = r₀ at hsp ⊢
            rw [hsp]⟩⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          have h1 := (Finset.mem_filter.mp hc₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hc₂).2.choose_spec
          rw [Fin.castSucc_inj.mp heq] at h1
          exact M''.row_inj c₁ c₂ _ h1 h2
        · intro r hr
          obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hr).2
          simp only [liftRowMatch] at hc
          cases hm : M''.toFun c with
          | none => rw [hm] at hc; simp at hc
          | some x =>
            cases x with
            | none => rw [hm] at hc; simp at hc
            | some r₀ =>
              rw [hm] at hc; dsimp only at hc
              have hr0 : r₀.castSucc = r := Option.some.inj (Option.some.inj hc)
              refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₀, hm⟩⟩, ?_⟩
              have hmem : c ∈ Finset.univ.filter fun c' => ∃ r', M''.toFun c' = some (some r') :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨r₀, hm⟩⟩
              have hsp := (Finset.mem_filter.mp hmem).2.choose_spec
              rw [Option.some.inj (Option.some.inj (hsp.symm.trans hm)), hr0]
        · intro c hc
          have hsp := (Finset.mem_filter.mp hc).2.choose_spec
          generalize (Finset.mem_filter.mp hc).2.choose = r₀ at hsp ⊢
          rw [hsp]
      have hsum_M : (∑ c : Fin n, match (liftRowMatch M).toFun c with
            | none => 0
            | some none => p (RVert.col c)
            | some (some r) => p (RVert.col c) - p (RVert.row r)) =
          (∑ c ∈ Finset.univ.filter (fun c => ((liftRowMatch M).toFun c).isSome), p (RVert.col c)) -
          (∑ r ∈ usedRows (liftRowMatch M), p (RVert.row r)) := by
        have hsplit : ∀ c : Fin n,
            (match (liftRowMatch M).toFun c with
              | none => 0
              | some none => p (RVert.col c)
              | some (some r) => p (RVert.col c) - p (RVert.row r)) =
            (if ((liftRowMatch M).toFun c).isSome then p (RVert.col c) else 0) -
            (match (liftRowMatch M).toFun c with
              | some (some r) => p (RVert.row r)
              | _ => 0) := by
          intro c; cases (liftRowMatch M).toFun c with
          | none => simp | some x => cases x with | none => simp | some r => simp
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1
        have hflt : (∑ c : Fin n, match (liftRowMatch M).toFun c with | some (some r) => p (RVert.row r) | _ => 0) =
            ∑ c ∈ Finset.univ.filter (fun c : Fin n => ∃ r, (liftRowMatch M).toFun c = some (some r)),
              (match (liftRowMatch M).toFun c with | some (some r) => p (RVert.row r) | _ => 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          cases hm : (liftRowMatch M).toFun c with
          | none => rfl
          | some x => cases x with | none => rfl | some r => exact absurd ⟨r, hm⟩ hc
        rw [hflt]
        refine Finset.sum_bij (fun c hc => (Finset.mem_filter.mp hc).2.choose) ?_ ?_ ?_ ?_
        · intro c hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, (Finset.mem_filter.mp hc).2.choose_spec⟩⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          have h1 := (Finset.mem_filter.mp hc₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hc₂).2.choose_spec
          rw [heq] at h1
          exact (liftRowMatch M).row_inj c₁ c₂ _ h1 h2
        · intro r hr
          obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hr).2
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hc⟩⟩, ?_⟩
          have hmem : c ∈ Finset.univ.filter fun c' => ∃ r', (liftRowMatch M).toFun c' = some (some r') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨r, hc⟩⟩
          have hsp := (Finset.mem_filter.mp hmem).2.choose_spec
          exact Option.some.inj (Option.some.inj (hsp.symm.trans hc))
        · intro c hc
          have hsp := (Finset.mem_filter.mp hc).2.choose_spec
          generalize (Finset.mem_filter.mp hc).2.choose = r₀ at hsp ⊢
          rw [hsp]
      -- Compare row sums: `∑_{r ∈ usedRows (lift M'')} p r ≤ ∑_{r : Fin (m+1)} p r = ∑_{r ∈ usedRows (lift M)} p r`
      have hrow_cmp : ∑ r ∈ usedRows (liftRowMatch M''), p (RVert.row r) ≤
          ∑ r ∈ usedRows (liftRowMatch M), p (RVert.row r) := by
        calc ∑ r ∈ usedRows (liftRowMatch M''), p (RVert.row r)
            ≤ ∑ r : Fin (m + 1), p (RVert.row r) :=
              Finset.sum_le_univ_sum_of_nonneg hrow_ge0
          _ = ∑ r ∈ usedRows (liftRowMatch M), p (RVert.row r) := by
              symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => hrow_unused r hr
      -- Compare col sums: `∑_{c ∈ matched M} (p c - p snk) = ∑_c (p c - p snk) ≤ ∑_{c ∈ matched M''} (p c - p snk)`
      have hcol_cmp : ∑ c ∈ Finset.univ.filter (fun c => ((liftRowMatch M).toFun c).isSome), p (RVert.col c) ≤
          ∑ c ∈ Finset.univ.filter (fun c => (M''.toFun c).isSome), p (RVert.col c) := by
        have h1 : ∑ c ∈ Finset.univ.filter (fun c => ((liftRowMatch M).toFun c).isSome),
            (p RVert.snk - p (RVert.col c)) =
            ∑ c : Fin n, (p RVert.snk - p (RVert.col c)) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          have hnone : (liftRowMatch M).toFun c = none := Option.not_isSome_iff_eq_none.mp hc
          rw [hcol_unused c hnone, sub_self]
        have h2 : ∑ c ∈ Finset.univ.filter (fun c => (M''.toFun c).isSome),
            (p RVert.snk - p (RVert.col c)) ≤
            ∑ c : Fin n, (p RVert.snk - p (RVert.col c)) :=
          Finset.sum_le_univ_sum_of_nonneg fun c => sub_nonneg.mpr (hcol_le_snk c)
        rw [Finset.sum_sub_distrib, Finset.sum_const, (liftRowMatch M).card_eq] at h1
        rw [Finset.sum_sub_distrib, Finset.sum_const, M''.card_eq] at h2
        linarith
      calc gcost (liftRowMatch M) A a
          = ∑ c : Fin n, match (liftRowMatch M).toFun c with
              | none => 0
              | some none => p (RVert.col c)
              | some (some r) => p (RVert.col c) - p (RVert.row r) := by
            unfold gcost
            refine Finset.sum_congr rfl fun c _ => ?_
            have := hcol_eq c
            cases hm : (liftRowMatch M).toFun c with
            | none => simp
            | some x => cases x with | none => simpa [hm] using this | some r => simpa [hm] using this
        _ = (∑ c ∈ Finset.univ.filter (fun c => ((liftRowMatch M).toFun c).isSome), p (RVert.col c)) -
            (∑ r ∈ usedRows (liftRowMatch M), p (RVert.row r)) := hsum_M
        _ ≤ (∑ c ∈ Finset.univ.filter (fun c => (M''.toFun c).isSome), p (RVert.col c)) -
            (∑ r ∈ usedRows (liftRowMatch M''), p (RVert.row r)) := by linarith
        _ = ∑ c : Fin n, match M''.toFun c with
              | none => 0
              | some none => p (RVert.col c)
              | some (some r) => p (RVert.col c) - p (RVert.row r.castSucc) := hsum_M''.symm
        _ ≤ gcost M'' (initRows A) g := Finset.sum_le_sum fun c _ => hcol_lb c
    -- Upgrade `≤` to strict `<` using `hno_tie_g`!
    exact lt_of_le_of_ne (by linarith) (hno_tie_g M M'' hne.symm)
  · intro ⟨hopt2, hghost_lt⟩ M' hne
    have hcost_M : gcost (liftRowMatch M) A a = gcost M (initRows A) g := by
      rw [gcost_liftRowMatch]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases hc : M.toFun c with
      | none => rfl
      | some x =>
        cases x with
        | none => simp [g, min_eq_left (hghost_lt c hc).le]
        | some r => rfl
    rw [hcost_M]
    -- Map `M'` to `M'' : GMatch k m n` by turning any edge `(Fin.last m, c)` into `(g, c)`!
    let M'' : GMatch k m n :=
      { toFun := fun c => match M'.toFun c with
          | none => none
          | some none => some none
          | some (some r) =>
            if hr : r.val < m then some (some ⟨r.val, hr⟩) else some none
        card_eq := by
          have heq : (Finset.univ.filter fun c : Fin n =>
              (match M'.toFun c with
                | none => none
                | some none => some none
                | some (some r) => if hr : r.val < m then some (some (⟨r.val, hr⟩ : Fin m)) else some none).isSome) =
              Finset.univ.filter fun c : Fin n => (M'.toFun c).isSome := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases M'.toFun c with
            | none => simp
            | some x => cases x with | none => simp | some r => dsimp only; split_ifs <;> simp
          rw [heq, M'.card_eq]
        row_inj := by
          intro c₁ c₂ r h1 h2
          cases hm1 : M'.toFun c₁ with
          | none => rw [hm1] at h1; simp at h1
          | some x₁ =>
            cases x₁ with
            | none => rw [hm1] at h1; simp at h1
            | some r₁ =>
              rw [hm1] at h1; dsimp only at h1; split_ifs at h1 with hr1
              · cases hm2 : M'.toFun c₂ with
                | none => rw [hm2] at h2; simp at h2
                | some x₂ =>
                  cases x₂ with
                  | none => rw [hm2] at h2; simp at h2
                  | some r₂ =>
                    rw [hm2] at h2; dsimp only at h2; split_ifs at h2 with hr2
                    · have h1v : r₁.val = r.val := congrArg Fin.val (Option.some.inj (Option.some.inj h1))
                      have h2v : r₂.val = r.val := congrArg Fin.val (Option.some.inj (Option.some.inj h2))
                      have hr12 : r₁ = r₂ := Fin.ext (h1v.trans h2v.symm)
                      rw [hr12] at hm1
                      exact M'.row_inj c₁ c₂ r₂ hm1 hm2
                    · simp at h2
              · simp at h1 }
    have hle_M'' : gcost M'' (initRows A) g ≤ gcost M' A a := by
      refine Finset.sum_le_sum fun c _ => ?_
      simp only [M'']
      cases hm : M'.toFun c with
      | none => exact le_refl 0
      | some x =>
        cases x with
        | none => exact min_le_left _ _
        | some r =>
          dsimp only
          split_ifs with hr
          · exact le_refl _
          · have hrl : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega)
            rw [hrl]; exact min_le_right _ _
    by_cases heq : M'' = M
    · have hex : ∃ c₀ : Fin n, M'.toFun c₀ = some (some (Fin.last m)) ∧ M.toFun c₀ = some none := by
        by_contra hno; push Not at hno
        apply hne; apply GMatch.ext; funext c
        have hc := congrArg (fun X => X.toFun c) heq
        simp only [M'', liftRowMatch] at hc ⊢
        cases hm : M'.toFun c with
        | none => rw [hm] at hc; dsimp only at hc; rw [← hc]
        | some x =>
          cases x with
          | none => rw [hm] at hc; dsimp only at hc; rw [← hc]
          | some r =>
            rw [hm] at hc; dsimp only at hc
            split_ifs at hc with hr
            · rw [← hc]; rfl
            · have hrl : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega)
              subst hrl
              exact absurd hc.symm (hno c hm)
      obtain ⟨c₀, hc0', hc0M⟩ := hex
      have hlt_c0 : g c₀ < lastRow A c₀ := by
        simp only [g, min_eq_left (hghost_lt c₀ hc0M).le]; exact hghost_lt c₀ hc0M
      rw [← heq]
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ _, ?_⟩
      · simp only [M'']
        cases hm : M'.toFun c with
        | none => exact le_refl 0
        | some x =>
          cases x with
          | none => exact min_le_left _ _
          | some r =>
            dsimp only
            split_ifs with hr
            · exact le_refl _
            · have hrl : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega)
              rw [hrl]; exact min_le_right _ _
      · change (match match M'.toFun c₀ with
            | none => none
            | some none => some none
            | some (some r) => if hr : r.val < m then some (some ⟨r.val, hr⟩) else some none with
          | none => 0
          | some none => g c₀
          | some (some r) => initRows A r c₀) < _
        rw [hc0']
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
        exact hlt_c0
    · exact lt_of_lt_of_le (hopt2 M'' heq) hle_M''

/- ### Section 2: Column-addition combinatorial lemma (for Equation B) -/

private def initCols {m n : ℕ} (A : Costs m (n + 1)) : Costs m n :=
  fun r c => A r c.castSucc

private def initVec {n : ℕ} (a : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun c => a c.castSucc

/-- Extend a `k`-matching `M₀` on `n` columns by matching `Fin.last n` to `v` (ghost or unused row). -/
private def extendColMatch {k m n : ℕ} (M₀ : GMatch k m n) (v : Option (Fin m))
    (hv : ∀ r, v = some r → r ∉ usedRows M₀) : GMatch (k + 1) m (n + 1) where
  toFun c := if h : c.val < n then M₀.toFun ⟨c.val, h⟩ else some v
  card_eq := by
    have hsplit : (Finset.univ.filter fun c : Fin (n + 1) =>
        (if h : c.val < n then M₀.toFun ⟨c.val, h⟩ else some v).isSome) =
        insert (Fin.last n) ((Finset.univ.filter fun c : Fin n => (M₀.toFun c).isSome).map
          ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      by_cases hc : c.val < n
      · simp only [hc, ↓reduceDIte]
        have hne : c ≠ Fin.last n := fun h => by subst h; simp at hc
        simp only [hne, false_or]
        constructor
        · intro h; exact ⟨⟨c.val, hc⟩, h, Fin.ext rfl⟩
        · rintro ⟨c', hc', rfl⟩; exact hc'
      · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
        subst hcl; simp
    rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map, M₀.card_eq]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, not_exists, not_and]
    intro c _ heq; exact Fin.castSucc_ne_last c heq
  row_inj := by
    intro c₁ c₂ r h1 h2
    by_cases hc₁ : c₁.val < n <;> by_cases hc₂ : c₂.val < n
    · simp only [hc₁, hc₂, ↓reduceDIte] at h1 h2
      have := M₀.row_inj ⟨c₁.val, hc₁⟩ ⟨c₂.val, hc₂⟩ r h1 h2
      exact Fin.ext (congrArg (fun x : Fin n => x.val) this)
    · simp only [hc₁, hc₂, ↓reduceDIte] at h1 h2
      have hvr : v = some r := Option.some.inj h2
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨c₁.val, hc₁⟩, h1⟩⟩) (hv r hvr)
    · simp only [hc₁, hc₂, ↓reduceDIte] at h1 h2
      have hvr : v = some r := Option.some.inj h1
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨c₂.val, hc₂⟩, h2⟩⟩) (hv r hvr)
    · have h1l : c₁ = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c₁.isLt; omega)
      have h2l : c₂ = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c₂.isLt; omega)
      rw [h1l, h2l]

private lemma gcost_extendColMatch {k m n : ℕ} (M₀ : GMatch k m n) (v : Option (Fin m))
    (hv : ∀ r, v = some r → r ∉ usedRows M₀) (A : Costs m (n + 1)) (a : Fin (n + 1) → ℝ) :
    gcost (extendColMatch M₀ v hv) A a =
      gcost M₀ (initCols A) (initVec a) +
        match v with | none => a (Fin.last n) | some r => A r (Fin.last n) := by
  unfold gcost
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [extendColMatch, Fin.val_castSucc, c.isLt, ↓reduceDIte, Fin.eta, initCols, initVec]
  · simp only [extendColMatch, Fin.val_last, lt_irrefl, ↓reduceDIte]
    cases v <;> rfl

/-- Drop `Fin.last n` (when matched) from a `(k + 1)`-matching to get a `k`-matching on `n` columns. -/
private def dropMatchedLastCol {k m n : ℕ} (M : GMatch (k + 1) m (n + 1))
    (hlast : (M.toFun (Fin.last n)).isSome) : GMatch k m n where
  toFun c := M.toFun c.castSucc
  card_eq := by
    have hsplit : (Finset.univ.filter fun c : Fin (n + 1) => (M.toFun c).isSome) =
        insert (Fin.last n) ((Finset.univ.filter fun c : Fin n => (M.toFun c.castSucc).isSome).map
          ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      by_cases hc : c = Fin.last n
      · subst hc; simp [hlast]
      · simp only [hc, false_or]
        have hlt : c.val < n := by have := c.isLt; have : c.val ≠ n := fun h => hc (Fin.ext h); omega
        constructor
        · intro h; exact ⟨⟨c.val, hlt⟩, by simpa using h, Fin.ext rfl⟩
        · rintro ⟨c', hc', rfl⟩; exact hc'
    have hcard := M.card_eq
    rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map] at hcard
    · omega
    · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, not_exists, not_and]
      intro c _ heq; exact Fin.castSucc_ne_last c heq
  row_inj := fun c₁ c₂ r h1 h2 => Fin.castSucc_injective n (M.row_inj c₁.castSucc c₂.castSucc r h1 h2)

/-- Drop ANY matched column from a `(k + 1)`-matching whose `Fin.last n` is unmatched to get a `k`-matching on `n` columns. -/
private lemma exists_subMatch_of_unmatched_lastCol {k m n : ℕ} (M : GMatch (k + 1) m (n + 1))
    (hnone : M.toFun (Fin.last n) = none) (A : Costs m (n + 1)) (a : Fin (n + 1) → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (ha : ∀ j, 0 ≤ a j) :
    ∃ M₀ : GMatch k m n, gcost M₀ (initCols A) (initVec a) ≤ gcost M A a := by
  have hne : (Finset.univ.filter fun c : Fin n => (M.toFun c.castSucc).isSome).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (Finset.univ.filter fun c : Fin (n + 1) => (M.toFun c).isSome) = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases hc : c = Fin.last n
      · subst hc; simp [hnone]
      · have hlt : c.val < n := by have := c.isLt; have : c.val ≠ n := fun h => hc (Fin.ext h); omega
        have hmem := Finset.notMem_empty (⟨c.val, hlt⟩ : Fin n)
        rw [← hemp] at hmem; simpa using hmem
    have := M.card_eq; rw [h0] at this; simp at this
  obtain ⟨c₀, hc₀⟩ := hne
  have hc₀_some : (M.toFun c₀.castSucc).isSome := (Finset.mem_filter.mp hc₀).2
  let M₀ : GMatch k m n :=
    { toFun := fun c => if c = c₀ then none else M.toFun c.castSucc
      card_eq := by
        have h1 : (Finset.univ.filter fun c : Fin (n + 1) => (M.toFun c).isSome) =
            (Finset.univ.filter fun c : Fin n => (M.toFun c.castSucc).isSome).map
              ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          by_cases hc : c = Fin.last n
          · subst hc; simp [hnone]
          · have hlt : c.val < n := by have := c.isLt; have : c.val ≠ n := fun h => hc (Fin.ext h); omega
            constructor
            · intro h; exact ⟨⟨c.val, hlt⟩, by simpa using h, Fin.ext rfl⟩
            · rintro ⟨c', hc', rfl⟩; exact hc'
        have h2 : (Finset.univ.filter fun c : Fin n => (if c = c₀ then none else M.toFun c.castSucc).isSome) =
            (Finset.univ.filter fun c : Fin n => (M.toFun c.castSucc).isSome).erase c₀ := by
          ext c; by_cases hc : c = c₀ <;> simp [hc]
        have hcard := M.card_eq
        rw [h1, Finset.card_map] at hcard
        rw [h2, Finset.card_erase_of_mem hc₀, hcard]; omega
      row_inj := by
        intro c₁ c₂ r h1 h2
        by_cases hc1 : c₁ = c₀ <;> by_cases hc2 : c₂ = c₀ <;>
          simp only [hc1, hc2, ↓reduceIte] at h1 h2
        · exact absurd h1 (by simp)
        · exact absurd h1 (by simp)
        · exact absurd h2 (by simp)
        · exact Fin.castSucc_injective n (M.row_inj c₁.castSucc c₂.castSucc r h1 h2) }
  refine ⟨M₀, ?_⟩
  unfold gcost
  rw [Fin.sum_univ_castSucc, hnone]
  simp only [add_zero]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [M₀, initCols, initVec]
  split_ifs with hc
  · cases M.toFun c.castSucc with
    | none => exact le_refl 0
    | some x => cases x with | none => exact ha _ | some r => exact hA _ _
  · exact le_refl _

/-- **4-Line Combinatorial Lemma for Equation (B)**:
Given `(A, a)` with `A ≥ 0, a ≥ 0`, and `M₀` optimal on `(initCols A, initVec a)` with `R = usedRows M₀`,
every `(k + 1)`-matching using `(v, Fin.last n)` for `v ∈ {none} ∪ {some r | r ∉ R}` has cost
`≥ w(v, last) + gcost M₀`, achieved by `extendColMatch M₀ v`.
Hence `gMinCost (k + 1) A a` equals the minimum of:
- `B` (the minimum over matchings `M` with `M (last n) = none` or `some (some r)` for `r ∈ R`), and
- `X + gcost M₀`, where `X = min (a (last n)) (min_{r ∉ R} A r (last n))`. -/
private lemma gMinCost_lastCol_eq {k m n : ℕ} (hkn : k ≤ n)
    (A : Costs m (n + 1)) (a : Fin (n + 1) → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (ha : ∀ j, 0 ≤ a j)
    (M₀ : GMatch k m n) (hM₀ : ∀ M' : GMatch k m n, gcost M₀ (initCols A) (initVec a) ≤ gcost M' (initCols A) (initVec a)) :
    let R := usedRows M₀
    let X : ℝ := Finset.univ.inf' (⟨(none : Option (Fin m)), Finset.mem_univ _⟩)
      (fun v : Option (Fin m) => match v with
        | none => a (Fin.last n)
        | some r => if r ∈ R then a (Fin.last n) else A r (Fin.last n))
    let S_bad : Finset (GMatch (k + 1) m (n + 1)) :=
      Finset.univ.filter fun M => M.toFun (Fin.last n) = none ∨ ∃ r ∈ R, M.toFun (Fin.last n) = some (some r)
    (S_bad = ∅ → gMinCost (k + 1) (Nat.succ_le_succ hkn) A a = X + gcost M₀ (initCols A) (initVec a)) ∧
    (∀ hne : S_bad.Nonempty,
      let B := S_bad.inf' hne (fun M => gcost M A a)
      gcost M₀ (initCols A) (initVec a) ≤ B ∧
      gMinCost (k + 1) (Nat.succ_le_succ hkn) A a = min B (X + gcost M₀ (initCols A) (initVec a))) := by
  intro R X S_bad
  -- First: `X + gcost M₀` is achieved by `extendColMatch M₀ v*` for some valid `v*`!
  have hX_ach : ∃ M : GMatch (k + 1) m (n + 1), gcost M A a = X + gcost M₀ (initCols A) (initVec a) := by
    let fX : Option (Fin m) → ℝ := fun v =>
      match v with | none => a (Fin.last n) | some r => if r ∈ R then a (Fin.last n) else A r (Fin.last n)
    have hne_v : (Finset.univ : Finset (Option (Fin m))).Nonempty := ⟨none, Finset.mem_univ _⟩
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' hne_v fX
    cases v with
    | none =>
      refine ⟨extendColMatch M₀ none (fun r h => by simp at h), ?_⟩
      rw [gcost_extendColMatch]; dsimp only [X, fX] at hv ⊢; linarith
    | some r =>
      by_cases hr : r ∈ R
      · refine ⟨extendColMatch M₀ none (fun r' h => by simp at h), ?_⟩
        rw [gcost_extendColMatch]; dsimp only [X, fX] at hv ⊢; simp only [hr, ↓reduceIte] at hv; linarith
      · refine ⟨extendColMatch M₀ (some r) (fun r' h => by rw [← Option.some.inj h]; exact hr), ?_⟩
        rw [gcost_extendColMatch]; dsimp only [X, fX] at hv ⊢; simp only [hr, ↓reduceIte] at hv; linarith
  -- Second: EVERY `M ∉ S_bad` has `X + gcost M₀ ≤ gcost M A a`!
  have hgood_lb : ∀ M : GMatch (k + 1) m (n + 1), M ∉ S_bad →
      X + gcost M₀ (initCols A) (initVec a) ≤ gcost M A a := by
    intro M hM
    simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hM
    obtain ⟨hne_none, hnotR⟩ := hM
    have hsome : (M.toFun (Fin.last n)).isSome := Option.isSome_iff_ne_none.mpr hne_none
    let M₁ : GMatch k m n := dropMatchedLastCol M hsome
    have hM₁_le : gcost M₀ (initCols A) (initVec a) ≤ gcost M₁ (initCols A) (initVec a) := hM₀ M₁
    have hM_eq : gcost M A a = gcost M₁ (initCols A) (initVec a) +
        match M.toFun (Fin.last n) with
        | none => 0 | some none => a (Fin.last n) | some (some r) => A r (Fin.last n) := by
      unfold gcost; rw [Fin.sum_univ_castSucc]; rfl
    rw [hM_eq]
    cases hml : M.toFun (Fin.last n) with
    | none => exact absurd hml hne_none
    | some x =>
      cases x with
      | none =>
        have hX_le : X ≤ a (Fin.last n) := Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin m)))
        linarith
      | some r =>
        have hr : r ∉ R := fun h => hnotR r h hml
        have hX_le : X ≤ A r (Fin.last n) := by
          have := Finset.inf'_le (f := fun v : Option (Fin m) => match v with
            | none => a (Fin.last n) | some r' => if r' ∈ R then a (Fin.last n) else A r' (Fin.last n))
            (Finset.mem_univ (some r))
          simpa [hr] using this
        linarith
  -- Third: EVERY `M ∈ S_bad` has `gcost M₀ ≤ gcost M A a`!
  have hbad_lb : ∀ M ∈ S_bad, gcost M₀ (initCols A) (initVec a) ≤ gcost M A a := by
    intro M hM
    simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    rcases hM with hnone | ⟨r, _, hr⟩
    · obtain ⟨M₁, hM₁⟩ := exists_subMatch_of_unmatched_lastCol M hnone A a hA ha
      exact le_trans (hM₀ M₁) hM₁
    · have hsome : (M.toFun (Fin.last n)).isSome := by simp [hr]
      let M₁ := dropMatchedLastCol M hsome
      have hM_eq : gcost M A a = gcost M₁ (initCols A) (initVec a) + A r (Fin.last n) := by
        unfold gcost; rw [Fin.sum_univ_castSucc, hr]; rfl
      linarith [hM₀ M₁, hA r (Fin.last n)]
  constructor
  · intro hemp
    apply le_antisymm
    · obtain ⟨M, hM⟩ := hX_ach
      rw [← hM]; exact gMinCost_le _ A a M
    · obtain ⟨M, hM⟩ := exists_gMatch_eq_gMinCost (Nat.succ_le_succ hkn) A a
      rw [← hM]
      exact hgood_lb M (by rw [hemp]; exact Finset.notMem_empty M)
  · intro hne B
    refine ⟨Finset.le_inf' hne _ hbad_lb, ?_⟩
    apply le_antisymm
    · refine le_min ?_ ?_
      · obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_inf' hne (fun M => gcost M A a)
        dsimp only [B]; rw [hM_eq]; exact gMinCost_le _ A a M
      · obtain ⟨M, hM⟩ := hX_ach
        rw [← hM]; exact gMinCost_le _ A a M
    · obtain ⟨M, hM⟩ := exists_gMatch_eq_gMinCost (Nat.succ_le_succ hkn) A a
      rw [← hM]
      by_cases hmem : M ∈ S_bad
      · exact le_trans (min_le_left _ _) (Finset.inf'_le _ hmem)
      · exact le_trans (min_le_right _ _) (hgood_lb M hmem)

/-- Complementary characterization of when the unique optimal `(k + 1)`-matching uses `(g, Fin.last n)`. -/
private lemma opt_uses_last_ghost_iff {k m n : ℕ} (_hkn : k ≤ n)
    (A : Costs m (n + 1)) (a : Fin (n + 1) → ℝ)
    (M₀ : GMatch k m n)
    (hM₀ : ∀ M' : GMatch k m n, M' ≠ M₀ → gcost M₀ (initCols A) (initVec a) < gcost M' (initCols A) (initVec a)) :
    let R := usedRows M₀
    let S_bad : Finset (GMatch (k + 1) m (n + 1)) :=
      Finset.univ.filter fun M => M.toFun (Fin.last n) = none ∨ ∃ r ∈ R, M.toFun (Fin.last n) = some (some r)
    (∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
      ∀ M' : GMatch (k + 1) m (n + 1), M' ≠ M → gcost M A a < gcost M' A a) ↔
    ((∀ r : Fin m, r ∉ R → a (Fin.last n) < A r (Fin.last n)) ∧
     (∀ M ∈ S_bad, a (Fin.last n) + gcost M₀ (initCols A) (initVec a) < gcost M A a)) := by
  intro R S_bad
  let Mg : GMatch (k + 1) m (n + 1) := extendColMatch M₀ none (fun r h => by simp at h)
  have hMg_last : Mg.toFun (Fin.last n) = some none := by simp [Mg, extendColMatch]
  have hMg_cost : gcost Mg A a = a (Fin.last n) + gcost M₀ (initCols A) (initVec a) := by
    rw [gcost_extendColMatch]; ring
  constructor
  · rintro ⟨M, hMlast, hMopt⟩
    have hM_eq_Mg : M = Mg := by
      have hsome : (M.toFun (Fin.last n)).isSome := by simp [hMlast]
      let M₁ := dropMatchedLastCol M hsome
      have hM₁_eq : M₁ = M₀ := by
        by_contra hne
        have hlt := hM₀ M₁ hne
        have hcostM : gcost M A a = gcost M₁ (initCols A) (initVec a) + a (Fin.last n) := by
          unfold gcost; rw [Fin.sum_univ_castSucc, hMlast]; rfl
        have hne' : Mg ≠ M := fun h => hne (by
          apply GMatch.ext; funext c
          have := congrArg (fun X => X.toFun c.castSucc) h
          simpa [Mg, extendColMatch, M₁, dropMatchedLastCol] using this.symm)
        linarith [hMopt Mg hne']
      apply GMatch.ext; funext c
      by_cases hc : c.val < n
      · have h1 := congrArg (fun X => X.toFun ⟨c.val, hc⟩) hM₁_eq
        simpa [Mg, extendColMatch, M₁, dropMatchedLastCol, hc] using h1
      · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
        subst hcl; rw [hMlast, hMg_last]
    subst hM_eq_Mg
    refine ⟨fun r hr => ?_, fun M' hM' => ?_⟩
    · let Mr : GMatch (k + 1) m (n + 1) :=
        extendColMatch M₀ (some r) (fun r' h => by rw [← Option.some.inj h]; exact hr)
      have hne : Mr ≠ Mg := fun h => by
        have := congrArg (fun X => X.toFun (Fin.last n)) h
        simp [Mr, Mg, extendColMatch] at this
      have hlt := hMopt Mr hne
      rw [hMg_cost, gcost_extendColMatch] at hlt
      linarith
    · have hne : M' ≠ Mg := fun h => by
        subst h
        simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and, hMg_last] at hM'
        rcases hM' with h1 | ⟨r, _, h2⟩
        · simp at h1
        · simp at h2
      have hlt := hMopt M' hne
      linarith
  · rintro ⟨hlt_rows, hlt_bad⟩
    refine ⟨Mg, hMg_last, fun M' hne => ?_⟩
    rw [hMg_cost]
    by_cases hmem : M' ∈ S_bad
    · exact hlt_bad M' hmem
    · simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hmem
      obtain ⟨hne_none, hnotR⟩ := hmem
      have hsome : (M'.toFun (Fin.last n)).isSome := Option.isSome_iff_ne_none.mpr hne_none
      let M₁ := dropMatchedLastCol M' hsome
      have hM₁_le : gcost M₀ (initCols A) (initVec a) ≤ gcost M₁ (initCols A) (initVec a) := by
        by_cases h : M₁ = M₀
        · rw [h]
        · exact (hM₀ M₁ h).le
      have hM'_eq : gcost M' A a = gcost M₁ (initCols A) (initVec a) +
          match M'.toFun (Fin.last n) with
          | none => 0 | some none => a (Fin.last n) | some (some r) => A r (Fin.last n) := by
        unfold gcost; rw [Fin.sum_univ_castSucc]; rfl
      rw [hM'_eq]
      cases hml : M'.toFun (Fin.last n) with
      | none => exact absurd hml hne_none
      | some x =>
        cases x with
        | none =>
          have hne1 : M₁ ≠ M₀ := fun h => hne (by
            apply GMatch.ext; funext c
            by_cases hc : c.val < n
            · have := congrArg (fun X => X.toFun ⟨c.val, hc⟩) h
              simpa [Mg, extendColMatch, M₁, dropMatchedLastCol, hc] using this
            · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
              subst hcl; rw [hml, hMg_last])
          linarith [hM₀ M₁ hne1]
        | some r =>
          have hr : r ∉ R := fun h => hnotR r h hml
          linarith [hlt_rows r hr]

/- ### Section 3: Polynomial Newton-basis extraction (Lemma 3) -/

/-- Falling factorial `(M : ℝ) * (M - 1) * ... * (M - j + 1)`. -/
private def rFall (M : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => rFall M j * ((M : ℝ) - j)

private lemma rFall_pos {M j : ℕ} (hj : j ≤ M) : 0 < rFall M j := by
  induction j with
  | zero => simp [rFall]
  | succ j ih =>
    simp only [rFall]
    have h1 : 0 < rFall M j := ih (by omega)
    have h2 : (0 : ℝ) < (M : ℝ) - j := by
      have : (j : ℝ) < M := Nat.cast_lt.mpr (by omega); linarith
    positivity

/-- Falling polynomial `∏_{t < j} (M - t - X)` in `ℝ[X]`. -/
private def fallPoly (M : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => fallPoly M j * (C ((M : ℝ) - j) - X)

private lemma natDegree_fallPoly_le (M j : ℕ) : (fallPoly M j).natDegree ≤ j := by
  induction j with
  | zero => simp [fallPoly]
  | succ j ih =>
    simp only [fallPoly]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hdeg1 : (C ((M : ℝ) - j) - X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, max_eq_right (Nat.zero_le 1), le_refl]
    omega

private lemma eval_fallPoly_nat (M j h : ℕ) (hh : h ≤ M) :
    (fallPoly M j).eval (h : ℝ) = rFall (M - h) j := by
  induction j with
  | zero => simp [fallPoly, rFall]
  | succ j ih =>
    simp only [fallPoly, rFall, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, ih]
    congr 1
    rw [Nat.cast_sub hh]; ring

private lemma eval_fallPoly_eq_zero {M j t : ℕ} (ht : t < j) :
    (fallPoly M j).eval ((M : ℝ) - t) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [fallPoly, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    by_cases h : t = j
    · subst h; simp
    · rw [ih (by omega), zero_mul]

private lemma eval_fallPoly_self_pos {M j : ℕ} :
    0 < (fallPoly M j).eval ((M : ℝ) - j) := by
  induction j with
  | zero => simp [fallPoly]
  | succ j ih =>
    -- Evaluate `fallPoly M (j + 1)` at `M - (j + 1)`: product of `j + 1 - t > 0` for `t ≤ j`
    suffices ∀ r : ℕ, r ≤ j + 1 → 0 < (fallPoly M r).eval ((M : ℝ) - (j + 1 : ℕ)) by
      exact this (j + 1) (le_refl _)
    intro r
    induction r with
    | zero => intro _; simp [fallPoly]
    | succ r ihr =>
      intro hr
      simp only [fallPoly, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      have h1 : 0 < (fallPoly M r).eval ((M : ℝ) - (j + 1 : ℕ)) := ihr (by omega)
      have h2 : (0 : ℝ) < (M : ℝ) - r - ((M : ℝ) - (j + 1 : ℕ)) := by
        have : (r : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      positivity

/-- Newton basis polynomial `p_j(X) = X^{k - j} * fallPoly M j`. -/
private def newtonP (k M j : ℕ) : ℝ[X] := X ^ (k - j) * fallPoly M j

private lemma natDegree_newtonP_le {k M j : ℕ} (hj : j ≤ k) : (newtonP k M j).natDegree ≤ k := by
  unfold newtonP
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h1 : (X ^ (k - j) : ℝ[X]).natDegree ≤ k - j := Polynomial.natDegree_X_pow_le (k - j)
  have h2 := natDegree_fallPoly_le M j
  omega

/-- Linear independence of `newtonP k M 0, ..., newtonP k M k` over `ℝ` when `k ≤ M`! -/
private lemma newtonP_linear_indep {k M : ℕ} (hkM : k ≤ M) (c : ℕ → ℝ)
    (h0 : ∑ j ∈ Finset.range (k + 1), C (c j) * newtonP k M j = 0) :
    ∀ j ≤ k, c j = 0 := by
  -- First prove `c j = 0` for all `j < k` by strong induction on `j`, evaluating at `X = M - j`!
  have hlt : ∀ j < k, c j = 0 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hjk
      have hev := congrArg (Polynomial.eval ((M : ℝ) - j)) h0
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero] at hev
      have hsingle : (∑ r ∈ Finset.range (k + 1), c r * (newtonP k M r).eval ((M : ℝ) - j)) =
          c j * (newtonP k M j).eval ((M : ℝ) - j) := by
        refine Finset.sum_eq_single j (fun r hr hne => ?_) (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)
        rcases lt_or_gt_of_ne hne with hlt_r | hgt_r
        · rw [ih r hlt_r (by omega), zero_mul]
        · simp only [newtonP, Polynomial.eval_mul, eval_fallPoly_eq_zero hgt_r, mul_zero]
      rw [hsingle] at hev
      have hpos : 0 < (newtonP k M j).eval ((M : ℝ) - j) := by
        simp only [newtonP, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
        have h1 : (0 : ℝ) < (M : ℝ) - j := by
          have : (j : ℝ) < M := Nat.cast_lt.mpr (by omega); linarith
        exact mul_pos (pow_pos h1 _) eval_fallPoly_self_pos
      rcases mul_eq_zero.mp hev with hcj | hp0
      · exact hcj
      · linarith
  -- Now evaluate at `X = 0` to get `c k = 0`!
  intro j hjk
  by_cases hj : j < k
  · exact hlt j hj
  · have hjeq : j = k := by omega
    rw [hjeq]
    have hev := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero] at hev
    have hsingle : (∑ r ∈ Finset.range (k + 1), c r * (newtonP k M r).eval 0) =
        c k * (newtonP k M k).eval 0 := by
      refine Finset.sum_eq_single k (fun r hr hne => ?_) (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)
      have hrk : r < k := by rw [Finset.mem_range] at hr; omega
      rw [hlt r hrk, zero_mul]
    rw [hsingle] at hev
    have hpos : 0 < (newtonP k M k).eval 0 := by
      simp only [newtonP, Nat.sub_self, pow_zero, one_mul]
      have := eval_fallPoly_nat M k 0 (Nat.zero_le M)
      simp only [Nat.cast_zero, Nat.sub_zero] at this
      rw [this]; exact rFall_pos hkM
    rcases mul_eq_zero.mp hev with hck | hp0
    · exact hck
    · linarith

/-- **Lemma 3 (Polynomial-to-Recursion Extraction)**:
If `F, E : ℕ → ℝ` satisfy the polynomial identity (A)+(B) at all `M + 1` integers `h ∈ {0, ..., M}`,
then `(F, E)` satisfies every off-diagonal and diagonal equation of recursion `(41)`! -/
private lemma poly_eval_implies_rec {k M n : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) (hkn : k ≤ n)
    (z : ℝ) (F E : ℕ → ℝ)
    (heval : ∀ h : ℕ, h ≤ M →
      (∑ j ∈ Finset.range (k + 1),
        ((h : ℝ) ^ (k - j) * rFall (M - h) j / rFall M j) * F (k - j)) -
      (∑ j ∈ Finset.range k,
        ((h : ℝ) ^ (k - 1 - j) * rFall (M - h) j / rFall M j) * E (k - 1 - j)) =
      (z / (n : ℝ)) * (∑ j ∈ Finset.range k,
        (((k - j : ℕ) : ℝ) * (h : ℝ) ^ (k - 1 - j) * rFall (M - h) j / rFall M j) * F (k - j))) :
    (∀ j : ℕ, j < k →
      (((M - j : ℕ) : ℝ) * (n : ℝ) - ((k - j : ℕ) : ℝ) * z) * F (k - j) =
        (n : ℝ) * E (k - 1 - j) +
          if j = 0 then 0
          else ((k - j + 1 : ℕ) : ℝ) * ((M - j : ℕ) : ℝ) * z * F (k - j + 1) +
            ((M - j : ℕ) : ℝ) * (n : ℝ) * E (k - j)) ∧
    ((n : ℝ) * F 0 = z * F 1 + (n : ℝ) * E 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  -- Express the polynomial `P(X) = ∑_{j ≤ k} c_j * newtonP k M j` of degree ≤ k!
  -- Recall for `r < k`: `((M : ℝ) - r) * newtonP (k - 1) M r = newtonP k M r + newtonP k M (r + 1)`!
  have hq_rel : ∀ r < k,
      C ((M : ℝ) - r) * newtonP (k - 1) M r = newtonP k M r + newtonP k M (r + 1) := by
    intro r hr
    simp only [newtonP, fallPoly]
    have h1 : k - r = (k - 1 - r) + 1 := by omega
    have h2 : k - (r + 1) = k - 1 - r := by omega
    rw [h1, h2, pow_succ]
    ring
  -- Let `A r = (E (k - 1 - r) + (z / n) * (k - r) * F (k - r)) / (rFall M r * (M - r))` for `r < k`!
  let A : ℕ → ℝ := fun r =>
    (E (k - 1 - r) + (z / (n : ℝ)) * ((k - r : ℕ) : ℝ) * F (k - r)) / (rFall M r * ((M : ℝ) - r))
  let c : ℕ → ℝ := fun j =>
    F (k - j) / rFall M j - (if j < k then A j else 0) - (if 0 < j then A (j - 1) else 0)
  let P : ℝ[X] := ∑ j ∈ Finset.range (k + 1), C (c j) * newtonP k M j
  have hP_deg : P.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 := natDegree_newtonP_le (k := k) (M := M) (j := j) (by rw [Finset.mem_range] at hj; omega)
    simp only [Polynomial.natDegree_C, zero_add]; exact h1
  -- Show `P(X)` equals the polynomial whose evaluation at every `h ≤ M` is `0`!
  have hP_eq : P = (∑ j ∈ Finset.range (k + 1), C (F (k - j) / rFall M j) * newtonP k M j) -
      ∑ r ∈ Finset.range k,
        C ((E (k - 1 - r) + (z / (n : ℝ)) * ((k - r : ℕ) : ℝ) * F (k - r)) / rFall M r) *
          newtonP (k - 1) M r := by
    -- Rewrite the second sum using `C ((M - r)⁻¹) * (newtonP k M r + newtonP k M (r + 1))`
    have hterm : ∀ r ∈ Finset.range k,
        C ((E (k - 1 - r) + (z / (n : ℝ)) * ((k - r : ℕ) : ℝ) * F (k - r)) / rFall M r) *
          newtonP (k - 1) M r =
        C (A r) * newtonP k M r + C (A r) * newtonP k M (r + 1) := by
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      have hMr : ((M : ℝ) - r) ≠ 0 := by
        have : (r : ℝ) < M := Nat.cast_lt.mpr (by omega); linarith
      have hsplit : (E (k - 1 - r) + (z / (n : ℝ)) * ((k - r : ℕ) : ℝ) * F (k - r)) / rFall M r =
          A r * ((M : ℝ) - r) := by
        dsimp only [A]; field_simp [hMr, (rFall_pos (M := M) (j := r) (by omega)).ne']
      rw [hsplit, map_mul, mul_assoc, hq_rel r hrk, mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Reindex `∑_{r < k} C (A r) * newtonP k M (r + 1)` as `∑_{j ≤ k} if 0 < j then C (A (j-1)) * newtonP k M j else 0`
    have hsum1 : ∑ r ∈ Finset.range k, C (A r) * newtonP k M r =
        ∑ j ∈ Finset.range (k + 1), C (if j < k then A j else 0) * newtonP k M j := by
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r hr => by simp [Finset.mem_range.mp hr]
    have hsum2 : ∑ r ∈ Finset.range k, C (A r) * newtonP k M (r + 1) =
        ∑ j ∈ Finset.range (k + 1), C (if 0 < j then A (j - 1) else 0) * newtonP k M j := by
      rw [Finset.sum_range_succ']
      simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r _ => by simp
    rw [hsum1, hsum2]
    dsimp only [P, c]
    simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  -- Evaluate `P` at every `h ∈ Finset.range (M + 1)`: equals `0`!
  have hP_eval0 : ∀ h : ℕ, h ≤ M → P.eval (h : ℝ) = 0 := by
    intro h hh
    rw [hP_eq, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    have hs1 : (∑ j ∈ Finset.range (k + 1), (C (F (k - j) / rFall M j) * newtonP k M j).eval (h : ℝ)) =
        ∑ j ∈ Finset.range (k + 1), ((h : ℝ) ^ (k - j) * rFall (M - h) j / rFall M j) * F (k - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [newtonP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, eval_fallPoly_nat M j h hh]
      ring
    have hs2 : (∑ r ∈ Finset.range k,
        (C ((E (k - 1 - r) + (z / (n : ℝ)) * ((k - r : ℕ) : ℝ) * F (k - r)) / rFall M r) *
          newtonP (k - 1) M r).eval (h : ℝ)) =
        (∑ j ∈ Finset.range k, ((h : ℝ) ^ (k - 1 - j) * rFall (M - h) j / rFall M j) * E (k - 1 - j)) +
        (z / (n : ℝ)) * (∑ j ∈ Finset.range k,
          (((k - j : ℕ) : ℝ) * (h : ℝ) ^ (k - 1 - j) * rFall (M - h) j / rFall M j) * F (k - j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [newtonP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, eval_fallPoly_nat M r h hh]
      ring
    rw [hs1, hs2]
    linarith [heval h hh]
  -- Since `P.natDegree ≤ k < M + 1` and `P` vanishes on `M + 1` distinct reals, `P = 0`!
  have hP_zero : P = 0 := by
    let S : Finset ℝ := (Finset.range (M + 1)).image (fun h : ℕ => (h : ℝ))
    have hScard : S.card = M + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hdeg_lt : P.natDegree < S.card := by omega
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S ?_ hdeg_lt
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    exact hP_eval0 h (by rw [Finset.mem_range] at hh; omega)
  -- By linear independence of `newtonP k M 0 .. k`, `c j = 0` for all `j ≤ k`!
  have hc0 : ∀ j ≤ k, c j = 0 := newtonP_linear_indep hkM c hP_zero
  -- Unpack `c j = 0` for `j < k` and `j = k`!
  constructor
  · intro j hjk
    have hcj := hc0 j hjk.le
    dsimp only [c, A] at hcj
    simp only [hjk, ↓reduceIte] at hcj
    have hrf_pos : 0 < rFall M j := rFall_pos (by omega)
    have hMj_pos : (0 : ℝ) < (M : ℝ) - j := by
      have : (j : ℝ) < M := Nat.cast_lt.mpr (by omega); linarith
    have hMj_cast : ((M - j : ℕ) : ℝ) = (M : ℝ) - j := Nat.cast_sub (by omega)
    rw [hMj_cast]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [lt_irrefl, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.sub_zero] at hcj ⊢
      have hrf0 : rFall M 0 = 1 := rfl
      rw [hrf0] at hcj
      have hMpos : (0 : ℝ) < (M : ℝ) := by simpa using hMj_pos
      have hmul : ((M : ℝ) * (n : ℝ)) *
          (F k / 1 - (E (k - 1) + z / (n : ℝ) * (k : ℝ) * F k) / (1 * (M : ℝ))) = 0 := by
        rw [hcj, mul_zero]
      have hsimp : (M : ℝ) * (n : ℝ) *
          (F k / 1 - (E (k - 1) + z / (n : ℝ) * (k : ℝ) * F k) / (1 * (M : ℝ))) =
          ((M : ℝ) * (n : ℝ) - (k : ℝ) * z) * F k - (n : ℝ) * E (k - 1) := by
        field_simp [hMpos.ne', hn_pos.ne']; ring
      linarith
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      simp only [hj_pos, ↓reduceIte] at hcj
      simp only [hj0, ↓reduceIte]
      have hrf_prev : rFall M j = rFall M (j - 1) * ((M : ℝ) - ((j - 1 : ℕ) : ℝ)) := by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        rfl
      have hrf_prev_pos : 0 < rFall M (j - 1) := rFall_pos (by omega)
      have hMjm1_pos : (0 : ℝ) < (M : ℝ) - ((j - 1 : ℕ) : ℝ) := by
        have : ((j - 1 : ℕ) : ℝ) < M := Nat.cast_lt.mpr (by omega); linarith
      have hk1 : k - 1 - (j - 1) = k - j := by omega
      have hk2 : k - (j - 1) = k - j + 1 := by omega
      rw [hk1, hk2, ← hrf_prev] at hcj
      have hmul : (rFall M j * ((M : ℝ) - j) * (n : ℝ)) *
          (F (k - j) / rFall M j -
            (E (k - 1 - j) + z / (n : ℝ) * ((k - j : ℕ) : ℝ) * F (k - j)) / (rFall M j * ((M : ℝ) - j)) -
            (E (k - j) + z / (n : ℝ) * ((k - j + 1 : ℕ) : ℝ) * F (k - j + 1)) / rFall M j) = 0 := by
        rw [hcj, mul_zero]
      have hsimp : rFall M j * ((M : ℝ) - j) * (n : ℝ) *
          (F (k - j) / rFall M j -
            (E (k - 1 - j) + z / (n : ℝ) * ((k - j : ℕ) : ℝ) * F (k - j)) / (rFall M j * ((M : ℝ) - j)) -
            (E (k - j) + z / (n : ℝ) * ((k - j + 1 : ℕ) : ℝ) * F (k - j + 1)) / rFall M j) =
          (((M : ℝ) - j) * (n : ℝ) - ((k - j : ℕ) : ℝ) * z) * F (k - j) -
          ((n : ℝ) * E (k - 1 - j) +
            ((k - j + 1 : ℕ) : ℝ) * ((M : ℝ) - j) * z * F (k - j + 1) +
            ((M : ℝ) - j) * (n : ℝ) * E (k - j)) := by
        field_simp [hrf_pos.ne', hMj_pos.ne', hn_pos.ne']; ring
      linarith
  · have hck := hc0 k (le_refl k)
    dsimp only [c, A] at hck
    have hk_pos : 0 < k := by omega
    simp only [lt_irrefl, ↓reduceIte, hk_pos, Nat.sub_self, sub_zero] at hck
    have hrf_k : rFall M k = rFall M (k - 1) * ((M : ℝ) - ((k - 1 : ℕ) : ℝ)) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
    have hrf_pos : 0 < rFall M k := rFall_pos hkM
    have hk2 : k - (k - 1) = 1 := by omega
    rw [hk2, ← hrf_k] at hck
    have hmul : (rFall M k * (n : ℝ)) *
        (F 0 / rFall M k - (E 0 + z / (n : ℝ) * ((1 : ℕ) : ℝ) * F 1) / rFall M k) = 0 := by
      rw [hck, mul_zero]
    have hsimp : rFall M k * (n : ℝ) *
        (F 0 / rFall M k - (E 0 + z / (n : ℝ) * ((1 : ℕ) : ℝ) * F 1) / rFall M k) =
        (n : ℝ) * F 0 - (z * F 1 + (n : ℝ) * E 0) := by
      simp only [Nat.cast_one]
      field_simp [hrf_pos.ne', hn_pos.ne']; ring
    linarith

/- ### Section 4: Explicit rational recursion table `Lrec` and analytic power-series extension -/

/-- Explicit rational function table defined by recursion `(41)` for `0 ≤ j ≤ i ≤ k`. -/
def Lrec (k m n : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | i + 1, j =>
    if j < i + 1 then
      let prev_row := Lrec k m n z i
      let num : ℂ := ((n - k + (i + 1) : ℕ) : ℂ) * prev_row j +
        if j = 0 then 0
        else (((i + 1) - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * Lrec k m n z (i + 1) (j - 1) +
          ((m - j : ℕ) : ℂ) * ((n - k + (i + 1) : ℕ) : ℂ) * prev_row (j - 1)
      num / (((m - j : ℕ) : ℂ) * ((n - k + (i + 1) : ℕ) : ℂ) - (((i + 1) - j : ℕ) : ℂ) * z)
    else
      (z * Lrec k m n z (i + 1) i + ((n - k + (i + 1) : ℕ) : ℂ) * Lrec k m n z i i) /
        ((n - k + (i + 1) : ℕ) : ℂ)
termination_by i j => (i, j)
decreasing_by all_goals (try simp_wf); all_goals omega

lemma Lrec_eq_spec {k m n : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < ((m : ℝ) * n) / k) :
    Lrec k m n z 0 0 = 1 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * Lrec k m n z i j =
        ((n - k + i : ℕ) : ℂ) * Lrec k m n z (i - 1) j +
          if j = 0 then 0
          else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * Lrec k m n z i (j - 1) +
            ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * Lrec k m n z (i - 1) (j - 1)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k →
      ((n - k + i : ℕ) : ℂ) * Lrec k m n z i i =
        z * Lrec k m n z i (i - 1) + ((n - k + i : ℕ) : ℂ) * Lrec k m n z (i - 1) (i - 1)) := by
  refine ⟨by simp [Lrec], ?_, ?_⟩
  · intro i hi hik j hji
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hden : (((m - j : ℕ) : ℂ) * ((n - k + (i' + 1) : ℕ) : ℂ) -
        (((i' + 1) - j : ℕ) : ℂ) * z) ≠ 0 :=
      rec_denom_ne_zero (by omega) hkm hkn hik hji hz
    rw [Lrec]
    simp only [hji, ↓reduceIte]
    exact mul_div_cancel₀ _ hden
  · intro i hi hik
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hden : ((n - k + (i' + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Lrec]
    simp only [lt_irrefl, ↓reduceIte]
    exact mul_div_cancel₀ _ hden

private lemma Lrec_unique {k m n : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < ((m : ℝ) * n) / k) (L : ℕ → ℕ → ℂ)
    (h00 : L 0 0 = 1)
    (hoff : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
        ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
          if j = 0 then 0
          else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
            ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1))
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ((n - k + i : ℕ) : ℂ) * L i i =
        z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) :
    ∀ i ≤ k, ∀ j ≤ i, L i j = Lrec k m n z i j := by
  obtain ⟨r00, roff, rdiag⟩ := Lrec_eq_spec hk hkm hkn hz
  intro i
  induction i with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by omega
    subst hj0; rw [h00, r00]
  | succ i ihi =>
    intro hik
    have hlt : ∀ j < i + 1, L (i + 1) j = Lrec k m n z (i + 1) j := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hden : (((m - 0 : ℕ) : ℂ) * ((n - k + (i + 1) : ℕ) : ℂ) -
            (((i + 1) - 0 : ℕ) : ℂ) * z) ≠ 0 :=
          rec_denom_ne_zero (by omega) hkm hkn hik hj hz
        apply mul_left_cancel₀ hden
        rw [hoff (i + 1) (by omega) hik 0 hj, roff (i + 1) (by omega) hik 0 hj]
        simp only [Nat.add_sub_cancel, ↓reduceIte, ihi (by omega) 0 (by omega)]
      | succ j ihj =>
        intro hj
        have hden : (((m - (j + 1) : ℕ) : ℂ) * ((n - k + (i + 1) : ℕ) : ℂ) -
            (((i + 1) - (j + 1) : ℕ) : ℂ) * z) ≠ 0 :=
          rec_denom_ne_zero (by omega) hkm hkn hik hj hz
        apply mul_left_cancel₀ hden
        rw [hoff (i + 1) (by omega) hik (j + 1) hj, roff (i + 1) (by omega) hik (j + 1) hj]
        simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [ihi (by omega) (j + 1) (by omega), ihj (by omega), ihi (by omega) j (by omega)]
    intro j hji
    by_cases hj : j < i + 1
    · exact hlt j hj
    · have hjeq : j = i + 1 := by omega
      subst hjeq
      have hden : ((n - k + (i + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hden
      rw [hdiag (i + 1) (by omega) hik, rdiag (i + 1) (by omega) hik]
      simp only [Nat.add_sub_cancel]
      rw [hlt i (by omega), ihi (by omega) i (le_refl i)]

private lemma Lrec_analyticOnNhd {k m n : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) :
    ∀ i ≤ k, ∀ j ≤ i,
      AnalyticOnNhd ℂ (fun z => Lrec k m n z i j) (Metric.ball 0 (((m : ℝ) * n) / k)) := by
  intro i
  induction i with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [Lrec] using (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ)) (s := Metric.ball 0 (((m : ℝ) * n) / k)))
  | succ i ihi =>
    intro hik
    have hlt : ∀ j < i + 1,
        AnalyticOnNhd ℂ (fun z => Lrec k m n z (i + 1) j) (Metric.ball 0 (((m : ℝ) * n) / k)) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hfun : (fun z => Lrec k m n z (i + 1) 0) = fun z =>
            (((n - k + (i + 1) : ℕ) : ℂ) * Lrec k m n z i 0) /
            (((m - 0 : ℕ) : ℂ) * ((n - k + (i + 1) : ℕ) : ℂ) - (((i + 1) - 0 : ℕ) : ℂ) * z) := by
          funext z; rw [Lrec]; simp
        rw [hfun]
        refine AnalyticOnNhd.div (analyticOnNhd_const.mul (ihi (by omega) 0 (by omega)))
          (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)) ?_
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact rec_denom_ne_zero (by omega) hkm hkn hik hj hz
      | succ j ihj =>
        intro hj
        have hfun : (fun z => Lrec k m n z (i + 1) (j + 1)) = fun z =>
            (((n - k + (i + 1) : ℕ) : ℂ) * Lrec k m n z i (j + 1) +
              ((((i + 1) - (j + 1) + 1 : ℕ) : ℂ) * ((m - (j + 1) : ℕ) : ℂ) * z * Lrec k m n z (i + 1) j +
               ((m - (j + 1) : ℕ) : ℂ) * ((n - k + (i + 1) : ℕ) : ℂ) * Lrec k m n z i j)) /
            (((m - (j + 1) : ℕ) : ℂ) * ((n - k + (i + 1) : ℕ) : ℂ) - (((i + 1) - (j + 1) : ℕ) : ℂ) * z) := by
          funext z; rw [Lrec]; simp only [hj, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        rw [hfun]
        refine AnalyticOnNhd.div
          ((analyticOnNhd_const.mul (ihi (by omega) (j + 1) (by omega))).add
            (((analyticOnNhd_const.mul analyticOnNhd_id).mul (ihj (by omega))).add
              (analyticOnNhd_const.mul (ihi (by omega) j (by omega)))))
          (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)) ?_
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact rec_denom_ne_zero (by omega) hkm hkn hik hj hz
    intro j hji
    by_cases hj : j < i + 1
    · exact hlt j hj
    · have hjeq : j = i + 1 := by omega
      subst hjeq
      have hfun : (fun z => Lrec k m n z (i + 1) (i + 1)) = fun z =>
          (z * Lrec k m n z (i + 1) i + ((n - k + (i + 1) : ℕ) : ℂ) * Lrec k m n z i i) /
          ((n - k + (i + 1) : ℕ) : ℂ) := by
        funext z; rw [Lrec]; simp
      rw [hfun]
      refine AnalyticOnNhd.div
        ((analyticOnNhd_id.mul (hlt i (by omega))).add (analyticOnNhd_const.mul (ihi (by omega) i (le_refl i))))
        analyticOnNhd_const (fun _ _ => Nat.cast_ne_zero.mpr (by omega))

/-- Elementary Taylor remainder bound for `e^{-u}` (`u ≥ 0`). -/
private lemma abs_exp_neg_sub_taylor_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - ∑ q ∈ Finset.range N, (-u) ^ q / (Nat.factorial q : ℝ)| ≤
      u ^ N / (Nat.factorial N : ℝ) := by
  induction N generalizing u with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ N ih =>
    let f : ℝ → ℝ := fun s =>
      Real.exp (-s) - ∑ q ∈ Finset.range (N + 1), (-s) ^ q / (Nat.factorial q : ℝ)
    let f' : ℝ → ℝ := fun s =>
      -(Real.exp (-s) - ∑ q ∈ Finset.range N, (-s) ^ q / (Nat.factorial q : ℝ))
    have hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
      intro s
      have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
        exact ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => ∑ q ∈ Finset.range (N + 1), (-x) ^ q / (Nat.factorial q : ℝ))
          (- ∑ q ∈ Finset.range N, (-s) ^ q / (Nat.factorial q : ℝ)) s := by
        have hfn : (fun x : ℝ => ∑ q ∈ Finset.range (N + 1), (-x) ^ q / (Nat.factorial q : ℝ)) =
            fun x => (∑ q ∈ Finset.range N, (-x) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) + 1 := by
          funext x; rw [Finset.sum_range_succ']; simp
        rw [hfn]
        have hsum : HasDerivAt (fun x => ∑ q ∈ Finset.range N, (-x) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ))
            (∑ q ∈ Finset.range N, -((-s) ^ q / (Nat.factorial q : ℝ))) s := by
          refine HasDerivAt.fun_sum fun q _ => ?_
          have hpow : HasDerivAt (fun x => (-x) ^ (q + 1)) ((((q + 1 : ℕ) : ℝ) * (-s) ^ q) * (-1)) s :=
            (hasDerivAt_pow (q + 1) (-s)).comp s (hasDerivAt_neg s)
          refine (hpow.div_const (Nat.factorial (q + 1) : ℝ)).congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
          have hqf : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
          field_simp [hq1, hqf]
        simpa [Finset.sum_neg_distrib] using hsum.add_const (1 : ℝ)
      exact (h1.sub h2).congr_deriv (by dsimp only [f']; ring)
    have hf0 : f 0 = 0 := by
      simp only [f, neg_zero, Real.exp_zero, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_pow (Nat.succ_ne_zero _), zero_div, Finset.sum_const_zero, zero_add, sub_self]
    have hftc : f u - f 0 = ∫ s in (0 : ℝ)..u, f' s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (Continuous.intervalIntegrable (by fun_prop) 0 u)).symm
    have hfu : f u = ∫ s in (0 : ℝ)..u, f' s := by linarith
    have habs : |f u| ≤ ∫ s in (0 : ℝ)..u, s ^ N / (Nat.factorial N : ℝ) := by
      rw [hfu]
      calc |∫ s in (0 : ℝ)..u, f' s|
          ≤ ∫ s in (0 : ℝ)..u, |f' s| := intervalIntegral.abs_integral_le_integral_abs hu
        _ ≤ ∫ s in (0 : ℝ)..u, s ^ N / (Nat.factorial N : ℝ) := by
            refine intervalIntegral.integral_mono_on hu
              (Continuous.intervalIntegrable (by fun_prop) 0 u)
              (Continuous.intervalIntegrable (by fun_prop) 0 u) fun s hs => ?_
            simp only [f', abs_neg]; exact ih hs.1
    have hint_pow : ∫ s in (0 : ℝ)..u, s ^ N / (Nat.factorial N : ℝ) =
        u ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero]
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp
    linarith

/- ### Section 5: Exponential probability measures and merging/cone lemmas -/

private def expDensity (h : ℝ) (x : ℝ) : ENNReal :=
  if 0 ≤ x then ENNReal.ofReal (h * Real.exp (-h * x)) else 0

private lemma measurable_expDensity (h : ℝ) : Measurable (expDensity h) := by
  unfold expDensity
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private def expMeas (h : ℝ) : Measure ℝ :=
  volume.withDensity (expDensity h)

private lemma integral_Ici_exp_neg_mul {h : ℝ} (hh : 0 < h) :
    ∫ x in Set.Ici (0 : ℝ), h * Real.exp (-h * x) = 1 := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-h * x) = 1 / h := by
    have h0 := integral_exp_mul_Ioi (a := -h) (by linarith : -h < 0) 0
    simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg] at h0
    simpa [one_div] using h0
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul, h1]
  field_simp [hh.ne']

private lemma expMeas_univ {h : ℝ} (hh : 0 < h) : expMeas h Set.univ = 1 := by
  rw [expMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (fun x => h * Real.exp (-h * x)) (Set.Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul h
  have hlint : ∫⁻ x : ℝ, expDensity h x =
      ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (h * Real.exp (-h * x)) := by
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 ≤ x
    · simp [expDensity, Set.indicator_of_mem, hx]
    · simp [expDensity, Set.indicator_of_notMem, hx]
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
    integral_Ici_exp_neg_mul hh, ENNReal.ofReal_one]

private lemma expMeas_isProbability {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (expMeas h) :=
  ⟨expMeas_univ hh⟩

private lemma expMeas_ac (h : ℝ) : expMeas h ≪ volume :=
  withDensity_absolutelyContinuous volume (expDensity h)

private lemma expMeas_ae_pos {h : ℝ} : ∀ᵐ x ∂(expMeas h), 0 < x := by
  have h1 : expMeas h (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    rw [expMeas, withDensity_apply _ measurableSet_Ioi.compl]
    have hsplit : (Set.Ioi (0 : ℝ))ᶜ = Set.Iio (0 : ℝ) ∪ {0} := by ext x; simp [le_iff_lt_or_eq]
    rw [hsplit]
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in Set.Iio (0 : ℝ) ∪ {0}, expDensity h x
        ≤ (∫⁻ x in Set.Iio (0 : ℝ), expDensity h x) + ∫⁻ x in ({0} : Set ℝ), expDensity h x :=
          lintegral_union_le _ _ _
      _ = 0 + 0 := by
          congr 1
          · rw [setLIntegral_eq_zero_iff measurableSet_Iio (measurable_expDensity h)]
            filter_upwards with x hx
            have hnot : ¬ (0 ≤ x) := not_le.mpr hx
            simp [expDensity, hnot]
          · simp
      _ = 0 := add_zero 0
  exact ae_iff.mpr h1

private lemma expMeas_ae_nonneg {h : ℝ} : ∀ᵐ x ∂(expMeas h), 0 ≤ x :=
  expMeas_ae_pos.mono fun _ hx => hx.le

private lemma expMeas_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (f : ℝ → E) :
    ∫ x, f x ∂(expMeas h) = ∫ x in Set.Ici (0 : ℝ), (h * Real.exp (-h * x)) • f x := by
  rw [expMeas, integral_withDensity_eq_integral_toReal_smul (measurable_expDensity h)]
  · rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : 0 ≤ x
    · have hnn : 0 ≤ h * Real.exp (-h * x) := by positivity
      have hx' : x ∈ Set.Ici (0 : ℝ) := hx
      simp only [expDensity, hx, ↓reduceIte, ENNReal.toReal_ofReal hnn, Set.indicator_of_mem hx']
    · simp [expDensity, hx, Set.indicator_of_notMem]
  · refine ae_of_all _ fun x => ?_
    unfold expDensity; split_ifs <;> simp

private lemma integral_Ici_exp_neg_tail (c : ℝ) :
    ∫ y in Set.Ici c, Real.exp (-y) = Real.exp (-c) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num : (-1 : ℝ) < 0) c
  simpa using h

/-- 1D exponential minimum merging lemma (used for BOTH Lemma 1 and Lemma 2!):
(1) `∫_{x < y} g(min x y) d(Exp h × Exp 1) = (h / (h + 1)) * ∫ g d(Exp (h + 1))`
(2) `∫ g(min x y) d(Exp h × Exp 1) = ∫ g d(Exp (h + 1))`. -/
private lemma expMeas_min_prod_lt {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ p : ℝ × ℝ, (if p.1 < p.2 then g (min p.1 p.2) else 0) ∂((expMeas h).prod (expMeas 1)) =
      (h / (h + 1)) * ∫ x, g x ∂(expMeas (h + 1)) := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
  have : IsProbabilityMeasure (expMeas (h + 1)) := expMeas_isProbability (by linarith)
  obtain ⟨C, hC⟩ := hg_bdd
  have hCnn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hint_prod : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then g (min p.1 p.2) else 0)
      ((expMeas h).prod (expMeas 1)) := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun p => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (hg_meas.comp (measurable_fst.min measurable_snd)) measurable_const).aestronglyMeasurable
    · split_ifs
      · simpa [Real.norm_eq_abs] using hC _
      · simpa using hCnn
  rw [integral_prod _ hint_prod, expMeas_integral_eq hh, expMeas_integral_eq (by linarith : 0 < h + 1),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  rw [expMeas_integral_eq one_pos]
  have hinner : (∫ y in Set.Ici (0 : ℝ),
      (1 * Real.exp (-1 * y)) • (if x < y then g (min x y) else 0)) =
      g x * Real.exp (-x) := by
    have hrew : (∫ y in Set.Ici (0 : ℝ),
        (1 * Real.exp (-1 * y)) • (if x < y then g (min x y) else 0)) =
        ∫ y in Set.Ioi x, Real.exp (-y) * g x := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : x < y
      · have hy0 : 0 ≤ y := le_trans hx hy.le
        simp [Set.indicator, hy, hy0, min_eq_left hy.le]
      · by_cases hy0 : 0 ≤ y
        · simp [Set.indicator, hy, hy0]
        · simp [Set.indicator, hy, hy0]
    rw [hrew, integral_mul_const, ← MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_Ici_exp_neg_tail x, mul_comm]
  rw [hinner, smul_eq_mul, smul_eq_mul]
  have hh1 : h + 1 ≠ 0 := by linarith
  have hexp : Real.exp (-h * x) * Real.exp (-x) = Real.exp (-(h + 1) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc h * Real.exp (-h * x) * (g x * Real.exp (-x))
      = h * (Real.exp (-h * x) * Real.exp (-x)) * g x := by ring
    _ = h * Real.exp (-(h + 1) * x) * g x := by rw [hexp]
    _ = h / (h + 1) * ((h + 1) * Real.exp (-(h + 1) * x) * g x) := by field_simp [hh1]

private lemma expMeas_min_prod_gt {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ p : ℝ × ℝ, (if p.2 < p.1 then g (min p.1 p.2) else 0) ∂((expMeas h).prod (expMeas 1)) =
      (1 / (h + 1)) * ∫ x, g x ∂(expMeas (h + 1)) := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
  have : IsProbabilityMeasure (expMeas (h + 1)) := expMeas_isProbability (by linarith)
  obtain ⟨C, hC⟩ := hg_bdd
  have hCnn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hint_prod : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then g (min p.1 p.2) else 0)
      ((expMeas h).prod (expMeas 1)) := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun p => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (hg_meas.comp (measurable_fst.min measurable_snd)) measurable_const).aestronglyMeasurable
    · split_ifs
      · simpa [Real.norm_eq_abs] using hC _
      · simpa using hCnn
  rw [integral_prod_symm _ hint_prod, expMeas_integral_eq one_pos,
    expMeas_integral_eq (by linarith : 0 < h + 1), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun y hy => ?_
  rw [expMeas_integral_eq hh]
  have hinner : (∫ x in Set.Ici (0 : ℝ),
      (h * Real.exp (-h * x)) • (if y < x then g (min x y) else 0)) =
      g y * Real.exp (-h * y) := by
    have hrew : (∫ x in Set.Ici (0 : ℝ),
        (h * Real.exp (-h * x)) • (if y < x then g (min x y) else 0)) =
        ∫ x in Set.Ioi y, (h * Real.exp (-h * x)) * g y := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : y < x
      · have hx0 : 0 ≤ x := le_trans hy hx.le
        simp [Set.indicator, hx, hx0, min_eq_right hx.le]
      · by_cases hx0 : 0 ≤ x
        · simp [Set.indicator, hx, hx0]
        · simp [Set.indicator, hx, hx0]
    rw [hrew, integral_mul_const, integral_const_mul]
    have htail := integral_exp_mul_Ioi (a := -h) (by linarith : -h < 0) y
    rw [htail]
    field_simp [hh.ne']
  rw [hinner, smul_eq_mul, smul_eq_mul]
  have hh1 : h + 1 ≠ 0 := by linarith
  have hexp : Real.exp (-y) * Real.exp (-h * y) = Real.exp (-(h + 1) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 1 * Real.exp (-1 * y) * (g y * Real.exp (-h * y))
      = (Real.exp (-y) * Real.exp (-h * y)) * g y := by ring
    _ = Real.exp (-(h + 1) * y) * g y := by rw [hexp]
    _ = 1 / (h + 1) * ((h + 1) * Real.exp (-(h + 1) * y) * g y) := by field_simp [hh1]

private lemma expMeas_prod_ae_ne {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∀ᵐ p : ℝ × ℝ ∂((expMeas h₁).prod (expMeas h₂)), p.1 ≠ p.2 := by
  have : IsProbabilityMeasure (expMeas h₁) := expMeas_isProbability hh₁
  have : IsProbabilityMeasure (expMeas h₂) := expMeas_isProbability hh₂
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  have hset : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} := by ext p; simp
  rw [hset, ← lintegral_indicator_one hmeas]
  rw [lintegral_prod (f := {p : ℝ × ℝ | p.1 = p.2}.indicator (1 : ℝ × ℝ → ENNReal))
    ((measurable_const : Measurable (1 : ℝ × ℝ → ENNReal)).indicator hmeas).aemeasurable]
  have hzero : ∀ x : ℝ, ∫⁻ y : ℝ, ({p : ℝ × ℝ | p.1 = p.2}.indicator (1 : ℝ × ℝ → ENNReal)) (x, y)
      ∂(expMeas h₂) = 0 := by
    intro x
    have hrew : (fun y : ℝ => ({p : ℝ × ℝ | p.1 = p.2}.indicator (1 : ℝ × ℝ → ENNReal)) (x, y)) =
        ({x} : Set ℝ).indicator (1 : ℝ → ENNReal) := by
      funext y; by_cases hxy : x = y <;> simp [Set.indicator, hxy, eq_comm]
    rw [hrew, lintegral_indicator_one (measurableSet_singleton x)]
    exact expMeas_ac h₂ Real.volume_singleton
  simp_rw [hzero, lintegral_zero]

private lemma expMeas_min_prod {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ p : ℝ × ℝ, g (min p.1 p.2) ∂((expMeas h).prod (expMeas 1)) =
      ∫ x, g x ∂(expMeas (h + 1)) := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
  obtain ⟨C, hC⟩ := hg_bdd
  have hCnn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hint1 : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then g (min p.1 p.2) else 0)
      ((expMeas h).prod (expMeas 1)) :=
    Integrable.of_bound
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (hg_meas.comp (measurable_fst.min measurable_snd)) measurable_const).aestronglyMeasurable
      C (ae_of_all _ fun p => by split_ifs; exact hC _; simpa using hCnn)
  have hint2 : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then g (min p.1 p.2) else 0)
      ((expMeas h).prod (expMeas 1)) :=
    Integrable.of_bound
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (hg_meas.comp (measurable_fst.min measurable_snd)) measurable_const).aestronglyMeasurable
      C (ae_of_all _ fun p => by split_ifs; exact hC _; simpa using hCnn)
  have hae : (fun p : ℝ × ℝ => g (min p.1 p.2)) =ᵐ[(expMeas h).prod (expMeas 1)]
      fun p => (if p.1 < p.2 then g (min p.1 p.2) else 0) +
        (if p.2 < p.1 then g (min p.1 p.2) else 0) := by
    filter_upwards [expMeas_prod_ae_ne hh one_pos] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le]
  rw [integral_congr_ae hae, integral_add hint1 hint2,
    expMeas_min_prod_lt hh hg_meas ⟨C, hC⟩, expMeas_min_prod_gt hh hg_meas ⟨C, hC⟩]
  have hh1 : h + 1 ≠ 0 := by linarith
  field_simp [hh1]

/-- Product exponential measure on `Fin n → ℝ` of rate `h`. -/
private def vecMeas (n : ℕ) (h : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => expMeas h)

private lemma vecMeas_isProbability (n : ℕ) {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (vecMeas n h) := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  unfold vecMeas; infer_instance

/-- Product exponential measure on `Costs m n = Fin m → Fin n → ℝ` of rate `1`. -/
private def costMeas (m n : ℕ) : Measure (Costs m n) :=
  Measure.pi (fun _ : Fin m => vecMeas n 1)

private lemma costMeas_isProbability (m n : ℕ) : IsProbabilityMeasure (costMeas m n) := by
  have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
  unfold costMeas; infer_instance

/-- Joint exponential measure on `(Costs m n) × (Fin n → ℝ)`. -/
private def confMeas (m n : ℕ) (h : ℝ) : Measure (Costs m n × (Fin n → ℝ)) :=
  (costMeas m n).prod (vecMeas n h)

private lemma confMeas_isProbability (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (confMeas m n h) := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
  unfold confMeas; infer_instance

/-- Vector version of exponential minimum merging (proved by induction on `n` using `expMeas_min_prod`!):
For any `S : Finset (Fin n)` and bounded measurable `F : (Fin n → ℝ) → ℝ`:
`∫ a, ∫ b, (if ∀ c ∈ S, a c < b c then F (fun c => min (a c) (b c)) else 0) ∂(vecMeas n 1) ∂(vecMeas n h)
  = (h / (h + 1)) ^ S.card * ∫ g, F g ∂(vecMeas n (h + 1))`. -/
private lemma vecMeas_min_merge : ∀ (n : ℕ) {h : ℝ}, 0 < h →
    ∀ (S : Finset (Fin n)) (F : (Fin n → ℝ) → ℝ),
      Measurable F → (∃ C, ∀ x, |F x| ≤ C) →
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        (if ∀ c ∈ S, p.1 c < p.2 c then F (fun c => min (p.1 c) (p.2 c)) else 0)
        ∂((vecMeas n h).prod (vecMeas n 1)) =
      (h / (h + 1)) ^ S.card * ∫ g, F g ∂(vecMeas n (h + 1)) := by
  intro n
  induction n with
  | zero =>
    intro h hh S F _ _
    have : IsProbabilityMeasure (vecMeas 0 h) := vecMeas_isProbability 0 hh
    have : IsProbabilityMeasure (vecMeas 0 1) := vecMeas_isProbability 0 one_pos
    have : IsProbabilityMeasure (vecMeas 0 (h + 1)) := vecMeas_isProbability 0 (by linarith)
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte,
      Finset.card_empty, pow_zero, one_mul]
    have hconst1 : (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) => F (fun c => min (p.1 c) (p.2 c))) =
        fun _ => F Fin.elim0 := by funext p; congr 1; funext c; exact Fin.elim0 c
    have hconst2 : F = fun _ => F Fin.elim0 := by funext g; congr 1; funext c; exact Fin.elim0 c
    rw [hconst1, hconst2, integral_const, integral_const]
    simp
  | succ n ih =>
    intro h hh S F hF_meas ⟨C, hC⟩
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (expMeas (h + 1)) := expMeas_isProbability (by linarith)
    have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
    have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
    have : IsProbabilityMeasure (vecMeas n (h + 1)) := vecMeas_isProbability n (by linarith)
    have : IsProbabilityMeasure (vecMeas (n + 1) h) := vecMeas_isProbability (n + 1) hh
    have : IsProbabilityMeasure (vecMeas (n + 1) 1) := vecMeas_isProbability (n + 1) one_pos
    have : IsProbabilityMeasure (vecMeas (n + 1) (h + 1)) := vecMeas_isProbability (n + 1) (by linarith)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have hmp : ∀ r : ℝ, 0 < r →
        MeasurePreserving e (vecMeas (n + 1) r) ((expMeas r).prod (vecMeas n r)) := by
      intro r hr
      have : IsProbabilityMeasure (expMeas r) := expMeas_isProbability hr
      exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeas r) (Fin.last n)
    let swap4 : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) :=
      { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        measurable_toFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        measurable_invFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
    have hmp_prod : MeasurePreserving (Prod.map e e) ((vecMeas (n + 1) h).prod (vecMeas (n + 1) 1))
        (((expMeas h).prod (vecMeas n h)).prod ((expMeas 1).prod (vecMeas n 1))) :=
      (hmp h hh).prod (hmp 1 one_pos)
    have hmp_swap : MeasurePreserving swap4
        (((expMeas h).prod (vecMeas n h)).prod ((expMeas 1).prod (vecMeas n 1)))
        (((expMeas h).prod (expMeas 1)).prod ((vecMeas n h).prod (vecMeas n 1))) := by
      refine ⟨swap4.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply swap4.measurable (hs.prod ht)]
      rw [← lintegral_indicator_one (swap4.measurable (hs.prod ht))]
      rw [lintegral_prod (f := (swap4 ⁻¹' (s ×ˢ t)).indicator (1 : ((ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ))) → ENNReal))
        ((measurable_const : Measurable (1 : ((ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ))) → ENNReal)).indicator
          (swap4.measurable (hs.prod ht))).aemeasurable]
      have h1 : ∀ a : ℝ × (Fin n → ℝ),
          ∫⁻ b : ℝ × (Fin n → ℝ),
            (swap4 ⁻¹' (s ×ˢ t)).indicator (1 : ((ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ))) → ENNReal) (a, b)
              ∂((expMeas 1).prod (vecMeas n 1)) =
          (∫⁻ y : ℝ, s.indicator (1 : ℝ × ℝ → ENNReal) (a.1, y) ∂(expMeas 1)) *
          (∫⁻ v : Fin n → ℝ, t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a.2, v) ∂(vecMeas n 1)) := by
        intro a
        have hrew : (fun b : ℝ × (Fin n → ℝ) =>
            (swap4 ⁻¹' (s ×ˢ t)).indicator (1 : ((ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ))) → ENNReal) (a, b)) =
            fun b => s.indicator (1 : ℝ × ℝ → ENNReal) (a.1, b.1) *
              t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a.2, b.2) := by
          funext ⟨y, v⟩
          by_cases h1 : (a.1, y) ∈ s <;> by_cases h2 : (a.2, v) ∈ t <;>
            simp [swap4, Set.indicator, h1, h2]
        have hs1 : Measurable (s.indicator (1 : ℝ × ℝ → ENNReal)) :=
          (measurable_const : Measurable (1 : ℝ × ℝ → ENNReal)).indicator hs
        have ht1 : Measurable (t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) :=
          (measurable_const : Measurable (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)).indicator ht
        rw [hrew, lintegral_prod (f := fun b : ℝ × (Fin n → ℝ) =>
            s.indicator (1 : ℝ × ℝ → ENNReal) (a.1, b.1) *
            t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a.2, b.2))
          ((hs1.comp (measurable_const.prodMk measurable_fst)).mul
            (ht1.comp (measurable_const.prodMk measurable_snd))).aemeasurable]
        have hty : Measurable (fun v : Fin n → ℝ => t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a.2, v)) :=
          ht1.comp (measurable_const.prodMk measurable_id)
        have hsx : Measurable (fun y : ℝ => s.indicator (1 : ℝ × ℝ → ENNReal) (a.1, y)) :=
          hs1.comp (measurable_const.prodMk measurable_id)
        simp_rw [lintegral_const_mul _ hty, lintegral_mul_const _ hsx]
      simp_rw [h1]
      have hs1 : Measurable (s.indicator (1 : ℝ × ℝ → ENNReal)) :=
        (measurable_const : Measurable (1 : ℝ × ℝ → ENNReal)).indicator hs
      have ht1 : Measurable (t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) :=
        (measurable_const : Measurable (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)).indicator ht
      have hm1 : Measurable (fun x : ℝ => ∫⁻ y : ℝ, s.indicator (1 : ℝ × ℝ → ENNReal) (x, y) ∂(expMeas 1)) :=
        hs1.lintegral_prod_right'
      have hm2 : Measurable (fun u : Fin n → ℝ =>
          ∫⁻ v : Fin n → ℝ, t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (u, v) ∂(vecMeas n 1)) :=
        ht1.lintegral_prod_right'
      rw [lintegral_prod (f := fun a : ℝ × (Fin n → ℝ) =>
          (∫⁻ y : ℝ, s.indicator (1 : ℝ × ℝ → ENNReal) (a.1, y) ∂(expMeas 1)) *
          (∫⁻ v : Fin n → ℝ, t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a.2, v) ∂(vecMeas n 1)))
        ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
      simp_rw [lintegral_const_mul _ hm2, lintegral_mul_const _ hm1]
      congr 1
      · rw [← lintegral_prod (f := s.indicator (1 : ℝ × ℝ → ENNReal)) hs1.aemeasurable,
          lintegral_indicator_one hs]
      · rw [← lintegral_prod (f := t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) ht1.aemeasurable,
          lintegral_indicator_one ht]
    let e_all := (e.prodCongr e).trans swap4
    have hmp_all : MeasurePreserving e_all ((vecMeas (n + 1) h).prod (vecMeas (n + 1) 1))
        (((expMeas h).prod (expMeas 1)).prod ((vecMeas n h).prod (vecMeas n 1))) :=
      hmp_swap.comp hmp_prod
    let S' : Finset (Fin n) := Finset.univ.filter fun c => c.castSucc ∈ S
    have hS_iff : ∀ a b : Fin (n + 1) → ℝ,
        (∀ c ∈ S, a c < b c) ↔
          ((Fin.last n ∈ S → a (Fin.last n) < b (Fin.last n)) ∧ ∀ c ∈ S', a c.castSucc < b c.castSucc) := by
      intro a b
      constructor
      · intro hall; exact ⟨fun h => hall _ h, fun c hc => hall _ (Finset.mem_filter.mp hc).2⟩
      · rintro ⟨hlast, hinit⟩ c hc
        by_cases hcl : c = Fin.last n
        · subst hcl; exact hlast hc
        · have hlt : c.val < n := by have := c.isLt; have : c.val ≠ n := fun h => hcl (Fin.ext h); omega
          have hc' : (⟨c.val, hlt⟩ : Fin n).castSucc = c := Fin.ext rfl
          rw [← hc'] at hc ⊢
          exact hinit ⟨c.val, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hcard_S : S.card = S'.card + if Fin.last n ∈ S then 1 else 0 := by
      have hbij : (S.erase (Fin.last n)).card = S'.card := by
        symm
        refine Finset.card_bij (fun c _ => c.castSucc) ?_ ?_ ?_
        · intro c hc; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last c, (Finset.mem_filter.mp hc).2⟩
        · intro c₁ _ c₂ _ h; exact Fin.castSucc_injective n h
        · intro c hc
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hc
          have hlt : c.val < n := by have := c.isLt; have : c.val ≠ n := fun h => hne (Fin.ext h); omega
          exact ⟨⟨c.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hmem⟩, Fin.ext rfl⟩
      by_cases hl : Fin.last n ∈ S
      · simp only [hl, ↓reduceIte, ← hbij]; exact (Finset.card_erase_add_one hl).symm
      · simp only [hl, ↓reduceIte, add_zero, ← hbij, Finset.erase_eq_of_notMem hl]
    let F' : ℝ → (Fin n → ℝ) → ℝ := fun x v => F (e.symm (x, v))
    have hF'_meas : Measurable (Function.uncurry F') := hF_meas.comp e.symm.measurable
    have hmin_symm : ∀ (a b : Fin (n + 1) → ℝ),
        (fun c : Fin (n + 1) => min (a c) (b c)) =
          e.symm (min (e a).1 (e b).1, fun c => min ((e a).2 c) ((e b).2 c)) := by
      intro a b
      apply e.injective
      rw [e.apply_symm_apply]
      ext
      · simp [e, MeasurableEquiv.piFinSuccAbove]
      · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
    let G : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun q =>
      if (Fin.last n ∈ S → q.1.1 < q.1.2) ∧ (∀ c ∈ S', q.2.1 c < q.2.2 c)
      then F' (min q.1.1 q.1.2) (fun c => min (q.2.1 c) (q.2.2 c))
      else 0
    have hCnn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
    have hG_meas : Measurable G := by
      have hcond1 : MeasurableSet {q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) |
          Fin.last n ∈ S → q.1.1 < q.1.2} := by
        by_cases hl : Fin.last n ∈ S
        · simp only [hl, true_implies]
          exact measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
        · simp only [hl, false_implies]; exact MeasurableSet.univ
      have hcond2 : MeasurableSet {q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) |
          ∀ c ∈ S', q.2.1 c < q.2.2 c} := by
        have : {q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) | ∀ c ∈ S', q.2.1 c < q.2.2 c} =
            ⋂ c ∈ S', {q | q.2.1 c < q.2.2 c} := by ext q; simp
        rw [this]
        exact Finset.measurableSet_biInter S' fun c _ =>
          measurableSet_lt ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd))
            ((measurable_pi_apply c).comp (measurable_snd.comp measurable_snd))
      have hmin_meas : Measurable (fun q : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          (min q.1.1 q.1.2, fun c : Fin n => min (q.2.1 c) (q.2.2 c))) := by
        refine Measurable.prodMk ?_ ?_
        · exact (measurable_fst.comp measurable_fst).min (measurable_snd.comp measurable_fst)
        · refine measurable_pi_lambda _ fun c => ?_
          exact ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd)).min
            ((measurable_pi_apply c).comp (measurable_snd.comp measurable_snd))
      exact Measurable.ite (hcond1.inter hcond2) (hF'_meas.comp hmin_meas) measurable_const
    have hG_int : Integrable G
        (((expMeas h).prod (expMeas 1)).prod ((vecMeas n h).prod (vecMeas n 1))) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable C (ae_of_all _ fun q => by
        dsimp [G]; split_ifs
        · simpa [Real.norm_eq_abs] using hC _
        · simpa using hCnn)
    have hLHS : (∫ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
        (if ∀ c ∈ S, p.1 c < p.2 c then F (fun c => min (p.1 c) (p.2 c)) else 0)
        ∂((vecMeas (n + 1) h).prod (vecMeas (n + 1) 1))) =
        ∫ q, G q ∂(((expMeas h).prod (expMeas 1)).prod ((vecMeas n h).prod (vecMeas n 1))) := by
      rw [← hmp_all.integral_comp' (g := G)]
      congr 1; funext ⟨a, b⟩
      have he_all : e_all (a, b) = (((e a).1, (e b).1), ((e a).2, (e b).2)) := rfl
      rw [he_all]
      dsimp only [G, F']
      have hcond : (∀ c ∈ S, a c < b c) ↔
          ((Fin.last n ∈ S → (e a).1 < (e b).1) ∧ ∀ c ∈ S', (e a).2 c < (e b).2 c) := by
        simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.init] using hS_iff a b
      simp only [hcond, hmin_symm a b]
    let H : ℝ → ℝ := fun x => ∫ v, F' x v ∂(vecMeas n (h + 1))
    have hH_meas : Measurable H :=
      StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right hF'_meas.stronglyMeasurable)
    have hH_bdd : ∃ C', ∀ x, |H x| ≤ C' := by
      refine ⟨C, fun x => ?_⟩
      calc |∫ v, F' x v ∂(vecMeas n (h + 1))|
          ≤ ∫ v, |F' x v| ∂(vecMeas n (h + 1)) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun v => F' x v)
        _ ≤ ∫ _, C ∂(vecMeas n (h + 1)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const C)
              (ae_of_all _ fun v => hC _)
        _ = C := by simp
    have hRHS_int : ∫ g, F g ∂(vecMeas (n + 1) (h + 1)) = ∫ x, H x ∂(expMeas (h + 1)) := by
      have hF'_int : Integrable (Function.uncurry F') ((expMeas (h + 1)).prod (vecMeas n (h + 1))) :=
        Integrable.of_bound hF'_meas.aestronglyMeasurable C (ae_of_all _ fun ⟨x, v⟩ => by
          simpa [Real.norm_eq_abs, F'] using hC (e.symm (x, v)))
      have hrew : (fun g => F g) = fun g => Function.uncurry F' (e g) := by
        funext g; simp [F', Function.uncurry]
      rw [hrew, (hmp (h + 1) (by linarith)).integral_comp' (g := Function.uncurry F'),
        integral_prod _ hF'_int]
      rfl
    rw [hLHS, integral_prod _ hG_int, hRHS_int, hcard_S]
    by_cases hl : Fin.last n ∈ S
    · simp only [hl, ↓reduceIte, pow_add, pow_one]
      have hinner : ∀ r : ℝ × ℝ,
          ∫ uv, G (r, uv) ∂((vecMeas n h).prod (vecMeas n 1)) =
            (h / (h + 1)) ^ S'.card * (if r.1 < r.2 then H (min r.1 r.2) else 0) := by
        intro r
        by_cases hlt : r.1 < r.2
        · have hrew : (fun uv => G (r, uv)) = fun uv =>
              if ∀ c ∈ S', uv.1 c < uv.2 c then F' (min r.1 r.2) (fun c => min (uv.1 c) (uv.2 c)) else 0 := by
            funext uv; simp [G, hl, hlt]
          rw [hrew, if_pos hlt]
          exact ih hh S' (F' (min r.1 r.2))
            (hF'_meas.comp (measurable_const.prodMk measurable_id)) ⟨C, fun v => hC _⟩
        · have hrew : (fun uv => G (r, uv)) = fun _ => 0 := by
            funext uv; simp [G, hl, hlt]
          rw [hrew, if_neg hlt, mul_zero, integral_zero]
      simp_rw [hinner, integral_const_mul, expMeas_min_prod_lt hh hH_meas hH_bdd]
      ring
    · simp only [hl, ↓reduceIte, add_zero]
      have hinner : ∀ r : ℝ × ℝ,
          ∫ uv, G (r, uv) ∂((vecMeas n h).prod (vecMeas n 1)) =
            (h / (h + 1)) ^ S'.card * H (min r.1 r.2) := by
        intro r
        have hrew : (fun uv => G (r, uv)) = fun uv =>
            if ∀ c ∈ S', uv.1 c < uv.2 c then F' (min r.1 r.2) (fun c => min (uv.1 c) (uv.2 c)) else 0 := by
          funext uv; simp [G, hl]
        rw [hrew]
        exact ih hh S' (F' (min r.1 r.2))
          (hF'_meas.comp (measurable_const.prodMk measurable_id)) ⟨C, fun v => hC _⟩
      simp_rw [hinner, integral_const_mul, expMeas_min_prod hh hH_meas hH_bdd]

/-- Minimum of a scalar `g` and all entries of a vector `x : Fin s → ℝ`. -/
private def minVec (g : ℝ) : ∀ {s : ℕ}, (Fin s → ℝ) → ℝ
  | 0, _ => g
  | _ + 1, x => min (minVec g (fun i => x i.castSucc)) (x (Fin.last _))

private lemma measurable_minVec (s : ℕ) :
    Measurable (fun p : ℝ × (Fin s → ℝ) => minVec p.1 p.2) := by
  induction s with
  | zero => exact measurable_fst
  | succ s ih =>
    have h1 : Measurable (fun p : ℝ × (Fin (s + 1) → ℝ) =>
        minVec p.1 (fun i : Fin s => p.2 i.castSucc)) :=
      ih.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd))
    have h2 : Measurable (fun p : ℝ × (Fin (s + 1) → ℝ) => p.2 (Fin.last s)) :=
      (measurable_pi_apply (Fin.last s)).comp measurable_snd
    exact h1.min h2

private lemma minVec_eq_inf' (g : ℝ) : ∀ {s : ℕ} (x : Fin s → ℝ),
    minVec g x = (Finset.univ : Finset (Option (Fin s))).inf' Finset.univ_nonempty
      (fun o => match o with | none => g | some i => x i) := by
  intro s
  induction s with
  | zero =>
    intro x
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun o _ => ?_
      cases o with
      | none => exact le_refl g
      | some i => exact Fin.elim0 i
    · exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin 0)))
  | succ s ih =>
    intro x
    simp only [minVec, ih (fun i => x i.castSucc)]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun o _ => ?_
      cases o with
      | none => exact le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin s))))
      | some i =>
        by_cases hi : i.val < s
        · have hi' : (⟨i.val, hi⟩ : Fin s).castSucc = i := Fin.ext rfl
          rw [← hi']
          exact le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ (some (⟨i.val, hi⟩ : Fin s))))
        · have hil : i = Fin.last s := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
          subst hil; exact min_le_right _ _
    · refine le_min ?_ ?_
      · refine Finset.le_inf' _ _ fun o _ => ?_
        cases o with
        | none => exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin (s + 1))))
        | some i => exact Finset.inf'_le _ (Finset.mem_univ (some i.castSucc))
      · exact Finset.inf'_le _ (Finset.mem_univ (some (Fin.last s)))

private def prodLeftCommEquiv (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    α × (β × γ) ≃ᵐ β × (α × γ) where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private lemma measurePreserving_prodLeftComm {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving (prodLeftCommEquiv α β γ) (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) := by
  let f := prodLeftCommEquiv α β γ
  refine ⟨f.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply f.measurable (hs.prod ht), ← lintegral_indicator_one (f.measurable (hs.prod ht))]
  rw [lintegral_prod (f := (f ⁻¹' (s ×ˢ t)).indicator (1 : α × (β × γ) → ENNReal))
    ((measurable_const : Measurable (1 : α × (β × γ) → ENNReal)).indicator (f.measurable (hs.prod ht))).aemeasurable]
  have hs1 : Measurable (s.indicator (1 : β → ENNReal)) :=
    (measurable_const : Measurable (1 : β → ENNReal)).indicator hs
  have ht1 : Measurable (t.indicator (1 : α × γ → ENNReal)) :=
    (measurable_const : Measurable (1 : α × γ → ENNReal)).indicator ht
  have h1 : ∀ a : α,
      ∫⁻ bc : β × γ, (f ⁻¹' (s ×ˢ t)).indicator (1 : α × (β × γ) → ENNReal) (a, bc) ∂(ν.prod ρ) =
      (∫⁻ b : β, s.indicator (1 : β → ENNReal) b ∂ν) *
      (∫⁻ c : γ, t.indicator (1 : α × γ → ENNReal) (a, c) ∂ρ) := by
    intro a
    have hrew : (fun bc : β × γ => (f ⁻¹' (s ×ˢ t)).indicator (1 : α × (β × γ) → ENNReal) (a, bc)) =
        fun bc => s.indicator (1 : β → ENNReal) bc.1 * t.indicator (1 : α × γ → ENNReal) (a, bc.2) := by
      funext ⟨b, c⟩
      by_cases h1 : b ∈ s <;> by_cases h2 : (a, c) ∈ t <;> simp [f, prodLeftCommEquiv, Set.indicator, h1, h2]
    have hta : Measurable (fun c : γ => t.indicator (1 : α × γ → ENNReal) (a, c)) :=
      ht1.comp (measurable_const.prodMk measurable_id)
    rw [hrew, lintegral_prod (f := fun bc : β × γ =>
        s.indicator (1 : β → ENNReal) bc.1 * t.indicator (1 : α × γ → ENNReal) (a, bc.2))
      ((hs1.comp measurable_fst).mul (ht1.comp (measurable_const.prodMk measurable_snd))).aemeasurable]
    simp_rw [lintegral_const_mul _ hta, lintegral_mul_const _ hs1]
  simp_rw [h1]
  rw [lintegral_const_mul _ ht1.lintegral_prod_right', lintegral_indicator_one hs,
    ← lintegral_prod (f := t.indicator (1 : α × γ → ENNReal)) ht1.aemeasurable, lintegral_indicator_one ht]

/-- Distribution of `min(g, x_0, ..., x_{s-1})` when `g ~ Exp(h)` and `x_i ~ Exp(1)`:
(1) `minVec g x ~ Exp(h + s)`. -/
private lemma expMeas_vec_min : ∀ (s : ℕ) {h : ℝ}, 0 < h →
    ∀ {f : ℝ → ℝ}, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ p : ℝ × (Fin s → ℝ), f (minVec p.1 p.2) ∂((expMeas h).prod (vecMeas s 1)) =
        ∫ y, f y ∂(expMeas (h + s)) := by
  intro s
  induction s with
  | zero =>
    intro h hh f hf_meas ⟨C, hC⟩
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (vecMeas 0 1) := vecMeas_isProbability 0 one_pos
    have hint : Integrable (fun p : ℝ × (Fin 0 → ℝ) => f p.1) ((expMeas h).prod (vecMeas 0 1)) :=
      Integrable.of_bound (hf_meas.comp measurable_fst).aestronglyMeasurable C
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hC p.1)
    simp only [minVec, Nat.cast_zero, add_zero]
    rw [integral_prod _ hint]
    simp [integral_const]
  | succ s ih =>
    intro h hh f hf_meas ⟨C, hC⟩
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (expMeas (h + s)) := expMeas_isProbability (by positivity)
    have : IsProbabilityMeasure (expMeas (h + (s + 1 : ℕ))) := expMeas_isProbability (by positivity)
    have : IsProbabilityMeasure (vecMeas s 1) := vecMeas_isProbability s one_pos
    have : IsProbabilityMeasure (vecMeas (s + 1) 1) := vecMeas_isProbability (s + 1) one_pos
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) (Fin.last s)
    have hmp_e : MeasurePreserving e (vecMeas (s + 1) 1) ((expMeas 1).prod (vecMeas s 1)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) => expMeas 1) (Fin.last s)
    let e_all : ℝ × (Fin (s + 1) → ℝ) ≃ᵐ ℝ × (ℝ × (Fin s → ℝ)) :=
      ((MeasurableEquiv.refl ℝ).prodCongr e).trans (prodLeftCommEquiv ℝ ℝ (Fin s → ℝ))
    have hmp_all : MeasurePreserving e_all ((expMeas h).prod (vecMeas (s + 1) 1))
        ((expMeas 1).prod ((expMeas h).prod (vecMeas s 1))) :=
      (measurePreserving_prodLeftComm (expMeas h) (expMeas 1) (vecMeas s 1)).comp
        ((MeasurePreserving.id (expMeas h)).prod hmp_e)
    let G : ℝ × (ℝ × (Fin s → ℝ)) → ℝ := fun q => f (min (minVec q.2.1 q.2.2) q.1)
    have hG_meas : Measurable G :=
      hf_meas.comp (((measurable_minVec s).comp measurable_snd).min measurable_fst)
    have hG_int : Integrable G ((expMeas 1).prod ((expMeas h).prod (vecMeas s 1))) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable C
        (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hC _)
    have hrew : (fun p : ℝ × (Fin (s + 1) → ℝ) => f (minVec p.1 p.2)) = fun p => G (e_all p) := by
      funext ⟨g, x⟩
      have he1 : (e x).1 = x (Fin.last s) := by simp [e, MeasurableEquiv.piFinSuccAbove]
      have he2 : (e x).2 = fun i : Fin s => x i.castSucc := by
        funext i; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
      have hall_eq : e_all (g, x) = ((e x).1, (g, (e x).2)) := rfl
      rw [hall_eq, he1, he2]; rfl
    rw [hrew, hmp_all.integral_comp' (g := G), integral_prod _ hG_int]
    have hinner : ∀ x_last : ℝ,
        ∫ q : ℝ × (Fin s → ℝ), G (x_last, q) ∂((expMeas h).prod (vecMeas s 1)) =
          ∫ y, f (min y x_last) ∂(expMeas (h + s)) := fun x_last =>
      ih hh (hf_meas.comp (measurable_id.min measurable_const)) ⟨C, fun y => hC _⟩
    simp_rw [hinner]
    have hF_int : Integrable (fun p : ℝ × ℝ => f (min p.1 p.2)) ((expMeas (h + s)).prod (expMeas 1)) :=
      Integrable.of_bound (hf_meas.comp (measurable_fst.min measurable_snd)).aestronglyMeasurable C
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hC _)
    rw [← integral_prod_symm _ hF_int, expMeas_min_prod (by positivity : 0 < h + s) hf_meas ⟨C, hC⟩]
    push_cast; ring_nf

/-- Conditional distribution of `g` given `∀ i, g < x_i` when `g ~ Exp(h)` and `x_i ~ Exp(1)`:
`∫_{∀ i, g < x_i} f(g) = (h / (h + s)) * ∫ f d(Exp(h + s))`. -/
private lemma expMeas_vec_min_lt : ∀ (s : ℕ) {h : ℝ}, 0 < h →
    ∀ {f : ℝ → ℝ}, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      ∫ p : ℝ × (Fin s → ℝ), (if ∀ i : Fin s, p.1 < p.2 i then f p.1 else 0)
          ∂((expMeas h).prod (vecMeas s 1)) =
        (h / (h + s)) * ∫ y, f y ∂(expMeas (h + s)) := by
  intro s
  induction s with
  | zero =>
    intro h hh f hf_meas ⟨C, hC⟩
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (vecMeas 0 1) := vecMeas_isProbability 0 one_pos
    have hint : Integrable (fun p : ℝ × (Fin 0 → ℝ) => f p.1) ((expMeas h).prod (vecMeas 0 1)) :=
      Integrable.of_bound (hf_meas.comp measurable_fst).aestronglyMeasurable C
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hC p.1)
    simp only [IsEmpty.forall_iff, ↓reduceIte, Nat.cast_zero, add_zero, div_self hh.ne', one_mul]
    rw [integral_prod _ hint]
    simp [integral_const]
  | succ s ih =>
    intro h hh f hf_meas ⟨C, hC⟩
    have hCnn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (expMeas (h + s)) := expMeas_isProbability (by positivity)
    have : IsProbabilityMeasure (expMeas (h + (s + 1 : ℕ))) := expMeas_isProbability (by positivity)
    have : IsProbabilityMeasure (vecMeas s 1) := vecMeas_isProbability s one_pos
    have : IsProbabilityMeasure (vecMeas (s + 1) 1) := vecMeas_isProbability (s + 1) one_pos
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) (Fin.last s)
    have hmp_e : MeasurePreserving e (vecMeas (s + 1) 1) ((expMeas 1).prod (vecMeas s 1)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) => expMeas 1) (Fin.last s)
    let e_all : ℝ × (Fin (s + 1) → ℝ) ≃ᵐ ℝ × (ℝ × (Fin s → ℝ)) :=
      ((MeasurableEquiv.refl ℝ).prodCongr e).trans (prodLeftCommEquiv ℝ ℝ (Fin s → ℝ))
    have hmp_all : MeasurePreserving e_all ((expMeas h).prod (vecMeas (s + 1) 1))
        ((expMeas 1).prod ((expMeas h).prod (vecMeas s 1))) :=
      (measurePreserving_prodLeftComm (expMeas h) (expMeas 1) (vecMeas s 1)).comp
        ((MeasurePreserving.id (expMeas h)).prod hmp_e)
    let G : ℝ × (ℝ × (Fin s → ℝ)) → ℝ := fun q =>
      if ∀ i : Fin s, q.2.1 < q.2.2 i then (if q.2.1 < q.1 then f q.2.1 else 0) else 0
    have hG_meas : Measurable G := by
      have hs1 : MeasurableSet {q : ℝ × (ℝ × (Fin s → ℝ)) | ∀ i : Fin s, q.2.1 < q.2.2 i} := by
        have : {q : ℝ × (ℝ × (Fin s → ℝ)) | ∀ i : Fin s, q.2.1 < q.2.2 i} =
            ⋂ i : Fin s, {q | q.2.1 < q.2.2 i} := by ext q; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt (measurable_fst.comp measurable_snd)
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      have hs2 : MeasurableSet {q : ℝ × (ℝ × (Fin s → ℝ)) | q.2.1 < q.1} :=
        measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
      exact Measurable.ite hs1 (Measurable.ite hs2 (hf_meas.comp (measurable_fst.comp measurable_snd)) measurable_const)
        measurable_const
    have hG_int : Integrable G ((expMeas 1).prod ((expMeas h).prod (vecMeas s 1))) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable C (ae_of_all _ fun q => by
        dsimp [G]; split_ifs
        · simpa [Real.norm_eq_abs] using hC _
        · simpa using hCnn
        · simpa using hCnn)
    have hrew : (fun p : ℝ × (Fin (s + 1) → ℝ) => if ∀ i : Fin (s + 1), p.1 < p.2 i then f p.1 else 0) =
        fun p => G (e_all p) := by
      funext ⟨g, x⟩
      have he1 : (e x).1 = x (Fin.last s) := by simp [e, MeasurableEquiv.piFinSuccAbove]
      have he2 : (e x).2 = fun i : Fin s => x i.castSucc := by
        funext i; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
      have hall_eq : e_all (g, x) = ((e x).1, (g, (e x).2)) := rfl
      rw [hall_eq, he1, he2]
      dsimp only [G]
      have hall : (∀ i : Fin (s + 1), g < x i) ↔ (∀ i : Fin s, g < x i.castSucc) ∧ g < x (Fin.last s) := by
        constructor
        · intro h'; exact ⟨fun i => h' i.castSucc, h' (Fin.last s)⟩
        · rintro ⟨h1, h2⟩ i
          by_cases hi : i.val < s
          · exact h1 ⟨i.val, hi⟩
          · have hil : i = Fin.last s := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
            subst hil; exact h2
      by_cases h1 : ∀ i : Fin s, g < x i.castSucc <;> by_cases h2 : g < x (Fin.last s) <;>
        simp [hall, h1, h2]
    rw [hrew, hmp_all.integral_comp' (g := G), integral_prod _ hG_int]
    have hinner : ∀ x_last : ℝ,
        ∫ q : ℝ × (Fin s → ℝ), G (x_last, q) ∂((expMeas h).prod (vecMeas s 1)) =
          (h / (h + s)) * ∫ y, (if y < x_last then f (min y x_last) else 0) ∂(expMeas (h + s)) := by
      intro x_last
      have h1 := ih hh (f := fun y => if y < x_last then f y else 0)
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) hf_meas measurable_const)
        ⟨C, fun y => by split_ifs; exact hC y; simpa using hCnn⟩
      rw [h1]
      congr 2; funext y
      split_ifs with hlt
      · rw [min_eq_left hlt.le]
      · rfl
    simp_rw [hinner, integral_const_mul]
    have hF_int : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then f (min p.1 p.2) else 0)
        ((expMeas (h + s)).prod (expMeas 1)) :=
      Integrable.of_bound
        (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (hf_meas.comp (measurable_fst.min measurable_snd)) measurable_const).aestronglyMeasurable
        C (ae_of_all _ fun p => by split_ifs; simpa [Real.norm_eq_abs] using hC _; simpa using hCnn)
    rw [← integral_prod_symm _ hF_int, expMeas_min_prod_lt (by positivity : 0 < h + s) hf_meas ⟨C, hC⟩]
    have hhs : (h + (s : ℝ)) ≠ 0 := by positivity
    have heq_rate : h + (s : ℝ) + 1 = h + ((s + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq_rate]
    field_simp [hhs]

/-- 1D exponential cone identity (unbounded threshold `Δ = none`):
For `r > 0` and `z ≤ 0`: `∫ e^{z y} d(Exp r) - 1 = (z / r) * ∫ e^{z y} d(Exp r)`. -/
private lemma expMeas_cone_1d_none {r z : ℝ} (hr : 0 < r) (hz : z ≤ 0) :
    (∫ y, Real.exp (z * y) ∂(expMeas r)) - 1 =
      (z / r) * ∫ y, Real.exp (z * y) ∂(expMeas r) := by
  have hrz : z - r < 0 := by linarith
  have hint : ∫ y, Real.exp (z * y) ∂(expMeas r) = r / (r - z) := by
    rw [expMeas_integral_eq hr, MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hrew : (fun y : ℝ => (r * Real.exp (-r * y)) • Real.exp (z * y)) =
        fun y => r * Real.exp ((z - r) * y) := by
      funext y; simp only [smul_eq_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrew, integral_const_mul]
    have h0 := integral_exp_mul_Ioi hrz 0
    simp only [mul_zero, Real.exp_zero] at h0
    rw [h0]
    have hne : z - r ≠ 0 := hrz.ne
    have hne2 : r - z ≠ 0 := by linarith
    field_simp [hne, hne2]; ring
  rw [hint]
  have hne : r - z ≠ 0 := by linarith
  field_simp [hr.ne', hne]; ring

/-- 1D exponential cone identity (finite threshold `Δ₀ ≥ 0`):
For `r > 0`, `z ≤ 0`, `Δ₀ ≥ 0`:
`∫ e^{z * min y Δ₀} d(Exp r) - 1 = (z / r) * ∫_{y < Δ₀} e^{z y} d(Exp r)`. -/
private lemma expMeas_cone_1d_some {r z Δ₀ : ℝ} (hr : 0 < r) (hz : z ≤ 0) (hΔ₀ : 0 ≤ Δ₀) :
    (∫ y, Real.exp (z * min y Δ₀) ∂(expMeas r)) - 1 =
      (z / r) * ∫ y, (if y < Δ₀ then Real.exp (z * y) else 0) ∂(expMeas r) := by
  have hrz : z - r < 0 := by linarith
  have hrz_ne : z - r ≠ 0 := hrz.ne
  have hrz2_ne : r - z ≠ 0 := by linarith
  -- Compute `J := ∫ y in Ico 0 Δ₀, r * exp ((z - r) * y)` via FTC!
  have hJ : ∫ y in Set.Ico (0 : ℝ) Δ₀, r * Real.exp ((z - r) * y) =
      (r / (r - z)) * (1 - Real.exp ((z - r) * Δ₀)) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hΔ₀]
    let F : ℝ → ℝ := fun y => (r / (z - r)) * Real.exp ((z - r) * y)
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) Δ₀, HasDerivAt F (r * Real.exp ((z - r) * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t => (z - r) * t) (z - r) y := by
        simpa using (hasDerivAt_id y).const_mul (z - r)
      have h2 := (Real.hasDerivAt_exp ((z - r) * y)).comp y h1
      have h3 := h2.const_mul (r / (z - r))
      refine h3.congr_deriv ?_
      field_simp [hrz_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 Δ₀)]
    dsimp [F]; simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [hrz_ne, hrz2_ne]; ring
  -- RHS integral equals `J`!
  have hRHS_int : ∫ y, (if y < Δ₀ then Real.exp (z * y) else 0) ∂(expMeas r) =
      (r / (r - z)) * (1 - Real.exp ((z - r) * Δ₀)) := by
    rw [expMeas_integral_eq hr, ← hJ]
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy0 : 0 ≤ y <;> by_cases hyΔ : y < Δ₀
    · have hmem1 : y ∈ Set.Ici (0 : ℝ) := hy0
      have hmem2 : y ∈ Set.Ico (0 : ℝ) Δ₀ := ⟨hy0, hyΔ⟩
      simp only [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hyΔ, ↓reduceIte,
        smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    · have hmem1 : y ∈ Set.Ici (0 : ℝ) := hy0
      have hnot2 : y ∉ Set.Ico (0 : ℝ) Δ₀ := fun h => hyΔ h.2
      simp [Set.indicator_of_mem hmem1, hyΔ]
    · have hnot1 : y ∉ Set.Ici (0 : ℝ) := hy0
      have hnot2 : y ∉ Set.Ico (0 : ℝ) Δ₀ := fun h => hy0 h.1
      simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    · have hnot1 : y ∉ Set.Ici (0 : ℝ) := hy0
      have hnot2 : y ∉ Set.Ico (0 : ℝ) Δ₀ := fun h => hy0 h.1
      simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  -- LHS integral splits into `[0, Δ₀)` and `[Δ₀, ∞)`!
  have hLHS_int : ∫ y, Real.exp (z * min y Δ₀) ∂(expMeas r) =
      (r / (r - z)) * (1 - Real.exp ((z - r) * Δ₀)) + Real.exp ((z - r) * Δ₀) := by
    rw [expMeas_integral_eq hr]
    have hsplit : Set.Ici (0 : ℝ) = Set.Ico (0 : ℝ) Δ₀ ∪ Set.Ici Δ₀ := by
      ext y; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hy; by_cases hlt : y < Δ₀
        · exact Or.inl ⟨hy, hlt⟩
        · exact Or.inr (le_of_not_gt hlt)
      · rintro (⟨hy, _⟩ | hy); exact hy; exact le_trans hΔ₀ hy
    have hdisj : Disjoint (Set.Ico (0 : ℝ) Δ₀) (Set.Ici Δ₀) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1.2
    have hint1 : IntegrableOn (fun y => (r * Real.exp (-r * y)) • Real.exp (z * min y Δ₀))
        (Set.Ico (0 : ℝ) Δ₀) volume := by
      have hc : Continuous (fun y : ℝ => (r * Real.exp (-r * y)) • Real.exp (z * min y Δ₀)) := by
        fun_prop
      exact (hc.integrableOn_Icc (a := 0) (b := Δ₀)).mono_set Set.Ico_subset_Icc_self
    have hint2 : IntegrableOn (fun y => (r * Real.exp (-r * y)) • Real.exp (z * min y Δ₀))
        (Set.Ici Δ₀) volume := by
      have hrew : Set.EqOn (fun y => (r * Real.exp (-r * y)) • Real.exp (z * min y Δ₀))
          (fun y => (r * Real.exp (z * Δ₀)) * Real.exp (-r * y)) (Set.Ici Δ₀) := by
        intro y hy; simp only [smul_eq_mul, min_eq_right (Set.mem_Ici.mp hy)]; ring
      rw [integrableOn_congr_fun hrew measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (by linarith : -r < 0) Δ₀).const_mul _
    rw [hsplit, setIntegral_union hdisj measurableSet_Ici hint1 hint2]
    congr 1
    · rw [← hJ]
      refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      simp only [smul_eq_mul, min_eq_left hy.2.le, mul_assoc, ← Real.exp_add]
      congr 2; ring
    · have hrew : Set.EqOn (fun y => (r * Real.exp (-r * y)) • Real.exp (z * min y Δ₀))
          (fun y => (r * Real.exp (z * Δ₀)) * Real.exp (-r * y)) (Set.Ici Δ₀) := by
        intro y hy; simp only [smul_eq_mul, min_eq_right (Set.mem_Ici.mp hy)]; ring
      rw [setIntegral_congr_fun measurableSet_Ici hrew, MeasureTheory.integral_Ici_eq_integral_Ioi,
        integral_const_mul, integral_exp_mul_Ioi (by linarith : -r < 0) Δ₀]
      have hexp : Real.exp (z * Δ₀) * Real.exp (-r * Δ₀) = Real.exp ((z - r) * Δ₀) := by
        rw [← Real.exp_add]; congr 1; ring
      calc r * Real.exp (z * Δ₀) * (-Real.exp (-r * Δ₀) / -r)
          = Real.exp (z * Δ₀) * Real.exp (-r * Δ₀) := by field_simp [hr.ne']
        _ = Real.exp ((z - r) * Δ₀) := hexp
  rw [hLHS_int, hRHS_int]
  field_simp [hr.ne', hrz2_ne]; ring

/-- Full multi-variable exponential cone identity (`Δ = none`) for Lemma 2! -/
private lemma expMeas_min_cone_none (s : ℕ) {h z : ℝ} (hh : 0 < h) (hz : z ≤ 0) (c₀ : ℝ) :
    (∫ p : ℝ × (Fin s → ℝ), Real.exp (z * (minVec p.1 p.2 + c₀)) ∂((expMeas h).prod (vecMeas s 1))) -
      Real.exp (z * c₀) =
    (z / h) * ∫ p : ℝ × (Fin s → ℝ),
      (if ∀ i : Fin s, p.1 < p.2 i then Real.exp (z * (p.1 + c₀)) else 0)
      ∂((expMeas h).prod (vecMeas s 1)) := by
  have h1 : ∀ y : ℝ, Real.exp (z * (y + c₀)) = Real.exp (z * c₀) * Real.exp (z * y) := fun y => by
    rw [← Real.exp_add]; congr 1; ring
  have hb : ∃ C, ∀ y : ℝ, |if 0 ≤ y then Real.exp (z * y) else 0| ≤ C := ⟨1, fun y => by
    split_ifs with hy
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz hy)
    · simp⟩
  have hmeas_b : Measurable (fun y : ℝ => if 0 ≤ y then Real.exp (z * y) else 0) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hae_min : ∀ᵐ p : ℝ × (Fin s → ℝ) ∂((expMeas h).prod (vecMeas s 1)),
      0 ≤ p.1 ∧ ∀ i : Fin s, 0 ≤ p.2 i := by
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (vecMeas s 1) := vecMeas_isProbability s one_pos
    have h1' : ∀ᵐ x : Fin s → ℝ ∂(vecMeas s 1), ∀ i : Fin s, 0 ≤ x i := by
      rw [ae_all_iff]
      intro i
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin s => expMeas 1) i
      exact hmp.quasiMeasurePreserving.ae expMeas_ae_nonneg
    have hmp_set : MeasurableSet {p : ℝ × (Fin s → ℝ) | 0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i} := by
      have : {p : ℝ × (Fin s → ℝ) | 0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i} =
          {p | 0 ≤ p.1} ∩ ⋂ i : Fin s, {p | 0 ≤ p.2 i} := by ext p; simp
      rw [this]
      exact (measurableSet_le measurable_const measurable_fst).inter
        (MeasurableSet.iInter fun i => measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd))
    exact (Measure.ae_prod_iff_ae_ae hmp_set).mpr
      (expMeas_ae_nonneg.mono fun g hg => h1'.mono fun x hx => ⟨hg, hx⟩)
  have hmin_nn : ∀ g (x : Fin s → ℝ), 0 ≤ g → (∀ i, 0 ≤ x i) → 0 ≤ minVec g x := by
    intro g x hg hx
    rw [minVec_eq_inf']
    refine Finset.le_inf' _ _ fun o _ => ?_
    cases o with | none => exact hg | some i => exact hx i
  have hLHS : ∫ p : ℝ × (Fin s → ℝ), Real.exp (z * (minVec p.1 p.2 + c₀)) ∂((expMeas h).prod (vecMeas s 1)) =
      Real.exp (z * c₀) * ∫ y, Real.exp (z * y) ∂(expMeas (h + s)) := by
    have hcongr : (fun p : ℝ × (Fin s → ℝ) => Real.exp (z * (minVec p.1 p.2 + c₀))) =ᵐ[(expMeas h).prod (vecMeas s 1)]
        fun p => Real.exp (z * c₀) * (if 0 ≤ minVec p.1 p.2 then Real.exp (z * minVec p.1 p.2) else 0) := by
      filter_upwards [hae_min] with p ⟨hp1, hp2⟩
      rw [if_pos (hmin_nn p.1 p.2 hp1 hp2), h1]
    rw [integral_congr_ae hcongr, integral_const_mul, expMeas_vec_min s hh hmeas_b hb]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [expMeas_ae_nonneg] with y hy
    simp [hy]
  have hRHS : ∫ p : ℝ × (Fin s → ℝ),
      (if ∀ i : Fin s, p.1 < p.2 i then Real.exp (z * (p.1 + c₀)) else 0)
      ∂((expMeas h).prod (vecMeas s 1)) =
      Real.exp (z * c₀) * ((h / (h + s)) * ∫ y, Real.exp (z * y) ∂(expMeas (h + s))) := by
    have hcongr : (fun p : ℝ × (Fin s → ℝ) => if ∀ i : Fin s, p.1 < p.2 i then Real.exp (z * (p.1 + c₀)) else 0)
        =ᵐ[(expMeas h).prod (vecMeas s 1)]
        fun p => Real.exp (z * c₀) *
          (if ∀ i : Fin s, p.1 < p.2 i then (if 0 ≤ p.1 then Real.exp (z * p.1) else 0) else 0) := by
      filter_upwards [hae_min] with p ⟨hp1, _⟩
      split_ifs <;> simp [h1]
    rw [integral_congr_ae hcongr, integral_const_mul, expMeas_vec_min_lt s hh hmeas_b hb]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [expMeas_ae_nonneg] with y hy
    simp [hy]
  rw [hLHS, hRHS]
  have hcone := expMeas_cone_1d_none (by positivity : 0 < h + s) hz
  have hhs : (h + (s : ℝ)) ≠ 0 := by positivity
  calc Real.exp (z * c₀) * (∫ y, Real.exp (z * y) ∂expMeas (h + s)) - Real.exp (z * c₀)
      = Real.exp (z * c₀) * ((∫ y, Real.exp (z * y) ∂expMeas (h + s)) - 1) := by ring
    _ = Real.exp (z * c₀) * ((z / (h + s)) * ∫ y, Real.exp (z * y) ∂expMeas (h + s)) := by rw [hcone]
    _ = z / h * (Real.exp (z * c₀) * (h / (h + s) * ∫ y, Real.exp (z * y) ∂expMeas (h + s))) := by
        field_simp [hh.ne', hhs]

/-- Full multi-variable exponential cone identity (`Δ = some Δ₀` with `Δ₀ ≥ 0`) for Lemma 2! -/
private lemma expMeas_min_cone_some (s : ℕ) {h z Δ₀ : ℝ} (hh : 0 < h) (hz : z ≤ 0)
    (hΔ₀ : 0 ≤ Δ₀) (c₀ : ℝ) :
    (∫ p : ℝ × (Fin s → ℝ), Real.exp (z * min (Δ₀ + c₀) (minVec p.1 p.2 + c₀))
        ∂((expMeas h).prod (vecMeas s 1))) - Real.exp (z * c₀) =
    (z / h) * ∫ p : ℝ × (Fin s → ℝ),
      (if (∀ i : Fin s, p.1 < p.2 i) ∧ p.1 < Δ₀ then Real.exp (z * (p.1 + c₀)) else 0)
      ∂((expMeas h).prod (vecMeas s 1)) := by
  have h1 : ∀ y : ℝ, Real.exp (z * (y + c₀)) = Real.exp (z * c₀) * Real.exp (z * y) := fun y => by
    rw [← Real.exp_add]; congr 1; ring
  have hmin_add : ∀ y : ℝ, min (Δ₀ + c₀) (y + c₀) = min y Δ₀ + c₀ := fun y => by
    rw [min_comm, min_add_add_right]
  have hb1 : ∃ C, ∀ y : ℝ, |if 0 ≤ y then Real.exp (z * min y Δ₀) else 0| ≤ C := ⟨1, fun y => by
    split_ifs with hy
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz (le_min hy hΔ₀))
    · simp⟩
  have hmeas1 : Measurable (fun y : ℝ => if 0 ≤ y then Real.exp (z * min y Δ₀) else 0) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hb2 : ∃ C, ∀ y : ℝ, |if 0 ≤ y ∧ y < Δ₀ then Real.exp (z * y) else 0| ≤ C := ⟨1, fun y => by
    split_ifs with hy
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz hy.1)
    · simp⟩
  have hmeas2 : Measurable (fun y : ℝ => if 0 ≤ y ∧ y < Δ₀ then Real.exp (z * y) else 0) :=
    Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) (by fun_prop) measurable_const
  have hae_min : ∀ᵐ p : ℝ × (Fin s → ℝ) ∂((expMeas h).prod (vecMeas s 1)),
      0 ≤ p.1 ∧ ∀ i : Fin s, 0 ≤ p.2 i := by
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (vecMeas s 1) := vecMeas_isProbability s one_pos
    have h1' : ∀ᵐ x : Fin s → ℝ ∂(vecMeas s 1), ∀ i : Fin s, 0 ≤ x i := by
      rw [ae_all_iff]
      intro i
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin s => expMeas 1) i
      exact hmp.quasiMeasurePreserving.ae expMeas_ae_nonneg
    have hmp_set : MeasurableSet {p : ℝ × (Fin s → ℝ) | 0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i} := by
      have : {p : ℝ × (Fin s → ℝ) | 0 ≤ p.1 ∧ ∀ i, 0 ≤ p.2 i} =
          {p | 0 ≤ p.1} ∩ ⋂ i : Fin s, {p | 0 ≤ p.2 i} := by ext p; simp
      rw [this]
      exact (measurableSet_le measurable_const measurable_fst).inter
        (MeasurableSet.iInter fun i => measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd))
    exact (Measure.ae_prod_iff_ae_ae hmp_set).mpr
      (expMeas_ae_nonneg.mono fun g hg => h1'.mono fun x hx => ⟨hg, hx⟩)
  have hmin_nn : ∀ g (x : Fin s → ℝ), 0 ≤ g → (∀ i, 0 ≤ x i) → 0 ≤ minVec g x := by
    intro g x hg hx
    rw [minVec_eq_inf']
    refine Finset.le_inf' _ _ fun o _ => ?_
    cases o with | none => exact hg | some i => exact hx i
  have hLHS : ∫ p : ℝ × (Fin s → ℝ), Real.exp (z * min (Δ₀ + c₀) (minVec p.1 p.2 + c₀))
      ∂((expMeas h).prod (vecMeas s 1)) =
      Real.exp (z * c₀) * ∫ y, Real.exp (z * min y Δ₀) ∂(expMeas (h + s)) := by
    have hcongr : (fun p : ℝ × (Fin s → ℝ) => Real.exp (z * min (Δ₀ + c₀) (minVec p.1 p.2 + c₀)))
        =ᵐ[(expMeas h).prod (vecMeas s 1)]
        fun p => Real.exp (z * c₀) *
          (if 0 ≤ minVec p.1 p.2 then Real.exp (z * min (minVec p.1 p.2) Δ₀) else 0) := by
      filter_upwards [hae_min] with p ⟨hp1, hp2⟩
      rw [if_pos (hmin_nn p.1 p.2 hp1 hp2), hmin_add, h1]
    rw [integral_congr_ae hcongr, integral_const_mul, expMeas_vec_min s hh hmeas1 hb1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [expMeas_ae_nonneg] with y hy
    simp [hy]
  have hRHS : ∫ p : ℝ × (Fin s → ℝ),
      (if (∀ i : Fin s, p.1 < p.2 i) ∧ p.1 < Δ₀ then Real.exp (z * (p.1 + c₀)) else 0)
      ∂((expMeas h).prod (vecMeas s 1)) =
      Real.exp (z * c₀) * ((h / (h + s)) *
        ∫ y, (if y < Δ₀ then Real.exp (z * y) else 0) ∂(expMeas (h + s))) := by
    have hcongr : (fun p : ℝ × (Fin s → ℝ) =>
        if (∀ i : Fin s, p.1 < p.2 i) ∧ p.1 < Δ₀ then Real.exp (z * (p.1 + c₀)) else 0)
        =ᵐ[(expMeas h).prod (vecMeas s 1)]
        fun p => Real.exp (z * c₀) *
          (if ∀ i : Fin s, p.1 < p.2 i then (if 0 ≤ p.1 ∧ p.1 < Δ₀ then Real.exp (z * p.1) else 0) else 0) := by
      filter_upwards [hae_min] with p ⟨hp1, _⟩
      by_cases hlt : ∀ i : Fin s, p.1 < p.2 i <;> by_cases hΔ : p.1 < Δ₀ <;>
        simp [hlt, hΔ, hp1, h1]
    rw [integral_congr_ae hcongr, integral_const_mul, expMeas_vec_min_lt s hh hmeas2 hb2]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [expMeas_ae_nonneg] with y hy
    simp [hy]
  rw [hLHS, hRHS]
  have hcone := expMeas_cone_1d_some (by positivity : 0 < h + s) hz hΔ₀
  have hhs : (h + (s : ℝ)) ≠ 0 := by positivity
  calc Real.exp (z * c₀) * (∫ y, Real.exp (z * min y Δ₀) ∂expMeas (h + s)) - Real.exp (z * c₀)
      = Real.exp (z * c₀) * ((∫ y, Real.exp (z * min y Δ₀) ∂expMeas (h + s)) - 1) := by ring
    _ = Real.exp (z * c₀) * ((z / (h + s)) *
          ∫ y, (if y < Δ₀ then Real.exp (z * y) else 0) ∂expMeas (h + s)) := by rw [hcone]
    _ = z / h * (Real.exp (z * c₀) * (h / (h + s) *
          ∫ y, (if y < Δ₀ then Real.exp (z * y) else 0) ∂expMeas (h + s))) := by
        field_simp [hh.ne', hhs]

/- ### Section 5b: Almost-everywhere positivity and no-ties lemmas -/

private lemma vecMeas_ae_pos (n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ v : Fin n → ℝ ∂(vecMeas n h), ∀ c : Fin n, 0 < v c := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  rw [ae_all_iff]
  intro c
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => expMeas h) c).quasiMeasurePreserving.ae
    expMeas_ae_pos

private lemma costMeas_ae_pos (m n : ℕ) :
    ∀ᵐ A : Costs m n ∂(costMeas m n), ∀ r : Fin m, ∀ c : Fin n, 0 < A r c := by
  have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
  rw [ae_all_iff]
  intro r
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin m => vecMeas n 1) r).quasiMeasurePreserving.ae
    (vecMeas_ae_pos n one_pos)

private lemma confMeas_ae_pos (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ p : Costs m n × (Fin n → ℝ) ∂(confMeas m n h),
      (∀ r : Fin m, ∀ c : Fin n, 0 < p.1 r c) ∧ (∀ c : Fin n, 0 < p.2 c) := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
  unfold confMeas
  have h1 : ∀ᵐ p : Costs m n × (Fin n → ℝ) ∂((costMeas m n).prod (vecMeas n h)),
      ∀ r : Fin m, ∀ c : Fin n, 0 < p.1 r c :=
    Measure.quasiMeasurePreserving_fst.ae (costMeas_ae_pos m n)
  have h2 : ∀ᵐ p : Costs m n × (Fin n → ℝ) ∂((costMeas m n).prod (vecMeas n h)),
      ∀ c : Fin n, 0 < p.2 c :=
    Measure.quasiMeasurePreserving_snd.ae (vecMeas_ae_pos n hh)
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨hp1, hp2⟩

/-- If `φ : (Fin n → ℝ) → ℝ` is measurable and does not depend on coordinate `c`, then `v c ≠ φ v` a.e. -/
private lemma vecMeas_ae_ne_indep {n : ℕ} {h : ℝ} (hh : 0 < h) (c : Fin n)
    {φ : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_indep : ∀ (v : Fin n → ℝ) (x : ℝ), φ (Function.update v c x) = φ v) :
    ∀ᵐ v : Fin n → ℝ ∂(vecMeas n h), v c ≠ φ v := by
  cases n with
  | zero => exact Fin.elim0 c
  | succ n =>
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) c
    have hmp : MeasurePreserving e (vecMeas (n + 1) h) ((expMeas h).prod (vecMeas n h)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeas h) c
    let ψ : (Fin n → ℝ) → ℝ := fun rest => φ (e.symm (0, rest))
    have hψ_meas : Measurable ψ := hφ_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hφ_eq : ∀ v : Fin (n + 1) → ℝ, φ v = ψ (e v).2 := by
      intro v
      have hupd : Function.update v c 0 = e.symm (0, (e v).2) := by
        apply e.injective; rw [e.apply_symm_apply]
        apply Prod.ext
        · change Function.update v c 0 c = 0; simp
        · funext i
          change Function.update v c 0 (c.succAbove i) = v (c.succAbove i)
          simp [Fin.succAbove_ne]
      rw [← hφ_indep v 0, hupd]
    have hs : MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 = ψ q.2} :=
      measurableSet_eq_fun measurable_fst (hψ_meas.comp measurable_snd)
    have hzero : ((expMeas h).prod (vecMeas n h)) {q : ℝ × (Fin n → ℝ) | q.1 = ψ q.2} = 0 := by
      rw [← lintegral_indicator_one hs]
      rw [lintegral_prod_symm (f := {q : ℝ × (Fin n → ℝ) | q.1 = ψ q.2}.indicator (1 : ℝ × (Fin n → ℝ) → ENNReal))
        ((measurable_const : Measurable (1 : ℝ × (Fin n → ℝ) → ENNReal)).indicator hs).aemeasurable]
      have hin : ∀ rest : Fin n → ℝ,
          ∫⁻ x : ℝ, {q : ℝ × (Fin n → ℝ) | q.1 = ψ q.2}.indicator (1 : ℝ × (Fin n → ℝ) → ENNReal) (x, rest)
            ∂(expMeas h) = 0 := by
        intro rest
        have hrew : (fun x : ℝ => {q : ℝ × (Fin n → ℝ) | q.1 = ψ q.2}.indicator
            (1 : ℝ × (Fin n → ℝ) → ENNReal) (x, rest)) =
            ({ψ rest} : Set ℝ).indicator (1 : ℝ → ENNReal) := by
          funext x; by_cases hx : x = ψ rest <;> simp [Set.indicator, hx]
        rw [hrew, lintegral_indicator_one (measurableSet_singleton _)]
        exact expMeas_ac h Real.volume_singleton
      simp_rw [hin, lintegral_zero]

    have hae_q : ∀ᵐ q : ℝ × (Fin n → ℝ) ∂((expMeas h).prod (vecMeas n h)), q.1 ≠ ψ q.2 := by
      rw [ae_iff]
      have hset : {q : ℝ × (Fin n → ℝ) | ¬ q.1 ≠ ψ q.2} = {q | q.1 = ψ q.2} := by ext q; simp
      rw [hset, hzero]
    have hae_v := hmp.quasiMeasurePreserving.ae hae_q
    filter_upwards [hae_v] with v hv
    rw [hφ_eq v]
    exact hv

/-- If `φ : Costs m n → ℝ` is measurable and does not depend on `(r, c)`, then `A r c ≠ φ A` a.e. -/
private lemma costMeas_ae_ne_indep {m n : ℕ} (r : Fin m) (c : Fin n)
    {φ : Costs m n → ℝ} (hφ_meas : Measurable φ)
    (hφ_indep : ∀ (A : Costs m n) (x : ℝ), φ (Function.update A r (Function.update (A r) c x)) = φ A) :
    ∀ᵐ A : Costs m n ∂(costMeas m n), A r c ≠ φ A := by
  cases m with
  | zero => exact Fin.elim0 r
  | succ m =>
    have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
    have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) r
    have hmp : MeasurePreserving e (costMeas (m + 1) n) ((vecMeas n 1).prod (costMeas m n)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => vecMeas n 1) r
    have hs : MeasurableSet {q : (Fin n → ℝ) × Costs m n | q.1 c = φ (e.symm q)} :=
      measurableSet_eq_fun ((measurable_pi_apply c).comp measurable_fst)
        (hφ_meas.comp e.symm.measurable)
    have hzero : ((vecMeas n 1).prod (costMeas m n)) {q : (Fin n → ℝ) × Costs m n | q.1 c = φ (e.symm q)} = 0 := by
      rw [← lintegral_indicator_one hs]
      rw [lintegral_prod_symm (f := {q : (Fin n → ℝ) × Costs m n | q.1 c = φ (e.symm q)}.indicator
          (1 : (Fin n → ℝ) × Costs m n → ENNReal))
        ((measurable_const : Measurable (1 : (Fin n → ℝ) × Costs m n → ENNReal)).indicator hs).aemeasurable]
      have hin : ∀ rest : Costs m n,
          ∫⁻ row : Fin n → ℝ, {q : (Fin n → ℝ) × Costs m n | q.1 c = φ (e.symm q)}.indicator
            (1 : (Fin n → ℝ) × Costs m n → ENNReal) (row, rest) ∂(vecMeas n 1) = 0 := by
        intro rest
        have hae_row : ∀ᵐ row : Fin n → ℝ ∂(vecMeas n 1), row c ≠ φ (e.symm (row, rest)) := by
          refine vecMeas_ae_ne_indep one_pos c
            (hφ_meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))) ?_
          intro row x
          have hupd : e.symm (Function.update row c x, rest) =
              Function.update (e.symm (row, rest)) r (Function.update (e.symm (row, rest) r) c x) := by
            apply e.injective; rw [e.apply_symm_apply]
            apply Prod.ext
            · change Function.update row c x =
                Function.update (e.symm (row, rest)) r (Function.update (e.symm (row, rest) r) c x) r
              have hr_eq : e.symm (row, rest) r = row := by
                have := congrArg Prod.fst (e.apply_symm_apply (row, rest))
                exact this
              rw [Function.update_self, hr_eq]
            · funext i
              change rest i = Function.update (e.symm (row, rest)) r
                (Function.update (e.symm (row, rest) r) c x) (r.succAbove i)
              rw [Function.update_of_ne (Fin.succAbove_ne r i)]
              have := congrFun (congrArg Prod.snd (e.apply_symm_apply (row, rest))) i
              exact this.symm
          rw [hupd, hφ_indep]
        have hrew : (fun row : Fin n → ℝ => {q : (Fin n → ℝ) × Costs m n | q.1 c = φ (e.symm q)}.indicator
            (1 : (Fin n → ℝ) × Costs m n → ENNReal) (row, rest)) =ᵐ[vecMeas n 1] fun _ => 0 := by
          filter_upwards [hae_row] with row hrow
          simp [Set.indicator, hrow]
        rw [lintegral_congr_ae hrew, lintegral_zero]
      simp_rw [hin, lintegral_zero]

    have hae_q : ∀ᵐ q : (Fin n → ℝ) × Costs m n ∂((vecMeas n 1).prod (costMeas m n)),
        q.1 c ≠ φ (e.symm q) := by
      rw [ae_iff]
      have hset : {q : (Fin n → ℝ) × Costs m n | ¬ q.1 c ≠ φ (e.symm q)} =
          {q | q.1 c = φ (e.symm q)} := by ext q; simp
      rw [hset, hzero]
    have hae_A := hmp.quasiMeasurePreserving.ae hae_q
    filter_upwards [hae_A] with A hA
    have hA' : (e A).1 c ≠ φ A := by simpa only [e.symm_apply_apply] using hA
    exact hA'

private lemma measurable_gcost {k m n : ℕ} (M : GMatch k m n) :
    Measurable (fun p : Costs m n × (Fin n → ℝ) => gcost M p.1 p.2) := by
  unfold gcost
  refine Finset.measurable_sum Finset.univ fun c _ => ?_
  cases M.toFun c with
  | none => exact measurable_const
  | some x =>
    cases x with
    | none => exact (measurable_pi_apply c).comp measurable_snd
    | some r => exact (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_fst)

/-- For distinct `M₁ ≠ M₂ : GMatch k m n`, `gcost M₁ A a ≠ gcost M₂ A a` for `confMeas m n h`-a.e. `(A, a)`. -/
private lemma confMeas_ae_gcost_ne {k m n : ℕ} {h : ℝ} (hh : 0 < h)
    {M₁ M₂ : GMatch k m n} (hne : M₁ ≠ M₂) :
    ∀ᵐ p : Costs m n × (Fin n → ℝ) ∂(confMeas m n h), gcost M₁ p.1 p.2 ≠ gcost M₂ p.1 p.2 := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
  have hex : ∃ c : Fin n, M₁.toFun c ≠ M₂.toFun c := by
    by_contra hall; push Not at hall
    exact hne (GMatch.ext (funext hall))
  obtain ⟨c₀, hc₀⟩ := hex
  have hmeas_eq : MeasurableSet {p : Costs m n × (Fin n → ℝ) | gcost M₁ p.1 p.2 = gcost M₂ p.1 p.2} :=
    measurableSet_eq_fun (measurable_gcost M₁) (measurable_gcost M₂)
  -- Helper: either `M₁.toFun c₀` is `some x` (with `M₂.toFun c₀ ≠ some x`) or vice versa!
  have hcase : ∀ (N₁ N₂ : GMatch k m n) (x : Option (Fin m)),
      N₁.toFun c₀ = some x → N₂.toFun c₀ ≠ some x →
      ∀ᵐ p : Costs m n × (Fin n → ℝ) ∂(confMeas m n h), gcost N₁ p.1 p.2 ≠ gcost N₂ p.1 p.2 := by
    intro N₁ N₂ x h1 h2
    have hme : MeasurableSet {p : Costs m n × (Fin n → ℝ) | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2} :=
      measurableSet_eq_fun (measurable_gcost N₁) (measurable_gcost N₂)
    rw [ae_iff]
    have hset : {p : Costs m n × (Fin n → ℝ) | ¬ gcost N₁ p.1 p.2 ≠ gcost N₂ p.1 p.2} =
        {p | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2} := by ext p; simp
    rw [hset, ← lintegral_indicator_one hme]
    unfold confMeas
    cases x with
    | none =>
      -- Variable `a c₀` has coeff 1 in `gcost N₁` and coeff 0 in `gcost N₂`!
      rw [lintegral_prod (f := {p : Costs m n × (Fin n → ℝ) | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2}.indicator
          (1 : Costs m n × (Fin n → ℝ) → ENNReal))
        ((measurable_const : Measurable (1 : Costs m n × (Fin n → ℝ) → ENNReal)).indicator hme).aemeasurable]
      have hin : ∀ A : Costs m n,
          ∫⁻ a : Fin n → ℝ, {p : Costs m n × (Fin n → ℝ) | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2}.indicator
            (1 : Costs m n × (Fin n → ℝ) → ENNReal) (A, a) ∂(vecMeas n h) = 0 := by
        intro A
        let φ : (Fin n → ℝ) → ℝ := fun a => gcost N₂ A a - (gcost N₁ A a - a c₀)
        have hφ_meas : Measurable φ :=
          ((measurable_gcost N₂).comp (measurable_const.prodMk measurable_id)).sub
            (((measurable_gcost N₁).comp (measurable_const.prodMk measurable_id)).sub (measurable_pi_apply c₀))
        have hφ_indep : ∀ (a : Fin n → ℝ) (y : ℝ), φ (Function.update a c₀ y) = φ a := by
          intro a y
          dsimp only [φ]
          have hN2 : gcost N₂ A (Function.update a c₀ y) = gcost N₂ A a := by
            unfold gcost; refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : c = c₀
            · subst hc
              cases hmc : N₂.toFun c with
              | none => rfl
              | some v =>
                cases v with
                | none => exact absurd hmc h2
                | some r => rfl
            · cases N₂.toFun c with
              | none => rfl
              | some v => cases v with | none => simp [Function.update, hc] | some r => rfl
          have hN1 : gcost N₁ A (Function.update a c₀ y) - Function.update a c₀ y c₀ =
              gcost N₁ A a - a c₀ := by
            unfold gcost
            have hs : ∀ (v : Fin n → ℝ),
                (∑ c : Fin n, match N₁.toFun c with | none => 0 | some none => v c | some (some r) => A r c) - v c₀ =
                ∑ c ∈ Finset.univ.erase c₀,
                  match N₁.toFun c with | none => 0 | some none => v c | some (some r) => A r c := by
              intro v
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), h1]; ring
            rw [hs, hs]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hne' : c ≠ c₀ := (Finset.mem_erase.mp hc).1
            cases N₁.toFun c with
            | none => rfl
            | some v => cases v with | none => simp [Function.update, hne'] | some r => rfl
          rw [hN2, hN1]
        have hae := vecMeas_ae_ne_indep hh c₀ hφ_meas hφ_indep
        have hrew : (fun a : Fin n → ℝ =>
            {p : Costs m n × (Fin n → ℝ) | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2}.indicator
              (1 : Costs m n × (Fin n → ℝ) → ENNReal) (A, a)) =ᵐ[vecMeas n h] fun _ => 0 := by
          filter_upwards [hae] with a ha
          have hne_g : gcost N₁ A a ≠ gcost N₂ A a := fun heq => ha (by dsimp [φ]; linarith)
          simp [Set.indicator, hne_g]
        rw [lintegral_congr_ae hrew, lintegral_zero]
      simp_rw [hin, lintegral_zero]

    | some r₀ =>
      -- Variable `A r₀ c₀` has coeff 1 in `gcost N₁` and coeff 0 in `gcost N₂`!
      rw [lintegral_prod_symm (f := {p : Costs m n × (Fin n → ℝ) | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2}.indicator
          (1 : Costs m n × (Fin n → ℝ) → ENNReal))
        ((measurable_const : Measurable (1 : Costs m n × (Fin n → ℝ) → ENNReal)).indicator hme).aemeasurable]
      have hin : ∀ a : Fin n → ℝ,
          ∫⁻ A : Costs m n, {p : Costs m n × (Fin n → ℝ) | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2}.indicator
            (1 : Costs m n × (Fin n → ℝ) → ENNReal) (A, a) ∂(costMeas m n) = 0 := by
        intro a
        let φ : Costs m n → ℝ := fun A => gcost N₂ A a - (gcost N₁ A a - A r₀ c₀)
        have hφ_meas : Measurable φ :=
          ((measurable_gcost N₂).comp (measurable_id.prodMk measurable_const)).sub
            (((measurable_gcost N₁).comp (measurable_id.prodMk measurable_const)).sub
              ((measurable_pi_apply c₀).comp (measurable_pi_apply r₀)))
        have hφ_indep : ∀ (A : Costs m n) (y : ℝ),
            φ (Function.update A r₀ (Function.update (A r₀) c₀ y)) = φ A := by
          intro A y
          dsimp only [φ]
          have hN2 : gcost N₂ (Function.update A r₀ (Function.update (A r₀) c₀ y)) a = gcost N₂ A a := by
            unfold gcost; refine Finset.sum_congr rfl fun c _ => ?_
            cases hmc : N₂.toFun c with
            | none => rfl
            | some v =>
              cases v with
              | none => rfl
              | some r =>
                by_cases hr : r = r₀
                · subst hr
                  by_cases hc : c = c₀
                  · subst hc; exact absurd hmc h2
                  · simp [Function.update, hc]
                · simp [Function.update, hr]
          have hN1 : gcost N₁ (Function.update A r₀ (Function.update (A r₀) c₀ y)) a -
              (Function.update A r₀ (Function.update (A r₀) c₀ y)) r₀ c₀ = gcost N₁ A a - A r₀ c₀ := by
            unfold gcost
            have hs : ∀ (B : Costs m n),
                (∑ c : Fin n, match N₁.toFun c with | none => 0 | some none => a c | some (some r) => B r c) - B r₀ c₀ =
                ∑ c ∈ Finset.univ.erase c₀,
                  match N₁.toFun c with | none => 0 | some none => a c | some (some r) => B r c := by
              intro B
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), h1]; ring
            rw [hs, hs]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hne' : c ≠ c₀ := (Finset.mem_erase.mp hc).1
            cases N₁.toFun c with
            | none => rfl
            | some v =>
              cases v with
              | none => rfl
              | some r =>
                by_cases hr : r = r₀
                · subst hr; simp [Function.update, hne']
                · simp [Function.update, hr]
          rw [hN2, hN1]
        have hae := costMeas_ae_ne_indep r₀ c₀ hφ_meas hφ_indep
        have hrew : (fun A : Costs m n =>
            {p : Costs m n × (Fin n → ℝ) | gcost N₁ p.1 p.2 = gcost N₂ p.1 p.2}.indicator
              (1 : Costs m n × (Fin n → ℝ) → ENNReal) (A, a)) =ᵐ[costMeas m n] fun _ => 0 := by
          filter_upwards [hae] with A hA
          have hne_g : gcost N₁ A a ≠ gcost N₂ A a := fun heq => hA (by dsimp [φ]; linarith)
          simp [Set.indicator, hne_g]
        rw [lintegral_congr_ae hrew, lintegral_zero]
      simp_rw [hin, lintegral_zero]

  cases h1 : M₁.toFun c₀ with
  | some x => exact hcase M₁ M₂ x h1 (by rw [← h1]; exact hc₀.symm)
  | none =>
    cases h2 : M₂.toFun c₀ with
    | none => exact absurd (h1.trans h2.symm) hc₀
    | some x =>
      exact (hcase M₂ M₁ x h2 (by rw [← h2]; exact hc₀)).mono fun p hp => hp.symm

/-- Almost every `(A, a)` under `confMeas m n h` has no ties between distinct `GMatch k m n`. -/
private lemma confMeas_ae_no_ties (k m n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ p : Costs m n × (Fin n → ℝ) ∂(confMeas m n h),
      ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ p.1 p.2 ≠ gcost M₂ p.1 p.2 := by
  rw [ae_all_iff]; intro M₁
  rw [ae_all_iff]; intro M₂
  by_cases hne : M₁ ≠ M₂
  · exact (confMeas_ae_gcost_ne hh hne).mono fun _ hp _ => hp
  · exact ae_of_all _ fun _ h => absurd h hne

/-- Almost every `(A, a)` under `confMeas m n h` has `a c ≠ A r c` for all `r, c`. -/
private lemma confMeas_ae_ghost_ne_entry (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ p : Costs m n × (Fin n → ℝ) ∂(confMeas m n h),
      ∀ (r : Fin m) (c : Fin n), p.2 c ≠ p.1 r c := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
  rw [ae_all_iff]; intro r
  rw [ae_all_iff]; intro c
  have hme : MeasurableSet {p : Costs m n × (Fin n → ℝ) | p.2 c = p.1 r c} :=
    measurableSet_eq_fun ((measurable_pi_apply c).comp measurable_snd)
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_fst))
  rw [ae_iff]
  have hset : {p : Costs m n × (Fin n → ℝ) | ¬ p.2 c ≠ p.1 r c} = {p | p.2 c = p.1 r c} := by ext p; simp
  rw [hset, ← lintegral_indicator_one hme]
  unfold confMeas
  rw [lintegral_prod (f := {p : Costs m n × (Fin n → ℝ) | p.2 c = p.1 r c}.indicator
      (1 : Costs m n × (Fin n → ℝ) → ENNReal))
      ((measurable_const : Measurable (1 : Costs m n × (Fin n → ℝ) → ENNReal)).indicator hme).aemeasurable]
  have hin : ∀ A : Costs m n,
      ∫⁻ a : Fin n → ℝ, {p : Costs m n × (Fin n → ℝ) | p.2 c = p.1 r c}.indicator
        (1 : Costs m n × (Fin n → ℝ) → ENNReal) (A, a) ∂(vecMeas n h) = 0 := by
    intro A
    have hae := vecMeas_ae_ne_indep hh c (φ := fun _ => A r c) measurable_const (fun _ _ => rfl)
    have hrew : (fun a : Fin n → ℝ =>
        {p : Costs m n × (Fin n → ℝ) | p.2 c = p.1 r c}.indicator
          (1 : Costs m n × (Fin n → ℝ) → ENNReal) (A, a)) =ᵐ[vecMeas n h] fun _ => 0 := by
      filter_upwards [hae] with a ha; simp [Set.indicator, ha]
    rw [lintegral_congr_ae hrew, lintegral_zero]
  simp_rw [hin, lintegral_zero]

/- ### Section 5c: `P_prob`, row-deletion identity (Lemma 1), and column-addition identity (Lemma 2) -/

section Section5c
open Classical

/-- Predicate that `M` is the strict unique minimum-cost `GMatch k m n` for `(A, a)`. -/
private def IsUniqueOpt {k m n : ℕ} (A : Costs m n) (a : Fin n → ℝ) (M : GMatch k m n) : Prop :=
  ∀ M' : GMatch k m n, M' ≠ M → gcost M A a < gcost M' A a

private lemma measurableSet_isUniqueOpt {k m n : ℕ} (M : GMatch k m n) :
    MeasurableSet {p : Costs m n × (Fin n → ℝ) | IsUniqueOpt p.1 p.2 M} := by
  have hrew : {p : Costs m n × (Fin n → ℝ) | IsUniqueOpt p.1 p.2 M} =
      ⋂ M' ∈ (Finset.univ : Finset (GMatch k m n)).filter (· ≠ M),
        {p | gcost M p.1 p.2 < gcost M' p.1 p.2} := by
    ext p; simp [IsUniqueOpt]
  rw [hrew]
  exact Finset.measurableSet_biInter _ fun M' _ =>
    measurableSet_lt (measurable_gcost M) (measurable_gcost M')

private lemma isUniqueOpt_unique {k m n : ℕ} {A : Costs m n} {a : Fin n → ℝ}
    {M₁ M₂ : GMatch k m n} (h1 : IsUniqueOpt A a M₁) (h2 : IsUniqueOpt A a M₂) : M₁ = M₂ := by
  by_contra hne
  have h12 : M₂ ≠ M₁ := Ne.symm hne
  linarith [h1 M₂ h12, h2 M₁ hne]

private lemma gcost_nonneg_of_nonneg {k m n : ℕ} (M : GMatch k m n)
    {A : Costs m n} {a : Fin n → ℝ} (hA : ∀ r c, 0 ≤ A r c) (ha : ∀ c, 0 ≤ a c) :
    0 ≤ gcost M A a := by
  unfold gcost
  refine Finset.sum_nonneg fun c _ => ?_
  cases M.toFun c with
  | none => exact le_refl 0
  | some x => cases x with | none => exact ha c | some r => exact hA r c

/-- Expected `e^{z * C*}` restricted to the event that the unique optimal `k`-matching uses `d` ghost edges. -/
private noncomputable def P_prob (k m n d : ℕ) (z h : ℝ) : ℝ :=
  ∑ M ∈ (Finset.univ : Finset (GMatch k m n)).filter (fun M => ghostCount M = d),
    ∫ p : Costs m n × (Fin n → ℝ),
      (if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0)
      ∂(confMeas m n h)

private lemma integrable_uniqueOpt_exp {k m n : ℕ} {z h : ℝ} (hz : z ≤ 0) (hh : 0 < h)
    (M : GMatch k m n) :
    Integrable (fun p : Costs m n × (Fin n → ℝ) =>
      if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0) (confMeas m n h) := by
  have : IsProbabilityMeasure (confMeas m n h) := confMeas_isProbability m n hh
  refine Integrable.of_bound
    (Measurable.ite (measurableSet_isUniqueOpt M)
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_gcost M)))
      measurable_const).aestronglyMeasurable 1 ?_
  filter_upwards [confMeas_ae_pos m n hh] with p ⟨hA, ha⟩
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz
      (gcost_nonneg_of_nonneg M (fun r c => (hA r c).le) (fun c => (ha c).le)))
  · simp

private lemma ghostCount_le {k m n : ℕ} (M : GMatch k m n) : ghostCount M ≤ k := by
  calc ghostCount M
      ≤ (Finset.univ.filter fun c : Fin n => (M.toFun c).isSome).card := by
        unfold ghostCount
        refine Finset.card_le_card fun c hc => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        simp [hc]
    _ = k := M.card_eq

private lemma card_usedRows_add_ghostCount {k m n : ℕ} (M : GMatch k m n) :
    (usedRows M).card + ghostCount M = k := by
  have hdisj : Disjoint
      (Finset.univ.filter fun c : Fin n => ∃ r : Fin m, M.toFun c = some (some r))
      (Finset.univ.filter fun c : Fin n => M.toFun c = some none) := by
    refine Finset.disjoint_filter.mpr fun c _ ⟨r, hr⟩ hg => ?_
    rw [hr] at hg; simp at hg
  have hunion : (Finset.univ.filter fun c : Fin n => ∃ r : Fin m, M.toFun c = some (some r)) ∪
      (Finset.univ.filter fun c : Fin n => M.toFun c = some none) =
      Finset.univ.filter fun c : Fin n => (M.toFun c).isSome := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases M.toFun c with
    | none => simp
    | some x => cases x with | none => simp | some r => simp
  have hbij : (usedRows M).card =
      (Finset.univ.filter fun c : Fin n => ∃ r : Fin m, M.toFun c = some (some r)).card := by
    symm
    refine Finset.card_bij (fun c hc => (Finset.mem_filter.mp hc).2.choose) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, (Finset.mem_filter.mp hc).2.choose_spec⟩⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp hc₂).2.choose_spec
      rw [heq] at h1
      exact M.row_inj c₁ c₂ _ h1 h2
    · intro r hr
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hr).2
      have hcm : c ∈ Finset.univ.filter (fun c : Fin n => ∃ r' : Fin m, M.toFun c = some (some r')) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hc⟩⟩
      refine ⟨c, hcm, ?_⟩
      have hsp := (Finset.mem_filter.mp hcm).2.choose_spec
      have heq : some (some (Finset.mem_filter.mp hcm).2.choose) = some (some r) := hsp.symm.trans hc
      exact Option.some.inj (Option.some.inj heq)
  rw [hbij]
  unfold ghostCount
  rw [← Finset.card_union_of_disjoint hdisj, hunion, M.card_eq]

private lemma sum_P_prob_eq_integral {k m n : ℕ} (hkn : k ≤ n) {z h : ℝ} (hz : z ≤ 0) (hh : 0 < h) :
    ∑ d ∈ Finset.range (k + 1), P_prob k m n d z h =
      ∫ p : Costs m n × (Fin n → ℝ), Real.exp (z * gMinCost k hkn p.1 p.2) ∂(confMeas m n h) := by
  unfold P_prob
  have hpart : ∑ d ∈ Finset.range (k + 1),
      ∑ M ∈ (Finset.univ : Finset (GMatch k m n)).filter (fun M => ghostCount M = d),
        ∫ p : Costs m n × (Fin n → ℝ),
          (if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0) ∂(confMeas m n h) =
      ∑ M : GMatch k m n,
        ∫ p : Costs m n × (Fin n → ℝ),
          (if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0) ∂(confMeas m n h) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext M
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨ghostCount M, Nat.lt_succ_of_le (ghostCount_le M), rfl⟩
    · intro d₁ _ d₂ _ hne
      refine Finset.disjoint_filter.mpr fun M _ h1 h2 => hne (h1.symm.trans h2)
  rw [hpart, ← integral_finsetSum Finset.univ (fun M _ => integrable_uniqueOpt_exp hz hh M)]
  refine integral_congr_ae ?_
  filter_upwards [confMeas_ae_no_ties k m n hh] with p hnt
  obtain ⟨M₀, hM₀⟩ := exists_gMatch_eq_gMinCost hkn p.1 p.2
  have hopt : IsUniqueOpt p.1 p.2 M₀ := by
    intro M' hne
    have hle : gcost M₀ p.1 p.2 ≤ gcost M' p.1 p.2 := by rw [hM₀]; exact gMinCost_le hkn p.1 p.2 M'
    exact lt_of_le_of_ne hle (hnt M₀ M' hne.symm)
  rw [Finset.sum_eq_single M₀]
  · simp [hopt, hM₀]
  · intro M' _ hne
    have hnot : ¬ IsUniqueOpt p.1 p.2 M' := fun h' => hne (isUniqueOpt_unique h' hopt)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ M₀) h

/-- Permute rows of a `GMatch` by `σ : Equiv.Perm (Fin m)`. -/
private def permRowMatch {k m n : ℕ} (σ : Equiv.Perm (Fin m)) (M : GMatch k m n) : GMatch k m n where
  toFun c := match M.toFun c with
    | none => none
    | some none => some none
    | some (some r) => some (some (σ r))
  card_eq := by
    have heq : (Finset.univ.filter fun c : Fin n =>
        (match M.toFun c with | none => none | some none => some none | some (some r) => some (some (σ r))).isSome) =
        Finset.univ.filter fun c : Fin n => (M.toFun c).isSome := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases M.toFun c with | none => simp | some x => cases x <;> simp
    rw [heq, M.card_eq]
  row_inj := by
    intro c₁ c₂ r h1 h2
    cases hm1 : M.toFun c₁ with
    | none => rw [hm1] at h1; simp at h1
    | some x₁ =>
      cases x₁ with
      | none => rw [hm1] at h1; simp at h1
      | some r₁ =>
        cases hm2 : M.toFun c₂ with
        | none => rw [hm2] at h2; simp at h2
        | some x₂ =>
          cases x₂ with
          | none => rw [hm2] at h2; simp at h2
          | some r₂ =>
            rw [hm1] at h1; rw [hm2] at h2
            have hr1 : σ r₁ = r := Option.some.inj (Option.some.inj h1)
            have hr2 : σ r₂ = r := Option.some.inj (Option.some.inj h2)
            have heq : r₁ = r₂ := σ.injective (hr1.trans hr2.symm)
            rw [heq] at hm1
            exact M.row_inj c₁ c₂ r₂ hm1 hm2

private lemma permRowMatch_invol {k m n : ℕ} (σ : Equiv.Perm (Fin m)) (M : GMatch k m n) :
    permRowMatch σ.symm (permRowMatch σ M) = M := by
  apply GMatch.ext; funext c; dsimp [permRowMatch]
  cases M.toFun c with | none => rfl | some x => cases x with | none => rfl | some r => simp

private lemma gcost_permRowMatch {k m n : ℕ} (σ : Equiv.Perm (Fin m)) (M : GMatch k m n)
    (A : Costs m n) (a : Fin n → ℝ) :
    gcost (permRowMatch σ M) (fun r => A (σ.symm r)) a = gcost M A a := by
  unfold gcost; refine Finset.sum_congr rfl fun c _ => ?_
  dsimp [permRowMatch]
  cases M.toFun c with | none => rfl | some x => cases x with | none => rfl | some r => simp

private lemma ghostCount_permRowMatch {k m n : ℕ} (σ : Equiv.Perm (Fin m)) (M : GMatch k m n) :
    ghostCount (permRowMatch σ M) = ghostCount M := by
  unfold ghostCount; congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [permRowMatch]
  cases M.toFun c with
  | none => simp
  | some x => cases x with | none => simp | some r => simp

private lemma mem_usedRows_permRowMatch {k m n : ℕ} (σ : Equiv.Perm (Fin m)) (M : GMatch k m n)
    (r : Fin m) : r ∈ usedRows (permRowMatch σ M) ↔ σ.symm r ∈ usedRows M := by
  simp only [usedRows, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [permRowMatch]
  constructor
  · rintro ⟨c, hc⟩
    cases hm : M.toFun c with
    | none => rw [hm] at hc; simp at hc
    | some x =>
      cases x with
      | none => rw [hm] at hc; simp at hc
      | some r' =>
        rw [hm] at hc
        have hr' : σ r' = r := Option.some.inj (Option.some.inj hc)
        exact ⟨c, by rw [← hr', σ.symm_apply_apply]; exact hm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; simp⟩

private lemma isUniqueOpt_permRowMatch {k m n : ℕ} (σ : Equiv.Perm (Fin m)) (M : GMatch k m n)
    (A : Costs m n) (a : Fin n → ℝ) :
    IsUniqueOpt (fun r => A (σ.symm r)) a (permRowMatch σ M) ↔ IsUniqueOpt A a M := by
  constructor
  · intro hopt M' hne
    have hne' : permRowMatch σ M' ≠ permRowMatch σ M := fun h => hne (by
      have := congrArg (permRowMatch σ.symm) h
      simpa [permRowMatch_invol] using this)
    simpa [gcost_permRowMatch] using hopt (permRowMatch σ M') hne'
  · intro hopt M' hne
    let M'' := permRowMatch σ.symm M'
    have hM' : permRowMatch σ M'' = M' := by
      simpa [M''] using permRowMatch_invol σ.symm M'
    have hne' : M'' ≠ M := fun h => hne (by rw [← hM', h])
    rw [← hM', gcost_permRowMatch, gcost_permRowMatch]
    exact hopt M'' hne'

/-- Helper: `MeasurePreserving` for rearranging `((vecMeas n 1 × costMeas m n) × vecMeas n h)`
into `costMeas m n × (vecMeas n h × vecMeas n 1)`. -/
private def rowSplitSwapEquiv (m n : ℕ) :
    ((Fin n → ℝ) × Costs m n) × (Fin n → ℝ) ≃ᵐ Costs m n × ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun q := (q.1.2, (q.2, q.1.1))
  invFun q := ((q.2.2, q.1), q.2.1)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  measurable_invFun := ((measurable_snd.comp measurable_snd).prodMk measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)

private lemma measurePreserving_rowSplitSwap (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (rowSplitSwapEquiv m n)
      (((vecMeas n 1).prod (costMeas m n)).prod (vecMeas n h))
      ((costMeas m n).prod ((vecMeas n h).prod (vecMeas n 1))) := by
  have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
  let f := rowSplitSwapEquiv m n
  refine ⟨f.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply f.measurable (hs.prod ht), ← lintegral_indicator_one (f.measurable (hs.prod ht))]
  rw [lintegral_prod (f := (f ⁻¹' (s ×ˢ t)).indicator (1 : ((Fin n → ℝ) × Costs m n) × (Fin n → ℝ) → ENNReal))
    ((measurable_const : Measurable (1 : ((Fin n → ℝ) × Costs m n) × (Fin n → ℝ) → ENNReal)).indicator
      (f.measurable (hs.prod ht))).aemeasurable]
  have hs1 : Measurable (s.indicator (1 : Costs m n → ENNReal)) :=
    (measurable_const : Measurable (1 : Costs m n → ENNReal)).indicator hs
  have ht1 : Measurable (t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) :=
    (measurable_const : Measurable (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)).indicator ht
  have h1 : ∀ ba : (Fin n → ℝ) × Costs m n,
      ∫⁻ a : Fin n → ℝ, (f ⁻¹' (s ×ˢ t)).indicator (1 : ((Fin n → ℝ) × Costs m n) × (Fin n → ℝ) → ENNReal) (ba, a)
        ∂(vecMeas n h) =
      s.indicator (1 : Costs m n → ENNReal) ba.2 *
      ∫⁻ a : Fin n → ℝ, t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a, ba.1) ∂(vecMeas n h) := by
    intro ⟨b, A'⟩
    have hrew : (fun a : Fin n → ℝ =>
        (f ⁻¹' (s ×ˢ t)).indicator (1 : ((Fin n → ℝ) × Costs m n) × (Fin n → ℝ) → ENNReal) ((b, A'), a)) =
        fun a => s.indicator (1 : Costs m n → ENNReal) A' *
          t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a, b) := by
      funext a
      by_cases h1 : A' ∈ s <;> by_cases h2 : (a, b) ∈ t <;> simp [f, rowSplitSwapEquiv, Set.indicator, h1, h2]
    have htb : Measurable (fun a : Fin n → ℝ => t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a, b)) :=
      ht1.comp (measurable_id.prodMk measurable_const)
    rw [hrew, lintegral_const_mul _ htb]
  simp_rw [h1]
  have hmt : Measurable (fun b : Fin n → ℝ =>
      ∫⁻ a : Fin n → ℝ, t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a, b) ∂(vecMeas n h)) :=
    ht1.lintegral_prod_left'
  rw [lintegral_prod (f := fun ba : (Fin n → ℝ) × Costs m n =>
      s.indicator (1 : Costs m n → ENNReal) ba.2 *
      ∫⁻ a : Fin n → ℝ, t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a, ba.1) ∂(vecMeas n h))
    ((hs1.comp measurable_snd).mul (hmt.comp measurable_fst)).aemeasurable]
  simp_rw [lintegral_mul_const _ hs1, lintegral_const_mul _ hmt]
  rw [lintegral_indicator_one hs,
    ← lintegral_prod_symm (f := t.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) ht1.aemeasurable,
    lintegral_indicator_one ht]

/-- **Lemma 1 (Row-Deletion / Ghost-Merging Identity)**: Exact for ALL `k, m, n, d : ℕ` (`d ≤ k`), `z ≤ 0`, `h > 0`! -/
private lemma P_prob_row_step {k m n d : ℕ} (_hd : d ≤ k) {z h : ℝ} (hz : z ≤ 0) (hh : 0 < h) :
    (((m + 1 : ℝ) - (k : ℝ) + (d : ℝ)) / ((m + 1 : ℕ) : ℝ)) * P_prob k (m + 1) n d z h =
      (h / (h + 1)) ^ d * P_prob k m n d z (h + 1) := by
  have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
  have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
  have : IsProbabilityMeasure (vecMeas n (h + 1)) := vecMeas_isProbability n (by linarith)
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (costMeas (m + 1) n) := costMeas_isProbability (m + 1) n
  have : IsProbabilityMeasure (confMeas m n (h + 1)) := confMeas_isProbability m n (by linarith)
  have : IsProbabilityMeasure (confMeas (m + 1) n h) := confMeas_isProbability (m + 1) n hh
  let I : GMatch k (m + 1) n → ℝ := fun M =>
    ∫ p : Costs (m + 1) n × (Fin n → ℝ),
      (if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0) ∂(confMeas (m + 1) n h)
  -- Step 1: Row-swap symmetry: `∑_{ghostCount = d, r ∉ usedRows M} I M` is independent of `r : Fin (m + 1)`!
  have hrow_symm : ∀ r : Fin (m + 1),
      ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter (fun M => ghostCount M = d ∧ r ∉ usedRows M), I M =
      ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter (fun M => ghostCount M = d ∧ Fin.last m ∉ usedRows M),
        I M := by
    intro r
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap r (Fin.last m)
    have hmp_cost : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => Fin n → ℝ) σ)
        (costMeas (m + 1) n) (costMeas (m + 1) n) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => vecMeas n 1) σ
    have hmp_conf : MeasurePreserving
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => Fin n → ℝ) σ).prodCongr
          (MeasurableEquiv.refl (Fin n → ℝ)))
        (confMeas (m + 1) n h) (confMeas (m + 1) n h) :=
      hmp_cost.prod (MeasurePreserving.id (vecMeas n h))
    refine Finset.sum_bij (fun M _ => permRowMatch σ M) ?_ ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      refine ⟨by rw [ghostCount_permRowMatch]; exact hM.1, ?_⟩
      rw [mem_usedRows_permRowMatch]
      have hsym : σ.symm (Fin.last m) = r := by simp [σ]
      rw [hsym]; exact hM.2
    · intro M₁ _ M₂ _ heq
      have := congrArg (permRowMatch σ.symm) heq
      simpa [permRowMatch_invol] using this
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      refine ⟨permRowMatch σ.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [ghostCount_permRowMatch]; exact hM.1
      · rw [mem_usedRows_permRowMatch]
        have hsym : σ.symm.symm r = Fin.last m := by simp [σ]
        rw [hsym]; exact hM.2
      · exact permRowMatch_invol σ.symm M
    · intro M _
      dsimp only [I]
      rw [← hmp_conf.integral_comp' (g := fun p : Costs (m + 1) n × (Fin n → ℝ) =>
        if IsUniqueOpt p.1 p.2 (permRowMatch σ M) then Real.exp (z * gcost (permRowMatch σ M) p.1 p.2) else 0)]
      congr 1; funext ⟨A, a⟩
      have heq_map : ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => Fin n → ℝ) σ).prodCongr
          (MeasurableEquiv.refl (Fin n → ℝ))) (A, a) = (fun r' => A (σ.symm r'), a) := by
        apply Prod.ext
        · funext r'
          change Equiv.piCongrLeft (fun _ : Fin (m + 1) => Fin n → ℝ) σ A r' = A (σ.symm r')
          have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (m + 1) => Fin n → ℝ) σ A (σ.symm r')
          simpa using this
        · rfl
      rw [heq_map, isUniqueOpt_permRowMatch, gcost_permRowMatch]
  -- Step 2: Double-count over `r : Fin (m + 1)`!
  have hdouble : ((m + 1 : ℝ) - (k : ℝ) + (d : ℝ)) * P_prob k (m + 1) n d z h =
      ((m + 1 : ℕ) : ℝ) *
        ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter
          (fun M => ghostCount M = d ∧ Fin.last m ∉ usedRows M), I M := by
    have hsum_r : ∑ r : Fin (m + 1),
        ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter (fun M => ghostCount M = d ∧ r ∉ usedRows M), I M =
        ((m + 1 : ℕ) : ℝ) *
          ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter
            (fun M => ghostCount M = d ∧ Fin.last m ∉ usedRows M), I M := by
      simp_rw [hrow_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hsum_r]
    unfold P_prob
    rw [Finset.mul_sum]
    have hswap : ∑ r : Fin (m + 1),
        ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter (fun M => ghostCount M = d ∧ r ∉ usedRows M), I M =
        ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter (fun M => ghostCount M = d),
          ((Finset.univ.filter fun r : Fin (m + 1) => r ∉ usedRows M).card : ℝ) * I M := by
      have h1 : ∀ r : Fin (m + 1),
          ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter (fun M => ghostCount M = d ∧ r ∉ usedRows M), I M =
          ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter (fun M => ghostCount M = d),
            if r ∉ usedRows M then I M else 0 := fun r => by
        rw [← Finset.sum_filter]
        congr 1; ext M; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hgd : ghostCount M = d := (Finset.mem_filter.mp hM).2
    have hused : (usedRows M).card + d = k := by rw [← hgd]; exact card_usedRows_add_ghostCount M
    have hcard_not : (Finset.univ.filter fun r : Fin (m + 1) => r ∉ usedRows M).card + (usedRows M).card = m + 1 := by
      have hdisj : Disjoint (Finset.univ.filter fun r : Fin (m + 1) => r ∉ usedRows M) (usedRows M) :=
        Finset.disjoint_left.mpr fun r hr => (Finset.mem_filter.mp hr).2
      have hunion : (Finset.univ.filter fun r : Fin (m + 1) => r ∉ usedRows M) ∪ usedRows M = Finset.univ := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em' (r ∈ usedRows M)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    congr 1
    have h1 : ((Finset.univ.filter fun r : Fin (m + 1) => r ∉ usedRows M).card : ℝ) + ((usedRows M).card : ℝ) =
        (m + 1 : ℝ) := by exact_mod_cast hcard_not
    have h2 : ((usedRows M).card : ℝ) + (d : ℝ) = (k : ℝ) := by exact_mod_cast hused
    linarith
  -- Step 3: For each `M' : GMatch k m n` with `ghostCount M' = d`, relate `I (liftRowMatch M')` to `(h / (h + 1))^d * J M'`!
  have hsingle : ∀ M' : GMatch k m n, ghostCount M' = d →
      I (liftRowMatch M') = (h / (h + 1)) ^ d *
        ∫ q : Costs m n × (Fin n → ℝ),
          (if IsUniqueOpt q.1 q.2 M' then Real.exp (z * gcost M' q.1 q.2) else 0) ∂(confMeas m n (h + 1)) := by
    intro M' hM'd
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) (Fin.last m)
    have hmp_e : MeasurePreserving e (costMeas (m + 1) n) ((vecMeas n 1).prod (costMeas m n)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => vecMeas n 1) (Fin.last m)
    let e_all : Costs (m + 1) n × (Fin n → ℝ) ≃ᵐ Costs m n × ((Fin n → ℝ) × (Fin n → ℝ)) :=
      (e.prodCongr (MeasurableEquiv.refl (Fin n → ℝ))).trans (rowSplitSwapEquiv m n)
    have hmp_all : MeasurePreserving e_all (confMeas (m + 1) n h)
        ((costMeas m n).prod ((vecMeas n h).prod (vecMeas n 1))) :=
      (measurePreserving_rowSplitSwap m n hh).comp (hmp_e.prod (MeasurePreserving.id (vecMeas n h)))
    let G : Costs m n × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun q =>
      if IsUniqueOpt (e.symm (q.2.2, q.1)) q.2.1 (liftRowMatch M')
      then Real.exp (z * gcost (liftRowMatch M') (e.symm (q.2.2, q.1)) q.2.1)
      else 0
    have hG_int : Integrable G ((costMeas m n).prod ((vecMeas n h).prod (vecMeas n 1))) := by
      have hint0 := integrable_uniqueOpt_exp (k := k) (m := m + 1) (n := n) hz hh (liftRowMatch M')
      have hrew : (fun p : Costs (m + 1) n × (Fin n → ℝ) =>
          if IsUniqueOpt p.1 p.2 (liftRowMatch M') then Real.exp (z * gcost (liftRowMatch M') p.1 p.2) else 0) =
          G ∘ e_all := by
        funext ⟨A, a⟩
        have heq : e_all (A, a) = ((e A).2, (a, (e A).1)) := rfl
        simp only [Function.comp_apply, heq, G, Prod.mk.eta, e.symm_apply_apply]
      rw [hrew] at hint0
      exact (hmp_all.integrable_comp_emb e_all.measurableEmbedding).mp hint0
    have hLHS_rew : I (liftRowMatch M') =
        ∫ A' : Costs m n, (∫ ab : (Fin n → ℝ) × (Fin n → ℝ), G (A', ab) ∂((vecMeas n h).prod (vecMeas n 1)))
          ∂(costMeas m n) := by
      dsimp only [I]
      have hrew : (fun p : Costs (m + 1) n × (Fin n → ℝ) =>
          if IsUniqueOpt p.1 p.2 (liftRowMatch M') then Real.exp (z * gcost (liftRowMatch M') p.1 p.2) else 0) =
          fun p => G (e_all p) := by
        funext ⟨A, a⟩
        have heq : e_all (A, a) = ((e A).2, (a, (e A).1)) := rfl
        simp only [heq, G, Prod.mk.eta, e.symm_apply_apply]
      rw [hrew, hmp_all.integral_comp' (g := G), integral_prod _ hG_int]
    -- Almost every `A' ∂(costMeas m n)` has `A' > 0` AND `∀ᵐ g ∂(vecMeas n (h + 1))`, `(A', g)` has no ties!
    have hA'_no_ties : ∀ᵐ A' : Costs m n ∂(costMeas m n),
        ∀ᵐ g : Fin n → ℝ ∂(vecMeas n (h + 1)),
          ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ A' g ≠ gcost M₂ A' g := by
      have hnt := confMeas_ae_no_ties k m n (by linarith : 0 < h + 1)
      have hm_nt : MeasurableSet {q : Costs m n × (Fin n → ℝ) |
          ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ q.1 q.2 ≠ gcost M₂ q.1 q.2} := by
        have hrew : {q : Costs m n × (Fin n → ℝ) |
            ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ q.1 q.2 ≠ gcost M₂ q.1 q.2} =
            ⋂ M₁ : GMatch k m n, ⋂ M₂ ∈ (Finset.univ : Finset (GMatch k m n)).filter (· ≠ M₁),
              {q | gcost M₁ q.1 q.2 ≠ gcost M₂ q.1 q.2} := by
          ext q; simp [eq_comm]
        rw [hrew]
        exact MeasurableSet.iInter fun M₁ => Finset.measurableSet_biInter _ fun M₂ _ =>
          (measurableSet_eq_fun (measurable_gcost M₁) (measurable_gcost M₂)).compl
      unfold confMeas at hnt
      exact (Measure.ae_prod_iff_ae_ae hm_nt).mp hnt
    -- For each such `A'`, prove the inner integral equals `(h / (h + 1))^d * ∫ g, ... ∂(vecMeas n (h + 1))`!
    have hinner_ae : (fun A' : Costs m n =>
        ∫ ab : (Fin n → ℝ) × (Fin n → ℝ), G (A', ab) ∂((vecMeas n h).prod (vecMeas n 1)))
        =ᵐ[costMeas m n]
        fun A' => (h / (h + 1)) ^ d * ∫ g : Fin n → ℝ,
          (if IsUniqueOpt A' g M' then Real.exp (z * gcost M' A' g) else 0) ∂(vecMeas n (h + 1)) := by
      filter_upwards [costMeas_ae_pos m n, hA'_no_ties] with A' hA'pos hA'nt
      let S : Finset (Fin n) := Finset.univ.filter fun c => M'.toFun c = some none
      have hScard : S.card = d := hM'd
      -- Show `(A', min a b)` has no ties for a.e. `(a, b) ∂(vecMeas n h × vecMeas n 1)` via `vecMeas_min_merge` with `S = ∅`!
      let tieInd : (Fin n → ℝ) → ℝ := fun g =>
        if ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ A' g ≠ gcost M₂ A' g then 0 else 1
      have htie_meas : Measurable tieInd := by
        have hm : MeasurableSet {g : Fin n → ℝ |
            ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ A' g ≠ gcost M₂ A' g} := by
          have hrew : {g : Fin n → ℝ | ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ A' g ≠ gcost M₂ A' g} =
              ⋂ M₁ : GMatch k m n, ⋂ M₂ ∈ (Finset.univ : Finset (GMatch k m n)).filter (· ≠ M₁),
                {g | gcost M₁ A' g ≠ gcost M₂ A' g} := by ext g; simp [eq_comm]
          rw [hrew]
          exact MeasurableSet.iInter fun M₁ => Finset.measurableSet_biInter _ fun M₂ _ =>
            (measurableSet_eq_fun ((measurable_gcost M₁).comp (measurable_const.prodMk measurable_id))
              ((measurable_gcost M₂).comp (measurable_const.prodMk measurable_id))).compl
        exact Measurable.ite hm measurable_const measurable_const
      have htie_int0 : ∫ ab : (Fin n → ℝ) × (Fin n → ℝ), tieInd (fun c => min (ab.1 c) (ab.2 c))
          ∂((vecMeas n h).prod (vecMeas n 1)) = 0 := by
        have hm0 := vecMeas_min_merge n hh ∅ tieInd htie_meas ⟨1, fun g => by dsimp [tieInd]; split_ifs <;> simp⟩
        simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte,
          Finset.card_empty, pow_zero, one_mul] at hm0
        rw [hm0]
        have hrew : tieInd =ᵐ[vecMeas n (h + 1)] fun _ => 0 := by
          filter_upwards [hA'nt] with g hg; dsimp only [tieInd]; rw [if_pos hg]
        rw [integral_congr_ae hrew, integral_zero]
      have hae_min_nt : ∀ᵐ ab : (Fin n → ℝ) × (Fin n → ℝ) ∂((vecMeas n h).prod (vecMeas n 1)),
          ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ →
            gcost M₁ A' (fun c => min (ab.1 c) (ab.2 c)) ≠ gcost M₂ A' (fun c => min (ab.1 c) (ab.2 c)) := by
        have hnn : ∀ ab : (Fin n → ℝ) × (Fin n → ℝ), 0 ≤ tieInd (fun c => min (ab.1 c) (ab.2 c)) := fun ab => by
          dsimp [tieInd]; split_ifs <;> norm_num
        have hint_tie : Integrable (fun ab : (Fin n → ℝ) × (Fin n → ℝ) => tieInd (fun c => min (ab.1 c) (ab.2 c)))
            ((vecMeas n h).prod (vecMeas n 1)) :=
          Integrable.of_bound
            (htie_meas.comp (measurable_pi_lambda _ fun c =>
              ((measurable_pi_apply c).comp measurable_fst).min ((measurable_pi_apply c).comp measurable_snd))).aestronglyMeasurable
            1 (ae_of_all _ fun ab => by dsimp [tieInd]; split_ifs <;> simp)
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun ab => hnn ab) hint_tie).mp htie_int0
        filter_upwards [hae0] with ab hab
        dsimp only [tieInd] at hab
        by_contra hbad
        rw [if_neg hbad] at hab
        norm_num at hab
      -- Also for a.e. `(a, b)`, `∀ c, a c ≠ b c` and `a > 0, b > 0`!
      have hae_ne : ∀ᵐ ab : (Fin n → ℝ) × (Fin n → ℝ) ∂((vecMeas n h).prod (vecMeas n 1)),
          ∀ c : Fin n, ab.1 c ≠ ab.2 c := by
        rw [ae_all_iff]; intro c
        have hme : MeasurableSet {ab : (Fin n → ℝ) × (Fin n → ℝ) | ab.1 c = ab.2 c} :=
          measurableSet_eq_fun ((measurable_pi_apply c).comp measurable_fst)
            ((measurable_pi_apply c).comp measurable_snd)
        rw [ae_iff]
        have hset : {ab : (Fin n → ℝ) × (Fin n → ℝ) | ¬ ab.1 c ≠ ab.2 c} = {ab | ab.1 c = ab.2 c} := by
          ext ab; simp
        rw [hset, ← lintegral_indicator_one hme,
          lintegral_prod_symm (f := {ab : (Fin n → ℝ) × (Fin n → ℝ) | ab.1 c = ab.2 c}.indicator
            (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal))
            ((measurable_const : Measurable (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)).indicator hme).aemeasurable]
        have hin : ∀ b : Fin n → ℝ,
            ∫⁻ a : Fin n → ℝ, {ab : (Fin n → ℝ) × (Fin n → ℝ) | ab.1 c = ab.2 c}.indicator
              (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a, b) ∂(vecMeas n h) = 0 := by
          intro b
          have hae := vecMeas_ae_ne_indep hh c (φ := fun _ => b c) measurable_const (fun _ _ => rfl)
          have hrew : (fun a : Fin n → ℝ => {ab : (Fin n → ℝ) × (Fin n → ℝ) | ab.1 c = ab.2 c}.indicator
              (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal) (a, b)) =ᵐ[vecMeas n h] fun _ => 0 := by
            filter_upwards [hae] with a ha; simp [Set.indicator, ha]
          rw [lintegral_congr_ae hrew, lintegral_zero]
        simp_rw [hin, lintegral_zero]
      have hae_ab_pos : ∀ᵐ ab : (Fin n → ℝ) × (Fin n → ℝ) ∂((vecMeas n h).prod (vecMeas n 1)),
          (∀ c : Fin n, 0 < ab.1 c) ∧ (∀ c : Fin n, 0 < ab.2 c) := by
        have h1 := Measure.quasiMeasurePreserving_fst (μ := vecMeas n h) (ν := vecMeas n 1) |>.ae (vecMeas_ae_pos n hh)
        have h2 := Measure.quasiMeasurePreserving_snd (μ := vecMeas n h) (ν := vecMeas n 1) |>.ae (vecMeas_ae_pos n one_pos)
        filter_upwards [h1, h2] with ab h1' h2'; exact ⟨h1', h2'⟩
      -- Define bounded measurable `F : (Fin n → ℝ) → ℝ`!
      let F : (Fin n → ℝ) → ℝ := fun g =>
        if IsUniqueOpt A' g M' ∧ (∀ c : Fin n, 0 ≤ g c) then Real.exp (z * gcost M' A' g) else 0
      have hF_meas : Measurable F := by
        have hm1 : MeasurableSet {g : Fin n → ℝ | IsUniqueOpt A' g M'} :=
          (measurable_const.prodMk measurable_id) (measurableSet_isUniqueOpt M')
        have hm2 : MeasurableSet {g : Fin n → ℝ | ∀ c : Fin n, 0 ≤ g c} := by
          have : {g : Fin n → ℝ | ∀ c : Fin n, 0 ≤ g c} = ⋂ c : Fin n, {g | 0 ≤ g c} := by ext g; simp
          rw [this]; exact MeasurableSet.iInter fun c => measurableSet_le measurable_const (measurable_pi_apply c)
        exact Measurable.ite (hm1.inter hm2)
          (Real.continuous_exp.measurable.comp (measurable_const.mul
            ((measurable_gcost M').comp (measurable_const.prodMk measurable_id))))
          measurable_const
      have hF_bdd : ∃ C, ∀ g, |F g| ≤ C := ⟨1, fun g => by
        dsimp [F]; split_ifs with hcond
        · rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz
            (gcost_nonneg_of_nonneg M' (fun r c => (hA'pos r c).le) hcond.2))
        · simp⟩
      -- Match integrand `G (A', ab)` with `(if ∀ c ∈ S, ab.1 c < ab.2 c then F (min ab.1 ab.2) else 0)` a.e.!
      have hcongr_ab : (fun ab : (Fin n → ℝ) × (Fin n → ℝ) => G (A', ab))
          =ᵐ[(vecMeas n h).prod (vecMeas n 1)]
          fun ab => if ∀ c ∈ S, ab.1 c < ab.2 c then F (fun c => min (ab.1 c) (ab.2 c)) else 0 := by
        filter_upwards [hae_min_nt, hae_ne, hae_ab_pos] with ⟨a, b⟩ hnt_ab hne_ab ⟨ha_pos, hb_pos⟩
        have hinit : initRows (e.symm (b, A')) = A' := by
          funext r c
          have h2 := congrFun (congrArg Prod.snd (e.apply_symm_apply (b, A'))) r
          have h2' : (e (e.symm (b, A'))).2 r = e.symm (b, A') r.castSucc := by
            simp [e, MeasurableEquiv.piFinSuccAbove]
          change e.symm (b, A') r.castSucc c = A' r c
          rw [← h2', h2]
        have hlast : lastRow (e.symm (b, A')) = b := by
          have h1 := congrArg Prod.fst (e.apply_symm_apply (b, A'))
          have h1' : (e (e.symm (b, A'))).1 = e.symm (b, A') (Fin.last m) := by
            simp [e, MeasurableEquiv.piFinSuccAbove]
          change e.symm (b, A') (Fin.last m) = b
          rw [← h1', h1]
        have hiff := opt_unmatched_last_iff_merged M' (e.symm (b, A')) a
          (by rw [hlast]; exact hne_ab) (by rw [hinit, hlast]; exact hnt_ab)
        rw [hinit, hlast] at hiff
        have hmin_nn : ∀ c : Fin n, 0 ≤ min (a c) (b c) := fun c => le_min (ha_pos c).le (hb_pos c).le
        dsimp only [G, F]
        by_cases hlhs : IsUniqueOpt (e.symm (b, A')) a (liftRowMatch M')
        · obtain ⟨hopt2, hglt⟩ := hiff.mp hlhs
          have hScond : ∀ c ∈ S, a c < b c := fun c hc => hglt c (Finset.mem_filter.mp hc).2
          rw [if_pos hlhs, if_pos hScond, if_pos ⟨hopt2, hmin_nn⟩]
          congr 2
          rw [gcost_liftRowMatch, hinit]
          refine Finset.sum_congr rfl fun c _ => ?_
          cases hc : M'.toFun c with
          | none => rfl
          | some x =>
            cases x with
            | none => simp [min_eq_left (hglt c hc).le]
            | some r => rfl
        · rw [if_neg hlhs]
          by_cases hScond : ∀ c ∈ S, a c < b c
          · rw [if_pos hScond]
            have hnot2 : ¬ (IsUniqueOpt A' (fun c => min (a c) (b c)) M' ∧
                ∀ c : Fin n, 0 ≤ min (a c) (b c)) := fun h2 =>
              hlhs (hiff.mpr ⟨h2.1, fun c hc => hScond c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩)
            rw [if_neg hnot2]
          · rw [if_neg hScond]
      rw [integral_congr_ae hcongr_ab, vecMeas_min_merge n hh S F hF_meas hF_bdd, hScard]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [vecMeas_ae_pos n (by linarith : 0 < h + 1)] with g hg
      have hnn : ∀ c : Fin n, 0 ≤ g c := fun c => (hg c).le
      simp [F, hnn]
    rw [hLHS_rew, integral_congr_ae hinner_ae, integral_const_mul]
    congr 1
    have hint_rhs := integrable_uniqueOpt_exp (k := k) (m := m) (n := n) hz (by linarith : 0 < h + 1) M'
    unfold confMeas at hint_rhs ⊢
    rw [integral_prod _ hint_rhs]
  -- Step 4: Reindex `Fin.last m ∉ usedRows M` via `liftRowMatch` and combine with `hdouble`!
  have hsum_lift : ∑ M ∈ (Finset.univ : Finset (GMatch k (m + 1) n)).filter
        (fun M => ghostCount M = d ∧ Fin.last m ∉ usedRows M), I M =
      (h / (h + 1)) ^ d * P_prob k m n d z (h + 1) := by
    unfold P_prob
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun M' _ => liftRowMatch M') ?_ ?_ ?_ ?_
    · intro M' hM'
      have hgd : ghostCount M' = d := (Finset.mem_filter.mp hM').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, liftRowMatch_not_last M'⟩
      rw [← hgd]; unfold ghostCount; congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [liftRowMatch]
      cases M'.toFun c with | none => simp | some x => cases x <;> simp
    · intro M₁ _ M₂ _ heq
      apply GMatch.ext; funext c
      have hc := congrArg (fun X => X.toFun c) heq
      dsimp only [liftRowMatch] at hc
      cases h1 : M₁.toFun c with
      | none =>
        cases h2 : M₂.toFun c with
        | none => rfl
        | some x₂ => cases x₂ <;> simp [h1, h2] at hc
      | some x₁ =>
        cases h2 : M₂.toFun c with
        | none => cases x₁ <;> simp [h1, h2] at hc
        | some x₂ =>
          cases x₁ with
          | none =>
            cases x₂ with
            | none => rfl
            | some r₂ => simp [h1, h2] at hc
          | some r₁ =>
            cases x₂ with
            | none => simp [h1, h2] at hc
            | some r₂ =>
              simp only [h1, h2, Option.some.injEq, Fin.castSucc_inj] at hc
              rw [hc]
    · intro M hM
      obtain ⟨hgd, hnotlast⟩ := (Finset.mem_filter.mp hM).2
      have hne_last : ∀ c : Fin n, M.toFun c ≠ some (some (Fin.last m)) := fun c hc =>
        hnotlast (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hc⟩⟩)
      let M' : GMatch k m n :=
        { toFun := fun c => match M.toFun c with
            | none => none
            | some none => some none
            | some (some r) =>
              if hr : r.val < m then some (some ⟨r.val, hr⟩) else none
          card_eq := by
            have heq : (Finset.univ.filter fun c : Fin n =>
                (match M.toFun c with
                  | none => none
                  | some none => some none
                  | some (some r) => if hr : r.val < m then some (some (⟨r.val, hr⟩ : Fin m)) else none).isSome) =
                Finset.univ.filter fun c : Fin n => (M.toFun c).isSome := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases hm : M.toFun c with
              | none => simp
              | some x =>
                cases x with
                | none => simp
                | some r =>
                  have hr : r.val < m := by
                    have := r.isLt
                    have hne' : r.val ≠ m := fun he => hne_last c (by rw [hm]; congr 2; exact Fin.ext he)
                    omega
                  simp [hr]
            rw [heq, M.card_eq]
          row_inj := by
            intro c₁ c₂ r h1 h2
            cases hm1 : M.toFun c₁ with
            | none => rw [hm1] at h1; simp at h1
            | some x₁ =>
              cases x₁ with
              | none => rw [hm1] at h1; simp at h1
              | some r₁ =>
                rw [hm1] at h1; dsimp only at h1; split_ifs at h1 with hr1
                cases hm2 : M.toFun c₂ with
                | none => rw [hm2] at h2; simp at h2
                | some x₂ =>
                  cases x₂ with
                  | none => rw [hm2] at h2; simp at h2
                  | some r₂ =>
                    rw [hm2] at h2; dsimp only at h2; split_ifs at h2 with hr2
                    have h1v : r₁.val = r.val := congrArg Fin.val (Option.some.inj (Option.some.inj h1))
                    have h2v : r₂.val = r.val := congrArg Fin.val (Option.some.inj (Option.some.inj h2))
                    have hr12 : r₁ = r₂ := Fin.ext (h1v.trans h2v.symm)
                    rw [hr12] at hm1
                    exact M.row_inj c₁ c₂ r₂ hm1 hm2 }
      have hlift : liftRowMatch M' = M := by
        apply GMatch.ext; funext c; dsimp [liftRowMatch, M']
        cases hm : M.toFun c with
        | none => rfl
        | some x =>
          cases x with
          | none => rfl
          | some r =>
            have hr : r.val < m := by
              have := r.isLt
              have hne' : r.val ≠ m := fun he => hne_last c (by rw [hm]; congr 2; exact Fin.ext he)
              omega
            simp only [hr, ↓reduceDIte]; rfl
      refine ⟨M', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlift⟩
      rw [← hgd]; unfold ghostCount; congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hlift]
      dsimp only [liftRowMatch]
      cases M'.toFun c with | none => simp | some x => cases x <;> simp
    · intro M' hM'
      exact (hsingle M' (Finset.mem_filter.mp hM').2).symm
  have hm1_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, hdouble, hsum_lift]
  field_simp [hm1_ne]

/-- Permute columns of a `GMatch` by `σ : Equiv.Perm (Fin n)`. -/
private def permColMatch {k m n : ℕ} (σ : Equiv.Perm (Fin n)) (M : GMatch k m n) : GMatch k m n where
  toFun c := M.toFun (σ.symm c)
  card_eq := by
    have hbij : (Finset.univ.filter fun c : Fin n => (M.toFun (σ.symm c)).isSome).card =
        (Finset.univ.filter fun c : Fin n => (M.toFun c).isSome).card := by
      refine Finset.card_bij (fun c _ => σ.symm c) ?_ ?_ ?_
      · intro c hc; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
      · intro c₁ _ c₂ _ h; exact σ.symm.injective h
      · intro c hc
        exact ⟨σ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hc).2⟩, by simp⟩
    rw [hbij, M.card_eq]
  row_inj := by
    intro c₁ c₂ r h1 h2
    exact σ.symm.injective (M.row_inj (σ.symm c₁) (σ.symm c₂) r h1 h2)

private lemma permColMatch_invol {k m n : ℕ} (σ : Equiv.Perm (Fin n)) (M : GMatch k m n) :
    permColMatch σ.symm (permColMatch σ M) = M := by
  apply GMatch.ext; funext c; simp [permColMatch]

private lemma gcost_permColMatch {k m n : ℕ} (σ : Equiv.Perm (Fin n)) (M : GMatch k m n)
    (A : Costs m n) (a : Fin n → ℝ) :
    gcost (permColMatch σ M) (fun r c => A r (σ.symm c)) (fun c => a (σ.symm c)) = gcost M A a := by
  unfold gcost
  refine Equiv.sum_comp σ.symm fun c => match M.toFun c with
    | none => 0 | some none => a c | some (some r) => A r c

private lemma isUniqueOpt_permColMatch {k m n : ℕ} (σ : Equiv.Perm (Fin n)) (M : GMatch k m n)
    (A : Costs m n) (a : Fin n → ℝ) :
    IsUniqueOpt (fun r c => A r (σ.symm c)) (fun c => a (σ.symm c)) (permColMatch σ M) ↔ IsUniqueOpt A a M := by
  constructor
  · intro hopt M' hne
    have hne' : permColMatch σ M' ≠ permColMatch σ M := fun h => hne (by
      have := congrArg (permColMatch σ.symm) h
      simpa [permColMatch_invol] using this)
    simpa [gcost_permColMatch] using hopt (permColMatch σ M') hne'
  · intro hopt M' hne
    let M'' := permColMatch σ.symm M'
    have hM' : permColMatch σ M'' = M' := by simpa [M''] using permColMatch_invol σ.symm M'
    have hne' : M'' ≠ M := fun h => hne (by rw [← hM', h])
    rw [← hM', gcost_permColMatch, gcost_permColMatch]
    exact hopt M'' hne'

private def permColCostEquiv (m : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Costs m n ≃ᵐ Costs m n where
  toFun A r c := A r (σ.symm c)
  invFun A r c := A r (σ c)
  left_inv A := by funext r c; simp
  right_inv A := by funext r c; simp
  measurable_toFun := measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun c =>
    (measurable_pi_apply (σ.symm c)).comp (measurable_pi_apply r)
  measurable_invFun := measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun c =>
    (measurable_pi_apply (σ c)).comp (measurable_pi_apply r)

private lemma measurePreserving_permColCost : ∀ (m : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)),
    MeasurePreserving (permColCostEquiv m σ) (costMeas m n) (costMeas m n) := by
  intro m
  induction m with
  | zero =>
    intro n σ
    have : IsProbabilityMeasure (costMeas 0 n) := costMeas_isProbability 0 n
    refine ⟨(permColCostEquiv 0 σ).measurable, ?_⟩
    have hid : (permColCostEquiv 0 σ : Costs 0 n → Costs 0 n) = id := by
      funext A r; exact Fin.elim0 r
    rw [hid, Measure.map_id]
  | succ m ih =>
    intro n σ
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
    have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) (Fin.last m)
    have hmp_e : MeasurePreserving e (costMeas (m + 1) n) ((vecMeas n 1).prod (costMeas m n)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => vecMeas n 1) (Fin.last m)
    have hmp_row : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ)
        (vecMeas n 1) (vecMeas n 1) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => expMeas 1) σ
    have hcomp := (hmp_e.symm.comp (hmp_row.prod (ih σ))).comp hmp_e
    have hfun : ((e.symm ∘ Prod.map (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ) (permColCostEquiv m σ)) ∘ e) =
        permColCostEquiv (m + 1) σ := by
      funext A
      simp only [Function.comp_apply]
      apply e.injective
      rw [e.apply_symm_apply]
      apply Prod.ext
      · funext c
        change Equiv.piCongrLeft (fun _ : Fin n => ℝ) σ (e A).1 c = (e (permColCostEquiv (m + 1) σ A)).1 c
        have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => ℝ) σ (e A).1 (σ.symm c)
        simp only [Equiv.apply_symm_apply] at h1
        rw [h1]
        change A (Fin.last m) (σ.symm c) = A (Fin.last m) (σ.symm c)
        rfl
      · funext r c
        change (e A).2 r (σ.symm c) = (e (permColCostEquiv (m + 1) σ A)).2 r c
        simp [e, MeasurableEquiv.piFinSuccAbove, permColCostEquiv, Fin.init]
    rwa [hfun] at hcomp

/-- Split the last column off `Costs m (n + 1)` into `Costs m n × (Fin m → ℝ)`. -/
private def splitLastColEquiv (m n : ℕ) : Costs m (n + 1) ≃ᵐ Costs m n × (Fin m → ℝ) where
  toFun A := (initCols A, fun r => A r (Fin.last n))
  invFun p r c := if h : c.val < n then p.1 r ⟨c.val, h⟩ else p.2 r
  left_inv A := by
    funext r c
    by_cases hc : c.val < n
    · simp [hc, initCols]
    · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
      subst hcl; simp
  right_inv p := by
    rcases p with ⟨A', v⟩
    apply Prod.ext
    · funext r c
      change (if h : c.castSucc.val < n then A' r ⟨c.castSucc.val, h⟩ else v r) = A' r c
      simp only [Fin.val_castSucc, c.isLt, ↓reduceDIte, Fin.eta]
    · funext r
      change (if h : (Fin.last n).val < n then A' r ⟨(Fin.last n).val, h⟩ else v r) = v r
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
  measurable_toFun := (measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun c =>
      (measurable_pi_apply c.castSucc).comp (measurable_pi_apply r)).prodMk
    (measurable_pi_lambda _ fun r => (measurable_pi_apply (Fin.last n)).comp (measurable_pi_apply r))
  measurable_invFun := measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun c => by
    change Measurable fun p : Costs m n × (Fin m → ℝ) => if h : c.val < n then p.1 r ⟨c.val, h⟩ else p.2 r
    by_cases hc : c.val < n
    · simp only [hc, ↓reduceDIte]
      exact (measurable_pi_apply (⟨c.val, hc⟩ : Fin n)).comp ((measurable_pi_apply r).comp measurable_fst)
    · simp only [hc, ↓reduceDIte]
      exact (measurable_pi_apply r).comp measurable_snd

/-- Generic 4-way swap `(α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ)`. -/
private def swap4Equiv (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma measurePreserving_swap4 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] [SigmaFinite μ₄] :
    MeasurePreserving (swap4Equiv α β γ δ) ((μ₁.prod μ₂).prod (μ₃.prod μ₄))
      ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  let f := swap4Equiv α β γ δ
  refine ⟨f.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply f.measurable (hs.prod ht), ← lintegral_indicator_one (f.measurable (hs.prod ht))]
  rw [lintegral_prod (f := (f ⁻¹' (s ×ˢ t)).indicator (1 : (α × β) × (γ × δ) → ENNReal))
    ((measurable_const : Measurable (1 : (α × β) × (γ × δ) → ENNReal)).indicator
      (f.measurable (hs.prod ht))).aemeasurable]
  have hs1 : Measurable (s.indicator (1 : α × γ → ENNReal)) :=
    (measurable_const : Measurable (1 : α × γ → ENNReal)).indicator hs
  have ht1 : Measurable (t.indicator (1 : β × δ → ENNReal)) :=
    (measurable_const : Measurable (1 : β × δ → ENNReal)).indicator ht
  have h1 : ∀ ab : α × β,
      ∫⁻ cd : γ × δ, (f ⁻¹' (s ×ˢ t)).indicator (1 : (α × β) × (γ × δ) → ENNReal) (ab, cd) ∂(μ₃.prod μ₄) =
      (∫⁻ c : γ, s.indicator (1 : α × γ → ENNReal) (ab.1, c) ∂μ₃) *
      (∫⁻ d : δ, t.indicator (1 : β × δ → ENNReal) (ab.2, d) ∂μ₄) := by
    intro ⟨a, b⟩
    have hrew : (fun cd : γ × δ => (f ⁻¹' (s ×ˢ t)).indicator (1 : (α × β) × (γ × δ) → ENNReal) ((a, b), cd)) =
        fun cd => s.indicator (1 : α × γ → ENNReal) (a, cd.1) * t.indicator (1 : β × δ → ENNReal) (b, cd.2) := by
      funext ⟨c, d⟩
      by_cases h1 : (a, c) ∈ s <;> by_cases h2 : (b, d) ∈ t <;> simp [f, swap4Equiv, Set.indicator, h1, h2]
    have htb : Measurable (fun d : δ => t.indicator (1 : β × δ → ENNReal) (b, d)) :=
      ht1.comp (measurable_const.prodMk measurable_id)
    have hsa : Measurable (fun c : γ => s.indicator (1 : α × γ → ENNReal) (a, c)) :=
      hs1.comp (measurable_const.prodMk measurable_id)
    rw [hrew, lintegral_prod (f := fun cd : γ × δ =>
        s.indicator (1 : α × γ → ENNReal) (a, cd.1) * t.indicator (1 : β × δ → ENNReal) (b, cd.2))
      ((hs1.comp (measurable_const.prodMk measurable_fst)).mul
        (ht1.comp (measurable_const.prodMk measurable_snd))).aemeasurable]
    simp_rw [lintegral_const_mul _ htb, lintegral_mul_const _ hsa]
  simp_rw [h1]
  have hm1 := hs1.lintegral_prod_right' (ν := μ₃)
  have hm2 := ht1.lintegral_prod_right' (ν := μ₄)
  rw [lintegral_prod (f := fun ab : α × β =>
      (∫⁻ c : γ, s.indicator (1 : α × γ → ENNReal) (ab.1, c) ∂μ₃) *
      (∫⁻ d : δ, t.indicator (1 : β × δ → ENNReal) (ab.2, d) ∂μ₄))
    ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
  simp_rw [lintegral_const_mul _ hm2, lintegral_mul_const _ hm1]
  congr 1
  · rw [← lintegral_prod (f := s.indicator (1 : α × γ → ENNReal)) hs1.aemeasurable, lintegral_indicator_one hs]
  · rw [← lintegral_prod (f := t.indicator (1 : β × δ → ENNReal)) ht1.aemeasurable, lintegral_indicator_one ht]

private lemma measurePreserving_splitLastCol : ∀ (m n : ℕ),
    MeasurePreserving (splitLastColEquiv m n) (costMeas m (n + 1)) ((costMeas m n).prod (vecMeas m 1)) := by
  intro m
  induction m with
  | zero =>
    intro n
    have : IsProbabilityMeasure (costMeas 0 (n + 1)) := costMeas_isProbability 0 (n + 1)
    have : IsProbabilityMeasure (costMeas 0 n) := costMeas_isProbability 0 n
    have : IsProbabilityMeasure (vecMeas 0 1) := vecMeas_isProbability 0 one_pos
    refine ⟨(splitLastColEquiv 0 n).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (splitLastColEquiv 0 n).measurable hs]
    have hsub : Subsingleton (Costs 0 n × (Fin 0 → ℝ)) := by
      constructor; intro ⟨A₁, v₁⟩ ⟨A₂, v₂⟩
      exact Prod.ext (funext fun r => Fin.elim0 r) (funext fun r => Fin.elim0 r)
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y => by rw [Subsingleton.elim y x]; exact hx
      rw [hs_univ, Set.preimage_univ, measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty, measure_empty, measure_empty]
  | succ m ih =>
    intro n
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
    have : IsProbabilityMeasure (vecMeas (n + 1) 1) := vecMeas_isProbability (n + 1) one_pos
    have : IsProbabilityMeasure (vecMeas m 1) := vecMeas_isProbability m one_pos
    have : IsProbabilityMeasure (vecMeas (m + 1) 1) := vecMeas_isProbability (m + 1) one_pos
    have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
    have : IsProbabilityMeasure (costMeas m (n + 1)) := costMeas_isProbability m (n + 1)
    have : IsProbabilityMeasure (costMeas (m + 1) n) := costMeas_isProbability (m + 1) n
    have : IsProbabilityMeasure (costMeas (m + 1) (n + 1)) := costMeas_isProbability (m + 1) (n + 1)
    let er1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin (n + 1) → ℝ) (Fin.last m)
    let er0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) (Fin.last m)
    let ec := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    let ev := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
    have h1 : MeasurePreserving er1 (costMeas (m + 1) (n + 1)) ((vecMeas (n + 1) 1).prod (costMeas m (n + 1))) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => vecMeas (n + 1) 1) (Fin.last m)
    have h2 : MeasurePreserving (ec.trans MeasurableEquiv.prodComm) (vecMeas (n + 1) 1) ((vecMeas n 1).prod (expMeas 1)) :=
      (Measure.measurePreserving_swap (μ := expMeas 1) (ν := vecMeas n 1)).comp
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeas 1) (Fin.last n))
    have h3 : MeasurePreserving (splitLastColEquiv m n) (costMeas m (n + 1)) ((costMeas m n).prod (vecMeas m 1)) :=
      ih n
    have h4 := measurePreserving_swap4 (vecMeas n 1) (expMeas 1) (costMeas m n) (vecMeas m 1)
    have h5 : MeasurePreserving er0.symm ((vecMeas n 1).prod (costMeas m n)) (costMeas (m + 1) n) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => vecMeas n 1) (Fin.last m)).symm
    have h6 : MeasurePreserving ev.symm ((expMeas 1).prod (vecMeas m 1)) (vecMeas (m + 1) 1) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => expMeas 1) (Fin.last m)).symm
    have hcomp := (h5.prod h6).comp (h4.comp ((h2.prod h3).comp h1))
    have hfun : (Prod.map er0.symm ev.symm ∘ swap4Equiv (Fin n → ℝ) ℝ (Costs m n) (Fin m → ℝ) ∘
        Prod.map (ec.trans MeasurableEquiv.prodComm) (splitLastColEquiv m n) ∘ er1) =
        splitLastColEquiv (m + 1) n := by
      funext A
      have hstep : (Prod.map er0.symm ev.symm
          (swap4Equiv (Fin n → ℝ) ℝ (Costs m n) (Fin m → ℝ)
            (Prod.map (ec.trans MeasurableEquiv.prodComm) (splitLastColEquiv m n) (er1 A)))) =
          (er0.symm ((ec (er1 A).1).2, (splitLastColEquiv m n (er1 A).2).1),
           ev.symm ((ec (er1 A).1).1, (splitLastColEquiv m n (er1 A).2).2)) := rfl
      simp only [Function.comp_apply, hstep]
      apply Prod.ext
      · apply er0.injective; rw [er0.apply_symm_apply]
        apply Prod.ext
        · funext c
          change (ec (er1 A).1).2 c = (er0 (initCols A)).1 c
          simp [er1, er0, ec, MeasurableEquiv.piFinSuccAbove, initCols, Fin.init]
        · funext r c
          change initCols (er1 A).2 r c = (er0 (initCols A)).2 r c
          simp [er1, er0, MeasurableEquiv.piFinSuccAbove, initCols, Fin.init]
      · apply ev.injective; rw [ev.apply_symm_apply]
        apply Prod.ext
        · change (ec (er1 A).1).1 = (ev (fun r => A r (Fin.last n))).1
          simp [er1, ec, ev, MeasurableEquiv.piFinSuccAbove]
        · funext r
          change (er1 A).2 r (Fin.last n) = (ev (fun r' => A r' (Fin.last n))).2 r
          simp [er1, ev, MeasurableEquiv.piFinSuccAbove, Fin.init]
    rwa [hfun] at hcomp

/-- Split `vecMeas (s₁ + s₂) 1` into `(vecMeas s₁ 1).prod (vecMeas s₂ 1)`. -/
private def vecSplitEquiv (s₁ s₂ : ℕ) : (Fin (s₁ + s₂) → ℝ) ≃ᵐ (Fin s₁ → ℝ) × (Fin s₂ → ℝ) where
  toFun v := (fun i => v (Fin.castAdd s₂ i), fun j => v (Fin.natAdd s₁ j))
  invFun p i := if h : i.val < s₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - s₁, by have := i.isLt; omega⟩
  left_inv v := by
    funext i; by_cases h : i.val < s₁
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
  right_inv p := by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j; simp
  measurable_toFun := (measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castAdd s₂ i)).prodMk
    (measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.natAdd s₁ j))
  measurable_invFun := measurable_pi_lambda _ fun i => by
    change Measurable fun p : (Fin s₁ → ℝ) × (Fin s₂ → ℝ) =>
      if h : i.val < s₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - s₁, by have := i.isLt; omega⟩
    by_cases h : i.val < s₁
    · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply (⟨i.val, h⟩ : Fin s₁)).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i.val - s₁, by have := i.isLt; omega⟩ : Fin s₂)).comp measurable_snd

private lemma measurePreserving_vecSplit (s₁ : ℕ) : ∀ (s₂ : ℕ),
    MeasurePreserving (vecSplitEquiv s₁ s₂) (vecMeas (s₁ + s₂) 1) ((vecMeas s₁ 1).prod (vecMeas s₂ 1)) := by
  intro s₂
  induction s₂ with
  | zero =>
    have : IsProbabilityMeasure (vecMeas s₁ 1) := vecMeas_isProbability s₁ one_pos
    have : IsProbabilityMeasure (vecMeas 0 1) := vecMeas_isProbability 0 one_pos
    refine ⟨(vecSplitEquiv s₁ 0).measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply (vecSplitEquiv s₁ 0).measurable (hs.prod ht)]
    by_cases hne : t.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have ht_univ : t = Set.univ := Set.eq_univ_of_forall fun y => by
        have : y = x := funext fun i => Fin.elim0 i
        rw [this]; exact hx
      rw [ht_univ, measure_univ, mul_one]
      have hpre : vecSplitEquiv s₁ 0 ⁻¹' (s ×ˢ Set.univ) = s := by
        ext v; simp [vecSplitEquiv]
      rw [hpre]; rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.prod_empty, Set.preimage_empty,
        measure_empty, measure_empty, mul_zero]
  | succ s₂ ih =>
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (vecMeas s₁ 1) := vecMeas_isProbability s₁ one_pos
    have : IsProbabilityMeasure (vecMeas s₂ 1) := vecMeas_isProbability s₂ one_pos
    have : IsProbabilityMeasure (vecMeas (s₁ + s₂) 1) := vecMeas_isProbability (s₁ + s₂) one_pos
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s₁ + s₂ + 1) => ℝ) (Fin.last (s₁ + s₂))
    let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s₂ + 1) => ℝ) (Fin.last s₂)
    have h1 : MeasurePreserving e1 (vecMeas (s₁ + s₂ + 1) 1) ((expMeas 1).prod (vecMeas (s₁ + s₂) 1)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (s₁ + s₂ + 1) => expMeas 1) (Fin.last (s₁ + s₂))
    have h2 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (vecSplitEquiv s₁ s₂))
        ((expMeas 1).prod (vecMeas (s₁ + s₂) 1)) ((expMeas 1).prod ((vecMeas s₁ 1).prod (vecMeas s₂ 1))) :=
      (MeasurePreserving.id (expMeas 1)).prod ih
    have h3 := measurePreserving_prodLeftComm (expMeas 1) (vecMeas s₁ 1) (vecMeas s₂ 1)
    have h4 : MeasurePreserving ((MeasurableEquiv.refl (Fin s₁ → ℝ)).prodCongr e2.symm)
        ((vecMeas s₁ 1).prod ((expMeas 1).prod (vecMeas s₂ 1))) ((vecMeas s₁ 1).prod (vecMeas (s₂ + 1) 1)) :=
      (MeasurePreserving.id (vecMeas s₁ 1)).prod
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (s₂ + 1) => expMeas 1) (Fin.last s₂)).symm
    have hcomp := h4.comp (h3.comp (h2.comp h1))
    have hfun : (((MeasurableEquiv.refl (Fin s₁ → ℝ)).prodCongr e2.symm) ∘
        prodLeftCommEquiv ℝ (Fin s₁ → ℝ) (Fin s₂ → ℝ) ∘
        ((MeasurableEquiv.refl ℝ).prodCongr (vecSplitEquiv s₁ s₂)) ∘ e1) =
        vecSplitEquiv s₁ (s₂ + 1) := by
      funext v
      have hstep : (((MeasurableEquiv.refl (Fin s₁ → ℝ)).prodCongr e2.symm)
          (prodLeftCommEquiv ℝ (Fin s₁ → ℝ) (Fin s₂ → ℝ)
            (((MeasurableEquiv.refl ℝ).prodCongr (vecSplitEquiv s₁ s₂)) (e1 v)))) =
          ((vecSplitEquiv s₁ s₂ (e1 v).2).1, e2.symm ((e1 v).1, (vecSplitEquiv s₁ s₂ (e1 v).2).2)) := rfl
      simp only [Function.comp_apply, hstep]
      apply Prod.ext
      · funext i
        change (e1 v).2 (Fin.castAdd s₂ i) = v (Fin.castAdd (s₂ + 1) i)
        change v ((Fin.last (s₁ + s₂)).succAbove (Fin.castAdd s₂ i)) = v (Fin.castAdd (s₂ + 1) i)
        congr 1; exact Fin.ext (by simp)
      · apply e2.injective; rw [e2.apply_symm_apply]
        apply Prod.ext
        · change (e1 v).1 = (e2 (fun j : Fin (s₂ + 1) => v (Fin.natAdd s₁ j))).1
          change v (Fin.last (s₁ + s₂)) = v (Fin.natAdd s₁ (Fin.last s₂))
          rfl
        · funext j
          change (e1 v).2 (Fin.natAdd s₁ j) = (e2 (fun j' : Fin (s₂ + 1) => v (Fin.natAdd s₁ j'))).2 j
          change v ((Fin.last (s₁ + s₂)).succAbove (Fin.natAdd s₁ j)) =
            v (Fin.natAdd s₁ ((Fin.last s₂).succAbove j))
          congr 1; exact Fin.ext (by simp)
    rwa [hfun] at hcomp

/-- Direct explicit MeasurableEquiv splitting `(Costs m (n + 1)) × (Fin (n + 1) → ℝ)` into
`(Costs m n × (Fin n → ℝ)) × (ℝ × (Fin m → ℝ))`. -/
private def splitLastColConfEquiv (m n : ℕ) :
    Costs m (n + 1) × (Fin (n + 1) → ℝ) ≃ᵐ (Costs m n × (Fin n → ℝ)) × (ℝ × (Fin m → ℝ)) where
  toFun p := ((initCols p.1, initVec p.2), (p.2 (Fin.last n), fun r => p.1 r (Fin.last n)))
  invFun q :=
    ((splitLastColEquiv m n).symm (q.1.1, q.2.2),
     fun c => if h : c.val < n then q.1.2 ⟨c.val, h⟩ else q.2.1)
  left_inv p := by
    rcases p with ⟨A, a⟩
    apply Prod.ext
    · exact (splitLastColEquiv m n).left_inv A
    · funext c
      by_cases hc : c.val < n
      · simp only [hc, ↓reduceDIte, initVec]; rfl
      · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
        subst hcl; simp
  right_inv q := by
    rcases q with ⟨⟨A', a'⟩, ⟨gL, vL⟩⟩
    have hA : (splitLastColEquiv m n) ((splitLastColEquiv m n).symm (A', vL)) = (A', vL) :=
      (splitLastColEquiv m n).apply_symm_apply (A', vL)
    have hA1 : initCols ((splitLastColEquiv m n).symm (A', vL)) = A' := congrArg Prod.fst hA
    have hA2 : (fun r => (splitLastColEquiv m n).symm (A', vL) r (Fin.last n)) = vL := congrArg Prod.snd hA
    refine Prod.ext (Prod.ext hA1 ?_) (Prod.ext ?_ hA2)
    · funext c
      change (if h : c.castSucc.val < n then a' ⟨c.castSucc.val, h⟩ else gL) = a' c
      simp only [Fin.val_castSucc, c.isLt, ↓reduceDIte, Fin.eta]
    · change (if h : (Fin.last n).val < n then a' ⟨(Fin.last n).val, h⟩ else gL) = gL
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
  measurable_toFun :=
    (((splitLastColEquiv m n).measurable.comp measurable_fst |> measurable_fst.comp).prodMk
      (measurable_pi_lambda _ fun c => (measurable_pi_apply c.castSucc).comp measurable_snd)).prodMk
    (((measurable_pi_apply (Fin.last n)).comp measurable_snd).prodMk
      ((splitLastColEquiv m n).measurable.comp measurable_fst |> measurable_snd.comp))
  measurable_invFun :=
    ((splitLastColEquiv m n).symm.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))).prodMk
    (measurable_pi_lambda _ fun c => by
      change Measurable fun q : (Costs m n × (Fin n → ℝ)) × (ℝ × (Fin m → ℝ)) =>
        if h : c.val < n then q.1.2 ⟨c.val, h⟩ else q.2.1
      by_cases hc : c.val < n
      · simp only [hc, ↓reduceDIte]
        exact (measurable_pi_apply (⟨c.val, hc⟩ : Fin n)).comp (measurable_snd.comp measurable_fst)
      · simp only [hc, ↓reduceDIte]
        exact measurable_fst.comp measurable_snd)

private lemma measurePreserving_splitLastColConf (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (splitLastColConfEquiv m n) (confMeas m (n + 1) h)
      ((confMeas m n h).prod ((expMeas h).prod (vecMeas m 1))) := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
  have : IsProbabilityMeasure (vecMeas (n + 1) h) := vecMeas_isProbability (n + 1) hh
  have : IsProbabilityMeasure (vecMeas m 1) := vecMeas_isProbability m one_pos
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (costMeas m (n + 1)) := costMeas_isProbability m (n + 1)
  have : IsProbabilityMeasure (confMeas m n h) := confMeas_isProbability m n hh
  let ec := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h1 := (measurePreserving_splitLastCol m n).prod
    ((Measure.measurePreserving_swap (μ := expMeas h) (ν := vecMeas n h)).comp
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeas h) (Fin.last n)))
  have h2 := measurePreserving_swap4 (costMeas m n) (vecMeas m 1) (vecMeas n h) (expMeas h)
  have h3 := (MeasurePreserving.id (confMeas m n h)).prod
    (Measure.measurePreserving_swap (μ := vecMeas m 1) (ν := expMeas h))
  have hcomp := h3.comp (h2.comp h1)
  have hfun : (Prod.map id Prod.swap ∘ swap4Equiv (Costs m n) (Fin m → ℝ) (Fin n → ℝ) ℝ ∘
      Prod.map (splitLastColEquiv m n) (Prod.swap ∘ ec)) = splitLastColConfEquiv m n := by
    funext ⟨A, a⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext c; change (ec a).2 c = a c.castSucc; simp [ec, MeasurableEquiv.piFinSuccAbove, Fin.init]
    · apply Prod.ext
      · change (ec a).1 = a (Fin.last n); simp [ec, MeasurableEquiv.piFinSuccAbove]
      · rfl
  rwa [hfun] at hcomp

/-- Pointwise inner cone identity for Lemma 2, extracted as a standalone lemma for fast compilation. -/
private lemma P_prob_col_step_inner {k m n : ℕ} (hkn : k ≤ n) {z h : ℝ} (hz : z ≤ 0) (hh : 0 < h)
    (A' : Costs m n) (a' : Fin n → ℝ)
    (hA'pos : ∀ r c, 0 < A' r c) (ha'pos : ∀ c, 0 < a' c)
    (hnt' : ∀ M₁ M₂ : GMatch k m n, M₁ ≠ M₂ → gcost M₁ A' a' ≠ gcost M₂ A' a')
    (hmeas_gMin : Measurable (fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) =>
      gMinCost (k + 1) (Nat.succ_le_succ hkn) p.1 p.2)) :
    (∫ gv : ℝ × (Fin m → ℝ),
        Real.exp (z * gMinCost (k + 1) (Nat.succ_le_succ hkn)
          ((splitLastColConfEquiv m n).symm ((A', a'), gv)).1
          ((splitLastColConfEquiv m n).symm ((A', a'), gv)).2)
        ∂((expMeas h).prod (vecMeas m 1))) - Real.exp (z * gMinCost k hkn A' a') =
    (z / h) * ∫ gv : ℝ × (Fin m → ℝ),
        (if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
            IsUniqueOpt ((splitLastColConfEquiv m n).symm ((A', a'), gv)).1
              ((splitLastColConfEquiv m n).symm ((A', a'), gv)).2 M
         then Real.exp (z * gMinCost (k + 1) (Nat.succ_le_succ hkn)
            ((splitLastColConfEquiv m n).symm ((A', a'), gv)).1
            ((splitLastColConfEquiv m n).symm ((A', a'), gv)).2)
         else 0)
        ∂((expMeas h).prod (vecMeas m 1)) := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
  have : IsProbabilityMeasure (vecMeas m 1) := vecMeas_isProbability m one_pos
  have hkn1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
  let e_all := splitLastColConfEquiv m n
  obtain ⟨M₀, hM₀_eq⟩ := exists_gMatch_eq_gMinCost hkn A' a'
  have hM₀_opt : ∀ M' : GMatch k m n, M' ≠ M₀ → gcost M₀ A' a' < gcost M' A' a' := fun M' hne =>
    lt_of_le_of_ne (by rw [hM₀_eq]; exact gMinCost_le hkn A' a' M') (hnt' M₀ M' hne.symm)
  let R := usedRows M₀
  let s₁ := R.card
  let s₂ := Rᶜ.card
  have hs_sum : s₁ + s₂ = m := by simp [s₁, s₂, Finset.card_add_card_compl]
  have hcard_Rc : Fintype.card {r : Fin m // r ∉ R} = s₂ := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hR : Fintype.card {r : Fin m // r ∈ R} = s₁ := by simp [s₁]
    rw [hR]; omega
  let eR : Fin s₁ ≃ {r : Fin m // r ∈ R} := (Fintype.equivFinOfCardEq (by simp [s₁])).symm
  let eRc : Fin s₂ ≃ {r : Fin m // r ∉ R} := (Fintype.equivFinOfCardEq hcard_Rc).symm
  let τ : Fin (s₁ + s₂) ≃ Fin m :=
    finSumFinEquiv.symm.trans ((eR.sumCongr eRc).trans (Equiv.sumCompl (· ∈ R)))
  have hτ_notR : ∀ j : Fin s₂, τ (Fin.natAdd s₁ j) ∉ R := fun j => by
    simpa [τ, finSumFinEquiv_symm_apply_natAdd] using (eRc j).2
  have hnotR_mem : ∀ r : Fin m, r ∉ R → ∃ j : Fin s₂, τ (Fin.natAdd s₁ j) = r := fun r hr =>
    ⟨eRc.symm ⟨r, hr⟩, by simp [τ, finSumFinEquiv_symm_apply_natAdd]⟩
  have : IsProbabilityMeasure (vecMeas s₁ 1) := vecMeas_isProbability s₁ one_pos
  have : IsProbabilityMeasure (vecMeas s₂ 1) := vecMeas_isProbability s₂ one_pos
  have : IsProbabilityMeasure (vecMeas (s₁ + s₂) 1) := vecMeas_isProbability (s₁ + s₂) one_pos
  -- Direct explicit `e_vec : (Fin m → ℝ) ≃ᵐ (Fin s₁ → ℝ) × (Fin s₂ → ℝ)`!
  let e_vec : (Fin m → ℝ) ≃ᵐ (Fin s₁ → ℝ) × (Fin s₂ → ℝ) :=
    { toFun := fun v => (fun i => v (τ (Fin.castAdd s₂ i)), fun j => v (τ (Fin.natAdd s₁ j)))
      invFun := fun p r =>
        if h : (τ.symm r).val < s₁ then p.1 ⟨(τ.symm r).val, h⟩
        else p.2 ⟨(τ.symm r).val - s₁, by have := (τ.symm r).isLt; omega⟩
      left_inv := fun v => by
        funext r
        by_cases hr : (τ.symm r).val < s₁
        · simp only [hr, ↓reduceDIte]; congr 1
          have : Fin.castAdd s₂ ⟨(τ.symm r).val, hr⟩ = τ.symm r := Fin.ext rfl
          rw [this, τ.apply_symm_apply]
        · simp only [hr, ↓reduceDIte]; congr 1
          have : Fin.natAdd s₁ ⟨(τ.symm r).val - s₁, by have := (τ.symm r).isLt; omega⟩ = τ.symm r :=
            Fin.ext (by simp; omega)
          rw [this, τ.apply_symm_apply]
      right_inv := fun ⟨vR, vF⟩ => by
        apply Prod.ext
        · funext i
          simp only [Equiv.symm_apply_apply, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
        · funext j
          have hnot : ¬ (Fin.natAdd s₁ j).val < s₁ := by simp
          simp only [Equiv.symm_apply_apply, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp)
      measurable_toFun :=
        (measurable_pi_lambda _ fun i => measurable_pi_apply (τ (Fin.castAdd s₂ i))).prodMk
        (measurable_pi_lambda _ fun j => measurable_pi_apply (τ (Fin.natAdd s₁ j)))
      measurable_invFun := measurable_pi_lambda _ fun r => by
        change Measurable fun p : (Fin s₁ → ℝ) × (Fin s₂ → ℝ) =>
          if h : (τ.symm r).val < s₁ then p.1 ⟨(τ.symm r).val, h⟩
          else p.2 ⟨(τ.symm r).val - s₁, by have := (τ.symm r).isLt; omega⟩
        by_cases hr : (τ.symm r).val < s₁
        · simp only [hr, ↓reduceDIte]; exact (measurable_pi_apply (⟨(τ.symm r).val, hr⟩ : Fin s₁)).comp measurable_fst
        · simp only [hr, ↓reduceDIte]
          exact (measurable_pi_apply (⟨(τ.symm r).val - s₁, by have := (τ.symm r).isLt; omega⟩ : Fin s₂)).comp measurable_snd }
  have hmp_evec : MeasurePreserving e_vec (vecMeas m 1) ((vecMeas s₁ 1).prod (vecMeas s₂ 1)) := by
    have hcomp := (measurePreserving_vecSplit s₁ s₂).comp
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (s₁ + s₂) => expMeas 1) τ.symm)
    have hfun : (vecSplitEquiv s₁ s₂ ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin (s₁ + s₂) => ℝ) τ.symm) = e_vec := by
      funext v
      apply Prod.ext
      · funext i
        change Equiv.piCongrLeft (fun _ : Fin (s₁ + s₂) => ℝ) τ.symm v (Fin.castAdd s₂ i) = v (τ (Fin.castAdd s₂ i))
        have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (s₁ + s₂) => ℝ) τ.symm v (τ (Fin.castAdd s₂ i))
        simpa using this
      · funext j
        change Equiv.piCongrLeft (fun _ : Fin (s₁ + s₂) => ℝ) τ.symm v (Fin.natAdd s₁ j) = v (τ (Fin.natAdd s₁ j))
        have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (s₁ + s₂) => ℝ) τ.symm v (τ (Fin.natAdd s₁ j))
        simpa using this
    rwa [hfun] at hcomp
  let e_gv : ℝ × (Fin m → ℝ) ≃ᵐ (Fin s₁ → ℝ) × (ℝ × (Fin s₂ → ℝ)) :=
    { toFun := fun q => ((e_vec q.2).1, (q.1, (e_vec q.2).2))
      invFun := fun w => (w.2.1, e_vec.symm (w.1, w.2.2))
      left_inv := fun ⟨gL, v⟩ => by simp
      right_inv := fun ⟨vR, gL, vF⟩ => by simp
      measurable_toFun :=
        (measurable_fst.comp (e_vec.measurable.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_snd.comp (e_vec.measurable.comp measurable_snd)))
      measurable_invFun :=
        (measurable_fst.comp measurable_snd).prodMk
        (e_vec.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) }
  have hmp_gv : MeasurePreserving e_gv ((expMeas h).prod (vecMeas m 1))
      ((vecMeas s₁ 1).prod ((expMeas h).prod (vecMeas s₂ 1))) :=
    (measurePreserving_prodLeftComm (expMeas h) (vecMeas s₁ 1) (vecMeas s₂ 1)).comp
      ((MeasurePreserving.id (expMeas h)).prod hmp_evec)
  -- Simple 1-line projection identities for `mkConf`!
  let mkConf : (Fin s₁ → ℝ) × (ℝ × (Fin s₂ → ℝ)) → Costs m (n + 1) × (Fin (n + 1) → ℝ) :=
    fun w => e_all.symm ((A', a'), (w.2.1, e_vec.symm (w.1, w.2.2)))
  have hmk_initCols : ∀ w, initCols (mkConf w).1 = A' := fun w =>
    congrArg (fun x => x.1.1) (e_all.apply_symm_apply ((A', a'), (w.2.1, e_vec.symm (w.1, w.2.2))))
  have hmk_initVec : ∀ w, initVec (mkConf w).2 = a' := fun w =>
    congrArg (fun x => x.1.2) (e_all.apply_symm_apply ((A', a'), (w.2.1, e_vec.symm (w.1, w.2.2))))
  have hmk_lastVec : ∀ vR gL vF, (mkConf (vR, (gL, vF))).2 (Fin.last n) = gL := fun vR gL vF =>
    congrArg (fun x => x.2.1) (e_all.apply_symm_apply ((A', a'), (gL, e_vec.symm (vR, vF))))
  have hmk_lastCol : ∀ vR gL vF (r : Fin m),
      (mkConf (vR, (gL, vF))).1 r (Fin.last n) = e_vec.symm (vR, vF) r := fun vR gL vF r =>
    congrFun (congrArg (fun x => x.2.2) (e_all.apply_symm_apply ((A', a'), (gL, e_vec.symm (vR, vF))))) r
  have hevec_inR : ∀ vR vF (i : Fin s₁), e_vec.symm (vR, vF) (τ (Fin.castAdd s₂ i)) = vR i := fun vR vF i =>
    congrFun (congrArg Prod.fst (e_vec.apply_symm_apply (vR, vF))) i
  have hevec_notR : ∀ vR vF (j : Fin s₂), e_vec.symm (vR, vF) (τ (Fin.natAdd s₁ j)) = vF j := fun vR vF j =>
    congrFun (congrArg Prod.snd (e_vec.apply_symm_apply (vR, vF))) j
  let S_bad : Finset (GMatch (k + 1) m (n + 1)) :=
    Finset.univ.filter fun M => M.toFun (Fin.last n) = none ∨ ∃ r ∈ R, M.toFun (Fin.last n) = some (some r)
  have hSbad_indep : ∀ M ∈ S_bad, ∀ vR gL vF,
      gcost M (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 =
      gcost M (mkConf (vR, (0, fun _ => 0))).1 (mkConf (vR, (0, fun _ => 0))).2 := by
    intro M hM vR gL vF
    unfold gcost
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      cases M.toFun c.castSucc with
      | none => rfl
      | some x =>
        cases x with
        | none =>
          change initVec (mkConf (vR, (gL, vF))).2 c = initVec (mkConf (vR, (0, fun _ => 0))).2 c
          rw [hmk_initVec, hmk_initVec]
        | some r =>
          change initCols (mkConf (vR, (gL, vF))).1 r c = initCols (mkConf (vR, (0, fun _ => 0))).1 r c
          rw [hmk_initCols, hmk_initCols]
    · simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      rcases hM with hnone | ⟨r, hrR, hsome⟩
      · simp [hnone]
      · simp only [hsome, hmk_lastCol]
        let i : Fin s₁ := eR.symm ⟨r, hrR⟩
        have hr_eq : τ (Fin.castAdd s₂ i) = r := by simp [τ, i, finSumFinEquiv_symm_apply_castAdd]
        rw [← hr_eq, hevec_inR, hevec_inR]
  let G1 : (Fin s₁ → ℝ) × (ℝ × (Fin s₂ → ℝ)) → ℝ := fun w =>
    Real.exp (z * gMinCost (k + 1) hkn1 (mkConf w).1 (mkConf w).2)
  let G2 : (Fin s₁ → ℝ) × (ℝ × (Fin s₂ → ℝ)) → ℝ := fun w =>
    if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
        IsUniqueOpt (mkConf w).1 (mkConf w).2 M
    then Real.exp (z * gMinCost (k + 1) hkn1 (mkConf w).1 (mkConf w).2) else 0
  have hmk_meas : Measurable mkConf :=
    e_all.symm.measurable.comp (measurable_const.prodMk e_gv.symm.measurable)
  have hG1_int : Integrable G1 ((vecMeas s₁ 1).prod ((expMeas h).prod (vecMeas s₂ 1))) := by
    have hmeas : Measurable G1 :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_gMin)).comp hmk_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    have hae_pos : ∀ᵐ w : (Fin s₁ → ℝ) × (ℝ × (Fin s₂ → ℝ)) ∂((vecMeas s₁ 1).prod ((expMeas h).prod (vecMeas s₂ 1))),
        (∀ i, 0 < w.1 i) ∧ 0 < w.2.1 ∧ (∀ j, 0 < w.2.2 j) := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := vecMeas s₁ 1)
        (ν := (expMeas h).prod (vecMeas s₂ 1)) |>.ae (vecMeas_ae_pos s₁ one_pos)
      have h2 := (Measure.quasiMeasurePreserving_fst (μ := expMeas h) (ν := vecMeas s₂ 1)).comp
        (Measure.quasiMeasurePreserving_snd (μ := vecMeas s₁ 1) (ν := (expMeas h).prod (vecMeas s₂ 1)))
        |>.ae expMeas_ae_pos
      have h3 := (Measure.quasiMeasurePreserving_snd (μ := expMeas h) (ν := vecMeas s₂ 1)).comp
        (Measure.quasiMeasurePreserving_snd (μ := vecMeas s₁ 1) (ν := (expMeas h).prod (vecMeas s₂ 1)))
        |>.ae (vecMeas_ae_pos s₂ one_pos)
      filter_upwards [h1, h2, h3] with w h1' h2' h3'; exact ⟨h1', h2', h3'⟩
    filter_upwards [hae_pos] with ⟨vR, gL, vF⟩ ⟨hvR, hgL, hvF⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨M₁, hM₁⟩ := exists_gMatch_eq_gMinCost hkn1 (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2
    change Real.exp (z * gMinCost (k + 1) hkn1 (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2) ≤ 1
    rw [← hM₁]
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz (gcost_nonneg_of_nonneg M₁ ?_ ?_))
    · intro r c
      by_cases hc : c.val < n
      · have : (mkConf (vR, (gL, vF))).1 r c = initCols (mkConf (vR, (gL, vF))).1 r ⟨c.val, hc⟩ := rfl
        rw [this, hmk_initCols]; exact (hA'pos r ⟨c.val, hc⟩).le
      · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
        subst hcl; rw [hmk_lastCol]
        by_cases hr : r ∈ R
        · have : τ (Fin.castAdd s₂ (eR.symm ⟨r, hr⟩)) = r := by simp [τ, finSumFinEquiv_symm_apply_castAdd]
          rw [← this, hevec_inR]; exact (hvR _).le
        · have : τ (Fin.natAdd s₁ (eRc.symm ⟨r, hr⟩)) = r := by simp [τ, finSumFinEquiv_symm_apply_natAdd]
          rw [← this, hevec_notR]; exact (hvF _).le
    · intro c
      by_cases hc : c.val < n
      · have : (mkConf (vR, (gL, vF))).2 c = initVec (mkConf (vR, (gL, vF))).2 ⟨c.val, hc⟩ := rfl
        rw [this, hmk_initVec]; exact (ha'pos ⟨c.val, hc⟩).le
      · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
        subst hcl; rw [hmk_lastVec]; exact hgL.le
  have hG2_int : Integrable G2 ((vecMeas s₁ 1).prod ((expMeas h).prod (vecMeas s₂ 1))) := by
    have hm_ex : MeasurableSet {w : (Fin s₁ → ℝ) × (ℝ × (Fin s₂ → ℝ)) |
        ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
          IsUniqueOpt (mkConf w).1 (mkConf w).2 M} := by
      have : {w : (Fin s₁ → ℝ) × (ℝ × (Fin s₂ → ℝ)) |
          ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
            IsUniqueOpt (mkConf w).1 (mkConf w).2 M} =
          ⋃ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => M.toFun (Fin.last n) = some none),
            mkConf ⁻¹' {p | IsUniqueOpt p.1 p.2 M} := by ext w; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun M _ => hmk_meas (measurableSet_isUniqueOpt M)
    have hmeas : Measurable G2 :=
      Measurable.ite hm_ex
        ((Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_gMin)).comp hmk_meas)
        measurable_const
    refine hG1_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    dsimp only [G2, G1]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · rw [norm_zero]; exact (Real.exp_pos _).le
  have hrew1 : (∫ gv : ℝ × (Fin m → ℝ),
        Real.exp (z * gMinCost (k + 1) hkn1 (e_all.symm ((A', a'), gv)).1 (e_all.symm ((A', a'), gv)).2)
        ∂((expMeas h).prod (vecMeas m 1))) =
      ∫ vR : Fin s₁ → ℝ, (∫ gf : ℝ × (Fin s₂ → ℝ), G1 (vR, gf) ∂((expMeas h).prod (vecMeas s₂ 1)))
        ∂(vecMeas s₁ 1) := by
    have h0 : (fun gv : ℝ × (Fin m → ℝ) =>
        Real.exp (z * gMinCost (k + 1) hkn1 (e_all.symm ((A', a'), gv)).1 (e_all.symm ((A', a'), gv)).2)) =
        fun gv => G1 (e_gv gv) := by funext ⟨gL, v⟩; simp [G1, mkConf, e_gv]
    rw [h0, hmp_gv.integral_comp' (g := G1), integral_prod _ hG1_int]
  have hrew2 : (∫ gv : ℝ × (Fin m → ℝ),
        (if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
            IsUniqueOpt (e_all.symm ((A', a'), gv)).1 (e_all.symm ((A', a'), gv)).2 M
         then Real.exp (z * gMinCost (k + 1) hkn1 (e_all.symm ((A', a'), gv)).1 (e_all.symm ((A', a'), gv)).2)
         else 0) ∂((expMeas h).prod (vecMeas m 1))) =
      ∫ vR : Fin s₁ → ℝ, (∫ gf : ℝ × (Fin s₂ → ℝ), G2 (vR, gf) ∂((expMeas h).prod (vecMeas s₂ 1)))
        ∂(vecMeas s₁ 1) := by
    have h0 : (fun gv : ℝ × (Fin m → ℝ) =>
        if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
            IsUniqueOpt (e_all.symm ((A', a'), gv)).1 (e_all.symm ((A', a'), gv)).2 M
        then Real.exp (z * gMinCost (k + 1) hkn1 (e_all.symm ((A', a'), gv)).1 (e_all.symm ((A', a'), gv)).2)
        else 0) = fun gv => G2 (e_gv gv) := by funext ⟨gL, v⟩; simp [G2, mkConf, e_gv]
    rw [h0, hmp_gv.integral_comp' (g := G2), integral_prod _ hG2_int]
  have hconst_c0 : Real.exp (z * gMinCost k hkn A' a') =
      ∫ _ : Fin s₁ → ℝ, Real.exp (z * gcost M₀ A' a') ∂(vecMeas s₁ 1) := by
    rw [hM₀_eq, integral_const]; simp
  rw [hrew1, hrew2, hconst_c0, ← integral_sub hG1_int.integral_prod_left (integrable_const _), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [vecMeas_ae_pos s₁ one_pos] with vR hvRpos
  have hX_eq : ∀ gL (vF : Fin s₂ → ℝ),
      (Finset.univ : Finset (Option (Fin m))).inf' ⟨none, Finset.mem_univ _⟩ (fun v => match v with
        | none => (mkConf (vR, (gL, vF))).2 (Fin.last n)
        | some r => if r ∈ R then (mkConf (vR, (gL, vF))).2 (Fin.last n)
                    else (mkConf (vR, (gL, vF))).1 r (Fin.last n)) =
      minVec gL vF := by
    intro gL vF
    rw [minVec_eq_inf']
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun o _ => ?_
      cases o with
      | none =>
        have := Finset.inf'_le (s := (Finset.univ : Finset (Option (Fin m))))
          (f := fun v => match v with
            | none => (mkConf (vR, (gL, vF))).2 (Fin.last n)
            | some r => if r ∈ R then (mkConf (vR, (gL, vF))).2 (Fin.last n)
                        else (mkConf (vR, (gL, vF))).1 r (Fin.last n))
          (Finset.mem_univ (none : Option (Fin m)))
        simpa [hmk_lastVec] using this
      | some j =>
        let r := τ (Fin.natAdd s₁ j)
        have hr : r ∉ R := hτ_notR j
        have := Finset.inf'_le (s := (Finset.univ : Finset (Option (Fin m))))
          (f := fun v => match v with
            | none => (mkConf (vR, (gL, vF))).2 (Fin.last n)
            | some r => if r ∈ R then (mkConf (vR, (gL, vF))).2 (Fin.last n)
                        else (mkConf (vR, (gL, vF))).1 r (Fin.last n))
          (Finset.mem_univ (some r))
        simpa [r, hr, hmk_lastCol, hevec_notR] using this
    · refine Finset.le_inf' _ _ fun v _ => ?_
      cases v with
      | none =>
        rw [hmk_lastVec]
        exact Finset.inf'_le (f := fun o : Option (Fin s₂) => match o with | none => gL | some j => vF j)
          (Finset.mem_univ (none : Option (Fin s₂)))
      | some r =>
        by_cases hr : r ∈ R
        · simp only [hr, ↓reduceIte, hmk_lastVec]
          exact Finset.inf'_le (f := fun o : Option (Fin s₂) => match o with | none => gL | some j => vF j)
            (Finset.mem_univ (none : Option (Fin s₂)))
        · obtain ⟨j, hj⟩ := hnotR_mem r hr
          dsimp only
          rw [if_neg hr, hmk_lastCol, ← hj, hevec_notR]
          exact Finset.inf'_le (f := fun o : Option (Fin s₂) => match o with | none => gL | some j => vF j)
            (Finset.mem_univ (some j))
  have hlt_rows_iff : ∀ gL (vF : Fin s₂ → ℝ),
      (∀ r : Fin m, r ∉ R → (mkConf (vR, (gL, vF))).2 (Fin.last n) < (mkConf (vR, (gL, vF))).1 r (Fin.last n)) ↔
      (∀ j : Fin s₂, gL < vF j) := by
    intro gL vF
    simp_rw [hmk_lastVec, hmk_lastCol]
    constructor
    · intro h j
      have := h (τ (Fin.natAdd s₁ j)) (hτ_notR j)
      rwa [hevec_notR] at this
    · intro h r hr
      obtain ⟨j, hj⟩ := hnotR_mem r hr
      rw [← hj, hevec_notR]
      exact h j
  have hae_gf_pos : ∀ᵐ gf : ℝ × (Fin s₂ → ℝ) ∂((expMeas h).prod (vecMeas s₂ 1)),
      0 < gf.1 ∧ ∀ j : Fin s₂, 0 < gf.2 j := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := expMeas h) (ν := vecMeas s₂ 1) |>.ae expMeas_ae_pos
    have h2 := Measure.quasiMeasurePreserving_snd (μ := expMeas h) (ν := vecMeas s₂ 1) |>.ae (vecMeas_ae_pos s₂ one_pos)
    filter_upwards [h1, h2] with gf h1' h2'; exact ⟨h1', h2'⟩
  have hmk_nn : ∀ gL (vF : Fin s₂ → ℝ), 0 < gL → (∀ j, 0 < vF j) →
      (∀ r c, 0 ≤ (mkConf (vR, (gL, vF))).1 r c) ∧ (∀ c, 0 ≤ (mkConf (vR, (gL, vF))).2 c) := by
    intro gL vF hgL hvF
    constructor
    · intro r c
      by_cases hc : c.val < n
      · have : (mkConf (vR, (gL, vF))).1 r c = initCols (mkConf (vR, (gL, vF))).1 r ⟨c.val, hc⟩ := rfl
        rw [this, hmk_initCols]; exact (hA'pos r ⟨c.val, hc⟩).le
      · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
        subst hcl; rw [hmk_lastCol]
        by_cases hr : r ∈ R
        · have : τ (Fin.castAdd s₂ (eR.symm ⟨r, hr⟩)) = r := by simp [τ, finSumFinEquiv_symm_apply_castAdd]
          rw [← this, hevec_inR]; exact (hvRpos _).le
        · have : τ (Fin.natAdd s₁ (eRc.symm ⟨r, hr⟩)) = r := by simp [τ, finSumFinEquiv_symm_apply_natAdd]
          rw [← this, hevec_notR]; exact (hvF _).le
    · intro c
      by_cases hc : c.val < n
      · have : (mkConf (vR, (gL, vF))).2 c = initVec (mkConf (vR, (gL, vF))).2 ⟨c.val, hc⟩ := rfl
        rw [this, hmk_initVec]; exact (ha'pos ⟨c.val, hc⟩).le
      · have hcl : c = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := c.isLt; omega)
        subst hcl; rw [hmk_lastVec]; exact hgL.le
  by_cases hSbad : S_bad = ∅
  · have hcongr1 : (fun gf : ℝ × (Fin s₂ → ℝ) => G1 (vR, gf)) =ᵐ[(expMeas h).prod (vecMeas s₂ 1)]
        fun gf => Real.exp (z * (minVec gf.1 gf.2 + gcost M₀ A' a')) := by
      filter_upwards [hae_gf_pos] with ⟨gL, vF⟩ ⟨hgL, hvF⟩
      obtain ⟨hAnn, hann⟩ := hmk_nn gL vF hgL hvF
      have hcomb := gMinCost_lastCol_eq hkn (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 hAnn hann M₀
        (by rw [hmk_initCols, hmk_initVec]; intro M'; by_cases h' : M' = M₀; rw [h']; exact (hM₀_opt M' h').le)
      have heq1 := hcomb.1 hSbad
      rw [hmk_initCols, hmk_initVec, hX_eq] at heq1
      change Real.exp (z * gMinCost (k + 1) hkn1 (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2) = _
      rw [heq1]
    have hcongr2 : (fun gf : ℝ × (Fin s₂ → ℝ) => G2 (vR, gf)) =ᵐ[(expMeas h).prod (vecMeas s₂ 1)]
        fun gf => if ∀ j : Fin s₂, gf.1 < gf.2 j then Real.exp (z * (gf.1 + gcost M₀ A' a')) else 0 := by
      filter_upwards [hae_gf_pos] with ⟨gL, vF⟩ ⟨hgL, hvF⟩
      obtain ⟨hAnn, hann⟩ := hmk_nn gL vF hgL hvF
      have hiff := opt_uses_last_ghost_iff hkn (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 M₀
        (by rw [hmk_initCols, hmk_initVec]; exact hM₀_opt)
      dsimp only at hiff
      rw [hmk_initCols, hmk_initVec, hlt_rows_iff] at hiff
      have hbad_vac : ∀ M ∈ S_bad, gL + gcost M₀ A' a' < gcost M (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 := by
        intro M hM; rw [hSbad] at hM; exact absurd hM (Finset.notMem_empty M)
      have hiff' : (∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
          IsUniqueOpt (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 M) ↔
          (∀ j : Fin s₂, gL < vF j) := by
        rw [hmk_lastVec] at hiff
        exact hiff.trans ⟨fun h => h.1, fun h => ⟨h, hbad_vac⟩⟩
      dsimp only [G2]
      by_cases hlt : ∀ j : Fin s₂, gL < vF j
      · rw [if_pos (hiff'.mpr hlt), if_pos hlt]
        have hcomb := gMinCost_lastCol_eq hkn (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 hAnn hann M₀
          (by rw [hmk_initCols, hmk_initVec]; intro M'; by_cases h' : M' = M₀; rw [h']; exact (hM₀_opt M' h').le)
        have heq1 := hcomb.1 hSbad
        rw [hmk_initCols, hmk_initVec, hX_eq] at heq1
        have hmin_eq : minVec gL vF = gL := by
          rw [minVec_eq_inf']
          apply le_antisymm
          · exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin s₂)))
          · refine Finset.le_inf' _ _ fun o _ => ?_
            cases o with | none => exact le_refl gL | some j => exact (hlt j).le
        rw [heq1, hmin_eq]
      · rw [if_neg (fun h' => hlt (hiff'.mp h')), if_neg hlt]
    rw [integral_congr_ae hcongr1, integral_congr_ae hcongr2]
    exact expMeas_min_cone_none s₂ hh hz (gcost M₀ A' a')
  · have hne : S_bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSbad
    let B : ℝ := S_bad.inf' hne (fun M => gcost M (mkConf (vR, (0, fun _ => 0))).1 (mkConf (vR, (0, fun _ => 0))).2)
    have hB_eq : ∀ gL (vF : Fin s₂ → ℝ),
        S_bad.inf' hne (fun M => gcost M (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2) = B := by
      intro gL vF; dsimp only [B]
      refine Finset.inf'_congr hne rfl fun M hM => hSbad_indep M hM vR gL vF
    have hB_ge : gcost M₀ A' a' ≤ B := by
      obtain ⟨hAnn, hann⟩ := hmk_nn 1 (fun _ => 1) one_pos (fun _ => one_pos)
      have hcomb := (gMinCost_lastCol_eq hkn (mkConf (vR, (1, fun _ => 1))).1 (mkConf (vR, (1, fun _ => 1))).2
        hAnn hann M₀ (by rw [hmk_initCols, hmk_initVec]; intro M'; by_cases h' : M' = M₀; rw [h']; exact (hM₀_opt M' h').le)).2 hne
      rw [hmk_initCols, hmk_initVec, hB_eq] at hcomb
      exact hcomb.1
    let Δ₀ : ℝ := B - gcost M₀ A' a'
    have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.mpr hB_ge
    have hB_add : Δ₀ + gcost M₀ A' a' = B := sub_add_cancel B (gcost M₀ A' a')
    have hcongr1 : (fun gf : ℝ × (Fin s₂ → ℝ) => G1 (vR, gf)) =ᵐ[(expMeas h).prod (vecMeas s₂ 1)]
        fun gf => Real.exp (z * min (Δ₀ + gcost M₀ A' a') (minVec gf.1 gf.2 + gcost M₀ A' a')) := by
      filter_upwards [hae_gf_pos] with ⟨gL, vF⟩ ⟨hgL, hvF⟩
      obtain ⟨hAnn, hann⟩ := hmk_nn gL vF hgL hvF
      have hcomb := (gMinCost_lastCol_eq hkn (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 hAnn hann M₀
        (by rw [hmk_initCols, hmk_initVec]; intro M'; by_cases h' : M' = M₀; rw [h']; exact (hM₀_opt M' h').le)).2 hne
      have heq1 := hcomb.2
      rw [hmk_initCols, hmk_initVec, hX_eq, hB_eq] at heq1
      change Real.exp (z * gMinCost (k + 1) hkn1 (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2) = _
      rw [heq1, hB_add]
    have hcongr2 : (fun gf : ℝ × (Fin s₂ → ℝ) => G2 (vR, gf)) =ᵐ[(expMeas h).prod (vecMeas s₂ 1)]
        fun gf => if (∀ j : Fin s₂, gf.1 < gf.2 j) ∧ gf.1 < Δ₀
          then Real.exp (z * (gf.1 + gcost M₀ A' a')) else 0 := by
      filter_upwards [hae_gf_pos] with ⟨gL, vF⟩ ⟨hgL, hvF⟩
      obtain ⟨hAnn, hann⟩ := hmk_nn gL vF hgL hvF
      have hiff := opt_uses_last_ghost_iff hkn (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 M₀
        (by rw [hmk_initCols, hmk_initVec]; exact hM₀_opt)
      dsimp only at hiff
      rw [hmk_initCols, hmk_initVec, hlt_rows_iff, hmk_lastVec] at hiff
      have hbad_iff : (∀ M ∈ S_bad, gL + gcost M₀ A' a' <
          gcost M (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2) ↔ gL < Δ₀ := by
        rw [← Finset.lt_inf'_iff hne, hB_eq]
        dsimp only [Δ₀]; constructor <;> intro h' <;> linarith
      have hiff' : (∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
          IsUniqueOpt (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 M) ↔
          ((∀ j : Fin s₂, gL < vF j) ∧ gL < Δ₀) :=
        hiff.trans (and_congr_right fun _ => hbad_iff)
      dsimp only [G2]
      by_cases hcond : (∀ j : Fin s₂, gL < vF j) ∧ gL < Δ₀
      · rw [if_pos (hiff'.mpr hcond), if_pos hcond]
        have hcomb := (gMinCost_lastCol_eq hkn (mkConf (vR, (gL, vF))).1 (mkConf (vR, (gL, vF))).2 hAnn hann M₀
          (by rw [hmk_initCols, hmk_initVec]; intro M'; by_cases h' : M' = M₀; rw [h']; exact (hM₀_opt M' h').le)).2 hne
        have heq1 := hcomb.2
        rw [hmk_initCols, hmk_initVec, hX_eq, hB_eq] at heq1
        have hmin_eq : minVec gL vF = gL := by
          rw [minVec_eq_inf']
          apply le_antisymm
          · exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin s₂)))
          · refine Finset.le_inf' _ _ fun o _ => ?_
            cases o with | none => exact le_refl gL | some j => exact (hcond.1 j).le
        rw [heq1, hmin_eq, min_eq_right (by dsimp [Δ₀] at hcond; linarith)]
      · rw [if_neg (fun h' => hcond (hiff'.mp h')), if_neg hcond]
    rw [integral_congr_ae hcongr1, integral_congr_ae hcongr2]
    exact expMeas_min_cone_some s₂ hh hz hΔ₀ (gcost M₀ A' a')

/-- **Lemma 2 (Column-Addition Identity)**: Exact for ALL `k ≤ n`, `m : ℕ`, `z ≤ 0`, `h > 0`! -/
private lemma P_prob_col_step {k m n : ℕ} (hkn : k ≤ n) {z h : ℝ} (hz : z ≤ 0) (hh : 0 < h) :
    (∑ d ∈ Finset.range (k + 2), P_prob (k + 1) m (n + 1) d z h) -
      (∑ d ∈ Finset.range (k + 1), P_prob k m n d z h) =
    (z / (((n + 1 : ℕ) : ℝ) * h)) *
      ∑ d ∈ Finset.range (k + 2), (d : ℝ) * P_prob (k + 1) m (n + 1) d z h := by
  have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
  have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
  have : IsProbabilityMeasure (vecMeas m 1) := vecMeas_isProbability m one_pos
  have : IsProbabilityMeasure (costMeas m (n + 1)) := costMeas_isProbability m (n + 1)
  have : IsProbabilityMeasure (vecMeas (n + 1) h) := vecMeas_isProbability (n + 1) hh
  have : IsProbabilityMeasure (confMeas m n h) := confMeas_isProbability m n hh
  have : IsProbabilityMeasure (confMeas m (n + 1) h) := confMeas_isProbability m (n + 1) hh
  have hkn1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
  -- Step 1: Column-swap symmetry reduces `∑ d, d * P_prob` to `(n + 1) * I_last`!
  let I : GMatch (k + 1) m (n + 1) → ℝ := fun M =>
    ∫ p : Costs m (n + 1) × (Fin (n + 1) → ℝ),
      (if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0) ∂(confMeas m (n + 1) h)
  have hcol_symm : ∀ c : Fin (n + 1),
      ∑ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => M.toFun c = some none), I M =
      ∑ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => M.toFun (Fin.last n) = some none),
        I M := by
    intro c
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap c (Fin.last n)
    have hmp_conf : MeasurePreserving
        ((permColCostEquiv m σ).prodCongr (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ))
        (confMeas m (n + 1) h) (confMeas m (n + 1) h) :=
      (measurePreserving_permColCost m σ).prod
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => expMeas h) σ)
    refine Finset.sum_bij (fun M _ => permColMatch σ M) ?_ ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, permColMatch] at hM ⊢
      have hsym : σ.symm (Fin.last n) = c := by simp [σ]
      rw [hsym]; exact hM
    · intro M₁ _ M₂ _ heq
      have := congrArg (permColMatch σ.symm) heq
      simpa [permColMatch_invol] using this
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      refine ⟨permColMatch σ.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, permColMatch_invol σ.symm M⟩
      dsimp only [permColMatch]
      have hsym : σ.symm.symm c = Fin.last n := by simp [σ]
      rw [hsym]; exact hM
    · intro M _
      dsimp only [I]
      rw [← hmp_conf.integral_comp' (g := fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) =>
        if IsUniqueOpt p.1 p.2 (permColMatch σ M) then Real.exp (z * gcost (permColMatch σ M) p.1 p.2) else 0)]
      congr 1; funext ⟨A, a⟩
      have heq_map : ((permColCostEquiv m σ).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ)) (A, a) =
          (fun r c' => A r (σ.symm c'), fun c' => a (σ.symm c')) := by
        apply Prod.ext
        · rfl
        · funext c'
          change Equiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ a c' = a (σ.symm c')
          have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (n + 1) => ℝ) σ a (σ.symm c')
          simpa using this
      rw [heq_map, isUniqueOpt_permColMatch, gcost_permColMatch]
  have hRHS_symm : ∑ d ∈ Finset.range (k + 2), (d : ℝ) * P_prob (k + 1) m (n + 1) d z h =
      ((n + 1 : ℕ) : ℝ) *
        ∫ p : Costs m (n + 1) × (Fin (n + 1) → ℝ),
          (if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M
           then Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2) else 0) ∂(confMeas m (n + 1) h) := by
    have hsum_d : ∑ d ∈ Finset.range (k + 2), (d : ℝ) * P_prob (k + 1) m (n + 1) d z h =
        ∑ M : GMatch (k + 1) m (n + 1), (ghostCount M : ℝ) * I M := by
      unfold P_prob
      have hrew : ∀ d ∈ Finset.range (k + 2),
          (d : ℝ) * ∑ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => ghostCount M = d), I M =
          ∑ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => ghostCount M = d),
            (ghostCount M : ℝ) * I M := fun d _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_biUnion]
      · congr 1; ext M
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨ghostCount M, Nat.lt_succ_of_le (ghostCount_le M), rfl⟩
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_filter.mpr fun M _ h1 h2 => hne (h1.symm.trans h2)
    have hsum_c : ∑ M : GMatch (k + 1) m (n + 1), (ghostCount M : ℝ) * I M =
        ((n + 1 : ℕ) : ℝ) *
          ∑ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter
            (fun M => M.toFun (Fin.last n) = some none), I M := by
      have h1 : ∑ M : GMatch (k + 1) m (n + 1), (ghostCount M : ℝ) * I M =
          ∑ c : Fin (n + 1),
            ∑ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => M.toFun c = some none), I M := by
        have h2 : ∀ c : Fin (n + 1),
            ∑ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => M.toFun c = some none), I M =
            ∑ M : GMatch (k + 1) m (n + 1), if M.toFun c = some none then I M else 0 := fun c =>
          Finset.sum_filter _ _
        simp_rw [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      rw [h1]
      simp_rw [hcol_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_d, hsum_c]
    congr 1
    dsimp only [I]
    rw [← integral_finsetSum _ (fun M _ => integrable_uniqueOpt_exp hz hh M)]
    refine integral_congr_ae ?_
    filter_upwards [confMeas_ae_no_ties (k + 1) m (n + 1) hh] with p hnt
    by_cases hex : ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M
    · obtain ⟨M₀, hM₀_last, hM₀_opt⟩ := hex
      have hM₀_mem : M₀ ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter
          (fun M => M.toFun (Fin.last n) = some none) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₀_last⟩
      rw [if_pos ⟨M₀, hM₀_last, hM₀_opt⟩, Finset.sum_eq_single M₀]
      · rw [if_pos hM₀_opt]
        have hcost_eq : gcost M₀ p.1 p.2 = gMinCost (k + 1) hkn1 p.1 p.2 := by
          apply le_antisymm
          · obtain ⟨M₁, hM₁⟩ := exists_gMatch_eq_gMinCost hkn1 p.1 p.2
            rw [← hM₁]
            by_cases heq : M₁ = M₀
            · rw [heq]
            · exact (hM₀_opt M₁ heq).le
          · exact gMinCost_le hkn1 p.1 p.2 M₀
        rw [hcost_eq]
      · intro M' _ hne
        have hnot : ¬ IsUniqueOpt p.1 p.2 M' := fun h' => hne (isUniqueOpt_unique h' hM₀_opt)
        rw [if_neg hnot]
      · intro hnot; exact absurd hM₀_mem hnot
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun M hM => ?_
      have hnot : ¬ IsUniqueOpt p.1 p.2 M := fun hopt => hex ⟨M, (Finset.mem_filter.mp hM).2, hopt⟩
      rw [if_neg hnot]
  -- Step 2: Reduce goal to the `(confMeas m n h).prod ((expMeas h).prod (vecMeas m 1))` identity!
  rw [sum_P_prob_eq_integral hkn1 hz hh, sum_P_prob_eq_integral hkn hz hh, hRHS_symm]
  have hn1_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hfactor : z / (((n + 1 : ℕ) : ℝ) * h) * (((n + 1 : ℕ) : ℝ) *
      ∫ p : Costs m (n + 1) × (Fin (n + 1) → ℝ),
        (if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M
         then Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2) else 0) ∂(confMeas m (n + 1) h)) =
      (z / h) * ∫ p : Costs m (n + 1) × (Fin (n + 1) → ℝ),
        (if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M
         then Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2) else 0) ∂(confMeas m (n + 1) h) := by
    field_simp [hn1_ne, hh.ne']
  rw [hfactor]
  -- Transport both integrals along `e_all := splitLastColConfEquiv m n`!
  let e_all := splitLastColConfEquiv m n
  have hmp_all := measurePreserving_splitLastColConf m n hh
  let F1 : (Costs m n × (Fin n → ℝ)) × (ℝ × (Fin m → ℝ)) → ℝ := fun q =>
    Real.exp (z * gMinCost (k + 1) hkn1 (e_all.symm q).1 (e_all.symm q).2)
  let F2 : (Costs m n × (Fin n → ℝ)) × (ℝ × (Fin m → ℝ)) → ℝ := fun q =>
    if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧
        IsUniqueOpt (e_all.symm q).1 (e_all.symm q).2 M
    then Real.exp (z * gMinCost (k + 1) hkn1 (e_all.symm q).1 (e_all.symm q).2)
    else 0
  have hmeas_gMin : Measurable (fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) => gMinCost (k + 1) hkn1 p.1 p.2) := by
    unfold gMinCost
    have hfin : ∀ (S : Finset (GMatch (k + 1) m (n + 1))) (hne : S.Nonempty),
        Measurable (fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) => S.inf' hne (fun M => gcost M p.1 p.2)) := by
      intro S
      induction S using Finset.induction with
      | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
      | insert M S hM ih =>
        intro _
        by_cases hS : S.Nonempty
        · have hrew : (fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) =>
              (insert M S).inf' (Finset.insert_nonempty M S) (fun M' => gcost M' p.1 p.2)) =
              fun p => min (gcost M p.1 p.2) (S.inf' hS (fun M' => gcost M' p.1 p.2)) := by
            funext p; exact Finset.inf'_insert hS _
          rw [hrew]; exact (measurable_gcost M).min (ih hS)
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          subst hSe
          simpa using measurable_gcost M
    exact hfin _ _
  have hF1_int : Integrable F1 ((confMeas m n h).prod ((expMeas h).prod (vecMeas m 1))) := by
    refine (hmp_all.integrable_comp_emb e_all.measurableEmbedding).mp ?_
    have hrew : F1 ∘ e_all = fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) =>
        Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2) := by
      funext p; simp [F1]
    rw [hrew]
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_gMin)).aestronglyMeasurable 1 ?_
    filter_upwards [confMeas_ae_pos m (n + 1) hh] with p ⟨hA, ha⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨M₀, hM₀⟩ := exists_gMatch_eq_gMinCost hkn1 p.1 p.2
    rw [← hM₀]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz
      (gcost_nonneg_of_nonneg M₀ (fun r c => (hA r c).le) (fun c => (ha c).le)))
  have hF2_int : Integrable F2 ((confMeas m n h).prod ((expMeas h).prod (vecMeas m 1))) := by
    refine (hmp_all.integrable_comp_emb e_all.measurableEmbedding).mp ?_
    have hrew : F2 ∘ e_all = fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) =>
        if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M
        then Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2) else 0 := by
      funext p; simp [F2]
    rw [hrew]
    have hm_ex : MeasurableSet {p : Costs m (n + 1) × (Fin (n + 1) → ℝ) |
        ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M} := by
      have : {p : Costs m (n + 1) × (Fin (n + 1) → ℝ) |
          ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M} =
          ⋃ M ∈ (Finset.univ : Finset (GMatch (k + 1) m (n + 1))).filter (fun M => M.toFun (Fin.last n) = some none),
            {p | IsUniqueOpt p.1 p.2 M} := by ext p; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun M _ => measurableSet_isUniqueOpt M
    refine Integrable.of_bound
      (Measurable.ite hm_ex (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_gMin))
        measurable_const).aestronglyMeasurable 1 ?_
    filter_upwards [confMeas_ae_pos m (n + 1) hh] with p ⟨hA, ha⟩
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      obtain ⟨M₀, hM₀⟩ := exists_gMatch_eq_gMinCost hkn1 p.1 p.2
      rw [← hM₀]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz
        (gcost_nonneg_of_nonneg M₀ (fun r c => (hA r c).le) (fun c => (ha c).le)))
    · simp
  have hLHS1 : ∫ p : Costs m (n + 1) × (Fin (n + 1) → ℝ), Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2)
        ∂(confMeas m (n + 1) h) =
      ∫ q : Costs m n × (Fin n → ℝ), (∫ gv : ℝ × (Fin m → ℝ), F1 (q, gv) ∂((expMeas h).prod (vecMeas m 1)))
        ∂(confMeas m n h) := by
    have hrew : (fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) => Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2)) =
        fun p => F1 (e_all p) := by funext p; simp [F1]
    rw [hrew, hmp_all.integral_comp' (g := F1), integral_prod _ hF1_int]
  have hRHS1 : ∫ p : Costs m (n + 1) × (Fin (n + 1) → ℝ),
        (if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M
         then Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2) else 0) ∂(confMeas m (n + 1) h) =
      ∫ q : Costs m n × (Fin n → ℝ), (∫ gv : ℝ × (Fin m → ℝ), F2 (q, gv) ∂((expMeas h).prod (vecMeas m 1)))
        ∂(confMeas m n h) := by
    have hrew : (fun p : Costs m (n + 1) × (Fin (n + 1) → ℝ) =>
        if ∃ M : GMatch (k + 1) m (n + 1), M.toFun (Fin.last n) = some none ∧ IsUniqueOpt p.1 p.2 M
        then Real.exp (z * gMinCost (k + 1) hkn1 p.1 p.2) else 0) =
        fun p => F2 (e_all p) := by funext p; simp [F2]
    rw [hrew, hmp_all.integral_comp' (g := F2), integral_prod _ hF2_int]
  have hF0_int : Integrable (fun q : Costs m n × (Fin n → ℝ) => Real.exp (z * gMinCost k hkn q.1 q.2))
      (confMeas m n h) := by
    have hmeas0 : Measurable (fun q : Costs m n × (Fin n → ℝ) => gMinCost k hkn q.1 q.2) := by
      unfold gMinCost
      have hfin : ∀ (S : Finset (GMatch k m n)) (hne : S.Nonempty),
          Measurable (fun q : Costs m n × (Fin n → ℝ) => S.inf' hne (fun M => gcost M q.1 q.2)) := by
        intro S
        induction S using Finset.induction with
        | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
        | insert M S hM ih =>
          intro _
          by_cases hS : S.Nonempty
          · have hrew : (fun q : Costs m n × (Fin n → ℝ) =>
                (insert M S).inf' (Finset.insert_nonempty M S) (fun M' => gcost M' q.1 q.2)) =
                fun q => min (gcost M q.1 q.2) (S.inf' hS (fun M' => gcost M' q.1 q.2)) := by
              funext q; exact Finset.inf'_insert hS _
            rw [hrew]; exact (measurable_gcost M).min (ih hS)
          · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
            subst hSe; simpa using measurable_gcost M
      exact hfin _ _
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas0)).aestronglyMeasurable 1 ?_
    filter_upwards [confMeas_ae_pos m n hh] with q ⟨hA, ha⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨M₀, hM₀⟩ := exists_gMatch_eq_gMinCost hkn q.1 q.2
    rw [← hM₀]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz
      (gcost_nonneg_of_nonneg M₀ (fun r c => (hA r c).le) (fun c => (ha c).le)))
  rw [hLHS1, hRHS1, ← integral_sub hF1_int.integral_prod_left hF0_int, ← integral_const_mul]
  -- Step 3: Apply the pointwise inner cone identity `P_prob_col_step_inner` for a.e. `(A', a')`!
  refine integral_congr_ae ?_
  filter_upwards [confMeas_ae_pos m n hh, confMeas_ae_no_ties k m n hh] with ⟨A', a'⟩ ⟨hA'pos, ha'pos⟩ hnt'
  exact P_prob_col_step_inner hkn hz hh A' a' hA'pos ha'pos hnt' hmeas_gMin

/- ### Section 6a: Rescaling, `h → 0+` limits, and proof of recursion `(41)` for real `z ≤ 0` -/

/-- Rescaling `x ↦ x / h` pushes `expMeas 1` forward to `expMeas h` for `h > 0`. -/
private def expScaleEquiv {h : ℝ} (hh : 0 < h) : ℝ ≃ᵐ ℝ where
  toFun x := x / h
  invFun y := h * y
  left_inv x := by field_simp [hh.ne']
  right_inv y := by field_simp [hh.ne']
  measurable_toFun := measurable_id.div_const h
  measurable_invFun := measurable_const.mul measurable_id

private lemma measurePreserving_expScale {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (expScaleEquiv hh) (expMeas 1) (expMeas h) := by
  refine ⟨(expScaleEquiv hh).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (expScaleEquiv hh).measurable hs]
  simp only [expMeas, withDensity_apply _ ((expScaleEquiv hh).measurable hs), withDensity_apply _ hs]
  rw [← lintegral_indicator ((expScaleEquiv hh).measurable hs), ← lintegral_indicator hs]
  have h1 : ∫⁻ y : ℝ, s.indicator (expDensity h) y =
      ENNReal.ofReal h⁻¹ * ∫⁻ x : ℝ, s.indicator (expDensity h) (x / h) := by
    have hmap : Measure.map (fun x : ℝ => h⁻¹ * x) volume = ENNReal.ofReal h • volume := by
      simpa [inv_inv, abs_of_pos hh] using Real.map_volume_mul_left (inv_ne_zero hh.ne')
    have hlint : ∫⁻ y : ℝ, s.indicator (expDensity h) y ∂(Measure.map (fun x : ℝ => h⁻¹ * x) volume) =
        ∫⁻ x : ℝ, s.indicator (expDensity h) (h⁻¹ * x) ∂volume :=
      lintegral_map ((measurable_expDensity h).indicator hs) (measurable_const.mul measurable_id)
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at hlint
    have hmul := congrArg (fun t => ENNReal.ofReal h⁻¹ * t) hlint
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),
      inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul] at hmul
    simpa [div_eq_inv_mul] using hmul
  have hmeas_ind : Measurable (fun x : ℝ => s.indicator (expDensity h) (x / h)) :=
    ((measurable_expDensity h).indicator hs).comp (measurable_id.div measurable_const)
  rw [h1, ← lintegral_const_mul _ hmeas_ind]
  refine lintegral_congr fun x => ?_
  by_cases hx : x / h ∈ s
  · have hx' : x ∈ (expScaleEquiv hh) ⁻¹' s := hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', expDensity]
    by_cases h0 : 0 ≤ x
    · have h0' : 0 ≤ x / h := div_nonneg h0 hh.le
      simp only [h0, h0', ↓reduceIte, one_mul, neg_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
      congr 1; field_simp [hh.ne']
    · have h0' : ¬ (0 ≤ x / h) := fun h' => h0 (by
        have := mul_nonneg h' hh.le
        rwa [div_mul_cancel₀ _ hh.ne'] at this)
      simp [h0, h0']
  · have hx' : x ∉ (expScaleEquiv hh) ⁻¹' s := hx
    simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

/-- Rescaling `(u : Fin n → ℝ) ↦ fun c => u c / h` pushes `vecMeas n 1` forward to `vecMeas n h`. -/
private def vecScaleEquiv (n : ℕ) {h : ℝ} (hh : 0 < h) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun u c := u c / h
  invFun a c := h * a c
  left_inv u := by funext c; field_simp [hh.ne']
  right_inv a := by funext c; field_simp [hh.ne']
  measurable_toFun := measurable_pi_lambda _ fun c => by
    change Measurable fun u : Fin n → ℝ => u c / h
    exact (measurable_pi_apply c).div measurable_const
  measurable_invFun := measurable_pi_lambda _ fun c => by
    change Measurable fun a : Fin n → ℝ => h * a c
    exact measurable_const.mul (measurable_pi_apply c)

private lemma measurePreserving_vecScale : ∀ (n : ℕ) {h : ℝ} (hh : 0 < h),
    MeasurePreserving (vecScaleEquiv n hh) (vecMeas n 1) (vecMeas n h) := by
  intro n
  induction n with
  | zero =>
    intro h hh
    have : IsProbabilityMeasure (vecMeas 0 1) := vecMeas_isProbability 0 one_pos
    have : IsProbabilityMeasure (vecMeas 0 h) := vecMeas_isProbability 0 hh
    refine ⟨(vecScaleEquiv 0 hh).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (vecScaleEquiv 0 hh).measurable hs]
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y => by
        have : y = x := funext fun c => Fin.elim0 c
        rw [this]; exact hx
      rw [hs_univ, Set.preimage_univ, measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty, measure_empty, measure_empty]
  | succ n ih =>
    intro h hh
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (expMeas h) := expMeas_isProbability hh
    have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
    have : IsProbabilityMeasure (vecMeas n h) := vecMeas_isProbability n hh
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have h1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeas 1) (Fin.last n)
    have h2 := (measurePreserving_expScale hh).prod (ih hh)
    have h3 := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeas h) (Fin.last n)).symm
    have hcomp := h3.comp (h2.comp h1)
    have hfun : (e.symm ∘ Prod.map (expScaleEquiv hh) (vecScaleEquiv n hh) ∘ e) = vecScaleEquiv (n + 1) hh := by
      funext u
      simp only [Function.comp_apply]
      apply e.injective; rw [e.apply_symm_apply]
      apply Prod.ext
      · change (e u).1 / h = (e (vecScaleEquiv (n + 1) hh u)).1
        simp [e, MeasurableEquiv.piFinSuccAbove, vecScaleEquiv]
      · funext c
        change (e u).2 c / h = (e (vecScaleEquiv (n + 1) hh u)).2 c
        simp [e, MeasurableEquiv.piFinSuccAbove, vecScaleEquiv, Fin.init]
    rwa [hfun] at hcomp

/-- Correspondence between ordinary matchings `(row : Fin k ↪ Fin m, col : Fin k ↪ Fin n)` and
ghost-free `GMatch k m n` (`ghostCount M = 0`), yielding `minCost k A = inf_{ghostCount M = 0} gcost M A a`. -/
private lemma minCost_eq_inf_ghostZero {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (A : Costs m n) (a : Fin n → ℝ) :
    let S0 : Finset (GMatch k m n) := Finset.univ.filter fun M => ghostCount M = 0
    ∃ hne : S0.Nonempty, minCost k A = S0.inf' hne (fun M => gcost M A a) := by
  intro S0
  -- Build a ghost-free matching from `(row : Fin k ↪ Fin m, col : Fin k ↪ Fin n)`!
  have hbuild : ∀ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
      ∃ M ∈ S0, gcost M A a = ∑ i : Fin k, A (row i) (col i) := by
    intro row col
    let toF : Fin n → Option (Option (Fin m)) := fun c =>
      if h : ∃ i : Fin k, col i = c then some (some (row h.choose)) else none
    have hM : ∃ M : GMatch k m n, M.toFun = toF := by
      refine ⟨{
        toFun := toF
        card_eq := by
          have hbij : (Finset.univ.filter fun c : Fin n => (toF c).isSome).card = k := by
            symm
            calc k = (Finset.univ : Finset (Fin k)).card := by simp
              _ = (Finset.univ.filter fun c : Fin n => (toF c).isSome).card := by
                refine Finset.card_bij (fun i _ => col i) ?_ ?_ ?_
                · intro i _
                  have hex : ∃ i' : Fin k, col i' = col i := ⟨i, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [toF]⟩
                · intro i₁ _ i₂ _ h; exact col.injective h
                · intro c hc
                  have hsome : (toF c).isSome := (Finset.mem_filter.mp hc).2
                  have hex : ∃ i : Fin k, col i = c := by
                    by_contra hno; simp [toF, hno] at hsome
                  exact ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩
          exact hbij
        row_inj := by
          intro c₁ c₂ r h1 h2
          dsimp only [toF] at h1 h2
          split_ifs at h1 with hex1
          split_ifs at h2 with hex2
          have hr1 : row hex1.choose = r := Option.some.inj (Option.some.inj h1)
          have hr2 : row hex2.choose = r := Option.some.inj (Option.some.inj h2)
          have hi : hex1.choose = hex2.choose := row.injective (hr1.trans hr2.symm)
          rw [← hex1.choose_spec, ← hex2.choose_spec, hi] }, rfl⟩
    obtain ⟨M, hM_eq⟩ := hM
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · unfold ghostCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      rw [hM_eq]; dsimp only [toF]; split_ifs <;> simp
    · unfold gcost
      have hsupp : (∑ c : Fin n, match M.toFun c with | none => 0 | some none => a c | some (some r) => A r c) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin n => ∃ i : Fin k, col i = c),
            match M.toFun c with | none => 0 | some none => a c | some (some r) => A r c := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
        have hno : ¬ ∃ i : Fin k, col i = c := by simpa using hc
        rw [hM_eq]; simp [toF, hno]
      rw [hsupp]
      symm
      refine Finset.sum_bij (fun i _ => col i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
      · intro i₁ _ i₂ _ h; exact col.injective h
      · intro c hc
        have hex : ∃ i : Fin k, col i = c := (Finset.mem_filter.mp hc).2
        exact ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩
      · intro i _
        rw [hM_eq]
        have hex : ∃ j : Fin k, col j = col i := ⟨i, rfl⟩
        simp only [toF, hex, ↓reduceDIte]
        have hj : hex.choose = i := col.injective hex.choose_spec
        rw [hj]
  -- Conversely, every `M ∈ S0` yields `(row : Fin k ↪ Fin m, col : Fin k ↪ Fin n)` with the same cost!
  have hdeconstruct : ∀ M ∈ S0, ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
      gcost M A a = ∑ i : Fin k, A (row i) (col i) := by
    intro M hM
    have hgd : ghostCount M = 0 := (Finset.mem_filter.mp hM).2
    have hno_ghost : ∀ c : Fin n, M.toFun c ≠ some none := by
      intro c hc
      have hmem : c ∈ Finset.univ.filter (fun c' : Fin n => M.toFun c' = some none) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hpos : 0 < ghostCount M := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    let Cset : Finset (Fin n) := Finset.univ.filter fun c => (M.toFun c).isSome
    have hCcard : Cset.card = k := M.card_eq
    have hCe : Fintype.card {c : Fin n // c ∈ Cset} = k := by rw [Fintype.card_coe]; exact hCcard
    let eC : Fin k ≃ {c : Fin n // c ∈ Cset} := (Fintype.equivFinOfCardEq hCe).symm
    let col : Fin k ↪ Fin n := ⟨fun i => (eC i).1, fun i₁ i₂ h => eC.injective (Subtype.ext h)⟩
    have hex_row : ∀ i : Fin k, ∃ r : Fin m, M.toFun (col i) = some (some r) := by
      intro i
      have hsome : (M.toFun (col i)).isSome := (Finset.mem_filter.mp (eC i).2).2
      cases hm : M.toFun (col i) with
      | none => simp [hm] at hsome
      | some x =>
        cases x with
        | none => exact absurd hm (hno_ghost (col i))
        | some r => exact ⟨r, rfl⟩
    let row : Fin k ↪ Fin m :=
      ⟨fun i => (hex_row i).choose, fun i₁ i₂ h => by
        dsimp only at h
        have h1 := (hex_row i₁).choose_spec
        have h2 := (hex_row i₂).choose_spec
        rw [h] at h1
        exact col.injective (M.row_inj (col i₁) (col i₂) _ h1 h2)⟩
    refine ⟨row, col, ?_⟩
    unfold gcost
    have hsupp : (∑ c : Fin n, match M.toFun c with | none => 0 | some none => a c | some (some r) => A r c) =
        ∑ c ∈ Cset, match M.toFun c with | none => 0 | some none => a c | some (some r) => A r c := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
      have hnone : M.toFun c = none := Option.not_isSome_iff_eq_none.mp (by simpa [Cset] using hc)
      simp [hnone]
    rw [hsupp]
    symm
    refine Finset.sum_bij (fun i _ => col i) ?_ ?_ ?_ ?_
    · intro i _; exact (eC i).2
    · intro i₁ _ i₂ _ h; exact col.injective h
    · intro c hc
      refine ⟨eC.symm ⟨c, hc⟩, Finset.mem_univ _, ?_⟩
      change (eC (eC.symm ⟨c, hc⟩)).1 = c
      simp only [Equiv.apply_symm_apply]
    · intro i _
      have hsp := (hex_row i).choose_spec
      rw [hsp]; rfl
  -- Existence of an ordinary embedding since `k ≤ m` and `k ≤ n`!
  let row0 : Fin k ↪ Fin m := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let col0 : Fin k ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  obtain ⟨M0, hM0, _⟩ := hbuild row0 col0
  have hne0 : S0.Nonempty := ⟨M0, hM0⟩
  refine ⟨hne0, ?_⟩
  unfold minCost
  have hS_ne : {v : ℝ | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n), v = ∑ i, A (row i) (col i)}.Nonempty :=
    ⟨∑ i, A (row0 i) (col0 i), row0, col0, rfl⟩
  have hS_bdd : BddBelow {v : ℝ | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n), v = ∑ i, A (row i) (col i)} := by
    refine ⟨S0.inf' hne0 (fun M => gcost M A a), ?_⟩
    rintro v ⟨row, col, rfl⟩
    obtain ⟨M, hM, hMeq⟩ := hbuild row col
    rw [← hMeq]; exact Finset.inf'_le _ hM
  apply le_antisymm
  · obtain ⟨M, hM, hMeq⟩ := Finset.exists_mem_eq_inf' hne0 (fun M => gcost M A a)
    obtain ⟨row, col, hrc⟩ := hdeconstruct M hM
    rw [hMeq, hrc]
    exact csInf_le hS_bdd ⟨row, col, rfl⟩
  · refine le_csInf hS_ne ?_
    rintro v ⟨row, col, rfl⟩
    obtain ⟨M, hM, hMeq⟩ := hbuild row col
    rw [← hMeq]; exact Finset.inf'_le _ hM

private lemma minCost_nonneg {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) {A : Costs m n}
    (hA : ∀ r c, 0 ≤ A r c) : 0 ≤ minCost k A := by
  obtain ⟨hne, heq⟩ := minCost_eq_inf_ghostZero hkm hkn A (fun _ => 0)
  rw [heq]
  refine Finset.le_inf' hne _ fun M _ => gcost_nonneg_of_nonneg M hA (fun _ => le_refl 0)

private lemma measurable_minCost {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    Measurable (fun A : Costs m n => minCost k A) := by
  let S0 : Finset (GMatch k m n) := Finset.univ.filter fun M => ghostCount M = 0
  obtain ⟨hne, _⟩ := minCost_eq_inf_ghostZero hkm hkn (fun _ _ => 0) (fun _ => 0)
  have hrew : (fun A : Costs m n => minCost k A) =
      fun A => S0.inf' hne (fun M => gcost M A (fun _ => 0)) := by
    funext A
    obtain ⟨hne', heq⟩ := minCost_eq_inf_ghostZero hkm hkn A (fun _ => 0)
    exact heq
  rw [hrew]
  have hfin : ∀ (S : Finset (GMatch k m n)) (hne' : S.Nonempty),
      Measurable (fun A : Costs m n => S.inf' hne' (fun M => gcost M A (fun _ => 0))) := by
    intro S
    induction S using Finset.induction with
    | empty => intro hne'; exact absurd hne' Finset.not_nonempty_empty
    | insert M S hM ih =>
      intro _
      by_cases hS : S.Nonempty
      · have h1 : (fun A : Costs m n => (insert M S).inf' (Finset.insert_nonempty M S) (fun M' => gcost M' A (fun _ => 0))) =
            fun A => min (gcost M A (fun _ => 0)) (S.inf' hS (fun M' => gcost M' A (fun _ => 0))) := by
          funext A; exact Finset.inf'_insert hS _
        rw [h1]
        exact ((measurable_gcost M).comp (measurable_id.prodMk measurable_const)).min (ih hS)
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst hSe
        exact (measurable_gcost M).comp (measurable_id.prodMk measurable_const)
  exact hfin S0 hne

/-- **Limit 1 (`h → 0+`)**: `∑_{d ≤ k} P_prob k m n d z h → ∫ A, Real.exp (z * minCost k A) ∂(costMeas m n)`. -/
private lemma sum_P_prob_tendsto_zero {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) {z : ℝ} (hz : z ≤ 0) :
    Filter.Tendsto (fun h : ℝ => ∑ d ∈ Finset.range (k + 1), P_prob k m n d z h)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ A : Costs m n, Real.exp (z * minCost k A) ∂(costMeas m n))) := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
  have : IsProbabilityMeasure (confMeas m n 1) := confMeas_isProbability m n one_pos
  -- Rewrite `∑ P_prob` for `h > 0` as an integral on fixed `confMeas m n 1`!
  let F : ℝ → Costs m n × (Fin n → ℝ) → ℝ := fun h p =>
    Real.exp (z * gMinCost k hkn p.1 (fun c => p.2 c / h))
  let Flim : Costs m n × (Fin n → ℝ) → ℝ := fun p => Real.exp (z * minCost k p.1)
  have heq_on : ∀ h ∈ Set.Ioi (0 : ℝ),
      (∑ d ∈ Finset.range (k + 1), P_prob k m n d z h) = ∫ p, F h p ∂(confMeas m n 1) := by
    intro h hh
    rw [sum_P_prob_eq_integral hkn hz hh]
    have hmp : MeasurePreserving ((MeasurableEquiv.refl (Costs m n)).prodCongr (vecScaleEquiv n hh))
        (confMeas m n 1) (confMeas m n h) :=
      (MeasurePreserving.id (costMeas m n)).prod (measurePreserving_vecScale n hh)
    rw [← hmp.integral_comp' (g := fun p : Costs m n × (Fin n → ℝ) => Real.exp (z * gMinCost k hkn p.1 p.2))]
    refine integral_congr_ae (ae_of_all _ fun ⟨A, u⟩ => rfl)
  have hlim_eq : ∫ p : Costs m n × (Fin n → ℝ), Flim p ∂(confMeas m n 1) =
      ∫ A : Costs m n, Real.exp (z * minCost k A) ∂(costMeas m n) := by
    have hint : Integrable Flim (confMeas m n 1) := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_minCost hkm hkn).comp measurable_fst))).aestronglyMeasurable
        1 ?_
      filter_upwards [confMeas_ae_pos m n one_pos] with p ⟨hA, _⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz (minCost_nonneg hkm hkn (fun r c => (hA r c).le)))
    unfold confMeas at hint ⊢
    rw [integral_prod _ hint]
    simp [Flim, integral_const]
  rw [← hlim_eq]
  refine Filter.Tendsto.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ioi (0 : ℝ), self_mem_nhdsWithin, fun h hh => (heq_on h hh).symm⟩) ?_
  have hmeas_gMin : Measurable (fun p : Costs m n × (Fin n → ℝ) => gMinCost k hkn p.1 p.2) := by
    unfold gMinCost
    have hfin : ∀ (S : Finset (GMatch k m n)) (hne : S.Nonempty),
        Measurable (fun p : Costs m n × (Fin n → ℝ) => S.inf' hne (fun M => gcost M p.1 p.2)) := by
      intro S
      induction S using Finset.induction with
      | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
      | insert M S hM ih =>
        intro _
        by_cases hS : S.Nonempty
        · have h1 : (fun p : Costs m n × (Fin n → ℝ) =>
              (insert M S).inf' (Finset.insert_nonempty M S) (fun M' => gcost M' p.1 p.2)) =
              fun p => min (gcost M p.1 p.2) (S.inf' hS (fun M' => gcost M' p.1 p.2)) := by
            funext p; exact Finset.inf'_insert hS _
          rw [h1]; exact (measurable_gcost M).min (ih hS)
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          subst hSe; simpa using measurable_gcost M
    exact hfin _ _
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) => ?_
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul
      (hmeas_gMin.comp (measurable_fst.prodMk ((vecScaleEquiv n hh).measurable.comp measurable_snd))))).aestronglyMeasurable
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) => ?_
    filter_upwards [confMeas_ae_pos m n one_pos] with p ⟨hA, hu⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨M₀, hM₀⟩ := exists_gMatch_eq_gMinCost hkn p.1 (fun c => p.2 c / h)
    rw [← hM₀]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz
      (gcost_nonneg_of_nonneg M₀ (fun r c => (hA r c).le) (fun c => div_nonneg (hu c).le hh.le)))
  · filter_upwards [confMeas_ae_pos m n one_pos] with ⟨A, u⟩ ⟨hA, hu⟩
    -- For every `(A, u)` with `A > 0, u > 0`, `F h (A, u) = Flim (A, u)` for all sufficiently small `h > 0`!
    refine tendsto_const_nhds.congr' ?_
    by_cases hn0 : n = 0
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun h _ => ?_
      obtain ⟨hne, heq⟩ := minCost_eq_inf_ghostZero hkm hkn A (fun c => u c / h)
      have hall0 : (Finset.univ : Finset (GMatch k m n)).filter (fun M => ghostCount M = 0) = Finset.univ := by
        ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        unfold ghostCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _; subst hn0; exact Fin.elim0 c
      dsimp only [F, Flim]
      rw [heq]; congr 2
      unfold gMinCost
      exact Finset.inf'_congr hne hall0 fun _ _ => rfl
    · have hne_c : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
      let umin : ℝ := Finset.univ.inf' hne_c u
      have humin_pos : 0 < umin := (Finset.lt_inf'_iff hne_c).mpr fun c _ => hu c
      have hmc_nn : 0 ≤ minCost k A := minCost_nonneg hkm hkn (fun r c => (hA r c).le)
      let δ : ℝ := umin / (minCost k A + 1)
      have hδ_pos : 0 < δ := div_pos humin_pos (by linarith)
      have hmem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT hδ_pos
      refine Filter.eventually_of_mem hmem fun h ⟨hh_pos, hh_lt⟩ => ?_
      dsimp only [F, Flim]
      congr 2
      obtain ⟨hne0, hmc_eq⟩ := minCost_eq_inf_ghostZero hkm hkn A (fun c => u c / h)
      rw [hmc_eq]
      apply le_antisymm
      · obtain ⟨M, hM_eq⟩ := exists_gMatch_eq_gMinCost hkn A (fun c => u c / h)
        rw [← hM_eq]
        by_cases hgd : ghostCount M = 0
        · exact Finset.inf'_le (f := fun M' => gcost M' A (fun c => u c / h))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hgd⟩)
        · have hpos_g : 0 < ghostCount M := Nat.pos_of_ne_zero hgd
          obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hpos_g
          have hc₀_eq : M.toFun c₀ = some none := (Finset.mem_filter.mp hc₀).2
          have hcost_ge : u c₀ / h ≤ gcost M A (fun c => u c / h) := by
            unfold gcost
            let term : Fin n → ℝ := fun c => match M.toFun c with
              | none => 0 | some none => u c / h | some (some r) => A r c
            have hterm : u c₀ / h = term c₀ := by simp [term, hc₀_eq]
            rw [hterm]
            refine Finset.single_le_sum (f := term) (fun c _ => ?_) (Finset.mem_univ c₀)
            dsimp only [term]
            cases M.toFun c with
            | none => exact le_refl 0
            | some x => cases x with | none => exact div_nonneg (hu c).le hh_pos.le | some r => exact (hA r c).le
          have humin_le : umin ≤ u c₀ := Finset.inf'_le _ (Finset.mem_univ c₀)
          have hdiv_gt : minCost k A < umin / h := by
            rw [lt_div_iff₀ hh_pos]
            have h1 : h * (minCost k A + 1) < umin := by
              have := mul_lt_mul_of_pos_right hh_lt (by linarith : 0 < minCost k A + 1)
              dsimp only [δ] at this
              rwa [div_mul_cancel₀ _ (by linarith : minCost k A + 1 ≠ 0)] at this
            linarith
          have hdiv_le : umin / h ≤ u c₀ / h := div_le_div_of_nonneg_right humin_le hh_pos.le
          rw [← hmc_eq]; linarith
      · obtain ⟨M, _, hM_eq⟩ := Finset.exists_mem_eq_inf' hne0 (fun M => gcost M A (fun c => u c / h))
        rw [hM_eq]; exact gMinCost_le hkn A (fun c => u c / h) M

/-- **Limit 2 (`h → 0+`)**: `P_prob k m n d z (h + 1) → P_prob k m n d z 1`. -/
private lemma P_prob_tendsto_one (k m n d : ℕ) {z : ℝ} (hz : z ≤ 0) :
    Filter.Tendsto (fun h : ℝ => P_prob k m n d z (h + 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (P_prob k m n d z 1)) := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
  have : IsProbabilityMeasure (confMeas m n 1) := confMeas_isProbability m n one_pos
  unfold P_prob
  refine tendsto_finsetSum _ fun M _ => ?_
  let F : ℝ → Costs m n × (Fin n → ℝ) → ℝ := fun h p =>
    if IsUniqueOpt p.1 (fun c => p.2 c / (h + 1)) M
    then Real.exp (z * gcost M p.1 (fun c => p.2 c / (h + 1))) else 0
  have heq_on : ∀ h ∈ Set.Ioi (0 : ℝ),
      (∫ p : Costs m n × (Fin n → ℝ),
        (if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0) ∂(confMeas m n (h + 1))) =
      ∫ p, F h p ∂(confMeas m n 1) := by
    intro h (hh : 0 < h)
    have hmp : MeasurePreserving ((MeasurableEquiv.refl (Costs m n)).prodCongr
        (vecScaleEquiv n (by linarith : 0 < h + 1)))
        (confMeas m n 1) (confMeas m n (h + 1)) :=
      (MeasurePreserving.id (costMeas m n)).prod (measurePreserving_vecScale n (by linarith : 0 < h + 1))
    rw [← hmp.integral_comp' (g := fun p : Costs m n × (Fin n → ℝ) =>
      if IsUniqueOpt p.1 p.2 M then Real.exp (z * gcost M p.1 p.2) else 0)]
    refine integral_congr_ae (ae_of_all _ fun ⟨A, u⟩ => rfl)
  refine Filter.Tendsto.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ioi (0 : ℝ), self_mem_nhdsWithin, fun h hh => (heq_on h hh).symm⟩) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) => ?_
    have hsc : Measurable (fun p : Costs m n × (Fin n → ℝ) => (p.1, fun c => p.2 c / (h + 1))) :=
      measurable_fst.prodMk (measurable_pi_lambda _ fun c =>
        ((measurable_pi_apply c).comp measurable_snd).div measurable_const)
    exact (Measurable.ite (hsc (measurableSet_isUniqueOpt M))
      (Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_gcost M).comp hsc)))
      measurable_const).aestronglyMeasurable
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) => ?_
    filter_upwards [confMeas_ae_pos m n one_pos] with p ⟨hA, hu⟩
    dsimp only [F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz
        (gcost_nonneg_of_nonneg M (fun r c => (hA r c).le) (fun c => div_nonneg (hu c).le (by linarith))))
    · simp
  · filter_upwards [confMeas_ae_no_ties k m n one_pos] with ⟨A, u⟩ hnt
    have hg_tend : ∀ M' : GMatch k m n,
        Filter.Tendsto (fun h : ℝ => gcost M' A (fun c => u c / (h + 1)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (gcost M' A u)) := fun M' => by
      unfold gcost
      refine tendsto_finsetSum Finset.univ fun c _ => ?_
      cases M'.toFun c with
      | none => exact tendsto_const_nhds
      | some x =>
        cases x with
        | none =>
          have hid : Filter.Tendsto (fun h : ℝ => h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          have h1 : Filter.Tendsto (fun h : ℝ => u c / (h + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (u c / (0 + 1))) :=
            tendsto_const_nhds.div (hid.add tendsto_const_nhds) (by norm_num)
          simpa using h1
        | some r => exact tendsto_const_nhds
    by_cases hopt : IsUniqueOpt A u M
    · rw [if_pos hopt]
      have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUniqueOpt A (fun c => u c / (h + 1)) M := by
        have hfin : ∀ M' ∈ (Finset.univ : Finset (GMatch k m n)).filter (· ≠ M),
            ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              gcost M A (fun c => u c / (h + 1)) < gcost M' A (fun c => u c / (h + 1)) := by
          intro M' hM'
          have hne : M' ≠ M := (Finset.mem_filter.mp hM').2
          exact (hg_tend M).eventually_lt (hg_tend M') (hopt M' hne)
        filter_upwards [(Filter.eventually_all_finset _).mpr hfin] with h hh M' hne
        exact hh M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      refine (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hg_tend M))).congr' ?_
      filter_upwards [hev] with h hh; simp [F, hh]
    · rw [if_neg hopt]
      have hex : ∃ M' : GMatch k m n, M' ≠ M ∧ gcost M' A u < gcost M A u := by
        by_contra hno; push Not at hno
        apply hopt; intro M' hne
        exact lt_of_le_of_ne (hno M' hne) (hnt M M' hne.symm)
      obtain ⟨M', hne, hlt⟩ := hex
      have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), ¬ IsUniqueOpt A (fun c => u c / (h + 1)) M := by
        filter_upwards [(hg_tend M').eventually_lt (hg_tend M) hlt] with h hh hopt_h
        linarith [hopt_h M' hne]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with h hh; simp [F, hh]

/-- Auxiliary `rFall` step identity: `((r + 1 - j) / (r + 1)) * rFall (r + 1) j = rFall r j`. -/
private lemma rFall_step_ratio (r j : ℕ) :
    (((r + 1 : ℝ) - (j : ℝ)) / ((r + 1 : ℕ) : ℝ)) * rFall (r + 1) j = rFall r j := by
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr1' : (r : ℝ) + 1 ≠ 0 := by positivity
  induction j with
  | zero => simp only [rFall, Nat.cast_zero, sub_zero, mul_one, Nat.cast_add, Nat.cast_one]; exact div_self hr1'
  | succ j ih =>
    simp only [rFall, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [← ih]; field_simp [hr1']; ring

/-- Master table `L_prob k m n z i j` (`0 ≤ j ≤ i ≤ k`) defined from `P_prob` and `minCost`. -/
private noncomputable def L_prob (k m n : ℕ) (z : ℝ) (i j : ℕ) : ℝ :=
  if j = i then
    ∫ A : Costs m (n - k + i), Real.exp (z * minCost i A) ∂(costMeas m (n - k + i))
  else
    (rFall m j / rFall (m - 1) j) * P_prob i (m - 1) (n - k + i) (i - j) z 1

/-- Iterated Lemma 1: for ALL `1 ≤ h ≤ m`, `0 ≤ j ≤ i ≤ k`:
`P_prob i (m - h) (n - k + i) (i - j) z h = ((h : ℝ)^(i - j) * rFall (m - h) j / rFall m j) * L_prob k m n z i j`. -/
private lemma P_prob_eq_rFall_L_prob {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (_hkn : k ≤ n)
    {z : ℝ} (hz : z ≤ 0) {i j : ℕ} (hi : i ≤ k) (hji : j ≤ i) :
    ∀ h : ℕ, 1 ≤ h → h ≤ m →
      P_prob i (m - h) (n - k + i) (i - j) z (h : ℝ) =
        (((h : ℝ) ^ (i - j) * rFall (m - h) j) / rFall m j) * L_prob k m n z i j := by
  have hm_pos : 1 ≤ m := le_trans hk hkm
  have hrf_m : 0 < rFall m j := rFall_pos (by omega)
  have hbase : P_prob i (m - 1) (n - k + i) (i - j) z 1 =
      (rFall (m - 1) j / rFall m j) * L_prob k m n z i j := by
    by_cases hjeq : j = i
    · subst j
      simp only [Nat.sub_self, L_prob, ↓reduceIte]
      -- From Lemma 1 at `(i, m - 1, n - k + i, 0, z, t)` as `t → 0+`!
      have hstep : ∀ t : ℝ, 0 < t →
          (((m : ℝ) - (i : ℝ)) / (m : ℝ)) * P_prob i m (n - k + i) 0 z t =
            P_prob i (m - 1) (n - k + i) 0 z (t + 1) := by
        intro t ht
        have h1 := P_prob_row_step (k := i) (m := m - 1) (n := n - k + i) (d := 0) (Nat.zero_le i) hz ht
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
        simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, hm1, hm1R] at h1
        exact h1
      -- For `d ≥ 1`, `P_prob i m (n - k + i) d z t → 0` as `t → 0+`!
      have hPd_zero : ∀ d : ℕ, 1 ≤ d → d ≤ i →
          Filter.Tendsto (fun t : ℝ => P_prob i m (n - k + i) d z t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        intro d hd hdi
        have hstep_d : ∀ t ∈ Set.Ioi (0 : ℝ),
            P_prob i m (n - k + i) d z t =
              ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) * (t / (t + 1)) ^ d *
                P_prob i (m - 1) (n - k + i) d z (t + 1) := by
          intro t (ht : 0 < t)
          have h1 := P_prob_row_step (k := i) (m := m - 1) (n := n - k + i) (d := d) hdi hz ht
          have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
          have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
          simp only [hm1, hm1R] at h1
          have hden_pos : 0 < (m : ℝ) - (i : ℝ) + (d : ℝ) := by
            have : (i : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
            have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
            linarith
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmul := congrArg (fun x => ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) * x) h1
          have hcancel : (m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ)) *
              (((m : ℝ) - (i : ℝ) + (d : ℝ)) / (m : ℝ) * P_prob i m (n - k + i) d z t) =
              P_prob i m (n - k + i) d z t := by field_simp [hden_pos.ne', hm_ne]
          rw [hcancel] at hmul; rw [hmul]; ring
        have ht0 : Filter.Tendsto (fun t : ℝ =>
            ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) * (t / (t + 1)) ^ d *
              P_prob i (m - 1) (n - k + i) d z (t + 1))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have ht_div : Filter.Tendsto (fun t : ℝ => (t / (t + 1)) ^ d) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have h1 : Filter.Tendsto (fun t : ℝ => t / (t + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / (0 + 1))) :=
              (tendsto_id.mono_left nhdsWithin_le_nhds).div
                ((tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds) (by norm_num)
            simp only [zero_div] at h1
            simpa [zero_pow (by omega : d ≠ 0)] using h1.pow d
          simpa using (tendsto_const_nhds.mul ht_div).mul (P_prob_tendsto_one i (m - 1) (n - k + i) d hz)
        exact ht0.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Ioi (0 : ℝ), self_mem_nhdsWithin, fun t ht => (hstep_d t ht).symm⟩)
      -- Hence `P_prob i m (n - k + i) 0 z t → ∫ A, exp (z * minCost i A)`!
      have hP0_lim : Filter.Tendsto (fun t : ℝ => P_prob i m (n - k + i) 0 z t)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ A : Costs m (n - k + i), Real.exp (z * minCost i A) ∂(costMeas m (n - k + i)))) := by
        have hsplit : ∀ t : ℝ, P_prob i m (n - k + i) 0 z t =
            (∑ d ∈ Finset.range (i + 1), P_prob i m (n - k + i) d z t) -
            ∑ d ∈ Finset.Ico 1 (i + 1), P_prob i m (n - k + i) d z t := by
          intro t
          have h1 : Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1)) := by
            ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [h1, Finset.sum_insert (by simp)]
          ring
        simp_rw [hsplit]
        have hsum_tail : Filter.Tendsto (fun t : ℝ => ∑ d ∈ Finset.Ico 1 (i + 1), P_prob i m (n - k + i) d z t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using tendsto_finsetSum (Finset.Ico 1 (i + 1)) fun d hd =>
            hPd_zero d (Finset.mem_Ico.mp hd).1 (by have := (Finset.mem_Ico.mp hd).2; omega)
        have htot := sum_P_prob_tendsto_zero (k := i) (m := m) (n := n - k + i) (by omega) (by omega) hz
        simpa using htot.sub hsum_tail
      have hLHS_lim := tendsto_const_nhds (x := ((m : ℝ) - (i : ℝ)) / (m : ℝ)) |>.mul hP0_lim
      have hRHS_lim := P_prob_tendsto_one i (m - 1) (n - k + i) 0 hz
      have hRHS_eq : Filter.Tendsto (fun t : ℝ => (((m : ℝ) - (i : ℝ)) / (m : ℝ)) * P_prob i m (n - k + i) 0 z t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (P_prob i (m - 1) (n - k + i) 0 z 1)) :=
        hRHS_lim.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Ioi (0 : ℝ), self_mem_nhdsWithin, fun t ht => (hstep t ht).symm⟩)
      have heq_lim := tendsto_nhds_unique hRHS_eq hLHS_lim
      rw [heq_lim]
      congr 1
      have hratio := rFall_step_ratio (m - 1) i
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
      rw [hm1, hm1R] at hratio
      rw [← hratio]
      field_simp [hrf_m.ne']
    · simp only [L_prob, hjeq, ↓reduceIte]
      have hrf_m1 : 0 < rFall (m - 1) j := rFall_pos (by omega)
      field_simp [hrf_m.ne', hrf_m1.ne']
  -- Induct on `h` from `1` up to `m`!
  intro h hh1 hhm
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hh0 : h = 0
    · subst hh0; simpa only [zero_add, Nat.cast_one, one_pow, one_mul] using hbase
    · have hh_ge1 : 1 ≤ h := Nat.pos_of_ne_zero hh0
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_ge1
      have hstep := P_prob_row_step (k := i) (m := m - (h + 1)) (n := n - k + i) (d := i - j)
        (Nat.sub_le i j) hz hh_pos
      have hm_eq : m - (h + 1) + 1 = m - h := by omega
      have hcast1 : ((m - (h + 1) : ℕ) : ℝ) + 1 = ((m - h : ℕ) : ℝ) := by exact_mod_cast hm_eq
      have hcast2 : ((h : ℝ) + 1) = ((h + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hm_eq, hcast1, hcast2] at hstep
      rw [ih hh_ge1 (by omega)] at hstep
      have hsub_ij : ((m - h : ℕ) : ℝ) - (i : ℝ) + ((i - j : ℕ) : ℝ) = ((m - h : ℕ) : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub hji]; ring
      rw [hsub_ij] at hstep
      have hrf_step := rFall_step_ratio (m - (h + 1)) j
      rw [hm_eq, hcast1] at hrf_step
      have hLHS_simp : (((m - h : ℕ) : ℝ) - (j : ℝ)) / ((m - h : ℕ) : ℝ) *
          (((h : ℝ) ^ (i - j) * rFall (m - h) j) / rFall m j * L_prob k m n z i j) =
          (((h : ℝ) ^ (i - j) * rFall (m - (h + 1)) j) / rFall m j) * L_prob k m n z i j := by
        rw [← hrf_step]; ring
      rw [hLHS_simp] at hstep
      have hpow_ne : ((h : ℝ) / ((h + 1 : ℕ) : ℝ)) ^ (i - j) ≠ 0 :=
        pow_ne_zero _ (div_ne_zero hh_pos.ne' (by positivity))
      have hmul := congrArg (fun x => (((h + 1 : ℕ) : ℝ) / (h : ℝ)) ^ (i - j) * x) hstep
      have hcancel : (((h + 1 : ℕ) : ℝ) / (h : ℝ)) ^ (i - j) *
          (((h : ℝ) / ((h + 1 : ℕ) : ℝ)) ^ (i - j) * P_prob i (m - (h + 1)) (n - k + i) (i - j) z ((h + 1 : ℕ) : ℝ)) =
          P_prob i (m - (h + 1)) (n - k + i) (i - j) z ((h + 1 : ℕ) : ℝ) := by
        rw [← mul_assoc, ← mul_pow]
        have : ((h + 1 : ℕ) : ℝ) / (h : ℝ) * ((h : ℝ) / ((h + 1 : ℕ) : ℝ)) = 1 := by
          field_simp [hh_pos.ne', (by positivity : ((h + 1 : ℕ) : ℝ) ≠ 0)]
        rw [this, one_pow, one_mul]
      rw [hcancel] at hmul
      rw [← hmul]
      rw [div_pow]
      field_simp [hh_pos.ne', hrf_m.ne']

/-- **Main Real-Axis Theorem**: For `2 ≤ k ≤ m, n` and real `z ≤ 0` with `|z| < m * n / k`,
`(∫ A, Real.exp (z * minCost k A) ∂(costMeas m n) : ℂ) = Lrec k m n (z : ℂ) k k`! -/
private lemma integral_costMeas_eq_Lrec_of_nonpos {k m n : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℝ} (hz : z ≤ 0) (hz_norm : |z| < ((m : ℝ) * n) / k) :
    ((∫ A : Costs m n, Real.exp (z * minCost k A) ∂(costMeas m n) : ℝ) : ℂ) =
      Lrec k m n (z : ℂ) k k := by
  have hm_pos : 1 ≤ m := by omega
  -- Check that `L_prob k m n z` satisfies ALL equations of recursion `(41)`!
  have hrec_real : L_prob k m n z 0 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
        (((m - j : ℕ) : ℝ) * ((n - k + i : ℕ) : ℝ) - ((i - j : ℕ) : ℝ) * z) * L_prob k m n z i j =
          ((n - k + i : ℕ) : ℝ) * L_prob k m n z (i - 1) j +
            if j = 0 then 0
            else ((i - j + 1 : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) * z * L_prob k m n z i (j - 1) +
              ((m - j : ℕ) : ℝ) * ((n - k + i : ℕ) : ℝ) * L_prob k m n z (i - 1) (j - 1)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k →
        ((n - k + i : ℕ) : ℝ) * L_prob k m n z i i =
          z * L_prob k m n z i (i - 1) + ((n - k + i : ℕ) : ℝ) * L_prob k m n z (i - 1) (i - 1)) := by
    have h00 : L_prob k m n z 0 0 = 1 := by
      have : IsProbabilityMeasure (costMeas m (n - k + 0)) := costMeas_isProbability m (n - k + 0)
      simp only [L_prob, ↓reduceIte]
      have hmc0 : ∀ A : Costs m (n - k + 0), minCost 0 A = 0 := fun A => by
        unfold minCost
        have hset : {v : ℝ | ∃ (row : Fin 0 ↪ Fin m) (col : Fin 0 ↪ Fin (n - k + 0)),
            v = ∑ i : Fin 0, A (row i) (col i)} = {0} := by
          ext v; simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hv⟩ => hv, fun hv => ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, hv⟩⟩
        rw [hset, csInf_singleton]
      simp [hmc0]
    have hstep_i : ∀ i : ℕ, 1 ≤ i → i ≤ k →
        (∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℝ) * ((n - k + i : ℕ) : ℝ) - ((i - j : ℕ) : ℝ) * z) * L_prob k m n z i j =
            ((n - k + i : ℕ) : ℝ) * L_prob k m n z (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) * z * L_prob k m n z i (j - 1) +
                ((m - j : ℕ) : ℝ) * ((n - k + i : ℕ) : ℝ) * L_prob k m n z (i - 1) (j - 1)) ∧
        (((n - k + i : ℕ) : ℝ) * L_prob k m n z i i =
          z * L_prob k m n z i (i - 1) + ((n - k + i : ℕ) : ℝ) * L_prob k m n z (i - 1) (i - 1)) := by
      intro i hi hik
      let F : ℕ → ℝ := fun d => L_prob k m n z i (i - d)
      let E : ℕ → ℝ := fun d => L_prob k m n z (i - 1) (i - 1 - d)
      have heval : ∀ h : ℕ, h ≤ m →
          (∑ j ∈ Finset.range (i + 1),
            ((h : ℝ) ^ (i - j) * rFall (m - h) j / rFall m j) * F (i - j)) -
          (∑ j ∈ Finset.range i,
            ((h : ℝ) ^ (i - 1 - j) * rFall (m - h) j / rFall m j) * E (i - 1 - j)) =
          (z / ((n - k + i : ℕ) : ℝ)) * (∑ j ∈ Finset.range i,
            (((i - j : ℕ) : ℝ) * (h : ℝ) ^ (i - 1 - j) * rFall (m - h) j / rFall m j) * F (i - j)) := by
        intro h hhm
        by_cases hh0 : h = 0
        · -- Boundary `h = 0`: take `t → 0+` in Lemma 2 at `(i - 1, m, n - k + i - 1, z, t)`!
          subst hh0
          have h1 : (∑ j ∈ Finset.range (i + 1),
              ((0 : ℝ) ^ (i - j) * rFall (m - 0) j / rFall m j) * F (i - j)) = L_prob k m n z i i := by
            rw [Finset.sum_eq_single i]
            · have hrf : 0 < rFall m i := rFall_pos (by omega)
              simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, div_self hrf.ne', F]
            · intro j hj hne
              have hlt : j < i := by rw [Finset.mem_range] at hj; omega
              simp [zero_pow (by omega : i - j ≠ 0)]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          have h2 : (∑ j ∈ Finset.range i,
              ((0 : ℝ) ^ (i - 1 - j) * rFall (m - 0) j / rFall m j) * E (i - 1 - j)) =
              L_prob k m n z (i - 1) (i - 1) := by
            rw [Finset.sum_eq_single (i - 1)]
            · have hrf : 0 < rFall m (i - 1) := rFall_pos (by omega)
              simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, div_self hrf.ne', E]
            · intro j hj hne
              have hlt : j < i - 1 := by rw [Finset.mem_range] at hj; omega
              simp [zero_pow (by omega : i - 1 - j ≠ 0)]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          have h3 : (∑ j ∈ Finset.range i,
              (((i - j : ℕ) : ℝ) * (0 : ℝ) ^ (i - 1 - j) * rFall (m - 0) j / rFall m j) * F (i - j)) =
              L_prob k m n z i (i - 1) := by
            rw [Finset.sum_eq_single (i - 1)]
            · have hrf : 0 < rFall m (i - 1) := rFall_pos (by omega)
              have hsub1 : i - (i - 1) = 1 := by omega
              simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, hsub1, Nat.cast_one, one_mul,
                div_self hrf.ne', F]
            · intro j hj hne
              have hlt : j < i - 1 := by rw [Finset.mem_range] at hj; omega
              simp [zero_pow (by omega : i - 1 - j ≠ 0)]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rw [Nat.cast_zero, h1, h2, h3]
          -- Prove `L_prob i i - L_prob (i - 1) (i - 1) = (z / (n - k + i)) * L_prob i (i - 1)` via `t → 0+`!
          have hcol_t : ∀ t ∈ Set.Ioi (0 : ℝ),
              (∑ d ∈ Finset.range (i + 1), P_prob i m (n - k + i) d z t) -
              (∑ d ∈ Finset.range i, P_prob (i - 1) m (n - k + (i - 1)) d z t) =
              (z / ((n - k + i : ℕ) : ℝ)) * ∑ d ∈ Finset.Ico 1 (i + 1),
                (d : ℝ) * ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) *
                  (t ^ (d - 1) / (t + 1) ^ d) * P_prob i (m - 1) (n - k + i) d z (t + 1) := by
            intro t (ht : 0 < t)
            have hi' : i - 1 + 1 = i := Nat.sub_add_cancel hi
            have hn' : n - k + (i - 1) + 1 = n - k + i := by omega
            have h2' := P_prob_col_step (k := i - 1) (m := m) (n := n - k + (i - 1)) (by omega) hz ht
            have hi2 : i - 1 + 2 = i + 1 := by omega
            rw [hi', hi2, hn'] at h2'
            rw [h2']
            have hdrop0 : ∑ d ∈ Finset.range (i + 1), (d : ℝ) * P_prob i m (n - k + i) d z t =
                ∑ d ∈ Finset.Ico 1 (i + 1), (d : ℝ) * P_prob i m (n - k + i) d z t := by
              have hr : Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1)) := by
                ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
              rw [hr, Finset.sum_insert (by simp)]; simp
            rw [hdrop0, div_mul_eq_div_div, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
            have hdi : d ≤ i := by have := (Finset.mem_Ico.mp hd).2; omega
            have h1' := P_prob_row_step (k := i) (m := m - 1) (n := n - k + i) (d := d) hdi hz ht
            have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
            have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
            simp only [hm1, hm1R] at h1'
            have hden_pos : 0 < (m : ℝ) - (i : ℝ) + (d : ℝ) := by
              have : (i : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
              have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
              linarith
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hP_eq : P_prob i m (n - k + i) d z t =
                ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) * (t / (t + 1)) ^ d *
                  P_prob i (m - 1) (n - k + i) d z (t + 1) := by
              have hmul := congrArg (fun x => ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) * x) h1'
              have hcancel : (m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ)) *
                  (((m : ℝ) - (i : ℝ) + (d : ℝ)) / (m : ℝ) * P_prob i m (n - k + i) d z t) =
                  P_prob i m (n - k + i) d z t := by field_simp [hden_pos.ne', hm_ne]
              rw [hcancel] at hmul; rw [hmul]; ring
            rw [hP_eq, div_pow]
            have htpow : t ^ d / t = t ^ (d - 1) := by
              obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
              simp only [pow_succ, Nat.succ_sub_one]
              field_simp [ht.ne']
            calc (d : ℝ) * ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ)) * (t ^ d / (t + 1) ^ d) *
                    P_prob i (m - 1) (n - k + i) d z (t + 1)) / t
                = (d : ℝ) * ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) *
                    ((t ^ d / t) / (t + 1) ^ d) * P_prob i (m - 1) (n - k + i) d z (t + 1) := by ring
              _ = _ := by rw [htpow]
          have hLHS_lim : Filter.Tendsto (fun t : ℝ =>
              (∑ d ∈ Finset.range (i + 1), P_prob i m (n - k + i) d z t) -
              (∑ d ∈ Finset.range i, P_prob (i - 1) m (n - k + (i - 1)) d z t))
              (nhdsWithin 0 (Set.Ioi 0))
              (nhds (L_prob k m n z i i - L_prob k m n z (i - 1) (i - 1))) := by
            simp only [L_prob, ↓reduceIte]
            have hi' : i - 1 + 1 = i := Nat.sub_add_cancel hi
            have hlim1 := sum_P_prob_tendsto_zero (k := i) (m := m) (n := n - k + i) (by omega) (by omega) hz
            have hlim2 := sum_P_prob_tendsto_zero (k := i - 1) (m := m) (n := n - k + (i - 1)) (by omega) (by omega) hz
            rw [hi'] at hlim2
            exact hlim1.sub hlim2
          have hRHS_lim : Filter.Tendsto (fun t : ℝ =>
              (z / ((n - k + i : ℕ) : ℝ)) * ∑ d ∈ Finset.Ico 1 (i + 1),
                (d : ℝ) * ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) *
                  (t ^ (d - 1) / (t + 1) ^ d) * P_prob i (m - 1) (n - k + i) d z (t + 1))
              (nhdsWithin 0 (Set.Ioi 0))
              (nhds ((z / ((n - k + i : ℕ) : ℝ)) * L_prob k m n z i (i - 1))) := by
            refine tendsto_const_nhds.mul ?_
            have hsum_lim : Filter.Tendsto (fun t : ℝ =>
                ∑ d ∈ Finset.Ico 1 (i + 1),
                  (d : ℝ) * ((m : ℝ) / ((m : ℝ) - (i : ℝ) + (d : ℝ))) *
                    (t ^ (d - 1) / (t + 1) ^ d) * P_prob i (m - 1) (n - k + i) d z (t + 1))
                (nhdsWithin 0 (Set.Ioi 0))
                (nhds (∑ d ∈ Finset.Ico 1 (i + 1),
                  if d = 1 then ((m : ℝ) / ((m : ℝ) - (i : ℝ) + 1)) * P_prob i (m - 1) (n - k + i) 1 z 1 else 0)) := by
              refine tendsto_finsetSum _ fun d hd => ?_
              by_cases hd1 : d = 1
              · subst hd1
                simp only [↓reduceIte, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, pow_one]
                have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
                  tendsto_id.mono_left nhdsWithin_le_nhds
                have hdiv : Filter.Tendsto (fun t : ℝ => (1 : ℝ) / (t + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
                  have h0 : Filter.Tendsto (fun t : ℝ => (1 : ℝ) / (t + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℝ) / (0 + 1))) :=
                    tendsto_const_nhds.div (hid.add tendsto_const_nhds) (by norm_num)
                  simpa using h0
                simpa using (tendsto_const_nhds.mul hdiv).mul (P_prob_tendsto_one i (m - 1) (n - k + i) 1 hz)
              · simp only [hd1, ↓reduceIte]
                have hd2 : 1 ≤ d - 1 := by have := (Finset.mem_Ico.mp hd).1; omega
                have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
                  tendsto_id.mono_left nhdsWithin_le_nhds
                have hdiv : Filter.Tendsto (fun t : ℝ => t ^ (d - 1) / (t + 1) ^ d)
                    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                  have hnum : Filter.Tendsto (fun t : ℝ => t ^ (d - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                    have h0 : Filter.Tendsto (fun t : ℝ => t ^ (d - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (d - 1))) :=
                      hid.pow (d - 1)
                    rwa [zero_pow (by omega : d - 1 ≠ 0)] at h0
                  have hden : Filter.Tendsto (fun t : ℝ => (t + 1) ^ d) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
                    have h0 : Filter.Tendsto (fun t : ℝ => (t + 1) ^ d) (nhdsWithin 0 (Set.Ioi 0)) (nhds (((0 : ℝ) + 1) ^ d)) :=
                      (hid.add tendsto_const_nhds).pow d
                    simpa using h0
                  have hq : Filter.Tendsto (fun t : ℝ => t ^ (d - 1) / (t + 1) ^ d)
                      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) / 1)) := hnum.div hden one_ne_zero
                  simpa using hq
                simpa using (tendsto_const_nhds.mul hdiv).mul (P_prob_tendsto_one i (m - 1) (n - k + i) d hz)
            have hval : (∑ d ∈ Finset.Ico 1 (i + 1),
                if d = 1 then ((m : ℝ) / ((m : ℝ) - (i : ℝ) + 1)) * P_prob i (m - 1) (n - k + i) 1 z 1 else 0) =
                L_prob k m n z i (i - 1) := by
              rw [Finset.sum_eq_single 1]
              · simp only [↓reduceIte, L_prob, show ¬ (i - 1 = i) by omega, show i - (i - 1) = 1 by omega]
                congr 1
                have hratio := rFall_step_ratio (m - 1) (i - 1)
                have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
                have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
                rw [hm1, hm1R] at hratio
                have hrf1 : 0 < rFall (m - 1) (i - 1) := rFall_pos (by omega)
                have hrf0 : 0 < rFall m (i - 1) := rFall_pos (by omega)
                have hcast_i1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
                  rw [Nat.cast_sub hi, Nat.cast_one]
                have hden_pos : 0 < (m : ℝ) - (i : ℝ) + 1 := by
                  have : (i : ℝ) ≤ m := Nat.cast_le.mpr (by omega); linarith
                rw [← hratio, hcast_i1]
                have hsub : (m : ℝ) - ((i : ℝ) - 1) = (m : ℝ) - (i : ℝ) + 1 := by ring
                rw [hsub]
                have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                field_simp [hrf1.ne', hrf0.ne', hden_pos.ne', hm_ne]
              · intro d _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩) hnot
            rwa [hval] at hsum_lim
          have hLHS_eq_RHS := hRHS_lim.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioi (0 : ℝ), self_mem_nhdsWithin, fun t ht => (hcol_t t ht).symm⟩)
          exact tendsto_nhds_unique hLHS_lim hLHS_eq_RHS
        · -- Interior `1 ≤ h ≤ m`: direct substitution of `P_prob_eq_rFall_L_prob` into Lemma 2!
          have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh0
          have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
          have hi' : i - 1 + 1 = i := Nat.sub_add_cancel hi
          have hi2 : i - 1 + 2 = i + 1 := by omega
          have hn' : n - k + (i - 1) + 1 = n - k + i := by omega
          have hcol := P_prob_col_step (k := i - 1) (m := m - h) (n := n - k + (i - 1)) (by omega) hz hh_pos
          rw [hi', hi2, hn'] at hcol
          -- Reindex all three sums from `d` to `j = i - d` (resp. `j = (i - 1) - d`)!
          have hs1 : ∑ j ∈ Finset.range (i + 1),
              ((h : ℝ) ^ (i - j) * rFall (m - h) j / rFall m j) * F (i - j) =
              ∑ d ∈ Finset.range (i + 1), P_prob i (m - h) (n - k + i) d z (h : ℝ) := by
            refine Finset.sum_bij (fun j _ => i - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega)
            · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
            · intro d hd; exact ⟨i - d, Finset.mem_range.mpr (by rw [Finset.mem_range] at hd; omega),
                by rw [Finset.mem_range] at hd; omega⟩
            · intro j hj
              have hji : j ≤ i := by rw [Finset.mem_range] at hj; omega
              have hij : i - (i - j) = j := by omega
              dsimp only [F]; rw [hij]
              exact (P_prob_eq_rFall_L_prob (by omega) hkm hkn hz hik hji h hh1 hhm).symm
          have hs2 : ∑ j ∈ Finset.range i,
              ((h : ℝ) ^ (i - 1 - j) * rFall (m - h) j / rFall m j) * E (i - 1 - j) =
              ∑ d ∈ Finset.range i, P_prob (i - 1) (m - h) (n - k + (i - 1)) d z (h : ℝ) := by
            refine Finset.sum_bij (fun j _ => i - 1 - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega)
            · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
            · intro d hd; exact ⟨i - 1 - d, Finset.mem_range.mpr (by rw [Finset.mem_range] at hd; omega),
                by rw [Finset.mem_range] at hd; omega⟩
            · intro j hj
              have hji : j ≤ i - 1 := by rw [Finset.mem_range] at hj; omega
              have hij : i - 1 - (i - 1 - j) = j := by omega
              dsimp only [E]; rw [hij]
              exact (P_prob_eq_rFall_L_prob (by omega) hkm hkn hz (by omega) hji h hh1 hhm).symm
          have hs3 : (z / ((n - k + i : ℕ) : ℝ)) * (∑ j ∈ Finset.range i,
              (((i - j : ℕ) : ℝ) * (h : ℝ) ^ (i - 1 - j) * rFall (m - h) j / rFall m j) * F (i - j)) =
              (z / (((n - k + i : ℕ) : ℝ) * (h : ℝ))) *
                ∑ d ∈ Finset.range (i + 1), (d : ℝ) * P_prob i (m - h) (n - k + i) d z (h : ℝ) := by
            have hdrop0 : ∑ d ∈ Finset.range (i + 1), (d : ℝ) * P_prob i (m - h) (n - k + i) d z (h : ℝ) =
                ∑ d ∈ Finset.Ico 1 (i + 1), (d : ℝ) * P_prob i (m - h) (n - k + i) d z (h : ℝ) := by
              have hr : Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1)) := by
                ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
              rw [hr, Finset.sum_insert (by simp)]; simp
            have hrew_div : (z / (((n - k + i : ℕ) : ℝ) * (h : ℝ))) *
                (∑ d ∈ Finset.Ico 1 (i + 1), (d : ℝ) * P_prob i (m - h) (n - k + i) d z (h : ℝ)) =
                (z / ((n - k + i : ℕ) : ℝ)) *
                ∑ d ∈ Finset.Ico 1 (i + 1), ((d : ℝ) * P_prob i (m - h) (n - k + i) d z (h : ℝ)) / (h : ℝ) := by
              rw [← Finset.sum_div]; ring
            rw [hdrop0, hrew_div]
            congr 1
            refine Finset.sum_bij (fun j _ => i - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hj; omega)
            · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
            · intro d hd
              exact ⟨i - d, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hd; omega),
                by have := Finset.mem_Ico.mp hd; omega⟩
            · intro j hj
              have hji : j < i := Finset.mem_range.mp hj
              have hij : i - (i - j) = j := by omega
              dsimp only [F]; rw [hij, P_prob_eq_rFall_L_prob (by omega) hkm hkn hz hik hji.le h hh1 hhm]
              have hpow : (h : ℝ) ^ (i - j) = (h : ℝ) ^ (i - 1 - j) * (h : ℝ) := by
                rw [← pow_succ]; congr 1; omega
              rw [hpow]; field_simp [hh_pos.ne']
          rw [hs1, hs2, hs3, hcol]
      -- Apply Lemma 3 (`poly_eval_implies_rec`)!
      have hpoly := poly_eval_implies_rec hi (by omega : i ≤ m) (by omega : i ≤ n - k + i) z F E heval
      refine ⟨fun j hji => ?_, ?_⟩
      · have hj := hpoly.1 j hji
        have h1 : i - (i - j) = j := by omega
        have h2 : i - 1 - (i - 1 - j) = j := by omega
        dsimp only [F, E] at hj
        rw [h1, h2] at hj
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
        · simp only [hj0, ↓reduceIte] at hj ⊢
          have h3 : i - (i - j + 1) = j - 1 := by omega
          have h4 : i - 1 - (i - j) = j - 1 := by omega
          rw [h3, h4] at hj; exact hj
      · have hd := hpoly.2
        dsimp only [F, E] at hd
        simp only [Nat.sub_zero] at hd
        exact hd
    exact ⟨h00, fun i hi hik j hji => (hstep_i i hi hik).1 j hji, fun i hi hik => (hstep_i i hi hik).2⟩
  -- Cast `L_prob k m n z` to `ℂ` and apply `Lrec_unique`!
  have hz_normC : ‖(z : ℂ)‖ < ((m : ℝ) * n) / k := by simpa [Complex.norm_real] using hz_norm
  have huniq := Lrec_unique hk hkm hkn hz_normC (fun i j => (L_prob k m n z i j : ℂ))
    (by exact_mod_cast hrec_real.1)
    (fun i hi hik j hji => by
      have h := hrec_real.2.1 i hi hik j hji
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h ⊢; exact_mod_cast h
      · simp only [hj0, ↓reduceIte] at h ⊢; exact_mod_cast h)
    (fun i hi hik => by exact_mod_cast hrec_real.2.2 i hi hik)
  have hkk := huniq k (le_refl k) k (le_refl k)
  have hLkk : L_prob k m n z k k = ∫ A : Costs m n, Real.exp (z * minCost k A) ∂(costMeas m n) := by
    simp only [L_prob, ↓reduceIte]
    have hnk : n - k + k = n := Nat.sub_add_cancel hkn
    have hcongr : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ →
        (∫ A : Costs m n₁, Real.exp (z * minCost k A) ∂(costMeas m n₁)) =
        (∫ A : Costs m n₂, Real.exp (z * minCost k A) ∂(costMeas m n₂)) := by
      intro n₁ n₂ heq; subst heq; rfl
    exact hcongr hnk
  rw [← hLkk]; exact hkk

/- ### Section 6b: Relating `costMeas` to `momentGF` and power-series extension to `‖z‖ < m * n / k` -/

private lemma withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ENNReal} {g : β → ENNReal} (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (μ.withDensity f)] [SigmaFinite (ν.withDensity g)] :
    (μ.withDensity f).prod (ν.withDensity g) = (μ.prod ν).withDensity (fun p => f p.1 * g p.2) := by
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht]
  rw [← lintegral_indicator (hs.prod ht), ← lintegral_indicator hs, ← lintegral_indicator ht]
  have hrew : (s ×ˢ t).indicator (fun p : α × β => f p.1 * g p.2) =
      fun p => s.indicator f p.1 * t.indicator g p.2 := by
    funext ⟨a, b⟩
    by_cases h1 : a ∈ s <;> by_cases h2 : b ∈ t <;> simp [Set.indicator, h1, h2]
  rw [hrew, lintegral_prod (f := fun p : α × β => s.indicator f p.1 * t.indicator g p.2)
    (((hf.indicator hs).comp measurable_fst).mul ((hg.indicator ht).comp measurable_snd)).aemeasurable]
  simp_rw [lintegral_const_mul _ (hg.indicator ht), lintegral_mul_const _ (hf.indicator hs)]

private lemma vecMeas_eq_withDensity : ∀ (n : ℕ),
    vecMeas n 1 = volume.withDensity (fun v : Fin n → ℝ =>
      if ∀ j : Fin n, 0 ≤ v j then ENNReal.ofReal (Real.exp (-∑ j : Fin n, v j)) else 0) := by
  intro n
  induction n with
  | zero =>
    have : IsProbabilityMeasure (vecMeas 0 1) := vecMeas_isProbability 0 one_pos
    ext s hs
    rw [withDensity_apply _ hs]
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y => by
        have : y = x := funext fun c => Fin.elim0 c
        rw [this]; exact hx
      rw [hs_univ, Measure.restrict_univ, measure_univ]
      have hconst : (fun v : Fin 0 → ℝ =>
          if ∀ j : Fin 0, 0 ≤ v j then ENNReal.ofReal (Real.exp (-∑ j : Fin 0, v j)) else 0) =
          fun _ => 1 := by funext v; simp
      rw [hconst, lintegral_const, one_mul]
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]; simp
      exact hvol.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, lintegral_zero_measure, measure_empty]
  | succ n ih =>
    have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
    have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
    have : IsProbabilityMeasure (vecMeas (n + 1) 1) := vecMeas_isProbability (n + 1) one_pos
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have hmp1 : MeasurePreserving e (vecMeas (n + 1) 1) ((expMeas 1).prod (vecMeas n 1)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeas 1) (Fin.last n)
    have hmp2 : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    let df : (Fin n → ℝ) → ENNReal := fun v =>
      if ∀ j : Fin n, 0 ≤ v j then ENNReal.ofReal (Real.exp (-∑ j : Fin n, v j)) else 0
    have hdf_meas : Measurable df := by
      have hm : MeasurableSet {v : Fin n → ℝ | ∀ j : Fin n, 0 ≤ v j} := by
        have : {v : Fin n → ℝ | ∀ j : Fin n, 0 ≤ v j} = ⋂ j : Fin n, {v | 0 ≤ v j} := by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
      exact Measurable.ite hm
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j).neg))
        measurable_const
    have hsf1 : SigmaFinite ((volume : Measure ℝ).withDensity (expDensity 1)) := by
      change SigmaFinite (expMeas 1); infer_instance
    have hsf2 : SigmaFinite ((volume : Measure (Fin n → ℝ)).withDensity df) := by
      rw [← ih]; infer_instance
    have hprod_eq : (expMeas 1).prod (vecMeas n 1) =
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity (fun p => expDensity 1 p.1 * df p.2) := by
      rw [ih]; exact withDensity_prod volume volume (measurable_expDensity 1) hdf_meas
    ext s hs
    have h1 : vecMeas (n + 1) 1 s = ((expMeas 1).prod (vecMeas n 1)) (e.symm ⁻¹' s) := by
      rw [← hmp1.map_eq, Measure.map_apply e.measurable (e.symm.measurable hs)]
      congr 1; ext v; simp
    rw [h1, hprod_eq, withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs]
    rw [← lintegral_indicator (e.symm.measurable hs), ← lintegral_indicator hs]
    have hm_prod : Measurable (fun p : ℝ × (Fin n → ℝ) => expDensity 1 p.1 * df p.2) :=
      ((measurable_expDensity 1).comp measurable_fst).mul (hdf_meas.comp measurable_snd)
    rw [← hmp2.map_eq, lintegral_map (f := (e.symm ⁻¹' s).indicator (fun p : ℝ × (Fin n → ℝ) => expDensity 1 p.1 * df p.2))
      (hm_prod.indicator (e.symm.measurable hs)) e.measurable]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ s
    · have hv' : e v ∈ e.symm ⁻¹' s := by simpa using hv
      simp only [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
      have he1 : (e v).1 = v (Fin.last n) := rfl
      have he2 : ∀ j : Fin n, (e v).2 j = v j.castSucc := fun j => by
        simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
      have hall : (∀ j : Fin (n + 1), 0 ≤ v j) ↔ (0 ≤ (e v).1 ∧ ∀ j : Fin n, 0 ≤ (e v).2 j) := by
        constructor
        · intro h'; exact ⟨by rw [he1]; exact h' (Fin.last n), fun j => by rw [he2]; exact h' j.castSucc⟩
        · rintro ⟨h1', h2'⟩ j
          by_cases hj : j.val < n
          · have h2 := h2' ⟨j.val, hj⟩
            rw [he2] at h2; exact h2
          · have hjl : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
            subst hjl; rwa [he1] at h1'
      have hsum : (∑ j : Fin (n + 1), v j) = (e v).1 + ∑ j : Fin n, (e v).2 j := by
        rw [Fin.sum_univ_castSucc, add_comm, he1]
        congr 1; exact Finset.sum_congr rfl fun j _ => (he2 j).symm
      by_cases hnn : ∀ j : Fin (n + 1), 0 ≤ v j
      · obtain ⟨h1', h2'⟩ := hall.mp hnn
        dsimp only [expDensity, df]
        rw [if_pos hnn, if_pos h1', if_pos h2', one_mul, neg_mul, one_mul,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hsum]
        congr 2; ring
      · rw [if_neg hnn]
        have hnot : ¬ (0 ≤ (e v).1 ∧ ∀ j : Fin n, 0 ≤ (e v).2 j) := fun h' => hnn (hall.mpr h')
        by_cases h1' : 0 ≤ (e v).1
        · have h2' : ¬ ∀ j : Fin n, 0 ≤ (e v).2 j := fun h2 => hnot ⟨h1', h2⟩
          simp [expDensity, df, h1', h2']
        · simp [expDensity, df, h1']
    · have hv' : e v ∉ e.symm ⁻¹' s := by simpa using hv
      simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']

private lemma costMeas_eq_withDensity : ∀ (m n : ℕ),
    costMeas m n = volume.withDensity (fun A : Costs m n =>
      if ∀ i j, 0 ≤ A i j then ENNReal.ofReal (Real.exp (-∑ i : Fin m, ∑ j : Fin n, A i j)) else 0) := by
  intro m n
  induction m with
  | zero =>
    have : IsProbabilityMeasure (costMeas 0 n) := costMeas_isProbability 0 n
    ext s hs
    rw [withDensity_apply _ hs]
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y => by
        have : y = x := funext fun r => Fin.elim0 r
        rw [this]; exact hx
      rw [hs_univ, Measure.restrict_univ, measure_univ]
      have hconst : (fun A : Costs 0 n =>
          if ∀ i j, 0 ≤ A i j then ENNReal.ofReal (Real.exp (-∑ i : Fin 0, ∑ j : Fin n, A i j)) else 0) =
          fun _ => 1 := by funext A; simp
      rw [hconst, lintegral_const, one_mul]
      have hvol : (volume : Measure (Costs 0 n)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure (Fin n → ℝ))) Set.univ = 1
        rw [Measure.pi_univ]; simp
      exact hvol.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, lintegral_zero_measure, measure_empty]
  | succ m ih =>
    have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
    have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
    have : IsProbabilityMeasure (costMeas (m + 1) n) := costMeas_isProbability (m + 1) n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) (Fin.last m)
    have hmp1 : MeasurePreserving e (costMeas (m + 1) n) ((vecMeas n 1).prod (costMeas m n)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => vecMeas n 1) (Fin.last m)
    have hmp2 : MeasurePreserving e (volume : Measure (Costs (m + 1) n))
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Costs m n))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Fin n → ℝ) (Fin.last m)
    let dr : (Fin n → ℝ) → ENNReal := fun v =>
      if ∀ j : Fin n, 0 ≤ v j then ENNReal.ofReal (Real.exp (-∑ j : Fin n, v j)) else 0
    let dm : Costs m n → ENNReal := fun A =>
      if ∀ i j, 0 ≤ A i j then ENNReal.ofReal (Real.exp (-∑ i : Fin m, ∑ j : Fin n, A i j)) else 0
    have hdr_meas : Measurable dr := by
      have hm : MeasurableSet {v : Fin n → ℝ | ∀ j : Fin n, 0 ≤ v j} := by
        have : {v : Fin n → ℝ | ∀ j : Fin n, 0 ≤ v j} = ⋂ j : Fin n, {v | 0 ≤ v j} := by ext v; simp
        rw [this]; exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
      exact Measurable.ite hm
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j).neg))
        measurable_const
    have hdm_meas : Measurable dm := by
      have hm : MeasurableSet {A : Costs m n | ∀ i j, 0 ≤ A i j} := by
        have : {A : Costs m n | ∀ i j, 0 ≤ A i j} = ⋂ i : Fin m, ⋂ j : Fin n, {A | 0 ≤ A i j} := by ext A; simp
        rw [this]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          measurableSet_le measurable_const ((measurable_pi_apply j).comp (measurable_pi_apply i))
      exact Measurable.ite hm
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ =>
            Finset.measurable_sum Finset.univ fun j _ =>
              (measurable_pi_apply j).comp (measurable_pi_apply i)).neg))
        measurable_const
    have hsf1 : SigmaFinite ((volume : Measure (Fin n → ℝ)).withDensity dr) := by
      rw [← vecMeas_eq_withDensity n]; infer_instance
    have hsf2 : SigmaFinite ((volume : Measure (Costs m n)).withDensity dm) := by
      rw [← ih]; infer_instance
    have hprod_eq : (vecMeas n 1).prod (costMeas m n) =
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Costs m n))).withDensity (fun p => dr p.1 * dm p.2) := by
      rw [vecMeas_eq_withDensity n, ih]; exact withDensity_prod volume volume hdr_meas hdm_meas
    ext s hs
    have h1 : costMeas (m + 1) n s = ((vecMeas n 1).prod (costMeas m n)) (e.symm ⁻¹' s) := by
      rw [← hmp1.map_eq, Measure.map_apply e.measurable (e.symm.measurable hs)]
      congr 1; ext A; simp
    rw [h1, hprod_eq, withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs]
    rw [← lintegral_indicator (e.symm.measurable hs), ← lintegral_indicator hs]
    have hm_prod : Measurable (fun p : (Fin n → ℝ) × Costs m n => dr p.1 * dm p.2) :=
      (hdr_meas.comp measurable_fst).mul (hdm_meas.comp measurable_snd)
    rw [← hmp2.map_eq, lintegral_map (f := (e.symm ⁻¹' s).indicator (fun p : (Fin n → ℝ) × Costs m n => dr p.1 * dm p.2))
      (hm_prod.indicator (e.symm.measurable hs)) e.measurable]
    refine lintegral_congr fun A => ?_
    by_cases hA : A ∈ s
    · have hA' : e A ∈ e.symm ⁻¹' s := by simpa using hA
      simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hA']
      have he1 : (e A).1 = A (Fin.last m) := rfl
      have he2 : ∀ i : Fin m, (e A).2 i = A i.castSucc := fun i => by
        simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
      have hall : (∀ i : Fin (m + 1), ∀ j : Fin n, 0 ≤ A i j) ↔
          ((∀ j : Fin n, 0 ≤ (e A).1 j) ∧ (∀ i : Fin m, ∀ j : Fin n, 0 ≤ (e A).2 i j)) := by
        constructor
        · intro h'; exact ⟨fun j => by rw [he1]; exact h' (Fin.last m) j, fun i j => by rw [he2]; exact h' i.castSucc j⟩
        · rintro ⟨h1', h2'⟩ i j
          by_cases hi : i.val < m
          · have h2 := h2' ⟨i.val, hi⟩ j
            rw [he2] at h2; exact h2
          · have hil : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
            subst hil; have h1 := h1' j; rwa [he1] at h1
      have hsum : (∑ i : Fin (m + 1), ∑ j : Fin n, A i j) =
          (∑ j : Fin n, (e A).1 j) + ∑ i : Fin m, ∑ j : Fin n, (e A).2 i j := by
        rw [Fin.sum_univ_castSucc, add_comm, he1]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [he2]
      by_cases hnn : ∀ i j, 0 ≤ A i j
      · obtain ⟨h1', h2'⟩ := hall.mp hnn
        dsimp only [dr, dm]
        rw [if_pos hnn, if_pos h1', if_pos h2',
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hsum]
        congr 2; ring
      · rw [if_neg hnn]
        have hnot : ¬ ((∀ j : Fin n, 0 ≤ (e A).1 j) ∧ (∀ i : Fin m, ∀ j : Fin n, 0 ≤ (e A).2 i j)) :=
          fun h' => hnn (hall.mpr h')
        by_cases h1' : ∀ j : Fin n, 0 ≤ (e A).1 j
        · have h2' : ¬ ∀ i : Fin m, ∀ j : Fin n, 0 ≤ (e A).2 i j := fun h2 => hnot ⟨h1', h2⟩
          simp [dr, dm, h1', h2']
        · simp [dr, dm, h1']
    · have hA' : e A ∉ e.symm ⁻¹' s := by simpa using hA
      simp [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA']

/-- Exact identity `momentGF k m n z = ∫ A, Complex.exp (z * minCost k A) ∂(costMeas m n)` for ALL `z : ℂ`! -/
private lemma momentGF_eq_integral_costMeas (k m n : ℕ) (z : ℂ) :
    momentGF k m n z = ∫ A : Costs m n, Complex.exp (z * (minCost k A : ℂ)) ∂(costMeas m n) := by
  unfold momentGF
  rw [costMeas_eq_withDensity m n]
  let S : Set (Costs m n) := {A | ∀ i j, 0 ≤ A i j}
  have hS_meas : MeasurableSet S := by
    have : S = ⋂ i : Fin m, ⋂ j : Fin n, {A : Costs m n | 0 ≤ A i j} := by ext A; simp [S]
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const ((measurable_pi_apply j).comp (measurable_pi_apply i))
  let dens : Costs m n → ENNReal := fun A =>
    if ∀ i j, 0 ≤ A i j then ENNReal.ofReal (Real.exp (-∑ i : Fin m, ∑ j : Fin n, A i j)) else 0
  have hdens_meas : Measurable dens :=
    Measurable.ite hS_meas
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ =>
          Finset.measurable_sum Finset.univ fun j _ =>
            (measurable_pi_apply j).comp (measurable_pi_apply i)).neg))
      measurable_const
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas (ae_of_all _ fun A => by
    dsimp [dens]; split_ifs <;> simp)]
  rw [← integral_indicator hS_meas]
  refine integral_congr_ae (ae_of_all _ fun A => ?_)
  by_cases hA : ∀ i j, 0 ≤ A i j
  · have hAm : A ∈ S := hA
    dsimp only [dens]
    rw [Set.indicator_of_mem hAm, if_pos hA, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · have hAm : A ∉ S := hA
    dsimp only [dens]
    rw [Set.indicator_of_notMem hAm, if_neg hA]
    simp

/-- All polynomial moments of `expMeas 1` are integrable. -/
private lemma expMeas_pow_integrable (p : ℕ) :
    Integrable (fun x : ℝ => |x| ^ p) (expMeas 1) := by
  have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
  have hmeas : Measurable (fun x : ℝ => |x| ^ p) := by fun_prop
  rw [expMeas, integrable_withDensity_iff (measurable_expDensity 1)
    (ae_of_all _ fun x => by unfold expDensity; split_ifs <;> simp)]
  have hdom : Integrable (fun x : ℝ =>
      if 0 ≤ x then (2 ^ p * (Nat.factorial p : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x) else 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => (2 ^ p * (Nat.factorial p : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x))
        (Set.Ici (0 : ℝ)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul _
    rw [← integrable_indicator_iff measurableSet_Ici] at h1
    refine h1.congr (ae_of_all _ fun x => ?_)
    by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx]
  refine hdom.mono' ((hmeas.mul ((measurable_expDensity 1).ennreal_toReal)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  by_cases hx : 0 ≤ x
  · dsimp only [expDensity]
    rw [if_pos hx, if_pos hx, one_mul, neg_one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
    have hpow_le : (x / 2) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp (x / 2) :=
      Real.pow_div_factorial_le_exp (x / 2) (by linarith) p
    have hx_le : x ^ p ≤ (2 ^ p * (Nat.factorial p : ℝ)) * Real.exp (x / 2) := by
      have h1 : x ^ p / (2 ^ p * (Nat.factorial p : ℝ)) ≤ Real.exp (x / 2) := by
        simpa [div_pow, div_div] using hpow_le
      have hden : 0 < 2 ^ p * (Nat.factorial p : ℝ) := by positivity
      exact (div_le_iff₀ hden).mp h1 |> fun h => by linarith
    have hexp_mul : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc x ^ p * Real.exp (-x)
        ≤ (2 ^ p * (Nat.factorial p : ℝ)) * Real.exp (x / 2) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
      _ = (2 ^ p * (Nat.factorial p : ℝ)) * (Real.exp (x / 2) * Real.exp (-x)) := by ring
      _ = (2 ^ p * (Nat.factorial p : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x) := by rw [hexp_mul]
  · simp [expDensity, hx]

/-- All moments `(minCost k A) ^ p` are integrable under `costMeas m n` for `k ≤ m, k ≤ n`. -/
private lemma minCost_pow_integrable {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (p : ℕ) :
    Integrable (fun A : Costs m n => (minCost k A) ^ p) (costMeas m n) := by
  have : IsProbabilityMeasure (expMeas 1) := expMeas_isProbability one_pos
  have : IsProbabilityMeasure (vecMeas n 1) := vecMeas_isProbability n one_pos
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  cases p with
  | zero => simp
  | succ p =>
    have hentry_int : ∀ (r : Fin m) (c : Fin n), Integrable (fun A : Costs m n => |A r c| ^ (p + 1)) (costMeas m n) := by
      intro r c
      have hmp1 := MeasureTheory.measurePreserving_eval (fun _ : Fin m => vecMeas n 1) r
      have hmp2 := MeasureTheory.measurePreserving_eval (fun _ : Fin n => expMeas 1) c
      have hmp := hmp2.comp hmp1
      exact hmp.integrable_comp_of_integrable (expMeas_pow_integrable (p + 1))
    let diag : Fin k → Costs m n → ℝ := fun i A =>
      |A ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩| ^ (p + 1)
    have hdom : Integrable (fun A : Costs m n => (k : ℝ) ^ (p + 1) * ∑ i : Fin k, diag i A) (costMeas m n) :=
      (integrable_finsetSum Finset.univ fun i _ => hentry_int _ _).const_mul ((k : ℝ) ^ (p + 1))
    refine hdom.mono' ((measurable_minCost hkm hkn).pow_const (p + 1)).aestronglyMeasurable ?_
    filter_upwards [costMeas_ae_pos m n] with A hA
    have hmc_nn : 0 ≤ minCost k A := minCost_nonneg hkm hkn (fun r c => (hA r c).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hmc_nn (p + 1))]
    let row0 : Fin k ↪ Fin m := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let col0 : Fin k ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hle_diag : minCost k A ≤ ∑ i : Fin k, A (row0 i) (col0 i) := by
      unfold minCost
      refine csInf_le ⟨0, ?_⟩ ⟨row0, col0, rfl⟩
      rintro v ⟨r', c', rfl⟩
      exact Finset.sum_nonneg fun i _ => (hA (r' i) (c' i)).le
    by_cases hk0 : k = 0
    · subst hk0
      have hmc0 : minCost 0 A = 0 := le_antisymm (by simpa using hle_diag) hmc_nn
      simp [hmc0]
    · have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, Finset.mem_univ _⟩
      let M : ℝ := Finset.univ.sup' hne_k (fun i : Fin k => A (row0 i) (col0 i))
      have hsum_le : ∑ i : Fin k, A (row0 i) (col0 i) ≤ (k : ℝ) * M := by
        calc ∑ i : Fin k, A (row0 i) (col0 i)
            ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ => Finset.le_sup' (fun j => A (row0 j) (col0 j)) (Finset.mem_univ i)
          _ = (k : ℝ) * M := by simp
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' hne_k (fun i : Fin k => A (row0 i) (col0 i))
      have hMp_le : M ^ (p + 1) ≤ ∑ i : Fin k, diag i A := by
        have hterm : M ^ (p + 1) = diag i0 A := by
          dsimp only [diag, M]; rw [hi0, abs_of_pos (hA _ _)]; rfl
        rw [hterm]
        exact Finset.single_le_sum (f := fun i => diag i A)
          (fun i _ => pow_nonneg (abs_nonneg _) (p + 1)) (Finset.mem_univ i0)
      calc (minCost k A) ^ (p + 1)
          ≤ (∑ i : Fin k, A (row0 i) (col0 i)) ^ (p + 1) := pow_le_pow_left₀ hmc_nn hle_diag (p + 1)
        _ ≤ ((k : ℝ) * M) ^ (p + 1) := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => (hA _ _).le) hsum_le (p + 1)
        _ = (k : ℝ) ^ (p + 1) * M ^ (p + 1) := mul_pow _ _ _
        _ ≤ (k : ℝ) ^ (p + 1) * ∑ i : Fin k, diag i A := mul_le_mul_of_nonneg_left hMp_le (by positivity)

/-- Helper 1 for coefficient identification: power-series Taylor remainder quotient converges to `c N`. -/
private lemma powerSeries_quot_tendsto {f : ℂ → ℂ} {c : ℕ → ℂ} {r ρ B : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt_r : ρ < r)
    (hhasSum : ∀ w : ℂ, ‖w‖ < r → HasSum (fun q : ℕ => c q * w ^ q) (f w))
    (hB : ∀ q : ℕ, ‖c q‖ * ρ ^ q ≤ B) (hBnn : 0 ≤ B) (N : ℕ) :
    Filter.Tendsto (fun t : ℝ =>
      (f ((-t : ℝ) : ℂ) - ∑ q ∈ Finset.range N, c q * ((-t : ℝ) : ℂ) ^ q) / ((-t : ℝ) : ℂ) ^ N)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c N)) := by
  have hmem : Set.Ioo (0 : ℝ) (ρ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by linarith)
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) (ρ / 2),
      ‖(f ((-t : ℝ) : ℂ) - ∑ q ∈ Finset.range N, c q * ((-t : ℝ) : ℂ) ^ q) / ((-t : ℝ) : ℂ) ^ N - c N‖ ≤
      (2 * B / ρ ^ N) * (t / ρ) := by
    intro t ⟨ht_pos, ht_lt⟩
    have ht_lt_r : ‖((-t : ℝ) : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]; linarith
    have hs_all := hhasSum ((-t : ℝ) : ℂ) ht_lt_r
    have hs_shift : HasSum (fun j : ℕ => c (j + (N + 1)) * ((-t : ℝ) : ℂ) ^ (j + (N + 1)))
        (f ((-t : ℝ) : ℂ) - ∑ q ∈ Finset.range (N + 1), c q * ((-t : ℝ) : ℂ) ^ q) :=
      (hasSum_nat_add_iff' (N + 1)).mpr hs_all
    have hnt_ne : ((-t : ℝ) : ℂ) ^ N ≠ 0 :=
      pow_ne_zero N (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht_pos.ne'))
    have hsub_eq : (f ((-t : ℝ) : ℂ) - ∑ q ∈ Finset.range N, c q * ((-t : ℝ) : ℂ) ^ q) / ((-t : ℝ) : ℂ) ^ N - c N =
        (f ((-t : ℝ) : ℂ) - ∑ q ∈ Finset.range (N + 1), c q * ((-t : ℝ) : ℂ) ^ q) / ((-t : ℝ) : ℂ) ^ N := by
      rw [Finset.sum_range_succ]; field_simp [hnt_ne]; ring
    rw [hsub_eq]
    have hs_div : HasSum (fun j : ℕ => c (j + (N + 1)) * ((-t : ℝ) : ℂ) ^ (j + 1))
        ((f ((-t : ℝ) : ℂ) - ∑ q ∈ Finset.range (N + 1), c q * ((-t : ℝ) : ℂ) ^ q) / ((-t : ℝ) : ℂ) ^ N) := by
      have h1 := hs_shift.div_const (((-t : ℝ) : ℂ) ^ N)
      refine h1.congr_fun fun j => ?_
      have hpow : ((-t : ℝ) : ℂ) ^ (j + (N + 1)) = ((-t : ℝ) : ℂ) ^ N * ((-t : ℝ) : ℂ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp [hnt_ne]
    have hterm_le : ∀ j : ℕ, ‖c (j + (N + 1)) * ((-t : ℝ) : ℂ) ^ (j + 1)‖ ≤
        (B / ρ ^ N) * (t / ρ) * (1 / 2 : ℝ) ^ j := by
      intro j
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have hcj : ‖c (j + (N + 1))‖ ≤ B / ρ ^ (j + (N + 1)) :=
        (le_div_iff₀ (pow_pos hρ_pos _)).mpr (hB (j + (N + 1)))
      have htr : t / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ_pos]; linarith
      calc ‖c (j + (N + 1))‖ * t ^ (j + 1)
          ≤ (B / ρ ^ (j + (N + 1))) * t ^ (j + 1) := mul_le_mul_of_nonneg_right hcj (by positivity)
        _ = (B / ρ ^ N) * (t / ρ) * (t / ρ) ^ j := by
            have : ρ ^ (j + (N + 1)) = ρ ^ N * ρ * ρ ^ j := by
              rw [show j + (N + 1) = N + 1 + j by omega, pow_add, pow_add, pow_one]
            rw [this, pow_succ', div_pow]; field_simp [hρ_pos.ne']
        _ ≤ (B / ρ ^ N) * (t / ρ) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htr j) (by positivity)
    have hgeom : HasSum (fun j : ℕ => (B / ρ ^ N) * (t / ρ) * (1 / 2 : ℝ) ^ j)
        ((2 * B / ρ ^ N) * (t / ρ)) := by
      have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have h2 := hg.mul_left ((B / ρ ^ N) * (t / ρ))
      have hsum_val : (B / ρ ^ N) * (t / ρ) * (1 - (1 / 2 : ℝ))⁻¹ = (2 * B / ρ ^ N) * (t / ρ) := by
        have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [hinv]; ring
      rwa [hsum_val] at h2
    have hnorm_sum : ‖(f ((-t : ℝ) : ℂ) - ∑ q ∈ Finset.range (N + 1), c q * ((-t : ℝ) : ℂ) ^ q) /
        ((-t : ℝ) : ℂ) ^ N‖ ≤ ∑' j : ℕ, ‖c (j + (N + 1)) * ((-t : ℝ) : ℂ) ^ (j + 1)‖ := by
      rw [← hs_div.tsum_eq]
      exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable)
    refine le_trans hnorm_sum ?_
    rw [← hgeom.tsum_eq]
    exact Summable.tsum_le_tsum hterm_le
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable) hgeom.summable
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_rhs : Filter.Tendsto (fun t : ℝ => (2 * B / ρ ^ N) * (t / ρ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := 2 * B / ρ ^ N)).mul (hid.div_const ρ)
  filter_upwards [hmem, hlim_rhs.eventually (gt_mem_nhds hε)] with t ht hlt
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hbound t ht) hlt

/-- Helper 2 for coefficient identification: integral Taylor remainder quotient converges to `M_mom N / N!`. -/
private lemma exp_moment_quot_tendsto {k m n : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {c : ℕ → ℂ} (N : ℕ)
    (ih : ∀ q < N, c q = (((∫ A : Costs m n, (minCost k A) ^ q ∂(costMeas m n)) / (Nat.factorial q : ℝ) : ℝ) : ℂ)) :
    Filter.Tendsto (fun t : ℝ =>
      (Lrec k m n ((-t : ℝ) : ℂ) k k - ∑ q ∈ Finset.range N, c q * ((-t : ℝ) : ℂ) ^ q) / ((-t : ℝ) : ℂ) ^ N)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((((∫ A : Costs m n, (minCost k A) ^ N ∂(costMeas m n)) / (Nat.factorial N : ℝ) : ℝ) : ℂ))) := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  let R : ℝ := ((m : ℝ) * n) / k
  have hR_pos : 0 < R := div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))
  let M_mom : ℕ → ℝ := fun q => ∫ A : Costs m n, (minCost k A) ^ q ∂(costMeas m n)
  have hmem : Set.Ioo (0 : ℝ) R ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hR_pos
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) R,
      ‖(Lrec k m n ((-t : ℝ) : ℂ) k k - ∑ q ∈ Finset.range N, c q * ((-t : ℝ) : ℂ) ^ q) / ((-t : ℝ) : ℂ) ^ N -
        ((M_mom N / (Nat.factorial N : ℝ) : ℝ) : ℂ)‖ ≤
      t * (M_mom (N + 1) / (Nat.factorial (N + 1) : ℝ)) := by
    intro t ⟨ht_pos, ht_lt⟩
    have hf_eq : Lrec k m n ((-t : ℝ) : ℂ) k k =
        ((∫ A : Costs m n, Real.exp ((-t) * minCost k A) ∂(costMeas m n) : ℝ) : ℂ) :=
      (integral_costMeas_eq_Lrec_of_nonpos hk hkm hkn (by linarith) (by rwa [abs_neg, abs_of_pos ht_pos])).symm
    have hsum_ih : ∑ q ∈ Finset.range N, c q * ((-t : ℝ) : ℂ) ^ q =
        ((∑ q ∈ Finset.range N, (M_mom q / (Nat.factorial q : ℝ)) * (-t) ^ q : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [ih q (Finset.mem_range.mp hq)]
      dsimp only [M_mom]
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hf_eq, hsum_ih]
    have hcast_eq : (((∫ A : Costs m n, Real.exp ((-t) * minCost k A) ∂(costMeas m n) : ℝ) : ℂ) -
        ((∑ q ∈ Finset.range N, (M_mom q / (Nat.factorial q : ℝ)) * (-t) ^ q : ℝ) : ℂ)) / ((-t : ℝ) : ℂ) ^ N -
        ((M_mom N / (Nat.factorial N : ℝ) : ℝ) : ℂ) =
        ((((∫ A : Costs m n, Real.exp ((-t) * minCost k A) ∂(costMeas m n)) -
          ∑ q ∈ Finset.range (N + 1), (M_mom q / (Nat.factorial q : ℝ)) * (-t) ^ q) / (-t) ^ N : ℝ) : ℂ) := by
      have hnt_ne : (-t : ℝ) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr ht_pos.ne')
      have hreal : ((∫ A : Costs m n, Real.exp ((-t) * minCost k A) ∂(costMeas m n)) -
            ∑ q ∈ Finset.range N, (M_mom q / (Nat.factorial q : ℝ)) * (-t) ^ q) / (-t) ^ N -
            (M_mom N / (Nat.factorial N : ℝ)) =
          ((∫ A : Costs m n, Real.exp ((-t) * minCost k A) ∂(costMeas m n)) -
            ∑ q ∈ Finset.range (N + 1), (M_mom q / (Nat.factorial q : ℝ)) * (-t) ^ q) / (-t) ^ N := by
        rw [Finset.sum_range_succ]; field_simp [hnt_ne]; ring
      rw [← hreal]
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]
    rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos ht_pos]
    have hint_exp : Integrable (fun A : Costs m n => Real.exp ((-t) * minCost k A)) (costMeas m n) := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_minCost hkm hkn))).aestronglyMeasurable 1 ?_
      filter_upwards [costMeas_ae_pos m n] with A hA
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (minCost_nonneg hkm hkn (fun r c => (hA r c).le)))
    have hint_q : ∀ q : ℕ, Integrable (fun A : Costs m n =>
        (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)) (costMeas m n) := fun q => by
      have hrew : (fun A : Costs m n => (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)) =
          fun A => ((-t) ^ q / (Nat.factorial q : ℝ)) * (minCost k A) ^ q := by
        funext A; rw [show -(t * minCost k A) = (-t) * minCost k A by ring, mul_pow]; ring
      rw [hrew]; exact (minCost_pow_integrable hkm hkn q).const_mul _
    have hint_sum : Integrable (fun A : Costs m n =>
        ∑ q ∈ Finset.range (N + 1), (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)) (costMeas m n) :=
      integrable_finsetSum _ fun q _ => hint_q q
    have hsum_int : ∑ q ∈ Finset.range (N + 1), (M_mom q / (Nat.factorial q : ℝ)) * (-t) ^ q =
        ∫ A : Costs m n, ∑ q ∈ Finset.range (N + 1), (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)
          ∂(costMeas m n) := by
      rw [integral_finsetSum _ fun q _ => hint_q q]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hrew : (fun A : Costs m n => (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)) =
          fun A => ((-t) ^ q / (Nat.factorial q : ℝ)) * (minCost k A) ^ q := by
        funext A; rw [show -(t * minCost k A) = (-t) * minCost k A by ring, mul_pow]; ring
      rw [hrew, integral_const_mul]; dsimp [M_mom]; ring
    rw [hsum_int, ← integral_sub hint_exp hint_sum]
    have hle_int : |∫ A : Costs m n, (Real.exp ((-t) * minCost k A) -
          ∑ q ∈ Finset.range (N + 1), (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)) ∂(costMeas m n)| ≤
        t ^ (N + 1) * (M_mom (N + 1) / (Nat.factorial (N + 1) : ℝ)) := by
      calc |∫ A : Costs m n, (Real.exp ((-t) * minCost k A) -
              ∑ q ∈ Finset.range (N + 1), (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)) ∂(costMeas m n)|
          ≤ ∫ A : Costs m n, |Real.exp ((-t) * minCost k A) -
              ∑ q ∈ Finset.range (N + 1), (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)| ∂(costMeas m n) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun A : Costs m n => Real.exp ((-t) * minCost k A) -
                ∑ q ∈ Finset.range (N + 1), (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ))
        _ ≤ ∫ A : Costs m n, (t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (minCost k A) ^ (N + 1)
              ∂(costMeas m n) := by
            refine integral_mono_ae (hint_exp.sub hint_sum).abs
              ((minCost_pow_integrable hkm hkn (N + 1)).const_mul _) ?_
            filter_upwards [costMeas_ae_pos m n] with A hA
            have hu : 0 ≤ t * minCost k A := mul_nonneg ht_pos.le (minCost_nonneg hkm hkn (fun r c => (hA r c).le))
            have hrem := abs_exp_neg_sub_taylor_le (N + 1) hu
            rw [show -(t * minCost k A) = (-t) * minCost k A by ring] at hrem
            have hrhs : (t * minCost k A) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) =
                t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) * (minCost k A) ^ (N + 1) := by
              rw [mul_pow]; ring
            rw [hrhs] at hrem
            simpa [show (-t) * minCost k A = -(t * minCost k A) by ring] using hrem
        _ = t ^ (N + 1) * (M_mom (N + 1) / (Nat.factorial (N + 1) : ℝ)) := by
            rw [integral_const_mul]; dsimp [M_mom]; ring
    calc |∫ A : Costs m n, (Real.exp ((-t) * minCost k A) -
            ∑ q ∈ Finset.range (N + 1), (-(t * minCost k A)) ^ q / (Nat.factorial q : ℝ)) ∂(costMeas m n)| / t ^ N
        ≤ (t ^ (N + 1) * (M_mom (N + 1) / (Nat.factorial (N + 1) : ℝ))) / t ^ N :=
          div_le_div_of_nonneg_right hle_int (pow_nonneg ht_pos.le N)
      _ = t * (M_mom (N + 1) / (Nat.factorial (N + 1) : ℝ)) := by
          rw [pow_succ]; field_simp [(pow_pos ht_pos N).ne']
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_rhs : Filter.Tendsto (fun t : ℝ => t * (M_mom (N + 1) / (Nat.factorial (N + 1) : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.mul (tendsto_const_nhds (x := M_mom (N + 1) / (Nat.factorial (N + 1) : ℝ)))
  filter_upwards [hmem, hlim_rhs.eventually (gt_mem_nhds hε)] with t ht hlt
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hbound t ht) hlt

/-- Helper 3: extract power-series coefficients from any complex function differentiable on `closedBall 0 r`. -/
private lemma exists_powerSeries_of_differentiableOn {f : ℂ → ℂ} {r : ℝ} (hr_pos : 0 < r)
    (hdiff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r)) :
    ∃ c : ℕ → ℂ, ∀ w : ℂ, ‖w‖ < r → HasSum (fun q : ℕ => c q * w ^ q) (f w) := by
  let rNN : NNReal := ⟨r, hr_pos.le⟩
  have hfps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 (rNN : ℝ)) 0 (rNN : ENNReal) :=
    hdiff.hasFPowerSeriesOnBall (show (0 : NNReal) < rNN from hr_pos)
  refine ⟨fun q => (cauchyPowerSeries f 0 (rNN : ℝ)).coeff q, fun w hw => ?_⟩
  have hw_ball : w ∈ Metric.eball (0 : ℂ) (rNN : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hw
  have hs := hfps.hasSum hw_ball
  simp only [zero_add] at hs
  refine hs.congr_fun fun q => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-- Step 1–2 of complex extension: extract the power series of `Lrec k m n · k k` on `Metric.ball 0 r`
and identify every coefficient `c q = (∫ A, (minCost k A)^q ∂costMeas / q! : ℂ)`. -/
private lemma Lrec_hasSum_moments {k m n : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < ((m : ℝ) * n) / k) :
    ∀ w : ℂ, ‖w‖ < r →
      HasSum (fun q : ℕ =>
        (((∫ A : Costs m n, (minCost k A) ^ q ∂(costMeas m n)) / (Nat.factorial q : ℝ) : ℝ) : ℂ) * w ^ q)
        (Lrec k m n w k k) := by
  let R : ℝ := ((m : ℝ) * n) / k
  have hana : AnalyticOnNhd ℂ (fun w => Lrec k m n w k k) (Metric.ball (0 : ℂ) R) :=
    Lrec_analyticOnNhd hk hkm hkn k (le_refl k) k (le_refl k)
  have hdiff : DifferentiableOn ℂ (fun w => Lrec k m n w k k) (Metric.closedBall (0 : ℂ) r) :=
    (hana.differentiableOn).mono (Metric.closedBall_subset_ball hr_lt)
  obtain ⟨c, hhasSum⟩ := exists_powerSeries_of_differentiableOn hr_pos hdiff
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt_r : ρ < r := by dsimp [ρ]; linarith
  have hρ_summ : Summable (fun q : ℕ => c q * (ρ : ℂ) ^ q) :=
    (hhasSum (ρ : ℂ) (by simpa [Complex.norm_real, abs_of_pos hρ_pos] using hρ_lt_r)).summable
  obtain ⟨B, hBnn, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℕ, ‖c q‖ * ρ ^ q ≤ B := by
    have ht0 : Filter.Tendsto (fun q : ℕ => ‖c q * (ρ : ℂ) ^ q‖) Filter.atTop (nhds 0) := by
      simpa [Nat.cofinite_eq_atTop] using hρ_summ.tendsto_cofinite_zero.norm
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp ht0) 1 zero_lt_one
    let B0 : ℝ := (Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N0)⟩ (fun q => ‖c q‖ * ρ ^ q)
    refine ⟨max 1 B0, le_trans zero_le_one (le_max_left _ _), fun q => ?_⟩
    by_cases hq : q < N0 + 1
    · exact le_trans (Finset.le_sup' (fun q => ‖c q‖ * ρ ^ q) (Finset.mem_range.mpr hq)) (le_max_right _ _)
    · have h1 := hN0 q (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos] at h1
      exact le_trans h1.le (le_max_left _ _)
  have hc_eq : ∀ N : ℕ, c N =
      (((∫ A : Costs m n, (minCost k A) ^ N ∂(costMeas m n)) / (Nat.factorial N : ℝ) : ℝ) : ℂ) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      exact tendsto_nhds_unique
        (powerSeries_quot_tendsto hρ_pos hρ_lt_r hhasSum hB hBnn N)
        (exp_moment_quot_tendsto hk hkm hkn N ih)
  intro w hw
  refine (hhasSum w hw).congr_fun fun q => by rw [hc_eq q]

/-- **Main Complex-Disk Theorem**: For `2 ≤ k ≤ m, n` and `‖z‖ < m * n / k`,
`momentGF k m n z = Lrec k m n z k k`! -/
lemma momentGF_eq_Lrec {k m n : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < ((m : ℝ) * n) / k) :
    momentGF k m n z = Lrec k m n z k k := by
  have : IsProbabilityMeasure (costMeas m n) := costMeas_isProbability m n
  let R : ℝ := ((m : ℝ) * n) / k
  let r : ℝ := (‖z‖ + R) / 2
  have hz_lt_r : ‖z‖ < r := by dsimp [r]; linarith
  have hr_lt_R : r < R := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz_lt_r
  let M_mom : ℕ → ℝ := fun q => ∫ A : Costs m n, (minCost k A) ^ q ∂(costMeas m n)
  have hM_nn : ∀ q : ℕ, 0 ≤ M_mom q := fun q => by
    refine integral_nonneg_of_ae ?_
    filter_upwards [costMeas_ae_pos m n] with A hA
    exact pow_nonneg (minCost_nonneg hkm hkn (fun r c => (hA r c).le)) q
  have hhasSum := Lrec_hasSum_moments hk hkm hkn hr_pos hr_lt_R
  have hsumm_norm : Summable (fun q : ℕ => M_mom q * ‖z‖ ^ q / (Nat.factorial q : ℝ)) := by
    have hs := (hhasSum (‖z‖ : ℂ) (by simpa [Complex.norm_real, abs_of_nonneg (norm_nonneg z)] using hz_lt_r)).summable
    have hre := Complex.reCLM.summable hs
    refine hre.congr fun q => ?_
    change (((M_mom q / (Nat.factorial q : ℝ) : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) ^ q).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hdom_int : Integrable (fun A : Costs m n => Real.exp (‖z‖ * minCost k A)) (costMeas m n) := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_minCost hkm hkn))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [costMeas_ae_pos m n] with A _
      exact (Real.exp_pos _).le)]
    have hae_tsum : (fun A : Costs m n => ENNReal.ofReal (Real.exp (‖z‖ * minCost k A)))
        =ᵐ[costMeas m n]
        fun A => ∑' q : ℕ, ENNReal.ofReal ((‖z‖ ^ q / (Nat.factorial q : ℝ)) * (minCost k A) ^ q) := by
      filter_upwards [costMeas_ae_pos m n] with A hA
      have hmc_nn : 0 ≤ minCost k A := minCost_nonneg hkm hkn (fun r c => (hA r c).le)
      have hs_exp : HasSum (fun q : ℕ => (‖z‖ ^ q / (Nat.factorial q : ℝ)) * (minCost k A) ^ q)
          (Real.exp (‖z‖ * minCost k A)) := by
        have h0 := NormedSpace.expSeries_div_hasSum_exp (‖z‖ * minCost k A)
        rw [Real.exp_eq_exp_ℝ]
        refine h0.congr_fun fun q => ?_
        rw [mul_pow]; ring
      rw [← hs_exp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hs_exp.summable]
    rw [lintegral_congr_ae hae_tsum,
      lintegral_tsum (f := fun q A => ENNReal.ofReal ((‖z‖ ^ q / (Nat.factorial q : ℝ)) * (minCost k A) ^ q))
        (fun q => (ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_minCost hkm hkn).pow_const q))).aemeasurable)]
    have hterm_eq : ∀ q : ℕ,
        ∫⁻ A : Costs m n, ENNReal.ofReal ((‖z‖ ^ q / (Nat.factorial q : ℝ)) * (minCost k A) ^ q) ∂(costMeas m n) =
        ENNReal.ofReal (M_mom q * ‖z‖ ^ q / (Nat.factorial q : ℝ)) := by
      intro q
      rw [← ofReal_integral_eq_lintegral_ofReal ((minCost_pow_integrable hkm hkn q).const_mul _)]
      · rw [integral_const_mul]; congr 1; dsimp [M_mom]; ring
      · filter_upwards [costMeas_ae_pos m n] with A hA
        exact mul_nonneg (by positivity) (pow_nonneg (minCost_nonneg hkm hkn (fun r c => (hA r c).le)) q)
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by have := hM_nn q; positivity) hsumm_norm]
    exact ENNReal.ofReal_lt_top
  rw [momentGF_eq_integral_costMeas]
  have hlim_sum : Filter.Tendsto (fun N : ℕ =>
      ∑ q ∈ Finset.range N, ((M_mom q / (Nat.factorial q : ℝ) : ℝ) : ℂ) * z ^ q)
      Filter.atTop (nhds (Lrec k m n z k k)) :=
    (hhasSum z hz_lt_r).tendsto_sum_nat
  have hlim_int : Filter.Tendsto (fun N : ℕ =>
      ∑ q ∈ Finset.range N, ((M_mom q / (Nat.factorial q : ℝ) : ℝ) : ℂ) * z ^ q)
      Filter.atTop (nhds (∫ A : Costs m n, Complex.exp (z * (minCost k A : ℂ)) ∂(costMeas m n))) := by
    have hrew : ∀ N : ℕ, ∑ q ∈ Finset.range N, ((M_mom q / (Nat.factorial q : ℝ) : ℝ) : ℂ) * z ^ q =
        ∫ A : Costs m n, ∑ q ∈ Finset.range N, (z * (minCost k A : ℂ)) ^ q / (Nat.factorial q : ℂ)
          ∂(costMeas m n) := by
      intro N
      rw [integral_finsetSum _ fun q _ => by
        have h1 : (fun A : Costs m n => (z * (minCost k A : ℂ)) ^ q / (Nat.factorial q : ℂ)) =
            fun A => (z ^ q / (Nat.factorial q : ℂ)) * (((minCost k A) ^ q : ℝ) : ℂ) := by
          funext A; rw [mul_pow, Complex.ofReal_pow]; ring
        rw [h1]
        exact ((minCost_pow_integrable hkm hkn q).ofReal).const_mul _]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : (fun A : Costs m n => (z * (minCost k A : ℂ)) ^ q / (Nat.factorial q : ℂ)) =
          fun A => (z ^ q / (Nat.factorial q : ℂ)) * (((minCost k A) ^ q : ℝ) : ℂ) := by
        funext A; rw [mul_pow, Complex.ofReal_pow]; ring
      have hco : (∫ a : Costs m n, (((minCost k a) ^ q : ℝ) : ℂ) ∂(costMeas m n)) = ((M_mom q : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (minCost_pow_integrable hkm hkn q)
      rw [h1, integral_const_mul, hco]
      push_cast; ring
    simp_rw [hrew]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun A : Costs m n => Real.exp (‖z‖ * minCost k A)) ?_ hdom_int ?_ ?_
    · intro N
      refine (Finset.measurable_sum (Finset.range N) fun q _ => ?_).aestronglyMeasurable
      exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_minCost hkm hkn))).pow_const q).div measurable_const
    · intro N
      filter_upwards [costMeas_ae_pos m n] with A hA
      have hmc_nn : 0 ≤ minCost k A := minCost_nonneg hkm hkn (fun r c => (hA r c).le)
      calc ‖∑ q ∈ Finset.range N, (z * (minCost k A : ℂ)) ^ q / (Nat.factorial q : ℂ)‖
          ≤ ∑ q ∈ Finset.range N, ‖(z * (minCost k A : ℂ)) ^ q / (Nat.factorial q : ℂ)‖ := norm_sum_le _ _
        _ = ∑ q ∈ Finset.range N, (‖z‖ * minCost k A) ^ q / (Nat.factorial q : ℝ) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmc_nn,
              Complex.norm_natCast]
        _ ≤ Real.exp (‖z‖ * minCost k A) :=
            Real.sum_le_exp_of_nonneg (mul_nonneg (norm_nonneg z) hmc_nn) N
    · refine ae_of_all _ fun A => ?_
      have hs := NormedSpace.expSeries_div_hasSum_exp (z * (minCost k A : ℂ))
      rw [Complex.exp_eq_exp_ℂ]
      exact hs.tendsto_sum_nat
  exact tendsto_nhds_unique hlim_int hlim_sum

end Section5c

end

end OMA.P_arxiv_2602_07563_R1_H1

theorem OMA.solution : OMA.R_arxiv_2602_07563_R1.H1 := by
  intro k m n hk hkm hkn z hz
  have hspec := OMA.P_arxiv_2602_07563_R1_H1.Lrec_eq_spec hk hkm hkn hz
  exact ⟨OMA.P_arxiv_2602_07563_R1_H1.Lrec k m n z, hspec.1, hspec.2.1, hspec.2.2,
    (OMA.P_arxiv_2602_07563_R1_H1.momentGF_eq_Lrec hk hkm hkn hz).symm⟩
