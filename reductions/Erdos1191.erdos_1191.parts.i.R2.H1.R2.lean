import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H1.R2 of step Erdos1191.erdos_1191.parts.i.R2.H1
-- Credit: @moltobenegesserit

/-!
# Finite Stride-Annulus and Short-Difference Reduction for Erdős Problem 1191(i) (`R2.H1`)

Unlike `R1` (which passes to an infinite Sidon set via ultrafilter compactness), this reduction
works entirely with finite Sidon sets `S ⊆ [1, 2 ^ K]` and splits `R2.H1` at short-difference
scale `h = 2 ^ (4 * n)` on supercritical macro-windows `(2 ^ (5 * n), 2 ^ (6 * n)]`:

* Inside this file we prove unconditionally:
  1. `degenerate_zero_ceiling`: handles the `C = 0` regularity ceiling directly at `K = J`.
  2. `sidon_diff_inj_finset` and `sidon_short_pairs_le`: every finite Sidon set `S` has at most
     `h` ordered pairs `(a, b) ∈ S ×ˢ S` with `a < b ≤ a + h`, via injectivity of `b - a` into
     `Finset.Icc 1 h`.
  3. `cell_partition_sq_le`: partitioning any finite set `A ⊆ (0, M * h]` into `M` cells of
     width `h` via `x ↦ (x - 1) / h` satisfies the Cauchy-Schwarz collision inequality
     `A.card ^ 2 ≤ M * (A.card + 2 * P.card)`, where `P` counts ordered pairs in `A` with
     `p.1 < p.2 ≤ p.1 + h`.
  4. `regular_stride_annulus_finset`: for stride `s = Nat.log 2 (8 * d * C) + 1`, any finite
     `C`-regular Sidon set violating `d * c_j ^ 2 * j ≤ 2 ^ j` across `[J, K]` satisfies the
     dense stride-`s` annulus lower bound
     `2 ^ (j + s) < 4 * d * (S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s))).card ^ 2 * (j + s)`
     for every `j` with `max J (max s 1) ≤ j` and `j + s ≤ K`.
  5. `soundness_H2`: proves that `OMA.R_Erdos1191_erdos_1191_parts_i_R2.H1` implies `H2`, so
     `H2` introduces no over-strengthening beyond the parent problem.

* The remaining problem splits into two non-vacuous finite combinatorial statements:
  - `H1` (Local supercritical short-difference forcing): on any single macro-window `[5 * n, 6 * n]`
    (`n ≥ N(d, s)`), dense stride-`s` annuli force more than `2 ^ (4 * n) / (192 * d * s)` ordered
    Sidon pairs of difference at most `2 ^ (4 * n)` inside `S ∩ (2 ^ (5 * n), 2 ^ (6 * n)]`.
  - `H2` (Global finite `C`-regular dichotomy): below a sufficiently large horizon `K ≥ J`, every
    `C`-regular Sidon set `S ⊆ [1, 2 ^ K]` either already achieves `d * c_j ^ 2 * j ≤ 2 ^ j` at
    some scale `j ∈ [J, K]` or admits a late window `[5 * n, 6 * n] ⊆ [J, K]` (`n ≥ N`) whose
    short-pair count is at most `2 ^ (4 * n) / (192 * d * s)`.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2

open Finset

/-- Degenerate regularity ceiling `C = 0`: the dyadic obstruction holds immediately at `K = J`. -/
lemma degenerate_zero_ceiling (d J : ℕ) :
    ∀ S : Finset ℕ,
      (∀ j ∈ Finset.Icc J J, (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ 0 * 2 ^ j) →
      ∃ j ∈ Finset.Icc J J, d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ 2 ^ j := by
  intro S hreg
  refine ⟨J, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · simp
  · have h0 := hreg J (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    simp only [zero_mul, nonpos_iff_eq_zero, mul_eq_zero, sq_eq_zero_iff] at h0
    rcases h0 with hc0 | hJ0
    · simp [hc0]
    · omega

/-- Ordered pairs in a finite Sidon set have injective positive differences. -/
lemma sidon_diff_inj_finset {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₂ : b₂ ∈ S)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : b₁ - a₁ = b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : b₁ + a₂ = b₂ + a₁ := by omega
  rcases hS b₁ (Finset.mem_coe.mpr hb₁) b₂ (Finset.mem_coe.mpr hb₂)
      a₂ (Finset.mem_coe.mpr ha₂) a₁ (Finset.mem_coe.mpr ha₁) hsum with ⟨hb, ha⟩ | ⟨hba, _⟩
  · exact ⟨ha.symm, hb⟩
  · omega

/-- Global short-difference upper bound: any finite Sidon set `S` contains at most `h` ordered
pairs `(a, b)` with `a < b ≤ a + h`. -/
lemma sidon_short_pairs_le {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (h : ℕ) :
    ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + h)).card ≤ h := by
  let Q := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + h)
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2 - p.1) (Q : Set (ℕ × ℕ))
      (Finset.Icc 1 h : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (Q : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    simp only [Q, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have ⟨ha, hb⟩ := sidon_diff_inj_finset hS hp₁.1.1 hp₁.1.2 hp₂.1.1 hp₂.1.2 hp₁.2.1 hp₂.2.1 heq
    exact Prod.ext ha hb
  calc Q.card ≤ (Finset.Icc 1 h).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = h := by rw [Nat.card_Icc]; omega

/-- Cell-partition Cauchy-Schwarz collision bound: if `A ⊆ (0, M * h]` (`0 < h`), partitioning `A`
into `M` cells of width `h` forces `A.card ^ 2 ≤ M * (A.card + 2 * P.card)`, where `P` is the set
of short ordered pairs `(x, y) ∈ A ×ˢ A` with `x < y ≤ x + h`. -/
lemma cell_partition_sq_le (A : Finset ℕ) {M h : ℕ} (hh : 0 < h)
    (hpos : ∀ x ∈ A, 0 < x) (hub : ∀ x ∈ A, x ≤ M * h) :
    A.card ^ 2 ≤
      M * (A.card + 2 * ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + h)).card) := by
  classical
  let B : ℕ → Finset ℕ := fun t => A.filter (fun x => (x - 1) / h = t)
  let P_cell : ℕ → Finset (ℕ × ℕ) := fun t => (B t ×ˢ B t).filter (fun p => p.1 < p.2)
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + h)
  have hB_disj : (Finset.range M : Set ℕ).PairwiseDisjoint B := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [B, Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hA_eq : (Finset.range M).biUnion B = A := by
    ext x
    simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx
      have hx1 : x - 1 < M * h := by
        have := hpos x hx
        have := hub x hx
        omega
      exact ⟨(x - 1) / h, Nat.div_lt_iff_lt_mul hh |>.mpr hx1, hx, rfl⟩
  have hcard_sum : ∑ t ∈ Finset.range M, (B t).card = A.card := by
    rw [← Finset.card_biUnion hB_disj, hA_eq]
  have hcs : (∑ t ∈ Finset.range M, (B t).card) ^ 2 ≤
      (Finset.range M).card * ∑ t ∈ Finset.range M, (B t).card ^ 2 := by
    have hreal : (∑ t ∈ Finset.range M, ((B t).card : ℝ) * 1) ^ 2 ≤
        (∑ t ∈ Finset.range M, ((B t).card : ℝ) ^ 2) * (∑ _t ∈ Finset.range M, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun t => ((B t).card : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hreal
    rw [mul_comm] at hreal
    exact_mod_cast hreal
  rw [Finset.card_range, hcard_sum] at hcs
  have hcell_sq : ∀ t : ℕ, (B t).card ^ 2 = (B t).card + 2 * (P_cell t).card := by
    intro t
    let Q_cell : Finset (ℕ × ℕ) := (B t ×ˢ B t).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint (P_cell t) Q_cell := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hunion : P_cell t ∪ Q_cell = (B t).offDiag := by
      ext ⟨a, b⟩
      simp only [P_cell, Q_cell, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
        · exact ⟨ha, hb, ne_of_lt hlt⟩
        · exact ⟨ha, hb, ne_of_gt hlt⟩
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
        · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    have hPQ : (P_cell t).card = Q_cell.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P_cell, Q_cell, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [P_cell, Q_cell, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    have hoff : (B t).offDiag.card = (B t).card * (B t).card - (B t).card :=
      Finset.offDiag_card (B t)
    have hsum : (P_cell t).card + Q_cell.card = (B t).offDiag.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hge : (B t).card ≤ (B t).card * (B t).card := Nat.le_mul_self (B t).card
    have hsq_eq : (B t).card ^ 2 = (B t).card * (B t).card := sq (B t).card
    omega
  have hP_disj : (Finset.range M : Set ℕ).PairwiseDisjoint P_cell := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P_cell, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Finset.disjoint_left.mp (hB_disj ht₁ ht₂ hne) hp₁.1.1 hp₂.1.1
  have hP_sub : (Finset.range M).biUnion P_cell ⊆ P := by
    intro p hp
    obtain ⟨t, _, hpt⟩ := Finset.mem_biUnion.mp hp
    simp only [P_cell, B, P, Finset.mem_filter, Finset.mem_product] at hpt ⊢
    have hx_pos : 0 < p.1 := hpos p.1 hpt.1.1.1
    have hy_pos : 0 < p.2 := hpos p.2 hpt.1.2.1
    have hdiv₁ : (p.1 - 1) / h = t := hpt.1.1.2
    have hdiv₂ : (p.2 - 1) / h = t := hpt.1.2.2
    have hlo : t * h ≤ p.1 - 1 := by
      rw [← hdiv₁, mul_comm]
      exact Nat.mul_div_le (p.1 - 1) h
    have hhi : p.2 - 1 < (t + 1) * h := by
      rw [← hdiv₂, mul_comm]
      exact Nat.lt_mul_div_succ (p.2 - 1) hh
    have hexp : (t + 1) * h = t * h + h := by ring
    exact ⟨⟨hpt.1.1.1, hpt.1.2.1⟩, hpt.2, by omega⟩
  have hP_sum : ∑ t ∈ Finset.range M, (P_cell t).card ≤ P.card := by
    rw [← Finset.card_biUnion hP_disj]
    exact Finset.card_le_card hP_sub
  have hsum_sq : ∑ t ∈ Finset.range M, (B t).card ^ 2 ≤ A.card + 2 * P.card := by
    calc ∑ t ∈ Finset.range M, (B t).card ^ 2
        = ∑ t ∈ Finset.range M, ((B t).card + 2 * (P_cell t).card) :=
          Finset.sum_congr rfl (fun t _ => hcell_sq t)
      _ = (∑ t ∈ Finset.range M, (B t).card) + 2 * ∑ t ∈ Finset.range M, (P_cell t).card := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ A.card + 2 * P.card := by
          rw [hcard_sum]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP_sum) A.card
  exact hcs.trans (Nat.mul_le_mul_left M hsum_sq)

/-- Finite stride-`s` annulus density extraction: for `s = Nat.log 2 (8 * d * C) + 1`, if a finite
set `S` obeys `c_j ^ 2 * j ≤ C * 2 ^ j` and `2 ^ j < d * c_j ^ 2 * j` across `[J, K]`, then every
scale `j` with `max J (max s 1) ≤ j` and `j + s ≤ K` has dense stride-`s` annulus `(2 ^ j, 2 ^ (j + s)]`. -/
lemma regular_stride_annulus_finset {S : Finset ℕ} {d C J K : ℕ}
    (hup : ∀ j ∈ Finset.Icc J K, (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j)
    (hlow : ∀ j ∈ Finset.Icc J K, 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) :
    let s := Nat.log 2 (8 * d * C) + 1
    ∀ j : ℕ, max J (max s 1) ≤ j → j + s ≤ K →
      2 ^ (j + s) <
        4 * d * (S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s))).card ^ 2 * (j + s) := by
  intro s j hjlo hjhi
  have hjJ : J ≤ j := (le_max_left _ _).trans hjlo
  have hjs : s ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hjlo
  have hj1 : 1 ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hjlo
  have hj_mem : j ∈ Finset.Icc J K := Finset.mem_Icc.mpr ⟨hjJ, by omega⟩
  have hjs_mem : j + s ∈ Finset.Icc J K := Finset.mem_Icc.mpr ⟨by omega, hjhi⟩
  have hpow_le : 2 ^ j ≤ 2 ^ (j + s) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right j s)
  have hsplit : S.filter (· ≤ 2 ^ (j + s)) =
      S.filter (· ≤ 2 ^ j) ∪ S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hxu⟩
      by_cases hle : x ≤ 2 ^ j
      · exact Or.inl ⟨hxS, hle⟩
      · exact Or.inr ⟨hxS, Nat.lt_of_not_ge hle, hxu⟩
    · rintro (⟨hxS, hle⟩ | ⟨hxS, _, hxu⟩)
      · exact ⟨hxS, hle.trans hpow_le⟩
      · exact ⟨hxS, hxu⟩
  have hdisj : Disjoint (S.filter (· ≤ 2 ^ j))
      (S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s))) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; omega
  have hadd : (S.filter (· ≤ 2 ^ (j + s))).card =
      (S.filter (· ≤ 2 ^ j)).card + (S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s))).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  set c₁ := (S.filter (· ≤ 2 ^ j)).card
  set c₂ := (S.filter (· ≤ 2 ^ (j + s))).card
  set a := (S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s))).card
  have h1 : c₁ ^ 2 * j ≤ C * 2 ^ j := hup j hj_mem
  have h2 : 2 ^ (j + s) < d * c₂ ^ 2 * (j + s) := hlow (j + s) hjs_mem
  have hs_gt : 8 * d * C < 2 ^ s := Nat.lt_pow_succ_log_self (by decide) (8 * d * C)
  have hpow_mul : 2 ^ (j + s) = 2 ^ s * 2 ^ j := by rw [pow_add, mul_comm]
  have h8d : 8 * d * (c₁ ^ 2 * j) < 2 ^ (j + s) := by
    calc 8 * d * (c₁ ^ 2 * j) ≤ 8 * d * (C * 2 ^ j) := Nat.mul_le_mul_left _ h1
      _ = (8 * d * C) * 2 ^ j := by ring
      _ < 2 ^ s * 2 ^ j := Nat.mul_lt_mul_of_pos_right hs_gt (Nat.two_pow_pos j)
      _ = 2 ^ (j + s) := hpow_mul.symm
  have h2j : d * c₂ ^ 2 * (j + s) ≤ 2 * d * c₂ ^ 2 * j := by
    have : j + s ≤ 2 * j := by omega
    calc d * c₂ ^ 2 * (j + s) ≤ d * c₂ ^ 2 * (2 * j) := Nat.mul_le_mul_left _ this
      _ = 2 * d * c₂ ^ 2 * j := by ring
  have hlt_sq : (2 * d * j) * (4 * c₁ ^ 2) < (2 * d * j) * c₂ ^ 2 := by
    have hL : (2 * d * j) * (4 * c₁ ^ 2) = 8 * d * (c₁ ^ 2 * j) := by ring
    have hR : (2 * d * j) * c₂ ^ 2 = 2 * d * c₂ ^ 2 * j := by ring
    rw [hL, hR]
    exact h8d.trans (h2.trans_le h2j)
  have h4sq : 4 * c₁ ^ 2 < c₂ ^ 2 := Nat.lt_of_mul_lt_mul_left hlt_sq
  have h2c : 2 * c₁ < c₂ := by nlinarith
  have hc2_lt : c₂ < 2 * a := by omega
  have hc2_sq : c₂ ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  calc 2 ^ (j + s) < d * c₂ ^ 2 * (j + s) := h2
    _ ≤ d * (4 * a ^ 2) * (j + s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc2_sq)
    _ = 4 * d * a ^ 2 * (j + s) := by ring

/-- Supercritical window short-difference forcing: on `[5 * n, 6 * n]` (`n ≥ N(d, s)`), dense
stride-`s` annuli force more than `2 ^ (4 * n) / (192 * d * s)` short Sidon pairs of difference at
most `2 ^ (4 * n)` inside `S ∩ (2 ^ (5 * n), 2 ^ (6 * n)]`. -/
def H1 : Prop :=
  ∀ d s : ℕ, 0 < d → 0 < s → ∃ N : ℕ, 0 < N ∧
    ∀ n : ℕ, N ≤ n → ∀ S : Finset ℕ, IsSidon (S : Set ℕ) →
      (∀ j : ℕ, 5 * n ≤ j → j + s ≤ 6 * n →
        2 ^ (j + s) <
          4 * d * (S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s))).card ^ 2 * (j + s)) →
      let W := S.filter (fun x => 2 ^ (5 * n) < x ∧ x ≤ 2 ^ (6 * n))
      2 ^ (4 * n) < (192 * d * s) *
        ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + 2 ^ (4 * n))).card

/-- Global finite `C`-regular Sidon dichotomy: below a sufficiently large horizon `K ≥ J`, every
`C`-regular Sidon set `S ⊆ [1, 2 ^ K]` either achieves `d * c_j ^ 2 * j ≤ 2 ^ j` on `[J, K]` or
has a late window `[5 * n, 6 * n] ⊆ [J, K]` (`n ≥ N`) with depleted short-pair count. -/
def H2 : Prop :=
  ∀ d C J N : ℕ, 0 < d → 0 < C →
    let s := Nat.log 2 (8 * d * C) + 1
    ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (S : Set ℕ) →
      (∀ j ∈ Finset.Icc J K, (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j) →
      (∃ j ∈ Finset.Icc J K, d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ 2 ^ j) ∨
        (∃ n : ℕ, N ≤ n ∧ J ≤ 5 * n ∧ 6 * n ≤ K ∧
          let W := S.filter (fun x => 2 ^ (5 * n) < x ∧ x ≤ 2 ^ (6 * n))
          (192 * d * s) *
            ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + 2 ^ (4 * n))).card ≤
            2 ^ (4 * n))

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2.H1 := by
  intro hH1 hH2 d C J hd
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · exact ⟨J, le_rfl, fun S _ _ hreg => degenerate_zero_ceiling d J S hreg⟩
  · let s := Nat.log 2 (8 * d * C) + 1
    have hs_pos : 0 < s := Nat.succ_pos _
    obtain ⟨N, _, hforce⟩ := hH1 d s hd hs_pos
    let N₁ := max N (max J s)
    obtain ⟨K, hKJ, hdich⟩ := hH2 d C J N₁ hd hC
    refine ⟨K, hKJ, fun S hsub hsid hreg => ?_⟩
    rcases hdich S hsub hsid hreg with hgood | ⟨n, hnN₁, hJ5n, h6nK, hdepl⟩
    · exact hgood
    · by_contra hnone
      have hlow : ∀ j ∈ Finset.Icc J K, 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j := by
        intro j hj
        exact Nat.lt_of_not_ge (fun hle => hnone ⟨j, hj, hle⟩)
      have hann := regular_stride_annulus_finset hreg hlow
      have hnN : N ≤ n := (le_max_left _ _).trans hnN₁
      have hnJ : J ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnN₁
      have hns : s ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hnN₁
      have hwin : ∀ j : ℕ, 5 * n ≤ j → j + s ≤ 6 * n →
          2 ^ (j + s) <
            4 * d * (S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s))).card ^ 2 * (j + s) := by
        intro j hj5 hj6
        apply hann j
        · have : max J (max s 1) ≤ n := by omega
          omega
        · omega
      have hmany := hforce n hnN S hsid hwin
      exact (Nat.not_lt_of_ge hdepl) hmany

/-- Soundness check: the parent statement `R2.H1` directly implies `H2`, confirming that `H2`
introduces zero over-strengthening. -/
theorem soundness_H2 (parent : OMA.R_Erdos1191_erdos_1191_parts_i_R2.H1) : H2 := by
  intro d C J _N hd _hC
  dsimp only
  obtain ⟨K, hKJ, hK⟩ := parent d C J hd
  refine ⟨K, hKJ, fun S hsub hsid hreg => Or.inl (hK S hsub hsid hreg)⟩

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2
