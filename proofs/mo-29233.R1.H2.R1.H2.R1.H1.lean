import OMAReductions.R_mo_29233_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_mo_29233_R1_H2_R1_H2_R1.H1`: `r^3 * X_2 ≤ 2 * X_0^3` and `leIneqRB1`.
-/

noncomputable section

namespace WangMod3b

open Finset BigOperators Real

-- ### Part 1: The 6 `X_m` power-sum inequalities (`cwang11.tex` lines 1690–1794)

def Xsum (m n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 n, (k : ℝ) ^ m * r ^ k

def Ssum (m N : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ range N, (k : ℝ) ^ m * r ^ k

lemma Xsum_eq_Ssum (m n : ℕ) (r : ℝ) (hm : 1 ≤ m) :
    Xsum m n r = Ssum m (n + 1) r := by
  unfold Xsum Ssum
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
  rw [Nat.cast_zero, zero_pow (by omega), zero_mul, zero_add]
  congr 1

lemma Xsum_zero_eq_Ssum (n : ℕ) (r : ℝ) :
    Xsum 0 n r = Ssum 0 (n + 1) r - 1 := by
  unfold Xsum Ssum
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  congr 1

lemma Ssum_closed_0 (N : ℕ) (r : ℝ) :
    (1 - r) * Ssum 0 N r = 1 - r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    simp only [pow_zero, one_mul]; ring

lemma Ssum_closed_1 (N : ℕ) (r : ℝ) :
    (1 - r) ^ 2 * Ssum 1 N r = r + (-r - (N : ℝ) + (N : ℝ) * r) * r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast; ring

lemma Ssum_closed_2 (N : ℕ) (r : ℝ) :
    (1 - r) ^ 3 * Ssum 2 N r =
      (r + r ^ 2) + (-r - r ^ 2 - 2 * (N : ℝ) * r + 2 * (N : ℝ) * r ^ 2 -
        (N : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 * r - (N : ℝ) ^ 2 * r ^ 2) * r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast; ring

lemma Ssum_closed_3 (N : ℕ) (r : ℝ) :
    (1 - r) ^ 4 * Ssum 3 N r =
      (r + 4 * r ^ 2 + r ^ 3) +
      (-r - 4 * r ^ 2 - r ^ 3 - 3 * (N : ℝ) * r + 3 * (N : ℝ) * r ^ 3 -
        3 * (N : ℝ) ^ 2 * r + 6 * (N : ℝ) ^ 2 * r ^ 2 - 3 * (N : ℝ) ^ 2 * r ^ 3 -
        (N : ℝ) ^ 3 + 3 * (N : ℝ) ^ 3 * r - 3 * (N : ℝ) ^ 3 * r ^ 2 + (N : ℝ) ^ 3 * r ^ 3) * r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast; ring

lemma Ssum_closed_4 (N : ℕ) (r : ℝ) :
    (1 - r) ^ 5 * Ssum 4 N r =
      (r + 11 * r ^ 2 + 11 * r ^ 3 + r ^ 4) +
      (-r - 11 * r ^ 2 - 11 * r ^ 3 - r ^ 4 - 4 * (N : ℝ) * r - 12 * (N : ℝ) * r ^ 2 +
        12 * (N : ℝ) * r ^ 3 + 4 * (N : ℝ) * r ^ 4 - 6 * (N : ℝ) ^ 2 * r + 6 * (N : ℝ) ^ 2 * r ^ 2 +
        6 * (N : ℝ) ^ 2 * r ^ 3 - 6 * (N : ℝ) ^ 2 * r ^ 4 - 4 * (N : ℝ) ^ 3 * r +
        12 * (N : ℝ) ^ 3 * r ^ 2 - 12 * (N : ℝ) ^ 3 * r ^ 3 + 4 * (N : ℝ) ^ 3 * r ^ 4 -
        (N : ℝ) ^ 4 + 4 * (N : ℝ) ^ 4 * r - 6 * (N : ℝ) ^ 4 * r ^ 2 + 4 * (N : ℝ) ^ 4 * r ^ 3 -
        (N : ℝ) ^ 4 * r ^ 4) * r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast; ring

lemma Ssum_closed_5 (N : ℕ) (r : ℝ) :
    (1 - r) ^ 6 * Ssum 5 N r =
      (r + 26 * r ^ 2 + 66 * r ^ 3 + 26 * r ^ 4 + r ^ 5) +
      (-r - 26 * r ^ 2 - 66 * r ^ 3 - 26 * r ^ 4 - r ^ 5 - 5 * (N : ℝ) * r - 50 * (N : ℝ) * r ^ 2 +
        50 * (N : ℝ) * r ^ 4 + 5 * (N : ℝ) * r ^ 5 - 10 * (N : ℝ) ^ 2 * r - 20 * (N : ℝ) ^ 2 * r ^ 2 +
        60 * (N : ℝ) ^ 2 * r ^ 3 - 20 * (N : ℝ) ^ 2 * r ^ 4 - 10 * (N : ℝ) ^ 2 * r ^ 5 -
        10 * (N : ℝ) ^ 3 * r + 20 * (N : ℝ) ^ 3 * r ^ 2 - 20 * (N : ℝ) ^ 3 * r ^ 4 +
        10 * (N : ℝ) ^ 3 * r ^ 5 - 5 * (N : ℝ) ^ 4 * r + 20 * (N : ℝ) ^ 4 * r ^ 2 -
        30 * (N : ℝ) ^ 4 * r ^ 3 + 20 * (N : ℝ) ^ 4 * r ^ 4 - 5 * (N : ℝ) ^ 4 * r ^ 5 -
        (N : ℝ) ^ 5 + 5 * (N : ℝ) ^ 5 * r - 10 * (N : ℝ) ^ 5 * r ^ 2 + 10 * (N : ℝ) ^ 5 * r ^ 3 -
        5 * (N : ℝ) ^ 5 * r ^ 4 + (N : ℝ) ^ 5 * r ^ 5) * r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast; ring

lemma Ssum_closed_6 (N : ℕ) (r : ℝ) :
    (1 - r) ^ 7 * Ssum 6 N r =
      (r + 57 * r ^ 2 + 302 * r ^ 3 + 302 * r ^ 4 + 57 * r ^ 5 + r ^ 6) +
      (-r - 57 * r ^ 2 - 302 * r ^ 3 - 302 * r ^ 4 - 57 * r ^ 5 - r ^ 6 - 6 * (N : ℝ) * r -
        150 * (N : ℝ) * r ^ 2 - 240 * (N : ℝ) * r ^ 3 + 240 * (N : ℝ) * r ^ 4 + 150 * (N : ℝ) * r ^ 5 +
        6 * (N : ℝ) * r ^ 6 - 15 * (N : ℝ) ^ 2 * r - 135 * (N : ℝ) ^ 2 * r ^ 2 + 150 * (N : ℝ) ^ 2 * r ^ 3 +
        150 * (N : ℝ) ^ 2 * r ^ 4 - 135 * (N : ℝ) ^ 2 * r ^ 5 - 15 * (N : ℝ) ^ 2 * r ^ 6 -
        20 * (N : ℝ) ^ 3 * r - 20 * (N : ℝ) ^ 3 * r ^ 2 + 160 * (N : ℝ) ^ 3 * r ^ 3 -
        160 * (N : ℝ) ^ 3 * r ^ 4 + 20 * (N : ℝ) ^ 3 * r ^ 5 + 20 * (N : ℝ) ^ 3 * r ^ 6 -
        15 * (N : ℝ) ^ 4 * r + 45 * (N : ℝ) ^ 4 * r ^ 2 - 30 * (N : ℝ) ^ 4 * r ^ 3 -
        30 * (N : ℝ) ^ 4 * r ^ 4 + 45 * (N : ℝ) ^ 4 * r ^ 5 - 15 * (N : ℝ) ^ 4 * r ^ 6 -
        6 * (N : ℝ) ^ 5 * r + 30 * (N : ℝ) ^ 5 * r ^ 2 - 60 * (N : ℝ) ^ 5 * r ^ 3 +
        60 * (N : ℝ) ^ 5 * r ^ 4 - 30 * (N : ℝ) ^ 5 * r ^ 5 + 6 * (N : ℝ) ^ 5 * r ^ 6 -
        (N : ℝ) ^ 6 + 6 * (N : ℝ) ^ 6 * r - 15 * (N : ℝ) ^ 6 * r ^ 2 + 20 * (N : ℝ) ^ 6 * r ^ 3 -
        15 * (N : ℝ) ^ 6 * r ^ 4 + 6 * (N : ℝ) ^ 6 * r ^ 5 - (N : ℝ) ^ 6 * r ^ 6) * r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast; ring

lemma Ssum_closed_7 (N : ℕ) (r : ℝ) :
    (1 - r) ^ 8 * Ssum 7 N r =
      (r + 120 * r ^ 2 + 1191 * r ^ 3 + 2416 * r ^ 4 + 1191 * r ^ 5 + 120 * r ^ 6 + r ^ 7) +
      (-r - 120 * r ^ 2 - 1191 * r ^ 3 - 2416 * r ^ 4 - 1191 * r ^ 5 - 120 * r ^ 6 - r ^ 7 -
        7 * (N : ℝ) * r - 392 * (N : ℝ) * r ^ 2 - 1715 * (N : ℝ) * r ^ 3 + 1715 * (N : ℝ) * r ^ 5 +
        392 * (N : ℝ) * r ^ 6 + 7 * (N : ℝ) * r ^ 7 - 21 * (N : ℝ) ^ 2 * r - 504 * (N : ℝ) ^ 2 * r ^ 2 -
        315 * (N : ℝ) ^ 2 * r ^ 3 + 1680 * (N : ℝ) ^ 2 * r ^ 4 - 315 * (N : ℝ) ^ 2 * r ^ 5 -
        504 * (N : ℝ) ^ 2 * r ^ 6 - 21 * (N : ℝ) ^ 2 * r ^ 7 - 35 * (N : ℝ) ^ 3 * r -
        280 * (N : ℝ) ^ 3 * r ^ 2 + 665 * (N : ℝ) ^ 3 * r ^ 3 - 665 * (N : ℝ) ^ 3 * r ^ 5 +
        280 * (N : ℝ) ^ 3 * r ^ 6 + 35 * (N : ℝ) ^ 3 * r ^ 7 - 35 * (N : ℝ) ^ 4 * r +
        315 * (N : ℝ) ^ 4 * r ^ 3 - 560 * (N : ℝ) ^ 4 * r ^ 4 + 315 * (N : ℝ) ^ 4 * r ^ 5 -
        35 * (N : ℝ) ^ 4 * r ^ 7 - 21 * (N : ℝ) ^ 5 * r + 84 * (N : ℝ) ^ 5 * r ^ 2 -
        105 * (N : ℝ) ^ 5 * r ^ 3 + 105 * (N : ℝ) ^ 5 * r ^ 5 - 84 * (N : ℝ) ^ 5 * r ^ 6 +
        21 * (N : ℝ) ^ 5 * r ^ 7 - 7 * (N : ℝ) ^ 6 * r + 42 * (N : ℝ) ^ 6 * r ^ 2 -
        105 * (N : ℝ) ^ 6 * r ^ 3 + 140 * (N : ℝ) ^ 6 * r ^ 4 - 105 * (N : ℝ) ^ 6 * r ^ 5 +
        42 * (N : ℝ) ^ 6 * r ^ 6 - 7 * (N : ℝ) ^ 6 * r ^ 7 - (N : ℝ) ^ 7 + 7 * (N : ℝ) ^ 7 * r -
        21 * (N : ℝ) ^ 7 * r ^ 2 + 35 * (N : ℝ) ^ 7 * r ^ 3 - 35 * (N : ℝ) ^ 7 * r ^ 4 +
        21 * (N : ℝ) ^ 7 * r ^ 5 - 7 * (N : ℝ) ^ 7 * r ^ 6 + (N : ℝ) ^ 7 * r ^ 7) * r ^ N := by
  unfold Ssum
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast; ring

/-- Continuity extension helper: if a continuous function `f : ℝ → ℝ` is `≥ 0` on `(0, 1)`,
    then it is also `≥ 0` at `r = 1`! -/
private lemma nonneg_on_Ioc_of_Ioo {f : ℝ → ℝ} (hcont : Continuous f)
    (hIoo : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ f r) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 ≤ f r := by
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact hIoo r hr0 hlt
  · have htend : Filter.Tendsto (fun k : ℕ => f (1 - 1 / ((k : ℝ) + 2))) Filter.atTop (nhds (f 1)) := by
      have harg : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using this
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      exact (hcont.continuousAt).tendsto.comp harg
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k => by
      apply hIoo
      · have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      · have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith)

/-- **Inequality (1693) (`eqIneqR2_000`):** `3 * r^2 * X_2 ≥ X_0^3` for all `n ≥ 1`, `r ∈ (0, 1]`. -/
theorem eqIneqR2_000 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Xsum 0 n r ^ 3 ≤ 3 * r ^ 2 * Xsum 2 n r := by
  -- Express `3 * r^2 * X_2 - X_0^3 = ∑_{k=3}^{3n} coeff(k) * r^k`
  -- where for `k ≤ n + 2`, `coeff(k) ≥ 0`, and for `k > n + 2`, `coeff(k) ≤ 0`!
  let S3 := (Icc 1 n) ×ˢ (Icc 1 n) ×ˢ (Icc 1 n)
  let cnt (k : ℕ) : ℕ := (S3.filter fun t => t.1 + t.2.1 + t.2.2 = k).card
  have hX03 : ∀ x : ℝ, Xsum 0 n x ^ 3 = ∑ k ∈ range (3 * n + 1), (cnt k : ℝ) * x ^ k := by
    intro x
    have hpow : Xsum 0 n x ^ 3 = ∑ t ∈ S3, x ^ (t.1 + t.2.1 + t.2.2) := by
      unfold Xsum
      simp only [pow_zero, one_mul, pow_three]
      dsimp only [S3]
      simp only [sum_product, sum_mul, mul_sum]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      apply sum_congr rfl; intro c _
      rw [pow_add, pow_add]; ring
    rw [hpow]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2) (t := range (3 * n + 1))
      (fun t ht => by
        simp only [S3, mem_product, mem_Icc] at ht
        rw [mem_range]; omega)]
    apply sum_congr rfl
    intro k _
    have hcongr : ∑ y ∈ S3.filter (fun t => t.1 + t.2.1 + t.2.2 = k), x ^ (y.1 + y.2.1 + y.2.2) =
        ∑ _y ∈ S3.filter (fun t => t.1 + t.2.1 + t.2.2 = k), x ^ k :=
      sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    rw [hcongr, sum_const, nsmul_eq_mul]
  have hX2 : ∀ x : ℝ, 3 * x ^ 2 * Xsum 2 n x =
      ∑ k ∈ range (3 * n + 1), (if 3 ≤ k ∧ k ≤ n + 2 then (3 * ((k : ℝ) - 2) ^ 2) else 0) * x ^ k := by
    intro x
    unfold Xsum
    rw [mul_sum]
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite, sum_const_zero, add_zero]
    symm
    apply sum_bij (fun k _ => k - 2)
    · intro k hk; simp only [mem_filter, mem_range] at hk; rw [mem_Icc]; omega
    · intro k1 hk1 k2 hk2 h; simp only [mem_filter, mem_range] at hk1 hk2; omega
    · intro j hj; rw [mem_Icc] at hj
      exact ⟨j + 2, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      have hksub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
      have hxpow : x ^ k = x ^ (k - 2) * x ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hxpow, hksub]
      ring
  -- Upper bound `cnt k ≤ (k - 1) * (k - 2) / 2` for all `k ≥ 3`:
  have hcnt_le : ∀ k, 3 ≤ k → 2 * cnt k ≤ (k - 1) * (k - 2) := by
    intro k hk
    -- Injection `(a, b, c) ↦ (a, b)` into `{(a, b) | 1 ≤ a ≤ k - 2, 1 ≤ b ≤ k - 1 - a}`
    let T := (Icc 1 (k - 2)).sigma fun a => Icc 1 (k - 1 - a)
    have hcard_le : cnt k ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun t => ⟨t.1, t.2.1⟩)
      · intro t ht
        simp only [mem_coe, mem_filter, S3, mem_product, mem_Icc] at ht
        simp only [mem_coe, T, mem_sigma, mem_Icc]; omega
      · intro t1 ht1 t2 ht2 h
        simp only [mem_coe, mem_filter] at ht1 ht2
        have h1 : t1.1 = t2.1 := congr_arg Sigma.fst h
        have h2 : t1.2.1 = t2.2.1 := by
          have := congr_arg Sigma.snd h
          simpa [h1] using this
        have h3 : t1.2.2 = t2.2.2 := by omega
        ext <;> assumption
    have hT_card : 2 * T.card = (k - 1) * (k - 2) := by
      rw [card_sigma]
      have hsum : ∀ m : ℕ, 2 * ∑ a ∈ Icc 1 m, (m + 1 - a) = (m + 1) * m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp [mem_Icc]; omega,
            sum_insert (by simp [mem_Icc]), show m + 1 + 1 - (m + 1) = 1 by omega]
          have hshift : ∑ a ∈ Icc 1 m, (m + 1 + 1 - a) = ∑ a ∈ Icc 1 m, ((m + 1 - a) + 1) := by
            apply sum_congr rfl; intro a ha; rw [mem_Icc] at ha; omega
          rw [hshift, sum_add_distrib, sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, smul_eq_mul, mul_one]
          nlinarith
      have h1 : ∑ a ∈ Icc 1 (k - 2), (Icc 1 (k - 1 - a)).card = ∑ a ∈ Icc 1 (k - 2), (k - 2 + 1 - a) := by
        apply sum_congr rfl; intro a ha; rw [mem_Icc] at ha; rw [Nat.card_Icc]; omega
      rw [h1, hsum (k - 2), show k - 2 + 1 = k - 1 by omega]
    omega
  -- Now compare term-by-term with `r ^ (n + 2)`!
  have hdiff : 3 * r ^ 2 * Xsum 2 n r - Xsum 0 n r ^ 3 =
      ∑ k ∈ range (3 * n + 1),
        ((if 3 ≤ k ∧ k ≤ n + 2 then (3 * ((k : ℝ) - 2) ^ 2) else 0) - (cnt k : ℝ)) * r ^ k := by
    rw [hX2 r, hX03 r, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  have hterm_ge : ∀ k ∈ range (3 * n + 1),
      ((if 3 ≤ k ∧ k ≤ n + 2 then (3 * ((k : ℝ) - 2) ^ 2) else 0) - (cnt k : ℝ)) * r ^ (n + 2) ≤
      ((if 3 ≤ k ∧ k ≤ n + 2 then (3 * ((k : ℝ) - 2) ^ 2) else 0) - (cnt k : ℝ)) * r ^ k := by
    intro k _
    by_cases hk : k ≤ n + 2
    · have hr_ge : r ^ (n + 2) ≤ r ^ k := pow_le_pow_of_le_one (le_of_lt hr0) hr1 hk
      by_cases hk3 : 3 ≤ k
      · rw [if_pos ⟨hk3, hk⟩]
        have hcnt := hcnt_le k hk3
        have hcoeff_nn : 0 ≤ (3 * ((k : ℝ) - 2) ^ 2) - (cnt k : ℝ) := by
          have hcntR : 2 * (cnt k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hcnt
          have hsub2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
          have h1 : ((k - 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 := by
            have : k - 1 = (k - 2) + 1 := by omega
            rw [this]; push_cast; ring
          have h2 : (1 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 2)
          nlinarith
        exact mul_le_mul_of_nonneg_left hr_ge hcoeff_nn
      · have hcnt0 : cnt k = 0 := by
          dsimp only [cnt]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t ht; simp only [S3, mem_product, mem_Icc] at ht; omega
        rw [if_neg (by omega), hcnt0]; simp
    · push Not at hk
      rw [if_neg (by omega), zero_sub]
      have hr_le : r ^ k ≤ r ^ (n + 2) := pow_le_pow_of_le_one (le_of_lt hr0) hr1 (by omega)
      have hcnt_nn : (0 : ℝ) ≤ (cnt k : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hsum_ge : (∑ k ∈ range (3 * n + 1),
        ((if 3 ≤ k ∧ k ≤ n + 2 then (3 * ((k : ℝ) - 2) ^ 2) else 0) - (cnt k : ℝ))) * r ^ (n + 2) ≤
      3 * r ^ 2 * Xsum 2 n r - Xsum 0 n r ^ 3 := by
    rw [hdiff, sum_mul]
    exact sum_le_sum hterm_ge
  -- Evaluate the coefficient sum at `r = 1`: `3 * ∑_{k=1}^n k^2 - n^3 = n*(3n+1)/2 ≥ 0`!
  have hsum_at_1 : ∑ k ∈ range (3 * n + 1),
      ((if 3 ≤ k ∧ k ≤ n + 2 then (3 * ((k : ℝ) - 2) ^ 2) else 0) - (cnt k : ℝ)) =
      3 * Xsum 2 n 1 - Xsum 0 n 1 ^ 3 := by
    have h1 := hX2 1
    have h2 := hX03 1
    simp only [one_pow, mul_one] at h1 h2
    rw [h1, h2, ← sum_sub_distrib]
  have hX0_1 : Xsum 0 n 1 = (n : ℝ) := by
    unfold Xsum; simp [Nat.card_Icc]
  have hX2_1 : 6 * Xsum 2 n 1 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    unfold Xsum
    simp only [one_pow, mul_one]
    clear hn hdiff hterm_ge hsum_ge hsum_at_1 hX0_1 hX03 hX2 hcnt_le
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp [mem_Icc]; omega,
        sum_insert (by simp [mem_Icc]), mul_add, ih]
      push_cast; ring
  have hpos1 : 0 ≤ 3 * Xsum 2 n 1 - Xsum 0 n 1 ^ 3 := by
    rw [hX0_1]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hX2_1]
  have hr_pow_nn : 0 ≤ r ^ (n + 2) := pow_nonneg (le_of_lt hr0) (n + 2)
  rw [hsum_at_1] at hsum_ge
  nlinarith

/-- **Inequality (1694) (`eqIneqR000_2`):** `r^2 * X_2 ≤ (r + 1) * X_0^3` for all `n ≥ 1`, `r ∈ (0, 1]`. -/
theorem eqIneqR000_2 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * Xsum 2 n r ≤ (r + 1) * Xsum 0 n r ^ 3 := by
  have hcont : Continuous (fun r => (r + 1) * Xsum 0 n r ^ 3 - r ^ 2 * Xsum 2 n r) := by
    unfold Xsum; fun_prop
  suffices h : 0 ≤ (r + 1) * Xsum 0 n r ^ 3 - r ^ 2 * Xsum 2 n r by linarith
  apply nonneg_on_Ioc_of_Ioo hcont _ hr0 hr1
  intro r hr0 hr1
  have h1mr : 0 < (1 - r) ^ 3 := pow_pos (by linarith) 3
  -- Prove `(1 - r)^3 * ((r+1)*X_0^3 - r^2*X_2) = (1 - r)^3 * r^(n+3) * ∑_{k=0}^{2n-1} a_k r^k`!
  let ak : ℕ → ℝ := fun k =>
    if k < n then (((n : ℝ) + (k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2)
    else (2 * (n : ℝ) - (k : ℝ) - 1) ^ 2
  have hak_nn : ∀ k < 2 * n, 0 ≤ ak k := by
    intro k hk
    dsimp only [ak]
    split_ifs with hkn
    · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    · exact sq_nonneg _
  have hid : (1 - r) ^ 3 * ((r + 1) * Xsum 0 n r ^ 3 - r ^ 2 * Xsum 2 n r) =
      (1 - r) ^ 3 * (r ^ (n + 3) * ∑ k ∈ range (2 * n), ak k * r ^ k) := by
    -- Split RHS sum into `range n` and `Ico n (2 * n)`!
    have hrhs_split : ∑ k ∈ range (2 * n), ak k * r ^ k =
        (∑ k ∈ range n, (((n : ℝ) + (k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k) +
        (∑ k ∈ Ico n (2 * n), (2 * (n : ℝ) - (k : ℝ) - 1) ^ 2 * r ^ k) := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n), ← range_eq_Ico]
      congr 1
      · apply sum_congr rfl; intro k hk; rw [mem_range] at hk; simp [ak, hk]
      · apply sum_congr rfl; intro k hk; rw [mem_Ico] at hk; simp [ak, show ¬ k < n by omega]
    -- Express both sums in terms of `Ssum 0, 1, 2`!
    have hpart1 : ∑ k ∈ range n, (((n : ℝ) + (k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k =
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 2) * Ssum 0 n r + (2 * (n : ℝ) - 4) * Ssum 1 n r - 2 * Ssum 2 n r := by
      unfold Ssum; simp_rw [mul_sum]; rw [← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro k _; ring
    have hpart2 : ∑ k ∈ Ico n (2 * n), (2 * (n : ℝ) - (k : ℝ) - 1) ^ 2 * r ^ k =
        (2 * (n : ℝ) - 1) ^ 2 * (Ssum 0 (2 * n) r - Ssum 0 n r) -
        2 * (2 * (n : ℝ) - 1) * (Ssum 1 (2 * n) r - Ssum 1 n r) +
        (Ssum 2 (2 * n) r - Ssum 2 n r) := by
      have hico : ∀ m, ∑ k ∈ Ico n (2 * n), (k : ℝ) ^ m * r ^ k = Ssum m (2 * n) r - Ssum m n r := fun m => by
        unfold Ssum
        rw [range_eq_Ico, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n)]
        ring
      rw [← hico 0, ← hico 1, ← hico 2]
      simp_rw [mul_sum]; rw [← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    rw [hrhs_split, hpart1, hpart2, Xsum_zero_eq_Ssum, Xsum_eq_Ssum 2 n r (by decide)]
    have h0n := Ssum_closed_0 n r; have h1n := Ssum_closed_1 n r; have h2n := Ssum_closed_2 n r
    have h02 := Ssum_closed_0 (2 * n) r; have h12 := Ssum_closed_1 (2 * n) r; have h22 := Ssum_closed_2 (2 * n) r
    have h0s := Ssum_closed_0 (n + 1) r; have h2s := Ssum_closed_2 (n + 1) r
    have hr2n : r ^ (2 * n) = (r ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    have hrn1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    have hrn3 : r ^ (n + 3) = r ^ n * r ^ 3 := pow_add r n 3
    have hN2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    have hNs : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hr2n] at h02 h12 h22
    rw [hN2] at h12 h22
    rw [hrn1] at h0s h2s
    rw [hNs] at h2s
    rw [hrn3]
    set rn := r ^ n
    have hX0c : (1 - r) * (Ssum 0 (n + 1) r - 1) = r - rn * r := by linear_combination h0s
    have hX03c : (1 - r) ^ 3 * (Ssum 0 (n + 1) r - 1) ^ 3 = (r - rn * r) ^ 3 := by
      rw [← mul_pow, hX0c]
    have h1n' : (1 - r) ^ 3 * Ssum 1 n r = (1 - r) * (r + (-r - (n : ℝ) + (n : ℝ) * r) * rn) := by
      linear_combination (1 - r) * h1n
    have h0n' : (1 - r) ^ 3 * Ssum 0 n r = (1 - r) ^ 2 * (1 - rn) := by
      linear_combination (1 - r) ^ 2 * h0n
    have h12' : (1 - r) ^ 3 * Ssum 1 (2 * n) r = (1 - r) * (r + (-r - 2 * (n : ℝ) + 2 * (n : ℝ) * r) * rn ^ 2) := by
      linear_combination (1 - r) * h12
    have h02' : (1 - r) ^ 3 * Ssum 0 (2 * n) r = (1 - r) ^ 2 * (1 - rn ^ 2) := by
      linear_combination (1 - r) ^ 2 * h02
    linear_combination (r + 1) * hX03c - r ^ 2 * h2s
      - rn * r ^ 3 * (((n : ℝ) ^ 2 + 2 * (n : ℝ) - 2) - (2 * (n : ℝ) - 1) ^ 2) * h0n'
      - rn * r ^ 3 * ((2 * (n : ℝ) - 4) + 2 * (2 * (n : ℝ) - 1)) * h1n'
      - rn * r ^ 3 * (-3) * h2n
      - rn * r ^ 3 * ((2 * (n : ℝ) - 1) ^ 2) * h02'
      - rn * r ^ 3 * (-2 * (2 * (n : ℝ) - 1)) * h12'
      - rn * r ^ 3 * h22
  have hrhs_nn : 0 ≤ (1 - r) ^ 3 * (r ^ (n + 3) * ∑ k ∈ range (2 * n), ak k * r ^ k) :=
    mul_nonneg (le_of_lt h1mr) (mul_nonneg (pow_nonneg (le_of_lt hr0) _)
      (sum_nonneg fun k hk => mul_nonneg (hak_nn k (mem_range.mp hk)) (pow_nonneg (le_of_lt hr0) k)))
  rw [← hid] at hrhs_nn
  exact nonneg_of_mul_nonneg_right hrhs_nn h1mr

-- ### Part 2: `leIneqRB1` (`cwang11.tex` lines 1796–1843)

/-- Key hyperbolic inequality `x^3 * cosh x ≤ sinh^3 x` for all `x ≥ 0` (via power series of
    `4 * sinh^3 x = sinh(3x) - 3 sinh x` vs `4 * x^3 * cosh x`, 15 lines!). -/
private lemma cube_mul_cosh_le_sinh_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 * Real.cosh x ≤ Real.sinh x ^ 3 := by
  have h4s : 4 * Real.sinh x ^ 3 = Real.sinh (3 * x) - 3 * Real.sinh x := by
    simp only [Real.sinh_eq]
    have e3 : Real.exp (3 * x) = Real.exp x ^ 3 := by simpa using Real.exp_nat_mul x 3
    have em3 : Real.exp (-(3 * x)) = Real.exp (-x) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [e3, em3]
    linear_combination -(3 / 2 : ℝ) * (Real.exp x - Real.exp (-x)) * hprod
  -- Power series of `sinh y`: `∑' k, y^(2k+1) / (2k+1)!`
  have hsinh_tsum : ∀ y : ℝ, HasSum (fun k : ℕ => y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sinh y) := by
    intro y
    have hp : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
    have hm : HasSum (fun n : ℕ => (-y) ^ n / (n.factorial : ℝ)) (Real.exp (-y)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-y)
    -- Split `exp y - exp (-y) = 2 * sinh y` into odd terms!
    have hsub := hp.sub hm
    have hdiv : HasSum (fun n : ℕ => (y ^ n / (n.factorial : ℝ) - (-y) ^ n / (n.factorial : ℝ)) / 2) (Real.sinh y) := by
      rw [Real.sinh_eq]
      exact hsub.div_const 2
    -- Every even term is 0, odd term `2k+1` is `y^(2k+1) / (2k+1)!`!
    have hcomp := (Function.Injective.hasSum_iff
      (f := fun n : ℕ => (y ^ n / (n.factorial : ℝ) - (-y) ^ n / (n.factorial : ℝ)) / 2)
      (g := fun k : ℕ => 2 * k + 1) (fun a b h => by dsimp only at h; omega) (by
      intro n hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [Even.neg_pow ⟨k, rfl⟩]; ring
      · exact absurd ⟨k, rfl⟩ hn)).mpr hdiv
    refine hcomp.congr_fun fun k => ?_
    simp only [Function.comp_def]
    rw [Odd.neg_pow ⟨k, rfl⟩]
    ring
  -- Power series of `cosh x`: `∑' k, x^(2k) / (2k)!`
  have hcosh_tsum : HasSum (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh x) := by
    have hp : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
    have hm : HasSum (fun n : ℕ => (-x) ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
    have hadd := (hp.add hm).div_const 2
    rw [← Real.cosh_eq] at hadd
    have hcomp := (Function.Injective.hasSum_iff
      (f := fun n : ℕ => (x ^ n / (n.factorial : ℝ) + (-x) ^ n / (n.factorial : ℝ)) / 2)
      (g := fun k : ℕ => 2 * k) (fun a b h => by dsimp only at h; omega) (by
      intro n hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd ⟨k, (by dsimp only; omega)⟩ hn
      · rw [Odd.neg_pow ⟨k, rfl⟩]; ring)).mpr hadd
    refine hcomp.congr_fun fun k => ?_
    simp only [Function.comp_def]
    rw [Even.neg_pow ⟨k, by omega⟩]; ring
  -- Shift `hcosh_tsum` by 1 so both sums index `k ≥ 1` (`2k+1` exponent)!
  have h1 := (hsinh_tsum (3 * x)).sub ((hsinh_tsum x).mul_left 3)
  have h2_shift : HasSum (fun k : ℕ => if k = 0 then (0 : ℝ) else 4 * x ^ (2 * k + 1) / ((2 * k - 2).factorial : ℝ))
      (4 * x ^ 3 * Real.cosh x) := by
    have hmul := hcosh_tsum.mul_left (4 * x ^ 3)
    refine (hasSum_nat_add_iff' 1 (f := fun k : ℕ =>
      if k = 0 then (0 : ℝ) else 4 * x ^ (2 * k + 1) / ((2 * k - 2).factorial : ℝ))).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
    refine hmul.congr_fun fun k => ?_
    rw [if_neg (Nat.succ_ne_zero k), show 2 * (k + 1) - 2 = 2 * k by omega,
      show 2 * (k + 1) + 1 = 3 + 2 * k by omega, pow_add]
    ring
  have hdiff := h1.sub h2_shift
  have hterm_nn : ∀ k : ℕ, 0 ≤ (3 * x) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) -
      3 * (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) -
      (if k = 0 then (0 : ℝ) else 4 * x ^ (2 * k + 1) / ((2 * k - 2).factorial : ℝ)) := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), mul_pow, show 2 * (m + 1) - 2 = 2 * m by omega]
      have hfac : ((2 * (m + 1) + 1).factorial : ℝ) =
          ((2 * m + 3 : ℝ) * (2 * m + 2) * (2 * m + 1)) * ((2 * m).factorial : ℝ) := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
          Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hnat : ∀ j : ℕ, 4 * ((2 * j + 3) * (2 * j + 2) * (2 * j + 1)) + 3 ≤ 3 ^ (2 * j + 3) := by
        intro j
        induction j with
        | zero => norm_num
        | succ j ih =>
          have hpow : 3 ^ (2 * (j + 1) + 3) = 9 * 3 ^ (2 * j + 3) := by
            rw [show 2 * (j + 1) + 3 = (2 * j + 3) + 2 by omega, pow_add]; ring
          rw [hpow]
          cases j with
          | zero => norm_num
          | succ k =>
            have h1 : 2 * (k + 2) + 3 ≤ 3 * (2 * (k + 1) + 1) := by omega
            have h2 : 2 * (k + 2) + 2 ≤ 3 * (2 * (k + 1) + 2) := by omega
            have h12 : (2 * (k + 2) + 3) * (2 * (k + 2) + 2) ≤ (3 * (2 * (k + 1) + 1)) * (3 * (2 * (k + 1) + 2)) :=
              Nat.mul_le_mul h1 h2
            have h123 : ((2 * (k + 2) + 3) * (2 * (k + 2) + 2)) * (2 * (k + 2) + 1) ≤
                ((3 * (2 * (k + 1) + 1)) * (3 * (2 * (k + 1) + 2))) * (2 * (k + 1) + 3) :=
              Nat.mul_le_mul h12 (by omega)
            calc 4 * ((2 * (k + 2) + 3) * (2 * (k + 2) + 2) * (2 * (k + 2) + 1)) + 3
                ≤ 4 * (((3 * (2 * (k + 1) + 1)) * (3 * (2 * (k + 1) + 2))) * (2 * (k + 1) + 3)) + 27 := by omega
              _ = 9 * (4 * ((2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1)) + 3) := by ring
              _ ≤ 9 * 3 ^ (2 * (k + 1) + 3) := Nat.mul_le_mul_left 9 ih
      have hcoefR : (4 : ℝ) * ((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) ≤
          (3 : ℝ) ^ (2 * (m + 1) + 1) - 3 := by
        have hnatm : 4 * ((2 * m + 3) * (2 * m + 2) * (2 * m + 1)) + 3 ≤ 3 ^ (2 * (m + 1) + 1) := by
          simpa only [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using hnat m
        have hle : ((4 * ((2 * m + 3) * (2 * m + 2) * (2 * m + 1)) + 3 : ℕ) : ℝ) ≤
            ((3 ^ (2 * (m + 1) + 1) : ℕ) : ℝ) := by exact_mod_cast hnatm
        push_cast at hle; linarith
      have hden_pos : (0 : ℝ) < ((2 * (m + 1) + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hrew : (3 : ℝ) ^ (2 * (m + 1) + 1) * x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ) -
            3 * (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) -
            4 * x ^ (2 * (m + 1) + 1) / ((2 * m).factorial : ℝ) =
          (((3 : ℝ) ^ (2 * (m + 1) + 1) - 3 - 4 * ((2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1))) *
            x ^ (2 * (m + 1) + 1)) / ((2 * (m + 1) + 1).factorial : ℝ) := by
        rw [hfac]
        have hf0 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm0 : (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [hrew]
      apply div_nonneg (mul_nonneg (by linarith) (pow_nonneg hx _)) (le_of_lt hden_pos)
  have hsum_nn : 0 ≤ Real.sinh (3 * x) - 3 * Real.sinh x - 4 * x ^ 3 * Real.cosh x := by
    rw [← hdiff.tsum_eq]
    exact tsum_nonneg hterm_nn
  linarith

/-- Helper: `log(sinh x / x)` has `f(z+h) + f(z-h) - 2 f(z) + 2 f(h) - f(2h) ≤ 0` for `0 < h ≤ z/2`
    (proved via TWO Mean Value Theorems — ZERO triple integrals!). -/
private lemma log_sinh_div_ineq {z h : ℝ} (hh : 0 < h) (h2h : 2 * h ≤ z) :
    let f : ℝ → ℝ := fun x => Real.log (Real.sinh x / x)
    f (z + h) + f (z - h) - 2 * f z + 2 * f h - f (2 * h) ≤ 0 := by
  intro f
  have hsinh_pos : ∀ x : ℝ, 0 < x → 0 < Real.sinh x := fun x hx => Real.sinh_pos_iff.mpr hx
  have hf_d1 : ∀ x : ℝ, 0 < x → HasDerivAt f (Real.cosh x / Real.sinh x - 1 / x) x := fun x hx => by
    have hsp : Real.sinh x ≠ 0 := ne_of_gt (hsinh_pos x hx)
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hq : HasDerivAt (fun t => Real.sinh t / t) ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx0
    have hlog := hq.log (div_ne_zero hsp hx0)
    refine hlog.congr_deriv ?_
    field_simp
  let f1 : ℝ → ℝ := fun x => Real.cosh x / Real.sinh x - 1 / x
  have hf_d2 : ∀ x : ℝ, 0 < x → HasDerivAt f1 (1 / x ^ 2 - 1 / Real.sinh x ^ 2) x := fun x hx => by
    have hsp : Real.sinh x ≠ 0 := ne_of_gt (hsinh_pos x hx)
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt (fun t => Real.cosh t / Real.sinh t)
        ((Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x) / Real.sinh x ^ 2) x :=
      (Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hsp
    have h2 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
      simpa [one_div] using hasDerivAt_inv hx0
    refine (h1.sub h2).congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq x
    field_simp
    linear_combination -x ^ 2 * hcs
  let f2 : ℝ → ℝ := fun x => 1 / x ^ 2 - 1 / Real.sinh x ^ 2
  have hf2_anti : AntitoneOn f2 (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      have hsp : Real.sinh x ≠ 0 := ne_of_gt (hsinh_pos x hx)
      exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx0)).sub
        (continuousAt_const.div (Real.continuous_sinh.continuousAt.pow 2) (pow_ne_zero 2 hsp))).continuousWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ioi] using hx
      have hx0 : x ≠ 0 := ne_of_gt hx'
      have hsp : Real.sinh x ≠ 0 := ne_of_gt (hsinh_pos x hx')
      exact (((differentiableAt_const (1 : ℝ)).div ((differentiableAt_id : DifferentiableAt ℝ id x).pow 2) (pow_ne_zero 2 hx0)).sub
        ((differentiableAt_const (1 : ℝ)).div ((Real.hasDerivAt_sinh x).differentiableAt.pow 2) (pow_ne_zero 2 hsp))).differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ioi] using hx
      have hx0 : x ≠ 0 := ne_of_gt hx'
      have hsp : Real.sinh x ≠ 0 := ne_of_gt (hsinh_pos x hx')
      have hd1 : HasDerivAt (fun t : ℝ => 1 / t ^ 2) (-2 / x ^ 3) x := by
        have := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)
        refine this.congr_deriv ?_; norm_num; field_simp
      have hd2 : HasDerivAt (fun t : ℝ => 1 / Real.sinh t ^ 2) (-2 * Real.cosh x / Real.sinh x ^ 3) x := by
        have hs2 : HasDerivAt (fun t : ℝ => Real.sinh t ^ 2) (2 * Real.sinh x * Real.cosh x) x := by
          simpa [Function.comp_def] using ((hasDerivAt_pow 2 (Real.sinh x)).comp x (Real.hasDerivAt_sinh x)).congr_deriv
            (by norm_num)
        have := (hasDerivAt_const x (1 : ℝ)).div hs2 (pow_ne_zero 2 hsp)
        refine this.congr_deriv ?_; field_simp; ring
      have hd : HasDerivAt f2 (2 * (Real.cosh x / Real.sinh x ^ 3 - 1 / x ^ 3)) x :=
        (hd1.sub hd2).congr_deriv (by ring)
      rw [hd.deriv]
      have hcube := cube_mul_cosh_le_sinh_cube (le_of_lt hx')
      have hden : 0 < Real.sinh x ^ 3 * x ^ 3 := mul_pos (pow_pos (hsinh_pos x hx') 3) (pow_pos hx' 3)
      have hfrac : Real.cosh x / Real.sinh x ^ 3 - 1 / x ^ 3 ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ (pow_pos (hsinh_pos x hx') 3) (pow_pos hx' 3), one_mul]
        linarith
      linarith
  -- Deduce `f1(t + h) + f1(t - h) - 2 f1(t) ≤ 0` for all `t > h` by two MVTs!
  have hf1_conc : ∀ t : ℝ, h < t → f1 (t + h) + f1 (t - h) - 2 * f1 t ≤ 0 := fun t ht => by
    have hm1 : ∃ c1 ∈ Set.Ioo t (t + h), f2 c1 = (f1 (t + h) - f1 t) / (t + h - t) :=
      exists_hasDerivAt_eq_slope f1 f2 (by linarith)
        (fun x hx => (hf_d2 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => hf_d2 x (by linarith [hx.1]))
    have hm2 : ∃ c2 ∈ Set.Ioo (t - h) t, f2 c2 = (f1 t - f1 (t - h)) / (t - (t - h)) :=
      exists_hasDerivAt_eq_slope f1 f2 (by linarith)
        (fun x hx => (hf_d2 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => hf_d2 x (by linarith [hx.1]))
    obtain ⟨c1, hc1, heq1⟩ := hm1
    obtain ⟨c2, hc2, heq2⟩ := hm2
    have hle : f2 c1 ≤ f2 c2 := hf2_anti (by show (0 : ℝ) < c2; linarith [hc2.1])
      (by show (0 : ℝ) < c1; linarith [hc1.1]) (by linarith [hc1.1, hc2.2])
    rw [heq1, heq2, show t + h - t = h by ring, show t - (t - h) = h by ring] at hle
    have := (div_le_div_iff_of_pos_right hh).mp hle
    linarith
  -- Therefore `Φ(t) = f(t + h) + f(t - h) - 2 f(t)` is antitone on `(h, ∞)`!
  -- Wait: `Φ(h) = f(2h) + f(0) - 2 f(h) = f(2h) - 2 f(h)` (since `lim_{x→0+} f(x) = 0`)!
  -- To avoid evaluating `f` at `0`, prove `Φ(z) ≤ Φ(h + ε)` for every `ε ∈ (0, h]` and let `ε → 0+`!
  let Φ : ℝ → ℝ := fun t => f (t + h) + f (t - h) - 2 * f t
  have hΦ_anti : AntitoneOn Φ (Set.Ioi h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi h)
    · intro t ht
      have ht' : h < t := ht
      have d1 := (hf_d1 (t + h) (by linarith)).comp t ((hasDerivAt_id t).add_const h)
      have d2 := (hf_d1 (t - h) (by linarith)).comp t ((hasDerivAt_id t).sub_const h)
      have d3 := (hf_d1 t (by linarith)).const_mul (2 : ℝ)
      exact ((d1.add d2).sub d3).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : h < t := by simpa [interior_Ioi] using ht
      have d1 := (hf_d1 (t + h) (by linarith)).comp t ((hasDerivAt_id t).add_const h)
      have d2 := (hf_d1 (t - h) (by linarith)).comp t ((hasDerivAt_id t).sub_const h)
      have d3 := (hf_d1 t (by linarith)).const_mul (2 : ℝ)
      exact ((d1.add d2).sub d3).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : h < t := by simpa [interior_Ioi] using ht
      have d1 : HasDerivAt (fun s => f (s + h)) (f1 (t + h)) t := by
        dsimp only [f1]
        simpa [Function.comp_def, mul_one] using (hf_d1 (t + h) (by linarith)).comp t ((hasDerivAt_id' t).add_const h)
      have d2 : HasDerivAt (fun s => f (s - h)) (f1 (t - h)) t := by
        dsimp only [f1]
        simpa [Function.comp_def, mul_one] using (hf_d1 (t - h) (by linarith)).comp t ((hasDerivAt_id' t).sub_const h)
      have d3 := (hf_d1 t (by linarith)).const_mul (2 : ℝ)
      have hd : HasDerivAt Φ (f1 (t + h) + f1 (t - h) - 2 * f1 t) t := (d1.add d2).sub d3
      rw [hd.deriv]
      exact hf1_conc t ht'
  -- Take `t_k = h + h / (k + 2) → h+` (with `t_k ≤ 2 * h ≤ z`)!
  have hlim_zero : Filter.Tendsto (fun k : ℕ => f (h / ((k : ℝ) + 2))) Filter.atTop (nhds 0) := by
    -- `sinh(u) / u → 1` as `u → 0` because `HasDerivAt sinh (cosh 0) 0` and `sinh 0 = 0, cosh 0 = 1`!
    have hderiv0 : Filter.Tendsto (fun u : ℝ => Real.sinh u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hd := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
      simpa [Real.sinh_zero, Real.cosh_zero, div_eq_inv_mul] using hd
    have harg : Filter.Tendsto (fun k : ℕ => h / ((k : ℝ) + 2)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k => ne_of_gt (by positivity)⟩
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      have h2 := h1.const_mul h
      rw [mul_zero] at h2
      refine h2.congr fun k => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      ring
    have hquot := hderiv0.comp harg
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    simpa [f, Function.comp_def, Real.log_one] using hlog
  have hlim_Φ : Filter.Tendsto (fun k : ℕ => Φ (h + h / ((k : ℝ) + 2))) Filter.atTop (nhds (f (2 * h) - 2 * f h)) := by
    have harg0 : Filter.Tendsto (fun k : ℕ => h / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      have h2 := h1.const_mul h
      rw [mul_zero] at h2
      refine h2.congr fun k => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      ring
    have h1 : Filter.Tendsto (fun k : ℕ => f (h + h / ((k : ℝ) + 2) + h)) Filter.atTop (nhds (f (2 * h))) := by
      have hc : ContinuousAt f (2 * h) := (hf_d1 (2 * h) (by linarith)).continuousAt
      have harg : Filter.Tendsto (fun k : ℕ => h + h / ((k : ℝ) + 2) + h) Filter.atTop (nhds (2 * h)) := by
        have := (tendsto_const_nhds (x := h)).add harg0 |>.add (tendsto_const_nhds (x := h))
        simpa [two_mul, add_zero] using this
      exact hc.tendsto.comp harg
    have h2 : Filter.Tendsto (fun k : ℕ => f (h + h / ((k : ℝ) + 2) - h)) Filter.atTop (nhds 0) := by
      simpa [add_sub_cancel_left] using hlim_zero
    have h3 : Filter.Tendsto (fun k : ℕ => 2 * f (h + h / ((k : ℝ) + 2))) Filter.atTop (nhds (2 * f h)) := by
      have hc : ContinuousAt f h := (hf_d1 h hh).continuousAt
      have harg : Filter.Tendsto (fun k : ℕ => h + h / ((k : ℝ) + 2)) Filter.atTop (nhds h) := by
        simpa [add_zero] using (tendsto_const_nhds (x := h)).add harg0
      exact (hc.tendsto.comp harg).const_mul 2
    simpa [Φ, add_zero] using (h1.add h2).sub h3
  have hle_Φ : Φ z ≤ f (2 * h) - 2 * f h := by
    apply ge_of_tendsto hlim_Φ
    refine Filter.Eventually.of_forall fun k => ?_
    have hk_pos : (0 : ℝ) < h / ((k : ℝ) + 2) := by positivity
    have hk_le : h / ((k : ℝ) + 2) ≤ h := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    exact hΦ_anti (by show h < h + h / ((k : ℝ) + 2); linarith) (by show h < z; linarith) (by linarith)
  dsimp only [Φ] at hle_Φ
  linarith

/-- **Chen Wang Lemma `leIneqRB1`:** for `r ∈ (0, 1)` and real `b ≥ 2`,
    `((1 - r^(b+1)) * (1 - r^(b-1))) / (r^(b-1) * (b^2 - 1) * (1 - r)^2) ≥ ((1 + r^(b/3)) * (1 + r^b)) / (2 * (r^(b/3) + r^b))`. -/
theorem leIneqRB1 {r b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hb : 2 ≤ b) :
    ((1 + r ^ (b / 3)) * (1 + r ^ b)) / (2 * (r ^ (b / 3) + r ^ b)) ≤
    ((1 - r ^ (b + 1)) * (1 - r ^ (b - 1))) / (r ^ (b - 1) * (b ^ 2 - 1) * (1 - r) ^ 2) := by
  -- Substitute `z = -(b / 2) * log r > 0` (so `r^a = exp(-2*a*z/b)`)!
  set z : ℝ := -(b / 2) * Real.log r
  have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hz : 0 < z := by dsimp only [z]; nlinarith
  have hpow_exp : ∀ a : ℝ, r ^ a = Real.exp (-2 * a * z / b) := fun a => by
    rw [Real.rpow_def_of_pos hr0]
    congr 1; dsimp only [z]
    have hb0 : b ≠ 0 := by linarith
    field_simp
  have hsinh_id : ∀ t : ℝ, 1 - Real.exp (-2 * t) = 2 * Real.exp (-t) * Real.sinh t := fun t => by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination -h1 + h2
  have hcosh_id : ∀ t : ℝ, 1 + Real.exp (-2 * t) = 2 * Real.exp (-t) * Real.cosh t := fun t => by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination -h1 - h2
  -- Rewrite LHS and RHS in terms of `sinh` and `cosh` of `z` and `z / b`!
  have hlhs_eq : ((1 + r ^ (b / 3)) * (1 + r ^ b)) / (2 * (r ^ (b / 3) + r ^ b)) =
      Real.cosh (z / 3) * Real.cosh z / Real.cosh (2 * z / 3) := by
    rw [hpow_exp (b / 3), hpow_exp b]
    have hb0 : b ≠ 0 := by linarith
    have e1 : -2 * (b / 3) * z / b = -2 * (z / 3) := by field_simp
    have e2 : -2 * b * z / b = -2 * z := by field_simp
    rw [e1, e2, hcosh_id (z / 3), hcosh_id z]
    have hden : Real.exp (-2 * (z / 3)) + Real.exp (-2 * z) =
        2 * Real.exp (-(z / 3) - z) * Real.cosh (2 * z / 3) := by
      rw [Real.cosh_eq]
      have p1 : Real.exp (-(z / 3) - z) * Real.exp (2 * z / 3) = Real.exp (-2 * (z / 3)) := by
        rw [← Real.exp_add]; congr 1; ring
      have p2 : Real.exp (-(z / 3) - z) * Real.exp (-(2 * z / 3)) = Real.exp (-2 * z) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination -p1 - p2
    rw [hden]
    have hexp_mul : Real.exp (-(z / 3)) * Real.exp (-z) = Real.exp (-(z / 3) - z) := by
      rw [← Real.exp_add]; congr 1
    have hc_pos : Real.cosh (2 * z / 3) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have he_pos : Real.exp (-(z / 3) - z) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [show 2 * Real.exp (-(z / 3)) * Real.cosh (z / 3) * (2 * Real.exp (-z) * Real.cosh z) =
        4 * (Real.exp (-(z / 3)) * Real.exp (-z)) * Real.cosh (z / 3) * Real.cosh z by ring, hexp_mul]
    field_simp; ring
  have hrhs_eq : ((1 - r ^ (b + 1)) * (1 - r ^ (b - 1))) / (r ^ (b - 1) * (b ^ 2 - 1) * (1 - r) ^ 2) =
      (Real.sinh (z + z / b) * Real.sinh (z - z / b)) / ((b ^ 2 - 1) * Real.sinh (z / b) ^ 2) := by
    rw [hpow_exp (b + 1), hpow_exp (b - 1), show r = r ^ (1 : ℝ) by simp, hpow_exp 1]
    have hb0 : b ≠ 0 := by linarith
    have e1 : -2 * (b + 1) * z / b = -2 * (z + z / b) := by field_simp
    have e2 : -2 * (b - 1) * z / b = -2 * (z - z / b) := by field_simp
    have e3 : -2 * 1 * z / b = -2 * (z / b) := by field_simp
    rw [e1, e2, e3, hsinh_id (z + z / b), hsinh_id (z - z / b), hsinh_id (z / b)]
    have hexp_eq : Real.exp (-(z + z / b)) * Real.exp (-(z - z / b)) =
        Real.exp (-2 * (z - z / b)) * Real.exp (-(z / b)) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hs_ne : Real.sinh (z / b) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
    have hb2_ne : b ^ 2 - 1 ≠ 0 := by nlinarith
    have he_ne : Real.exp (-2 * (z - z / b)) * Real.exp (-(z / b)) ^ 2 ≠ 0 := by positivity
    rw [show (2 * Real.exp (-(z + z / b)) * Real.sinh (z + z / b)) *
        (2 * Real.exp (-(z - z / b)) * Real.sinh (z - z / b)) =
        4 * (Real.exp (-(z + z / b)) * Real.exp (-(z - z / b))) *
        (Real.sinh (z + z / b) * Real.sinh (z - z / b)) by ring, hexp_eq]
    field_simp; ring
  rw [hlhs_eq, hrhs_eq]
  -- Step 1: Base case at `b = 2`: `sinh(3z/2) * sinh(z/2) / (3 sinh^2(z/2)) ≥ cosh(z/3)*cosh(z)/cosh(2z/3)`!
  have hbase : Real.cosh (z / 3) * Real.cosh z / Real.cosh (2 * z / 3) ≤
      Real.sinh (z + z / 2) * Real.sinh (z - z / 2) / ((2 ^ 2 - 1) * Real.sinh (z / 2) ^ 2) := by
    have hsp : 0 < Real.sinh (z / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hcp : 0 < Real.cosh (2 * z / 3) := Real.cosh_pos _
    have h3z : Real.sinh (z + z / 2) = Real.sinh (z / 2) * (1 + 2 * Real.cosh z) := by
      set w := z / 2
      have hz2 : z = 2 * w := by dsimp only [w]; ring
      rw [hz2, show 2 * w + w = 3 * w by ring]
      simp only [Real.sinh_eq, Real.cosh_eq]
      have e3 : Real.exp (3 * w) = Real.exp w ^ 3 := by simpa using Real.exp_nat_mul w 3
      have em3 : Real.exp (-(3 * w)) = Real.exp (-w) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; ring
      have e2 : Real.exp (2 * w) = Real.exp w ^ 2 := by simpa using Real.exp_nat_mul w 2
      have em2 : Real.exp (-(2 * w)) = Real.exp (-w) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hp : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
      rw [e3, em3, e2, em2]
      linear_combination (1 / 2 : ℝ) * (Real.exp w - Real.exp (-w)) * hp
    have hsub : z - z / 2 = z / 2 := by ring
    rw [h3z, hsub]
    have hsimp : Real.sinh (z / 2) * (1 + 2 * Real.cosh z) * Real.sinh (z / 2) / ((2 ^ 2 - 1) * Real.sinh (z / 2) ^ 2) =
        (1 + 2 * Real.cosh z) / 3 := by
      have hs0 : Real.sinh (z / 2) ≠ 0 := ne_of_gt hsp
      field_simp; ring
    rw [hsimp, div_le_div_iff₀ hcp (by norm_num)]
    -- Express `cosh(2z/3)` and `cosh(z)` in terms of `c = cosh(z/3) ≥ 1`!
    set c := Real.cosh (z / 3)
    have hc1 : 1 ≤ c := Real.one_le_cosh _
    have hc2 : Real.cosh (2 * z / 3) = 2 * c ^ 2 - 1 := by
      rw [show 2 * z / 3 = 2 * (z / 3) by ring, Real.cosh_two_mul]
      have := Real.cosh_sq_sub_sinh_sq (z / 3)
      dsimp only [c]; linarith
    have hc3 : Real.cosh z = 4 * c ^ 3 - 3 * c := by
      rw [show z = 3 * (z / 3) by ring]
      simp only [c, Real.cosh_eq]
      have e3 : Real.exp (3 * (z / 3)) = Real.exp (z / 3) ^ 3 := by simpa using Real.exp_nat_mul (z / 3) 3
      have em3 : Real.exp (-(3 * (z / 3))) = Real.exp (-(z / 3)) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hp : Real.exp (z / 3) * Real.exp (-(z / 3)) = 1 := by rw [← Real.exp_add]; simp
      rw [e3, em3]
      linear_combination -(3 / 2 : ℝ) * (Real.exp (z / 3) + Real.exp (-(z / 3))) * hp
    rw [hc2, hc3]
    have hdiff : (1 + 2 * (4 * c ^ 3 - 3 * c)) * (2 * c ^ 2 - 1) - c * (4 * c ^ 3 - 3 * c) * 3 =
        (c - 1) ^ 2 * (2 * c + 1) * (8 * c ^ 2 + 6 * c - 1) := by ring
    have hpos : 0 ≤ (c - 1) ^ 2 * (2 * c + 1) * (8 * c ^ 2 + 6 * c - 1) := by
      have : 0 ≤ 8 * c ^ 2 + 6 * c - 1 := by nlinarith
      positivity
    linarith
  -- Step 2: `g(t) = sinh(z + z/t) * sinh(z - z/t) / ((t^2 - 1) * sinh(z/t)^2)` is increasing for `t ≥ 2`!
  let g : ℝ → ℝ := fun t => Real.sinh (z + z / t) * Real.sinh (z - z / t) / ((t ^ 2 - 1) * Real.sinh (z / t) ^ 2)
  have hg_mono : MonotoneOn g (Set.Ici 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
    · intro t ht
      have ht2 : 2 ≤ t := ht
      have ht0 : t ≠ 0 := by linarith
      have hsp : Real.sinh (z / t) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
      have hd0 : (t ^ 2 - 1) * Real.sinh (z / t) ^ 2 ≠ 0 := mul_ne_zero (by nlinarith) (pow_ne_zero 2 hsp)
      have hc1 : ContinuousAt (fun u => Real.sinh (z + z / u)) t :=
        Real.continuous_sinh.continuousAt.comp (continuousAt_const.add (continuousAt_const.div continuousAt_id ht0))
      have hc2 : ContinuousAt (fun u => Real.sinh (z - z / u)) t :=
        Real.continuous_sinh.continuousAt.comp (continuousAt_const.sub (continuousAt_const.div continuousAt_id ht0))
      have hc3 : ContinuousAt (fun u => (u ^ 2 - 1) * Real.sinh (z / u) ^ 2) t :=
        ((continuousAt_id.pow 2).sub continuousAt_const).mul
          ((Real.continuous_sinh.continuousAt.comp (continuousAt_const.div continuousAt_id ht0)).pow 2)
      exact ((hc1.mul hc2).div hc3 hd0).continuousWithinAt
    · intro t ht
      have ht2 : 2 < t := by simpa [interior_Ici] using ht
      have ht0 : t ≠ 0 := by linarith
      have hsp : Real.sinh (z / t) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
      have hd0 : (t ^ 2 - 1) * Real.sinh (z / t) ^ 2 ≠ 0 := mul_ne_zero (by nlinarith) (pow_ne_zero 2 hsp)
      have hd1 : DifferentiableAt ℝ (fun u => Real.sinh (z + z / u)) t :=
        (Real.hasDerivAt_sinh _).differentiableAt.comp t
          (differentiableAt_const _ |>.add (differentiableAt_const _ |>.div differentiableAt_id ht0))
      have hd2 : DifferentiableAt ℝ (fun u => Real.sinh (z - z / u)) t :=
        (Real.hasDerivAt_sinh _).differentiableAt.comp t
          (differentiableAt_const _ |>.sub (differentiableAt_const _ |>.div differentiableAt_id ht0))
      have hd3 : DifferentiableAt ℝ (fun u => (u ^ 2 - 1) * Real.sinh (z / u) ^ 2) t :=
        ((differentiableAt_id.pow 2).sub (differentiableAt_const _)).mul
          (((Real.hasDerivAt_sinh _).differentiableAt.comp t
            (differentiableAt_const _ |>.div differentiableAt_id ht0)).pow 2)
      exact ((hd1.mul hd2).div hd3 hd0).differentiableWithinAt
    · intro t ht
      have ht2 : 2 < t := by simpa [interior_Ici] using ht
      have ht0 : t ≠ 0 := by linarith
      set h := z / t
      have hh : 0 < h := by positivity
      have hsp : Real.sinh h ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hh)
      have hzt_pos : 0 < z - h := by dsimp only [h]; rw [sub_pos, div_lt_iff₀ (by linarith)]; nlinarith
      -- Compute `deriv g t` explicitly via `HasDerivAt`:
      have h_div : HasDerivAt (fun u => z / u) (-z / t ^ 2) t := by
        have := (hasDerivAt_const t z).div (hasDerivAt_id' t) ht0
        refine this.congr_deriv ?_; field_simp; ring
      have hd1 : HasDerivAt (fun u => Real.sinh (z + z / u)) (Real.cosh (z + h) * (-z / t ^ 2)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh (z + h)).comp t (h_div.const_add z)
      have hd2 : HasDerivAt (fun u => Real.sinh (z - z / u)) (Real.cosh (z - h) * (z / t ^ 2)) t := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (z - h)).comp t (h_div.const_sub z)).congr_deriv (by ring)
      have hd_num : HasDerivAt (fun u => Real.sinh (z + z / u) * Real.sinh (z - z / u))
          ((z / t ^ 2) * (Real.sinh (z + h) * Real.cosh (z - h) - Real.cosh (z + h) * Real.sinh (z - h))) t :=
        (hd1.mul hd2).congr_deriv (by ring)
      -- Notice `sinh(z+h)*cosh(z-h) - cosh(z+h)*sinh(z-h) = sinh((z+h)-(z-h)) = sinh(2h) = 2 sinh h cosh h`!
      have hnum_simp : Real.sinh (z + h) * Real.cosh (z - h) - Real.cosh (z + h) * Real.sinh (z - h) =
          2 * Real.sinh h * Real.cosh h := by
        have := (Real.sinh_sub (z + h) (z - h)).symm
        rw [show (z + h) - (z - h) = 2 * h by ring, Real.sinh_two_mul] at this
        linarith
      have hds : HasDerivAt (fun u => Real.sinh (z / u) ^ 2) (2 * Real.sinh h * Real.cosh h * (-z / t ^ 2)) t := by
        have hs : HasDerivAt (fun u => Real.sinh (z / u)) (Real.cosh h * (-z / t ^ 2)) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sinh h).comp t h_div
        simpa [Function.comp_def] using ((hasDerivAt_pow 2 (Real.sinh h)).comp t hs).congr_deriv (by norm_num; ring)
      have hd_den : HasDerivAt (fun u => (u ^ 2 - 1) * Real.sinh (z / u) ^ 2)
          (2 * t * Real.sinh h ^ 2 + (t ^ 2 - 1) * (2 * Real.sinh h * Real.cosh h * (-z / t ^ 2))) t := by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * t) t :=
          ((hasDerivAt_pow 2 t).sub_const 1).congr_deriv (by norm_num)
        exact (h1.mul hds).congr_deriv (by ring)
      have hden_ne : (t ^ 2 - 1) * Real.sinh h ^ 2 ≠ 0 := mul_ne_zero (by nlinarith) (pow_ne_zero 2 hsp)
      have hdg : HasDerivAt g _ t := hd_num.div hd_den hden_ne
      rw [hdg.deriv, hnum_simp]
      -- Simplify numerator of `deriv g t`:
      -- = 2 * sinh h * [ (t^2 - 1) * (z / t^2) * cosh h * (sinh h ^ 2 + sinh(z+h)*sinh(z-h)) - t * sinh h * sinh(z+h)*sinh(z-h) ]
      -- AND `sinh h ^ 2 + sinh(z+h)*sinh(z-h) = sinh z ^ 2`!!
      have hsinh_sq_id : Real.sinh h ^ 2 + Real.sinh (z + h) * Real.sinh (z - h) = Real.sinh z ^ 2 := by
        rw [Real.sinh_add, Real.sinh_sub]
        have hcs1 := Real.cosh_sq_sub_sinh_sq z
        have hcs2 := Real.cosh_sq_sub_sinh_sq h
        nlinarith [sq_nonneg (Real.sinh z), sq_nonneg (Real.sinh h)]
      apply div_nonneg _ (sq_nonneg _)
      have hnum_eq :
          (z / t ^ 2 * (2 * Real.sinh h * Real.cosh h) * ((t ^ 2 - 1) * Real.sinh h ^ 2) -
            Real.sinh (z + h) * Real.sinh (z - h) *
              (2 * t * Real.sinh h ^ 2 + (t ^ 2 - 1) * (2 * Real.sinh h * Real.cosh h * (-z / t ^ 2)))) =
          (2 * Real.sinh h / t ^ 2) *
            ((t ^ 2 - 1) * z * Real.cosh h * Real.sinh z ^ 2 -
              t ^ 3 * Real.sinh h * Real.sinh (z + h) * Real.sinh (z - h)) := by
        rw [← hsinh_sq_id]; field_simp; ring
      rw [hnum_eq]
      apply mul_nonneg (by positivity)
      -- Apply `log_sinh_div_ineq` to get `(t^2 - 1) * z * cosh h * sinh z^2 ≥ t^3 * sinh h * sinh(z+h) * sinh(z-h)`!
      have h2hz : 2 * h ≤ z := by
        dsimp only [h]
        rw [show 2 * (z / t) = (2 * z) / t by ring, div_le_iff₀ (by linarith)]
        nlinarith
      have hineq := log_sinh_div_ineq hh h2hz
      dsimp only at hineq
      -- Exponentiate `log(sinh(z+h)/(z+h)) + log(sinh(z-h)/(z-h)) + 2*log(sinh h / h) ≤ 2*log(sinh z / z) + log(sinh(2h)/(2h))`!
      have hpos_zh : 0 < Real.sinh (z + h) / (z + h) := div_pos (Real.sinh_pos_iff.mpr (by linarith)) (by linarith)
      have hpos_zmh : 0 < Real.sinh (z - h) / (z - h) := div_pos (Real.sinh_pos_iff.mpr hzt_pos) hzt_pos
      have hpos_h : 0 < Real.sinh h / h := div_pos (Real.sinh_pos_iff.mpr hh) hh
      have hpos_z : 0 < Real.sinh z / z := div_pos (Real.sinh_pos_iff.mpr hz) hz
      have hpos_2h : 0 < Real.sinh (2 * h) / (2 * h) := div_pos (Real.sinh_pos_iff.mpr (by linarith)) (by linarith)
      have hexp_le := Real.exp_le_exp.mpr (by linarith :
        Real.log (Real.sinh (z + h) / (z + h)) + Real.log (Real.sinh (z - h) / (z - h)) +
          2 * Real.log (Real.sinh h / h) ≤
        2 * Real.log (Real.sinh z / z) + Real.log (Real.sinh (2 * h) / (2 * h)))
      simp only [Real.exp_add, show ∀ y : ℝ, Real.exp (2 * y) = Real.exp y ^ 2 by intro y; rw [← Real.exp_nat_mul]; simp,
        Real.exp_log hpos_zh, Real.exp_log hpos_zmh, Real.exp_log hpos_h, Real.exp_log hpos_z, Real.exp_log hpos_2h] at hexp_le
      rw [Real.sinh_two_mul] at hexp_le
      -- Clear denominators in `hexp_le`!
      have hden_prod : 0 < (z + h) * (z - h) * h ^ 2 * z ^ 2 * (2 * h) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hexp_le (le_of_lt hden_prod)
      have h1 : (Real.sinh (z + h) / (z + h) * (Real.sinh (z - h) / (z - h)) * (Real.sinh h / h) ^ 2) *
          ((z + h) * (z - h) * h ^ 2 * z ^ 2 * (2 * h)) =
          (2 * Real.sinh h * z ^ 2 * h / t ^ 3) * (t ^ 3 * Real.sinh h * Real.sinh (z + h) * Real.sinh (z - h)) := by
        have : z + h ≠ 0 := by linarith
        have : z - h ≠ 0 := by linarith
        have : h ≠ 0 := ne_of_gt hh
        field_simp
      have h2 : ((Real.sinh z / z) ^ 2 * (2 * Real.sinh h * Real.cosh h / (2 * h))) *
          ((z + h) * (z - h) * h ^ 2 * z ^ 2 * (2 * h)) =
          (2 * Real.sinh h * z ^ 2 * h / t ^ 3) * ((t ^ 2 - 1) * z * Real.cosh h * Real.sinh z ^ 2) := by
        have hz0 : z ≠ 0 := ne_of_gt hz
        have hh0 : h ≠ 0 := ne_of_gt hh
        have hz_eq : z = h * t := by dsimp only [h]; field_simp
        have hzh : (z + h) * (z - h) = (t ^ 2 - 1) * h ^ 2 := by rw [hz_eq]; ring
        rw [hzh]; field_simp; rw [hz_eq]; ring
      rw [h1, h2] at hmul
      have hpref : 0 < 2 * Real.sinh h * z ^ 2 * h / t ^ 3 := by positivity
      have := le_of_mul_le_mul_left hmul hpref
      linarith
  exact le_trans hbase (hg_mono (le_refl (2 : ℝ)) hb hb)

end WangMod3b

theorem OMA.solution : OMA.R_mo_29233_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn r hr0 hr1
    have h000_2 := WangMod3b.eqIneqR000_2 n hn hr0 hr1
    have hX0_eq : WangMod3b.Xsum 0 n r = ∑ k ∈ Finset.Icc 1 n, r ^ k := by
      unfold WangMod3b.Xsum; simp only [pow_zero, one_mul]
    have hX0_nn : 0 ≤ WangMod3b.Xsum 0 n r :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg (le_of_lt hr0) _)
    rw [← hX0_eq]
    calc r ^ 3 * WangMod3b.Xsum 2 n r
        = r * (r ^ 2 * WangMod3b.Xsum 2 n r) := by ring
      _ ≤ r * ((r + 1) * WangMod3b.Xsum 0 n r ^ 3) := mul_le_mul_of_nonneg_left h000_2 (le_of_lt hr0)
      _ = (r ^ 2 + r) * WangMod3b.Xsum 0 n r ^ 3 := by ring
      _ ≤ 2 * WangMod3b.Xsum 0 n r ^ 3 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hX0_nn 3)
  · intro r b hr0 hr1 hb
    exact WangMod3b.leIneqRB1 hr0 hr1 hb
