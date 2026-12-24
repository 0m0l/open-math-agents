import OMAReductions.R_mo_29233_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_mo_29233_R1_H2_R1_H1_R1.H2`: all six `X_m` power-sum inequalities and `leRDerivative1`.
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

/-- **Inequality (1695) (`eqIneqR02_3`):** `r * (r + 1) * X_3 ≤ (r^2 + 4*r + 1) * X_0 * X_2`. -/
theorem eqIneqR02_3 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * (r + 1) * Xsum 3 n r ≤ (r ^ 2 + 4 * r + 1) * Xsum 0 n r * Xsum 2 n r := by
  have hcont : Continuous (fun r => (r ^ 2 + 4 * r + 1) * Xsum 0 n r * Xsum 2 n r - r * (r + 1) * Xsum 3 n r) := by
    unfold Xsum; fun_prop
  suffices h : 0 ≤ (r ^ 2 + 4 * r + 1) * Xsum 0 n r * Xsum 2 n r - r * (r + 1) * Xsum 3 n r by linarith
  apply nonneg_on_Ioc_of_Ioo hcont _ hr0 hr1
  intro r hr0 hr1
  have h1mr : 0 < (1 - r) ^ 4 := pow_pos (by linarith) 4
  let bk : ℕ → ℝ := fun k =>
    if k = 0 then (n : ℝ) * ((n : ℝ) + 1) ^ 2 - 1
    else if k = n then (n : ℝ) ^ 2
    else (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - (2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + (k : ℝ) + 1)
  have hbk_nn : ∀ k < n + 1, 0 ≤ bk k := by
    intro k hk
    dsimp only [bk]
    split_ifs with h0 hkn
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    · exact sq_nonneg _
    · have hlt : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 2 * (k : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by linarith
      have h2 : (k : ℝ) ^ 2 + (k : ℝ) + 1 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      have hmul : (2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + (k : ℝ) + 1) ≤ (2 * (n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
  have hid : (1 - r) ^ 4 * ((r ^ 2 + 4 * r + 1) * Xsum 0 n r * Xsum 2 n r - r * (r + 1) * Xsum 3 n r) =
      (1 - r) ^ 4 * (r ^ (n + 2) * ∑ k ∈ range (n + 1), bk k * r ^ k) := by
    -- Rewrite `∑_{k=0}^n bk k * r^k` as `∑_{k=0}^{n-1} P(k) r^k + correction at k=0 + b_n r^n`!
    let P : ℕ → ℝ := fun k =>
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - (2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 + (k : ℝ) + 1)
    have hsum_bk : ∑ k ∈ range (n + 1), bk k * r ^ k =
        (∑ k ∈ range n, P k * r ^ k) + (-(n : ℝ) ^ 2 * ((n : ℝ) + 1)) + (n : ℝ) ^ 2 * r ^ n := by
      rw [sum_range_succ]
      have hbn : bk n = (n : ℝ) ^ 2 := by dsimp only [bk]; rw [if_neg (by omega), if_pos rfl]
      rw [hbn]
      have h0_in : 0 ∈ range n := mem_range.mpr (by omega)
      have hdiff0 : (∑ k ∈ range n, bk k * r ^ k) - (∑ k ∈ range n, P k * r ^ k) =
          (bk 0 - P 0) * r ^ 0 := by
        rw [← sum_sub_distrib, ← sum_singleton (fun k => (bk k - P k) * r ^ k) 0]
        -- Use `sum_eq_single`
        have heq : ∑ k ∈ range n, (bk k * r ^ k - P k * r ^ k) = ∑ k ∈ range n, (bk k - P k) * r ^ k :=
          sum_congr rfl fun k _ => by ring
        rw [heq, sum_singleton]
        apply Finset.sum_eq_single 0
        · intro k hk hk0
          rw [mem_range] at hk
          have : bk k = P k := by dsimp only [bk, P]; rw [if_neg hk0, if_neg (by omega)]
          rw [this, sub_self, zero_mul]
        · intro hnot; exact absurd h0_in hnot
      have hbk0 : bk 0 - P 0 = -(n : ℝ) ^ 2 * ((n : ℝ) + 1) := by
        dsimp only [bk, P]; simp; ring
      rw [hbk0, pow_zero, mul_one] at hdiff0
      linarith
    have hP_sum : ∑ k ∈ range n, P k * r ^ k =
        ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 1) * Ssum 0 n r -
        3 * Ssum 1 n r - 3 * Ssum 2 n r - 2 * Ssum 3 n r := by
      unfold Ssum; simp_rw [mul_sum]
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro k _; dsimp only [P]; ring
    rw [hsum_bk, hP_sum, Xsum_zero_eq_Ssum, Xsum_eq_Ssum 2 n r (by decide), Xsum_eq_Ssum 3 n r (by decide)]
    have h0n := Ssum_closed_0 n r; have h1n := Ssum_closed_1 n r
    have h2n := Ssum_closed_2 n r; have h3n := Ssum_closed_3 n r
    have h0s := Ssum_closed_0 (n + 1) r; have h2s := Ssum_closed_2 (n + 1) r; have h3s := Ssum_closed_3 (n + 1) r
    have hrn1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    have hrn2 : r ^ (n + 2) = r ^ n * r ^ 2 := pow_add r n 2
    have hNs : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hrn1] at h0s h2s h3s
    rw [hNs] at h2s h3s
    rw [hrn2]
    set rn := r ^ n
    have hX0c : (1 - r) * (Ssum 0 (n + 1) r - 1) = r - rn * r := by linear_combination h0s
    have hX0X2 : (1 - r) ^ 4 * ((Ssum 0 (n + 1) r - 1) * Ssum 2 (n + 1) r) =
        (r - rn * r) * ((r + r ^ 2) + (-r - r ^ 2 - 2 * ((n : ℝ) + 1) * r + 2 * ((n : ℝ) + 1) * r ^ 2 -
          ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2 * r - ((n : ℝ) + 1) ^ 2 * r ^ 2) * (rn * r)) := by
      calc _ = ((1 - r) * (Ssum 0 (n + 1) r - 1)) * ((1 - r) ^ 3 * Ssum 2 (n + 1) r) := by ring
        _ = _ := by rw [hX0c, h2s]
    have h0n' : (1 - r) ^ 4 * Ssum 0 n r = (1 - r) ^ 3 * (1 - rn) := by linear_combination (1 - r) ^ 3 * h0n
    have h1n' : (1 - r) ^ 4 * Ssum 1 n r = (1 - r) ^ 2 * (r + (-r - (n : ℝ) + (n : ℝ) * r) * rn) := by
      linear_combination (1 - r) ^ 2 * h1n
    have h2n' : (1 - r) ^ 4 * Ssum 2 n r = (1 - r) * ((r + r ^ 2) + (-r - r ^ 2 - 2 * (n : ℝ) * r + 2 * (n : ℝ) * r ^ 2 -
        (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 * r - (n : ℝ) ^ 2 * r ^ 2) * rn) := by
      linear_combination (1 - r) * h2n
    linear_combination (r ^ 2 + 4 * r + 1) * hX0X2 - r * (r + 1) * h3s
      - rn * r ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 1) * h0n'
      - rn * r ^ 2 * (-3) * h1n' - rn * r ^ 2 * (-3) * h2n' - rn * r ^ 2 * (-2) * h3n
  have hrhs_nn : 0 ≤ (1 - r) ^ 4 * (r ^ (n + 2) * ∑ k ∈ range (n + 1), bk k * r ^ k) :=
    mul_nonneg (le_of_lt h1mr) (mul_nonneg (pow_nonneg (le_of_lt hr0) _)
      (sum_nonneg fun k hk => mul_nonneg (hbk_nn k (mem_range.mp hk)) (pow_nonneg (le_of_lt hr0) k)))
  rw [← hid] at hrhs_nn
  exact nonneg_of_mul_nonneg_right hrhs_nn h1mr

/-- **Inequality (1697) (`eqIneqR002_4`):** `r^2 * X_4 ≤ (r^2 + 10*r + 1) * X_0^2 * X_2`. -/
theorem eqIneqR002_4 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * Xsum 4 n r ≤ (r ^ 2 + 10 * r + 1) * Xsum 0 n r ^ 2 * Xsum 2 n r := by
  have hcont : Continuous (fun r => (r ^ 2 + 10 * r + 1) * Xsum 0 n r ^ 2 * Xsum 2 n r - r ^ 2 * Xsum 4 n r) := by
    unfold Xsum; fun_prop
  suffices h : 0 ≤ (r ^ 2 + 10 * r + 1) * Xsum 0 n r ^ 2 * Xsum 2 n r - r ^ 2 * Xsum 4 n r by linarith
  apply nonneg_on_Ioc_of_Ioo hcont _ hr0 hr1
  intro r hr0 hr1
  have h1mr : 0 < (1 - r) ^ 5 := pow_pos (by linarith) 5
  let dk : ℕ → ℝ := fun k =>
    if k < n then
      (n : ℝ) ^ 4 + 4 * ((k : ℝ) + 1) * (n : ℝ) ^ 3 - 2 * ((k : ℝ) + 1) ^ 4 +
        (6 * (k : ℝ) + 5) * (n : ℝ) ^ 2 + 2 * ((k : ℝ) + 1) * (n : ℝ)
    else
      (2 * (n : ℝ) - 1 - (k : ℝ)) ^ 2 * (2 * (n : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) +
        2 * (n : ℝ) * (3 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1 - (k : ℝ)) + (n : ℝ) ^ 2
  have hdk_nn : ∀ k < 2 * n, 0 ≤ dk k := by
    intro k hk
    dsimp only [dk]
    split_ifs with hkn
    · have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h4 : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 1) * (n : ℝ) ^ 3 := by
        have h3 : ((k : ℝ) + 1) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hk1 3
        calc ((k : ℝ) + 1) ^ 4 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 := by ring
          _ ≤ ((k : ℝ) + 1) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
      have t1 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      have t2 : (0 : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) ^ 3 := by positivity
      have t3 : (0 : ℝ) ≤ (6 * (k : ℝ) + 5) * (n : ℝ) ^ 2 := by positivity
      have t4 : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) * (n : ℝ) := by positivity
      linarith
    · have h2n : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 - (k : ℝ) := by
        have : k + 1 ≤ 2 * n := hk
        have : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast this
        linarith
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      positivity
  have hid : (1 - r) ^ 5 * ((r ^ 2 + 10 * r + 1) * Xsum 0 n r ^ 2 * Xsum 2 n r - r ^ 2 * Xsum 4 n r) =
      (1 - r) ^ 5 * (r ^ (n + 3) * ∑ k ∈ range (2 * n), dk k * r ^ k) := by
    have hrhs_split : ∑ k ∈ range (2 * n), dk k * r ^ k =
        (∑ k ∈ range n, ((n : ℝ) ^ 4 + 4 * ((k : ℝ) + 1) * (n : ℝ) ^ 3 - 2 * ((k : ℝ) + 1) ^ 4 +
          (6 * (k : ℝ) + 5) * (n : ℝ) ^ 2 + 2 * ((k : ℝ) + 1) * (n : ℝ)) * r ^ k) +
        (∑ k ∈ Ico n (2 * n), ((2 * (n : ℝ) - 1 - (k : ℝ)) ^ 2 * (2 * (n : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) +
          2 * (n : ℝ) * (3 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1 - (k : ℝ)) + (n : ℝ) ^ 2) * r ^ k) := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n), ← range_eq_Ico]
      congr 1
      · apply sum_congr rfl; intro k hk; rw [mem_range] at hk; simp [dk, hk]
      · apply sum_congr rfl; intro k hk; rw [mem_Ico] at hk; simp [dk, show ¬ k < n by omega]
    set N : ℝ := (n : ℝ)
    have hpart1 : ∑ k ∈ range n, (N ^ 4 + 4 * ((k : ℝ) + 1) * N ^ 3 - 2 * ((k : ℝ) + 1) ^ 4 +
          (6 * (k : ℝ) + 5) * N ^ 2 + 2 * ((k : ℝ) + 1) * N) * r ^ k =
        (N ^ 4 + 4 * N ^ 3 + 5 * N ^ 2 + 2 * N - 2) * Ssum 0 n r +
        (4 * N ^ 3 + 6 * N ^ 2 + 2 * N - 8) * Ssum 1 n r -
        12 * Ssum 2 n r - 8 * Ssum 3 n r - 2 * Ssum 4 n r := by
      unfold Ssum; simp_rw [mul_sum]
      rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro k _; ring
    have hico : ∀ m, ∑ k ∈ Ico n (2 * n), (k : ℝ) ^ m * r ^ k = Ssum m (2 * n) r - Ssum m n r := fun m => by
      unfold Ssum
      rw [range_eq_Ico, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n)]
      ring
    have hpart2 : ∑ k ∈ Ico n (2 * n), ((2 * N - 1 - (k : ℝ)) ^ 2 * (2 * N ^ 2 + ((k : ℝ) + 1) ^ 2) +
          2 * N * (3 * N + 1) * (2 * N - 1 - (k : ℝ)) + N ^ 2) * r ^ k =
        (8 * N ^ 4 + 4 * N ^ 3 + 5 * N ^ 2 - 6 * N + 1) * (Ssum 0 (2 * n) r - Ssum 0 n r) +
        (-8 * N ^ 3 + 6 * N ^ 2 - 14 * N + 4) * (Ssum 1 (2 * n) r - Ssum 1 n r) +
        (6 * N ^ 2 - 12 * N + 6) * (Ssum 2 (2 * n) r - Ssum 2 n r) +
        (-4 * N + 4) * (Ssum 3 (2 * n) r - Ssum 3 n r) +
        (Ssum 4 (2 * n) r - Ssum 4 n r) := by
      rw [← hico 0, ← hico 1, ← hico 2, ← hico 3, ← hico 4]
      simp_rw [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    rw [hrhs_split, hpart1, hpart2, Xsum_zero_eq_Ssum, Xsum_eq_Ssum 2 n r (by decide), Xsum_eq_Ssum 4 n r (by decide)]
    have h0n := Ssum_closed_0 n r; have h1n := Ssum_closed_1 n r; have h2n := Ssum_closed_2 n r
    have h3n := Ssum_closed_3 n r; have h4n := Ssum_closed_4 n r
    have h02 := Ssum_closed_0 (2 * n) r; have h12 := Ssum_closed_1 (2 * n) r; have h22 := Ssum_closed_2 (2 * n) r
    have h32 := Ssum_closed_3 (2 * n) r; have h42 := Ssum_closed_4 (2 * n) r
    have h0s := Ssum_closed_0 (n + 1) r; have h2s := Ssum_closed_2 (n + 1) r; have h4s := Ssum_closed_4 (n + 1) r
    have hr2n : r ^ (2 * n) = (r ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    have hrn1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    have hrn3 : r ^ (n + 3) = r ^ n * r ^ 3 := pow_add r n 3
    have hN2 : ((2 * n : ℕ) : ℝ) = 2 * N := by dsimp only [N]; push_cast; ring
    have hNs : ((n + 1 : ℕ) : ℝ) = N + 1 := by dsimp only [N]; push_cast; ring
    rw [hr2n] at h02 h12 h22 h32 h42
    rw [hN2] at h12 h22 h32 h42
    rw [hrn1] at h0s h2s h4s
    rw [hNs] at h2s h4s
    rw [hrn3]
    set rn := r ^ n
    have hX0c : (1 - r) * (Ssum 0 (n + 1) r - 1) = r - rn * r := by linear_combination h0s
    have hX02X2 : (1 - r) ^ 5 * ((Ssum 0 (n + 1) r - 1) ^ 2 * Ssum 2 (n + 1) r) =
        (r - rn * r) ^ 2 * ((r + r ^ 2) + (-r - r ^ 2 - 2 * (N + 1) * r + 2 * (N + 1) * r ^ 2 -
          (N + 1) ^ 2 + 2 * (N + 1) ^ 2 * r - (N + 1) ^ 2 * r ^ 2) * (rn * r)) := by
      calc _ = ((1 - r) * (Ssum 0 (n + 1) r - 1)) ^ 2 * ((1 - r) ^ 3 * Ssum 2 (n + 1) r) := by ring
        _ = _ := by rw [hX0c, h2s]
    -- Lift `h0n..h3n` and `h02..h32` to `(1 - r)^5`!
    have lift : ∀ {d : ℕ} {A B : ℝ}, (1 - r) ^ d * A = B → d ≤ 5 →
        (1 - r) ^ 5 * A = (1 - r) ^ (5 - d) * B := fun {d A B} h hd => by
      have hp : (1 - r) ^ 5 = (1 - r) ^ (5 - d) * (1 - r) ^ d := by rw [← pow_add]; congr 1; omega
      rw [hp, mul_assoc, h]
    have e0n := lift (d := 1) (by simpa using h0n) (by decide)
    have e1n := lift h1n (by decide)
    have e2n := lift h2n (by decide)
    have e3n := lift h3n (by decide)
    have e02 := lift (d := 1) (by simpa using h02) (by decide)
    have e12 := lift h12 (by decide)
    have e22 := lift h22 (by decide)
    have e32 := lift h32 (by decide)
    linear_combination (r ^ 2 + 10 * r + 1) * hX02X2 - r ^ 2 * h4s
      - rn * r ^ 3 * ((N ^ 4 + 4 * N ^ 3 + 5 * N ^ 2 + 2 * N - 2) - (8 * N ^ 4 + 4 * N ^ 3 + 5 * N ^ 2 - 6 * N + 1)) * e0n
      - rn * r ^ 3 * ((4 * N ^ 3 + 6 * N ^ 2 + 2 * N - 8) - (-8 * N ^ 3 + 6 * N ^ 2 - 14 * N + 4)) * e1n
      - rn * r ^ 3 * (-12 - (6 * N ^ 2 - 12 * N + 6)) * e2n
      - rn * r ^ 3 * (-8 - (-4 * N + 4)) * e3n
      - rn * r ^ 3 * (-3) * h4n
      - rn * r ^ 3 * (8 * N ^ 4 + 4 * N ^ 3 + 5 * N ^ 2 - 6 * N + 1) * e02
      - rn * r ^ 3 * (-8 * N ^ 3 + 6 * N ^ 2 - 14 * N + 4) * e12
      - rn * r ^ 3 * (6 * N ^ 2 - 12 * N + 6) * e22
      - rn * r ^ 3 * (-4 * N + 4) * e32
      - rn * r ^ 3 * h42
  have hrhs_nn : 0 ≤ (1 - r) ^ 5 * (r ^ (n + 3) * ∑ k ∈ range (2 * n), dk k * r ^ k) :=
    mul_nonneg (le_of_lt h1mr) (mul_nonneg (pow_nonneg (le_of_lt hr0) _)
      (sum_nonneg fun k hk => mul_nonneg (hdk_nn k (mem_range.mp hk)) (pow_nonneg (le_of_lt hr0) k)))
  rw [← hid] at hrhs_nn
  exact nonneg_of_mul_nonneg_right hrhs_nn h1mr

/-- **Inequality (1698) (`eqIneqR22_04`):** `(r + 1) * X_4 * X_0 ≤ (r^2 + 10*r + 1) * X_2^2`. -/
theorem eqIneqR22_04 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r + 1) * Xsum 4 n r * Xsum 0 n r ≤ (r ^ 2 + 10 * r + 1) * Xsum 2 n r ^ 2 := by
  have hcont : Continuous (fun r => (r ^ 2 + 10 * r + 1) * Xsum 2 n r ^ 2 - (r + 1) * Xsum 4 n r * Xsum 0 n r) := by
    unfold Xsum; fun_prop
  suffices h : 0 ≤ (r ^ 2 + 10 * r + 1) * Xsum 2 n r ^ 2 - (r + 1) * Xsum 4 n r * Xsum 0 n r by linarith
  apply nonneg_on_Ioc_of_Ioo hcont _ hr0 hr1
  intro r hr0 hr1
  have h1mr : 0 < (1 - r) ^ 6 := pow_pos (by linarith) 6
  set N : ℝ := (n : ℝ)
  let ek : ℕ → ℝ := fun k =>
    N ^ 3 + 2 * (N - (k : ℝ)) * ((k : ℝ) * N ^ 2 + (3 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) * N + ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2))
  have hek_nn : ∀ k < n + 1, 0 ≤ ek k := by
    intro k hk
    dsimp only [ek]
    have hkn : (k : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : k ≤ n)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg n
    have h1 : 0 ≤ N - (k : ℝ) := by linarith
    positivity
  have hid : (1 - r) ^ 6 * ((r ^ 2 + 10 * r + 1) * Xsum 2 n r ^ 2 - (r + 1) * Xsum 4 n r * Xsum 0 n r) =
      (1 - r) ^ 6 * (N * r ^ (n + 2) * ∑ k ∈ range (n + 1), ek k * r ^ k) := by
    have hek_sum : ∑ k ∈ range (n + 1), ek k * r ^ k =
        (N ^ 3 + 4 * N ^ 2 + 4 * N) * Ssum 0 (n + 1) r +
        (2 * N ^ 3 + 8 * N ^ 2 + 6 * N - 4) * Ssum 1 (n + 1) r +
        (4 * N ^ 2 - 10) * Ssum 2 (n + 1) r +
        (-4 * N - 8) * Ssum 3 (n + 1) r - 2 * Ssum 4 (n + 1) r := by
      unfold Ssum; simp_rw [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro k _; dsimp only [ek]; ring
    rw [hek_sum, Xsum_zero_eq_Ssum, Xsum_eq_Ssum 2 n r (by decide), Xsum_eq_Ssum 4 n r (by decide)]
    have h0s := Ssum_closed_0 (n + 1) r; have h1s := Ssum_closed_1 (n + 1) r
    have h2s := Ssum_closed_2 (n + 1) r; have h3s := Ssum_closed_3 (n + 1) r; have h4s := Ssum_closed_4 (n + 1) r
    have hrn1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    have hrn2 : r ^ (n + 2) = r ^ n * r ^ 2 := pow_add r n 2
    have hNs : ((n + 1 : ℕ) : ℝ) = N + 1 := by dsimp only [N]; push_cast; ring
    rw [hrn1] at h0s h1s h2s h3s h4s
    rw [hNs] at h1s h2s h3s h4s
    rw [hrn2]
    set rn := r ^ n
    have hX0c : (1 - r) * (Ssum 0 (n + 1) r - 1) = r - rn * r := by linear_combination h0s
    have hX2sq : (1 - r) ^ 6 * Ssum 2 (n + 1) r ^ 2 =
        ((r + r ^ 2) + (-r - r ^ 2 - 2 * (N + 1) * r + 2 * (N + 1) * r ^ 2 -
          (N + 1) ^ 2 + 2 * (N + 1) ^ 2 * r - (N + 1) ^ 2 * r ^ 2) * (rn * r)) ^ 2 := by
      rw [show (1 - r) ^ 6 = ((1 - r) ^ 3) ^ 2 by ring, ← mul_pow, h2s]
    have hX4X0 : (1 - r) ^ 6 * (Ssum 4 (n + 1) r * (Ssum 0 (n + 1) r - 1)) =
        ((r + 11 * r ^ 2 + 11 * r ^ 3 + r ^ 4) +
          (-r - 11 * r ^ 2 - 11 * r ^ 3 - r ^ 4 - 4 * (N + 1) * r - 12 * (N + 1) * r ^ 2 +
            12 * (N + 1) * r ^ 3 + 4 * (N + 1) * r ^ 4 - 6 * (N + 1) ^ 2 * r + 6 * (N + 1) ^ 2 * r ^ 2 +
            6 * (N + 1) ^ 2 * r ^ 3 - 6 * (N + 1) ^ 2 * r ^ 4 - 4 * (N + 1) ^ 3 * r +
            12 * (N + 1) ^ 3 * r ^ 2 - 12 * (N + 1) ^ 3 * r ^ 3 + 4 * (N + 1) ^ 3 * r ^ 4 -
            (N + 1) ^ 4 + 4 * (N + 1) ^ 4 * r - 6 * (N + 1) ^ 4 * r ^ 2 + 4 * (N + 1) ^ 4 * r ^ 3 -
            (N + 1) ^ 4 * r ^ 4) * (rn * r)) * (r - rn * r) := by
      calc _ = ((1 - r) ^ 5 * Ssum 4 (n + 1) r) * ((1 - r) * (Ssum 0 (n + 1) r - 1)) := by ring
        _ = _ := by rw [h4s, hX0c]
    have lift : ∀ {d : ℕ} {A B : ℝ}, (1 - r) ^ d * A = B → d ≤ 6 →
        (1 - r) ^ 6 * A = (1 - r) ^ (6 - d) * B := fun {d A B} h hd => by
      have hp : (1 - r) ^ 6 = (1 - r) ^ (6 - d) * (1 - r) ^ d := by rw [← pow_add]; congr 1; omega
      rw [hp, mul_assoc, h]
    have e0 := lift (d := 1) (by simpa using h0s) (by decide)
    have e1 := lift h1s (by decide)
    have e2 := lift h2s (by decide)
    have e3 := lift h3s (by decide)
    have e4 := lift h4s (by decide)
    linear_combination (r ^ 2 + 10 * r + 1) * hX2sq - (r + 1) * hX4X0
      - N * rn * r ^ 2 * (N ^ 3 + 4 * N ^ 2 + 4 * N) * e0
      - N * rn * r ^ 2 * (2 * N ^ 3 + 8 * N ^ 2 + 6 * N - 4) * e1
      - N * rn * r ^ 2 * (4 * N ^ 2 - 10) * e2
      - N * rn * r ^ 2 * (-4 * N - 8) * e3
      - N * rn * r ^ 2 * (-2) * e4
  have hrhs_nn : 0 ≤ (1 - r) ^ 6 * (N * r ^ (n + 2) * ∑ k ∈ range (n + 1), ek k * r ^ k) :=
    mul_nonneg (le_of_lt h1mr) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_of_lt hr0) _))
      (sum_nonneg fun k hk => mul_nonneg (hek_nn k (mem_range.mp hk)) (pow_nonneg (le_of_lt hr0) k)))
  rw [← hid] at hrhs_nn
  exact nonneg_of_mul_nonneg_right hrhs_nn h1mr

private def sp0_0 (_r : ℝ) : ℝ := 1
private def sp1_0 (_M _r : ℝ) : ℝ := -1
private def sp0_1 (r : ℝ) : ℝ := r
private def sp1_1 (M r : ℝ) : ℝ := -r - M + M * r
private def sp0_2 (r : ℝ) : ℝ := r + r ^ 2
private def sp1_2 (M r : ℝ) : ℝ :=
  -r - r ^ 2 - 2 * M * r + 2 * M * r ^ 2 - M ^ 2 + 2 * M ^ 2 * r - M ^ 2 * r ^ 2
private def sp0_3 (r : ℝ) : ℝ := r + 4 * r ^ 2 + r ^ 3
private def sp1_3 (M r : ℝ) : ℝ :=
  -r - 4 * r ^ 2 - r ^ 3 - 3 * M * r + 3 * M * r ^ 3 - 3 * M ^ 2 * r + 6 * M ^ 2 * r ^ 2 -
    3 * M ^ 2 * r ^ 3 - M ^ 3 + 3 * M ^ 3 * r - 3 * M ^ 3 * r ^ 2 + M ^ 3 * r ^ 3
private def sp0_4 (r : ℝ) : ℝ := r + 11 * r ^ 2 + 11 * r ^ 3 + r ^ 4
private def sp1_4 (M r : ℝ) : ℝ :=
  -r - 11 * r ^ 2 - 11 * r ^ 3 - r ^ 4 - 4 * M * r - 12 * M * r ^ 2 + 12 * M * r ^ 3 + 4 * M * r ^ 4 -
    6 * M ^ 2 * r + 6 * M ^ 2 * r ^ 2 + 6 * M ^ 2 * r ^ 3 - 6 * M ^ 2 * r ^ 4 - 4 * M ^ 3 * r +
    12 * M ^ 3 * r ^ 2 - 12 * M ^ 3 * r ^ 3 + 4 * M ^ 3 * r ^ 4 - M ^ 4 + 4 * M ^ 4 * r -
    6 * M ^ 4 * r ^ 2 + 4 * M ^ 4 * r ^ 3 - M ^ 4 * r ^ 4
private def sp0_5 (r : ℝ) : ℝ := r + 26 * r ^ 2 + 66 * r ^ 3 + 26 * r ^ 4 + r ^ 5
private def sp1_5 (M r : ℝ) : ℝ :=
  -r - 26 * r ^ 2 - 66 * r ^ 3 - 26 * r ^ 4 - r ^ 5 - 5 * M * r - 50 * M * r ^ 2 + 50 * M * r ^ 4 +
    5 * M * r ^ 5 - 10 * M ^ 2 * r - 20 * M ^ 2 * r ^ 2 + 60 * M ^ 2 * r ^ 3 - 20 * M ^ 2 * r ^ 4 -
    10 * M ^ 2 * r ^ 5 - 10 * M ^ 3 * r + 20 * M ^ 3 * r ^ 2 - 20 * M ^ 3 * r ^ 4 + 10 * M ^ 3 * r ^ 5 -
    5 * M ^ 4 * r + 20 * M ^ 4 * r ^ 2 - 30 * M ^ 4 * r ^ 3 + 20 * M ^ 4 * r ^ 4 - 5 * M ^ 4 * r ^ 5 -
    M ^ 5 + 5 * M ^ 5 * r - 10 * M ^ 5 * r ^ 2 + 10 * M ^ 5 * r ^ 3 - 5 * M ^ 5 * r ^ 4 + M ^ 5 * r ^ 5
private def sp0_6 (r : ℝ) : ℝ := r + 57 * r ^ 2 + 302 * r ^ 3 + 302 * r ^ 4 + 57 * r ^ 5 + r ^ 6
private def sp1_6 (M r : ℝ) : ℝ :=
  -r - 57 * r ^ 2 - 302 * r ^ 3 - 302 * r ^ 4 - 57 * r ^ 5 - r ^ 6 - 6 * M * r - 150 * M * r ^ 2 -
    240 * M * r ^ 3 + 240 * M * r ^ 4 + 150 * M * r ^ 5 + 6 * M * r ^ 6 - 15 * M ^ 2 * r -
    135 * M ^ 2 * r ^ 2 + 150 * M ^ 2 * r ^ 3 + 150 * M ^ 2 * r ^ 4 - 135 * M ^ 2 * r ^ 5 -
    15 * M ^ 2 * r ^ 6 - 20 * M ^ 3 * r - 20 * M ^ 3 * r ^ 2 + 160 * M ^ 3 * r ^ 3 - 160 * M ^ 3 * r ^ 4 +
    20 * M ^ 3 * r ^ 5 + 20 * M ^ 3 * r ^ 6 - 15 * M ^ 4 * r + 45 * M ^ 4 * r ^ 2 - 30 * M ^ 4 * r ^ 3 -
    30 * M ^ 4 * r ^ 4 + 45 * M ^ 4 * r ^ 5 - 15 * M ^ 4 * r ^ 6 - 6 * M ^ 5 * r + 30 * M ^ 5 * r ^ 2 -
    60 * M ^ 5 * r ^ 3 + 60 * M ^ 5 * r ^ 4 - 30 * M ^ 5 * r ^ 5 + 6 * M ^ 5 * r ^ 6 - M ^ 6 +
    6 * M ^ 6 * r - 15 * M ^ 6 * r ^ 2 + 20 * M ^ 6 * r ^ 3 - 15 * M ^ 6 * r ^ 4 + 6 * M ^ 6 * r ^ 5 -
    M ^ 6 * r ^ 6
private def sp0_7 (r : ℝ) : ℝ := r + 120 * r ^ 2 + 1191 * r ^ 3 + 2416 * r ^ 4 + 1191 * r ^ 5 + 120 * r ^ 6 + r ^ 7
private def sp1_7 (M r : ℝ) : ℝ :=
  -r - 120 * r ^ 2 - 1191 * r ^ 3 - 2416 * r ^ 4 - 1191 * r ^ 5 - 120 * r ^ 6 - r ^ 7 - 7 * M * r -
    392 * M * r ^ 2 - 1715 * M * r ^ 3 + 1715 * M * r ^ 5 + 392 * M * r ^ 6 + 7 * M * r ^ 7 -
    21 * M ^ 2 * r - 504 * M ^ 2 * r ^ 2 - 315 * M ^ 2 * r ^ 3 + 1680 * M ^ 2 * r ^ 4 -
    315 * M ^ 2 * r ^ 5 - 504 * M ^ 2 * r ^ 6 - 21 * M ^ 2 * r ^ 7 - 35 * M ^ 3 * r -
    280 * M ^ 3 * r ^ 2 + 665 * M ^ 3 * r ^ 3 - 665 * M ^ 3 * r ^ 5 + 280 * M ^ 3 * r ^ 6 +
    35 * M ^ 3 * r ^ 7 - 35 * M ^ 4 * r + 315 * M ^ 4 * r ^ 3 - 560 * M ^ 4 * r ^ 4 +
    315 * M ^ 4 * r ^ 5 - 35 * M ^ 4 * r ^ 7 - 21 * M ^ 5 * r + 84 * M ^ 5 * r ^ 2 -
    105 * M ^ 5 * r ^ 3 + 105 * M ^ 5 * r ^ 5 - 84 * M ^ 5 * r ^ 6 + 21 * M ^ 5 * r ^ 7 -
    7 * M ^ 6 * r + 42 * M ^ 6 * r ^ 2 - 105 * M ^ 6 * r ^ 3 + 140 * M ^ 6 * r ^ 4 -
    105 * M ^ 6 * r ^ 5 + 42 * M ^ 6 * r ^ 6 - 7 * M ^ 6 * r ^ 7 - M ^ 7 + 7 * M ^ 7 * r -
    21 * M ^ 7 * r ^ 2 + 35 * M ^ 7 * r ^ 3 - 35 * M ^ 7 * r ^ 4 + 21 * M ^ 7 * r ^ 5 -
    7 * M ^ 7 * r ^ 6 + M ^ 7 * r ^ 7

private lemma r222_slice0 (r : ℝ) :
    210 * (r ^ 2 + 4 * r + 1) ^ 2 * sp0_2 r ^ 3 - 210 * (r + 1) ^ 3 * sp0_3 r ^ 2 * r = 0 := by
  unfold sp0_2 sp0_3; ring

private lemma r222_slice1 (r N : ℝ) :
    210 * (r ^ 2 + 4 * r + 1) ^ 2 * (3 * sp0_2 r ^ 2 * (sp1_2 (N + 1) r * r)) -
      210 * (r + 1) ^ 3 * (2 * sp0_3 r * (sp1_3 (N + 1) r * r) * r - sp0_3 r ^ 2 * r) =
    N * r ^ 3 *
      ((420 * N ^ 2 + 630 * N) * ((1 - r) ^ 8 * sp0_0 r) +
        (1372 * N ^ 2 + 1974 * N - 156) * ((1 - r) ^ 7 * sp0_1 r) +
        (1680 * N ^ 2 + 2247 * N - 546) * ((1 - r) ^ 6 * sp0_2 r) +
        (1400 * N ^ 2 + 1680 * N - 798) * ((1 - r) ^ 5 * sp0_3 r) +
        (420 * N ^ 2 + 315 * N - 630) * ((1 - r) ^ 4 * sp0_4 r) +
        (168 * N ^ 2 + 126 * N - 294) * ((1 - r) ^ 3 * sp0_5 r) +
        (-42 * N - 84) * ((1 - r) ^ 2 * sp0_6 r) - 12 * ((1 - r) * sp0_7 r)) := by
  unfold sp0_0 sp0_1 sp0_2 sp0_3 sp0_4 sp0_5 sp0_6 sp0_7 sp1_2 sp1_3; ring

set_option maxHeartbeats 400000 in
private lemma r222_slice2 (r N : ℝ) :
    210 * (r ^ 2 + 4 * r + 1) ^ 2 * (3 * sp0_2 r * (sp1_2 (N + 1) r * r) ^ 2) -
      210 * (r + 1) ^ 3 * ((sp1_3 (N + 1) r * r) ^ 2 * r - 2 * sp0_3 r * (sp1_3 (N + 1) r * r) * r) =
    N * r ^ 3 *
      (((420 * N ^ 2 + 630 * N) * ((1 - r) ^ 8 * sp1_0 N r) +
          (1372 * N ^ 2 + 1974 * N - 156) * ((1 - r) ^ 7 * sp1_1 N r) +
          (1680 * N ^ 2 + 2247 * N - 546) * ((1 - r) ^ 6 * sp1_2 N r) +
          (1400 * N ^ 2 + 1680 * N - 798) * ((1 - r) ^ 5 * sp1_3 N r) +
          (420 * N ^ 2 + 315 * N - 630) * ((1 - r) ^ 4 * sp1_4 N r) +
          (168 * N ^ 2 + 126 * N - 294) * ((1 - r) ^ 3 * sp1_5 N r) +
          (-42 * N - 84) * ((1 - r) ^ 2 * sp1_6 N r) - 12 * ((1 - r) * sp1_7 N r)) +
        (114 * N ^ 7 + 462 * N ^ 6 + 1211 * N ^ 5 + 1470 * N ^ 4 + 301 * N ^ 3 - 252 * N ^ 2 - 156 * N) * (1 - r) ^ 9 -
        ((816 * N ^ 7 + 1512 * N ^ 6 + 1372 * N ^ 5 + 2100 * N ^ 4 + 2114 * N ^ 3 + 588 * N ^ 2 - 312 * N) * ((1 - r) ^ 8 * (sp1_0 (N + 1) r * r)) +
          (-3024 * N ^ 6 - 6468 * N ^ 5 - 3360 * N ^ 4 + 840 * N ^ 3 - 28 * N ^ 2 - 1386 * N + 156) * ((1 - r) ^ 7 * (sp1_1 (N + 1) r * r)) +
          (3276 * N ^ 5 + 7560 * N ^ 4 + 5250 * N ^ 3 - 420 * N ^ 2 - 1953 * N + 546) * ((1 - r) ^ 6 * (sp1_2 (N + 1) r * r)) +
          (-840 * N ^ 4 - 1680 * N ^ 3 - 2240 * N ^ 2 - 1680 * N + 798) * ((1 - r) ^ 5 * (sp1_3 (N + 1) r * r)) +
          (-420 * N ^ 2 - 315 * N + 630) * ((1 - r) ^ 4 * (sp1_4 (N + 1) r * r)) +
          (-168 * N ^ 2 - 126 * N + 294) * ((1 - r) ^ 3 * (sp1_5 (N + 1) r * r)) +
          (42 * N + 84) * ((1 - r) ^ 2 * (sp1_6 (N + 1) r * r)) +
          12 * ((1 - r) * (sp1_7 (N + 1) r * r)))) := by
  unfold sp0_2 sp0_3 sp1_0 sp1_1 sp1_2 sp1_3 sp1_4 sp1_5 sp1_6 sp1_7; ring

set_option maxHeartbeats 400000 in
private lemma r222_slice3 (r N : ℝ) :
    210 * (r ^ 2 + 4 * r + 1) ^ 2 * (sp1_2 (N + 1) r * r) ^ 3 +
      210 * (r + 1) ^ 3 * (sp1_3 (N + 1) r * r) ^ 2 * r =
    N * r ^ 3 *
      (((816 * N ^ 7 + 1512 * N ^ 6 + 1372 * N ^ 5 + 2100 * N ^ 4 + 2114 * N ^ 3 + 588 * N ^ 2 - 312 * N) * ((1 - r) ^ 8 * (sp1_0 (2 * N + 1) r * r)) +
          (-3024 * N ^ 6 - 6468 * N ^ 5 - 3360 * N ^ 4 + 840 * N ^ 3 - 28 * N ^ 2 - 1386 * N + 156) * ((1 - r) ^ 7 * (sp1_1 (2 * N + 1) r * r)) +
          (3276 * N ^ 5 + 7560 * N ^ 4 + 5250 * N ^ 3 - 420 * N ^ 2 - 1953 * N + 546) * ((1 - r) ^ 6 * (sp1_2 (2 * N + 1) r * r)) +
          (-840 * N ^ 4 - 1680 * N ^ 3 - 2240 * N ^ 2 - 1680 * N + 798) * ((1 - r) ^ 5 * (sp1_3 (2 * N + 1) r * r)) +
          (-420 * N ^ 2 - 315 * N + 630) * ((1 - r) ^ 4 * (sp1_4 (2 * N + 1) r * r)) +
          (-168 * N ^ 2 - 126 * N + 294) * ((1 - r) ^ 3 * (sp1_5 (2 * N + 1) r * r)) +
          (42 * N + 84) * ((1 - r) ^ 2 * (sp1_6 (2 * N + 1) r * r)) +
          12 * ((1 - r) * (sp1_7 (2 * N + 1) r * r))) +
        210 * N ^ 5 * r * (1 - r) ^ 9) := by
  unfold sp1_0 sp1_1 sp1_2 sp1_3 sp1_4 sp1_5 sp1_6 sp1_7; ring

set_option maxHeartbeats 400000 in
/-- **Inequality (1696) (`eqIneqR222_033`):** `(r + 1)^3 * X_3^2 * X_0 ≤ (r^2 + 4*r + 1)^2 * X_2^3`. -/
theorem eqIneqR222_033 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r + 1) ^ 3 * Xsum 3 n r ^ 2 * Xsum 0 n r ≤ (r ^ 2 + 4 * r + 1) ^ 2 * Xsum 2 n r ^ 3 := by
  have hcont : Continuous (fun r => (r ^ 2 + 4 * r + 1) ^ 2 * Xsum 2 n r ^ 3 - (r + 1) ^ 3 * Xsum 3 n r ^ 2 * Xsum 0 n r) := by
    unfold Xsum; fun_prop
  suffices h : 0 ≤ (r ^ 2 + 4 * r + 1) ^ 2 * Xsum 2 n r ^ 3 - (r + 1) ^ 3 * Xsum 3 n r ^ 2 * Xsum 0 n r by linarith
  apply nonneg_on_Ioc_of_Ioo hcont _ hr0 hr1
  intro r hr0 hr1
  have h1mr : 0 < (1 - r) ^ 9 := pow_pos (by linarith) 9
  set N : ℝ := (n : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  let P1 : ℝ → ℝ := fun k =>
    -12 * k ^ 7 - 42 * k ^ 6 * N - 84 * k ^ 6 + 168 * k ^ 5 * N ^ 2 + 126 * k ^ 5 * N - 294 * k ^ 5 +
    420 * k ^ 4 * N ^ 2 + 315 * k ^ 4 * N - 630 * k ^ 4 + 1400 * k ^ 3 * N ^ 2 + 1680 * k ^ 3 * N - 798 * k ^ 3 +
    1680 * k ^ 2 * N ^ 2 + 2247 * k ^ 2 * N - 546 * k ^ 2 + 1372 * k * N ^ 2 + 1974 * k * N - 156 * k +
    420 * N ^ 2 + 630 * N
  let P2 : ℝ → ℝ := fun k =>
    12 * k ^ 7 + 42 * k ^ 6 * N + 84 * k ^ 6 - 168 * k ^ 5 * N ^ 2 - 126 * k ^ 5 * N + 294 * k ^ 5 -
    420 * k ^ 4 * N ^ 2 - 315 * k ^ 4 * N + 630 * k ^ 4 - 840 * k ^ 3 * N ^ 4 - 1680 * k ^ 3 * N ^ 3 -
    2240 * k ^ 3 * N ^ 2 - 1680 * k ^ 3 * N + 798 * k ^ 3 + 3276 * k ^ 2 * N ^ 5 + 7560 * k ^ 2 * N ^ 4 +
    5250 * k ^ 2 * N ^ 3 - 420 * k ^ 2 * N ^ 2 - 1953 * k ^ 2 * N + 546 * k ^ 2 - 3024 * k * N ^ 6 -
    6468 * k * N ^ 5 - 3360 * k * N ^ 4 + 840 * k * N ^ 3 - 28 * k * N ^ 2 - 1386 * k * N + 156 * k +
    816 * N ^ 7 + 1512 * N ^ 6 + 1372 * N ^ 5 + 2100 * N ^ 4 + 2114 * N ^ 3 + 588 * N ^ 2 - 312 * N
  let ck : ℕ → ℝ := fun k =>
    if k < n then P1 k
    else if k = n then 114 * N ^ 7 + 462 * N ^ 6 + 1211 * N ^ 5 + 1470 * N ^ 4 + 301 * N ^ 3 - 252 * N ^ 2 - 156 * N
    else if k ≤ 2 * n then P2 k
    else 210 * N ^ 5
  -- Nonnegativity of `ck k` using Chen Wang's EXACT algebraic decompositions (lines 1763-1792)!
  have hck_nn : ∀ k < 2 * n + 2, 0 ≤ ck k := by
    intro k hk
    dsimp only [ck]
    split_ifs with h1 h2 h3
    · -- `0 ≤ k < n`: substitute `l = k / N ∈ [0, 1)`
      set l : ℝ := (k : ℝ) / N
      have hl0 : 0 ≤ l := by positivity
      have hl1 : l ≤ 1 := by
        dsimp only [l]; rw [div_le_one (by linarith)]
        dsimp only [N]; exact_mod_cast le_of_lt h1
      have hkl : (k : ℝ) = l * N := by dsimp only [l]; field_simp
      dsimp only [P1]; rw [hkl]
      have hid : -12 * (l * N) ^ 7 - 42 * (l * N) ^ 6 * N - 84 * (l * N) ^ 6 + 168 * (l * N) ^ 5 * N ^ 2 +
            126 * (l * N) ^ 5 * N - 294 * (l * N) ^ 5 + 420 * (l * N) ^ 4 * N ^ 2 + 315 * (l * N) ^ 4 * N -
            630 * (l * N) ^ 4 + 1400 * (l * N) ^ 3 * N ^ 2 + 1680 * (l * N) ^ 3 * N - 798 * (l * N) ^ 3 +
            1680 * (l * N) ^ 2 * N ^ 2 + 2247 * (l * N) ^ 2 * N - 546 * (l * N) ^ 2 + 1372 * (l * N) * N ^ 2 +
            1974 * (l * N) * N - 156 * (l * N) + 420 * N ^ 2 + 630 * N =
          l ^ 5 * (168 - 42 * l - 12 * l ^ 2) * N ^ 7 +
          l ^ 4 * (420 + 126 * l - 84 * l ^ 2) * N ^ 6 +
          l ^ 3 * (1400 + 315 * l - 294 * l ^ 2) * N ^ 5 +
          l ^ 2 * (1680 + 1680 * l - 630 * l ^ 2) * N ^ 4 +
          l * (1372 + 2247 * l - 798 * l ^ 2) * N ^ 3 +
          (420 + 1974 * l - 546 * l ^ 2) * N ^ 2 +
          (630 - 156 * l) * N := by ring
      rw [hid]
      have hl2 : l ^ 2 ≤ l := by
        calc l ^ 2 = l * l := sq l
          _ ≤ l * 1 := mul_le_mul_of_nonneg_left hl1 hl0
          _ = l := mul_one l
      have f7 : 0 ≤ 168 - 42 * l - 12 * l ^ 2 := by linarith
      have f6 : 0 ≤ 420 + 126 * l - 84 * l ^ 2 := by linarith
      have f5 : 0 ≤ 1400 + 315 * l - 294 * l ^ 2 := by linarith
      have f4 : 0 ≤ 1680 + 1680 * l - 630 * l ^ 2 := by linarith
      have f3 : 0 ≤ 1372 + 2247 * l - 798 * l ^ 2 := by linarith
      have f2 : 0 ≤ 420 + 1974 * l - 546 * l ^ 2 := by linarith
      have f1 : 0 ≤ 630 - 156 * l := by linarith
      positivity
    · -- `k = n`: `114 N^7 + ... - 156 N ≥ 0` for `N ≥ 1`
      have : 114 * N ^ 7 + 462 * N ^ 6 + 1211 * N ^ 5 + 1470 * N ^ 4 + 301 * N ^ 3 - 252 * N ^ 2 - 156 * N =
          N * (114 * N ^ 6 + 462 * N ^ 5 + 1211 * N ^ 4 + 1470 * N ^ 3 + 301 * N ^ 2 - 252 * N - 156) := by ring
      rw [this]
      have hN2 : N ≤ N ^ 2 := by
        calc N = N * 1 := (mul_one N).symm
          _ ≤ N * N := mul_le_mul_of_nonneg_left hN1 (by linarith)
          _ = N ^ 2 := by ring
      have hN3 : N ^ 2 ≤ N ^ 3 := by
        calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
          _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
          _ = N ^ 3 := by ring
      have hN4 : N ^ 3 ≤ N ^ 4 := by
        calc N ^ 3 = N ^ 3 * 1 := (mul_one _).symm
          _ ≤ N ^ 3 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
          _ = N ^ 4 := by ring
      have hN5 : N ^ 4 ≤ N ^ 5 := by
        calc N ^ 4 = N ^ 4 * 1 := (mul_one _).symm
          _ ≤ N ^ 4 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
          _ = N ^ 5 := by ring
      have hN6 : N ^ 5 ≤ N ^ 6 := by
        calc N ^ 5 = N ^ 5 * 1 := (mul_one _).symm
          _ ≤ N ^ 5 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
          _ = N ^ 6 := by ring
      exact mul_nonneg (by linarith) (by linarith)
    · -- `n < k ≤ 2 * n`: substitute `l = 2 - k / N ∈ [0, 1]`!
      set l : ℝ := 2 - (k : ℝ) / N
      have hl0 : 0 ≤ l := by
        dsimp only [l]
        have : (k : ℝ) / N ≤ 2 := by rw [div_le_iff₀ (by linarith)]; dsimp only [N]; exact_mod_cast h3
        linarith
      have hl1 : l ≤ 1 := by
        dsimp only [l]
        have : 1 ≤ (k : ℝ) / N := by rw [le_div_iff₀ (by linarith), one_mul]; dsimp only [N]; exact_mod_cast (by omega : n ≤ k)
        linarith
      have hkl : (k : ℝ) = (2 - l) * N := by dsimp only [l]; field_simp; ring
      dsimp only [P2]; rw [hkl]
      have hid : 12 * ((2 - l) * N) ^ 7 + 42 * ((2 - l) * N) ^ 6 * N + 84 * ((2 - l) * N) ^ 6 -
            168 * ((2 - l) * N) ^ 5 * N ^ 2 - 126 * ((2 - l) * N) ^ 5 * N + 294 * ((2 - l) * N) ^ 5 -
            420 * ((2 - l) * N) ^ 4 * N ^ 2 - 315 * ((2 - l) * N) ^ 4 * N + 630 * ((2 - l) * N) ^ 4 -
            840 * ((2 - l) * N) ^ 3 * N ^ 4 - 1680 * ((2 - l) * N) ^ 3 * N ^ 3 -
            2240 * ((2 - l) * N) ^ 3 * N ^ 2 - 1680 * ((2 - l) * N) ^ 3 * N + 798 * ((2 - l) * N) ^ 3 +
            3276 * ((2 - l) * N) ^ 2 * N ^ 5 + 7560 * ((2 - l) * N) ^ 2 * N ^ 4 +
            5250 * ((2 - l) * N) ^ 2 * N ^ 3 - 420 * ((2 - l) * N) ^ 2 * N ^ 2 -
            1953 * ((2 - l) * N) ^ 2 * N + 546 * ((2 - l) * N) ^ 2 - 3024 * ((2 - l) * N) * N ^ 6 -
            6468 * ((2 - l) * N) * N ^ 5 - 3360 * ((2 - l) * N) * N ^ 4 + 840 * ((2 - l) * N) * N ^ 3 -
            28 * ((2 - l) * N) * N ^ 2 - 1386 * ((2 - l) * N) * N + 156 * ((2 - l) * N) +
            816 * N ^ 7 + 1512 * N ^ 6 + 1372 * N ^ 5 + 2100 * N ^ 4 + 2114 * N ^ 3 + 588 * N ^ 2 - 312 * N =
          (-12 * l ^ 7 + 210 * l ^ 6 - 1344 * l ^ 5 + 4200 * l ^ 4 - 5880 * l ^ 3 + 2940 * l ^ 2) * N ^ 7 +
          (84 * l ^ 6 - 882 * l ^ 5 + 3360 * l ^ 4 - 3360 * l ^ 3 - 2520 * l ^ 2 + 3780 * l) * N ^ 6 +
          (-294 * l ^ 5 + 2625 * l ^ 4 - 7000 * l ^ 3 + 7770 * l ^ 2 - 4200 * l + 2100) * N ^ 5 +
          (630 * l ^ 4 - 3360 * l ^ 3 + 4620 * l ^ 2 + 840 * l - 1260) * N ^ 4 +
          (-798 * l ^ 3 + 2835 * l ^ 2 - 1736 * l + 630) * N ^ 3 +
          (546 * l ^ 2 - 798 * l) * N ^ 2 + (-156 * l) * N := by ring
      rw [hid]
      have hl2 : l ^ 2 ≤ l := by
        calc l ^ 2 = l * l := sq l
          _ ≤ l * 1 := mul_le_mul_of_nonneg_left hl1 hl0
          _ = l := mul_one l
      have hl3 : l ^ 3 ≤ l ^ 2 := by
        calc l ^ 3 = l ^ 2 * l := by ring
          _ ≤ l ^ 2 * 1 := mul_le_mul_of_nonneg_left hl1 (sq_nonneg l)
          _ = l ^ 2 := mul_one _
      have h1ml : 0 ≤ 1 - l := by linarith
      -- Coeff of N^7: exact positive expansion in `u = 1 - l`!
      have c7 : 0 ≤ -12 * l ^ 7 + 210 * l ^ 6 - 1344 * l ^ 5 + 4200 * l ^ 4 - 5880 * l ^ 3 + 2940 * l ^ 2 := by
        have h : -12 * l ^ 7 + 210 * l ^ 6 - 1344 * l ^ 5 + 4200 * l ^ 4 - 5880 * l ^ 3 + 2940 * l ^ 2 =
            l ^ 2 * (114 + 732 * (1 - l) + 1308 * (1 - l) ^ 2 + 624 * (1 - l) ^ 3 + 150 * (1 - l) ^ 4 + 12 * (1 - l) ^ 5) := by ring
        rw [h]; positivity
      -- Coeff of N^6: exact positive Bernstein expansion of degree 5!
      have c6 : 0 ≤ 84 * l ^ 6 - 882 * l ^ 5 + 3360 * l ^ 4 - 3360 * l ^ 3 - 2520 * l ^ 2 + 3780 * l := by
        have h_u : 84 * l ^ 6 - 882 * l ^ 5 + 3360 * l ^ 4 - 3360 * l ^ 3 - 2520 * l ^ 2 + 3780 * l =
            l * (3780 * (1 - l) ^ 5 + 16380 * l * (1 - l) ^ 4 + 24360 * l ^ 2 * (1 - l) ^ 3 +
              15960 * l ^ 3 * (1 - l) ^ 2 + 4578 * l ^ 4 * (1 - l) + 462 * l ^ 5) := by ring
        rw [h_u]; positivity
      -- Coeff of N^5 (nonnegative on [0, 1]):
      have c5 : 0 ≤ -294 * l ^ 5 + 2625 * l ^ 4 - 7000 * l ^ 3 + 7770 * l ^ 2 - 4200 * l + 2100 := by
        have h : -294 * l ^ 5 + 2625 * l ^ 4 - 7000 * l ^ 3 + 7770 * l ^ 2 - 4200 * l + 2100 =
            2100 * (1 - l) ^ 2 + l ^ 2 * (2625 * (1 - l) ^ 2 + 1750 * (1 - l) + (1295 - 294 * l ^ 3)) := by ring
        rw [h]
        have : 0 ≤ 1295 - 294 * l ^ 3 := by linarith
        positivity
      -- Wang eq 1787: `[N^5] + [N^4] ≥ 0`, AND since `[N^5] ≥ 0` and `N ≥ 1`, `[N^5]*N^5 + [N^4]*N^4 ≥ ([N^5] + [N^4])*N^4 ≥ 0`!
      have c54 : 0 ≤ (-294 * l ^ 5 + 2625 * l ^ 4 - 7000 * l ^ 3 + 7770 * l ^ 2 - 4200 * l + 2100) +
          (630 * l ^ 4 - 3360 * l ^ 3 + 4620 * l ^ 2 + 840 * l - 1260) := by
        have h : (-294 * l ^ 5 + 2625 * l ^ 4 - 7000 * l ^ 3 + 7770 * l ^ 2 - 4200 * l + 2100) +
            (630 * l ^ 4 - 3360 * l ^ 3 + 4620 * l ^ 2 + 840 * l - 1260) =
            840 * (1 - 2 * l + 2 * l ^ 2) ^ 2 + 7 * l ^ 2 * (810 - 520 * l - 15 * l ^ 2 - 42 * l ^ 3) := by ring
        rw [h]
        have : 0 ≤ 810 - 520 * l - 15 * l ^ 2 - 42 * l ^ 3 := by linarith
        positivity
      -- Coeff of N^3 + N^2 + N (Wang eq 1789):
      have c3 : 0 ≤ -798 * l ^ 3 + 2835 * l ^ 2 - 1736 * l + 630 := by
        have h : -798 * l ^ 3 + 2835 * l ^ 2 - 1736 * l + 630 =
            630 * (1 - 2 * l) ^ 2 + 784 * l * (1 - l) + l ^ 2 * (1099 - 798 * l) := by ring
        rw [h]
        have : 0 ≤ 1099 - 798 * l := by linarith
        positivity
      have c321 : 0 ≤ (-798 * l ^ 3 + 2835 * l ^ 2 - 1736 * l + 630) +
          (546 * l ^ 2 - 798 * l) + (-156 * l) := by
        have h : (-798 * l ^ 3 + 2835 * l ^ 2 - 1736 * l + 630) + (546 * l ^ 2 - 798 * l) + (-156 * l) =
            523 * (1 - 2 * l) ^ 2 + (1 - l) * (798 * l ^ 2 - 491 * l + 107) := by ring
        rw [h]
        have h2 : 0 ≤ 798 * l ^ 2 - 491 * l + 107 := by
          rw [show 798 * l ^ 2 - 491 * l + 107 = (28 * l - 9) ^ 2 + 14 * l ^ 2 + 13 * l + 26 by ring]
          positivity
        positivity
      have hc2_neg : 546 * l ^ 2 - 798 * l ≤ 0 := by
        rw [show 546 * l ^ 2 - 798 * l = l * (546 * l - 798) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos hl0 (by linarith)
      have hN45 : N ^ 4 ≤ N ^ 5 := by
        calc N ^ 4 = N ^ 4 * 1 := (mul_one _).symm
          _ ≤ N ^ 4 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
          _ = N ^ 5 := by ring
      have hN23 : N ^ 2 ≤ N ^ 3 := by
        calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
          _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
          _ = N ^ 3 := by ring
      have hN13 : N ≤ N ^ 3 := by
        have hN12 : N ≤ N ^ 2 := by
          calc N = N * 1 := (mul_one _).symm
            _ ≤ N * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
            _ = N ^ 2 := by ring
        exact le_trans hN12 hN23
      have hpart54 : 0 ≤ (-294 * l ^ 5 + 2625 * l ^ 4 - 7000 * l ^ 3 + 7770 * l ^ 2 - 4200 * l + 2100) * N ^ 5 +
          (630 * l ^ 4 - 3360 * l ^ 3 + 4620 * l ^ 2 + 840 * l - 1260) * N ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hN45 c5
        have h2 : 0 ≤ ((-294 * l ^ 5 + 2625 * l ^ 4 - 7000 * l ^ 3 + 7770 * l ^ 2 - 4200 * l + 2100) +
            (630 * l ^ 4 - 3360 * l ^ 3 + 4620 * l ^ 2 + 840 * l - 1260)) * N ^ 4 := mul_nonneg c54 (by positivity)
        linarith
      have hpart321 : 0 ≤ (-798 * l ^ 3 + 2835 * l ^ 2 - 1736 * l + 630) * N ^ 3 +
          (546 * l ^ 2 - 798 * l) * N ^ 2 + (-156 * l) * N := by
        have h1 := mul_le_mul_of_nonpos_left hN23 hc2_neg
        have h2 := mul_le_mul_of_nonpos_left hN13 (by linarith : -156 * l ≤ 0)
        have h3 : 0 ≤ ((-798 * l ^ 3 + 2835 * l ^ 2 - 1736 * l + 630) +
            (546 * l ^ 2 - 798 * l) + (-156 * l)) * N ^ 3 := mul_nonneg c321 (by positivity)
        linarith
      have ht7 : 0 ≤ (-12 * l ^ 7 + 210 * l ^ 6 - 1344 * l ^ 5 + 4200 * l ^ 4 - 5880 * l ^ 3 + 2940 * l ^ 2) * N ^ 7 :=
        mul_nonneg c7 (by positivity)
      have ht6 : 0 ≤ (84 * l ^ 6 - 882 * l ^ 5 + 3360 * l ^ 4 - 3360 * l ^ 3 - 2520 * l ^ 2 + 3780 * l) * N ^ 6 :=
        mul_nonneg c6 (by positivity)
      linarith
    · positivity
  -- Algebraic identity `(1-r)^9 * LHS = (1-r)^9 * (N * r^(n+3) / 210 * ∑ ck r^k)`!
  have hid : (1 - r) ^ 9 * (210 * ((r ^ 2 + 4 * r + 1) ^ 2 * Xsum 2 n r ^ 3 - (r + 1) ^ 3 * Xsum 3 n r ^ 2 * Xsum 0 n r)) =
      (1 - r) ^ 9 * (N * r ^ (n + 3) * ∑ k ∈ range (2 * n + 2), ck k * r ^ k) := by
    have hsplit : ∑ k ∈ range (2 * n + 2), ck k * r ^ k =
        (∑ k ∈ range n, P1 k * r ^ k) +
        (114 * N ^ 7 + 462 * N ^ 6 + 1211 * N ^ 5 + 1470 * N ^ 4 + 301 * N ^ 3 - 252 * N ^ 2 - 156 * N) * r ^ n +
        (∑ k ∈ Ico (n + 1) (2 * n + 1), P2 k * r ^ k) +
        (210 * N ^ 5) * r ^ (2 * n + 1) := by
      rw [sum_range_succ]
      have htop : ck (2 * n + 1) = 210 * N ^ 5 := by
        dsimp only [ck]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [htop]
      congr 1
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (n + 1)) (by omega : n + 1 ≤ 2 * n + 1),
        ← sum_Ico_consecutive _ (Nat.zero_le n) (Nat.le_succ n), ← range_eq_Ico, Nat.Ico_succ_singleton, sum_singleton]
      congr 1
      · congr 1
        · apply sum_congr rfl; intro k hk; rw [mem_range] at hk; dsimp only [ck]; rw [if_pos hk]
        · dsimp only [ck]; rw [if_neg (by omega), if_pos rfl]
      · apply sum_congr rfl; intro k hk; rw [mem_Ico] at hk; dsimp only [ck]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hP1 : ∑ k ∈ range n, P1 k * r ^ k =
        (420 * N ^ 2 + 630 * N) * Ssum 0 n r +
        (1372 * N ^ 2 + 1974 * N - 156) * Ssum 1 n r +
        (1680 * N ^ 2 + 2247 * N - 546) * Ssum 2 n r +
        (1400 * N ^ 2 + 1680 * N - 798) * Ssum 3 n r +
        (420 * N ^ 2 + 315 * N - 630) * Ssum 4 n r +
        (168 * N ^ 2 + 126 * N - 294) * Ssum 5 n r +
        (-42 * N - 84) * Ssum 6 n r - 12 * Ssum 7 n r := by
      unfold Ssum; simp_rw [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro k _; dsimp only [P1]; ring
    have hico : ∀ m, ∑ k ∈ Ico (n + 1) (2 * n + 1), (k : ℝ) ^ m * r ^ k = Ssum m (2 * n + 1) r - Ssum m (n + 1) r := fun m => by
      unfold Ssum
      rw [range_eq_Ico, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (n + 1)) (by omega : n + 1 ≤ 2 * n + 1)]
      ring
    have hP2 : ∑ k ∈ Ico (n + 1) (2 * n + 1), P2 k * r ^ k =
        (816 * N ^ 7 + 1512 * N ^ 6 + 1372 * N ^ 5 + 2100 * N ^ 4 + 2114 * N ^ 3 + 588 * N ^ 2 - 312 * N) * (Ssum 0 (2 * n + 1) r - Ssum 0 (n + 1) r) +
        (-3024 * N ^ 6 - 6468 * N ^ 5 - 3360 * N ^ 4 + 840 * N ^ 3 - 28 * N ^ 2 - 1386 * N + 156) * (Ssum 1 (2 * n + 1) r - Ssum 1 (n + 1) r) +
        (3276 * N ^ 5 + 7560 * N ^ 4 + 5250 * N ^ 3 - 420 * N ^ 2 - 1953 * N + 546) * (Ssum 2 (2 * n + 1) r - Ssum 2 (n + 1) r) +
        (-840 * N ^ 4 - 1680 * N ^ 3 - 2240 * N ^ 2 - 1680 * N + 798) * (Ssum 3 (2 * n + 1) r - Ssum 3 (n + 1) r) +
        (-420 * N ^ 2 - 315 * N + 630) * (Ssum 4 (2 * n + 1) r - Ssum 4 (n + 1) r) +
        (-168 * N ^ 2 - 126 * N + 294) * (Ssum 5 (2 * n + 1) r - Ssum 5 (n + 1) r) +
        (42 * N + 84) * (Ssum 6 (2 * n + 1) r - Ssum 6 (n + 1) r) +
        12 * (Ssum 7 (2 * n + 1) r - Ssum 7 (n + 1) r) := by
      rw [← hico 0, ← hico 1, ← hico 2, ← hico 3, ← hico 4, ← hico 5, ← hico 6, ← hico 7]
      simp_rw [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro k _; dsimp only [P2]; ring
    -- Lift all `Ssum_closed_m` for `n`, `n + 1`, `2 * n + 1` to `(1 - r)^9`!
    have lift : ∀ {d : ℕ} {A B : ℝ}, (1 - r) ^ d * A = B → d ≤ 9 →
        (1 - r) ^ 9 * A = (1 - r) ^ (9 - d) * B := fun {d A B} h hd => by
      have hp : (1 - r) ^ 9 = (1 - r) ^ (9 - d) * (1 - r) ^ d := by rw [← pow_add]; congr 1; omega
      rw [hp, mul_assoc, h]
    rw [hsplit, hP1, hP2, Xsum_zero_eq_Ssum, Xsum_eq_Ssum 2 n r (by decide), Xsum_eq_Ssum 3 n r (by decide)]
    have h0n : (1 - r) ^ 9 * Ssum 0 n r = (1 - r) ^ 8 * (sp0_0 r + sp1_0 N r * r ^ n) := by
      have := lift (d := 1) (by simpa using Ssum_closed_0 n r) (by decide)
      unfold sp0_0 sp1_0; linear_combination this
    have h1n : (1 - r) ^ 9 * Ssum 1 n r = (1 - r) ^ 7 * (sp0_1 r + sp1_1 N r * r ^ n) := lift (Ssum_closed_1 n r) (by decide)
    have h2n : (1 - r) ^ 9 * Ssum 2 n r = (1 - r) ^ 6 * (sp0_2 r + sp1_2 N r * r ^ n) := lift (Ssum_closed_2 n r) (by decide)
    have h3n : (1 - r) ^ 9 * Ssum 3 n r = (1 - r) ^ 5 * (sp0_3 r + sp1_3 N r * r ^ n) := lift (Ssum_closed_3 n r) (by decide)
    have h4n : (1 - r) ^ 9 * Ssum 4 n r = (1 - r) ^ 4 * (sp0_4 r + sp1_4 N r * r ^ n) := lift (Ssum_closed_4 n r) (by decide)
    have h5n : (1 - r) ^ 9 * Ssum 5 n r = (1 - r) ^ 3 * (sp0_5 r + sp1_5 N r * r ^ n) := lift (Ssum_closed_5 n r) (by decide)
    have h6n : (1 - r) ^ 9 * Ssum 6 n r = (1 - r) ^ 2 * (sp0_6 r + sp1_6 N r * r ^ n) := lift (Ssum_closed_6 n r) (by decide)
    have h7n : (1 - r) ^ 9 * Ssum 7 n r = (1 - r) * (sp0_7 r + sp1_7 N r * r ^ n) := by
      have h := lift (Ssum_closed_7 n r) (by decide)
      rwa [show (9 - 8 : ℕ) = 1 by rfl, pow_one] at h
    have hrn1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    have hrn3 : r ^ (n + 3) = r ^ n * r ^ 3 := pow_add r n 3
    have hr2n1 : r ^ (2 * n + 1) = (r ^ n) ^ 2 * r := by rw [pow_succ, mul_comm 2 n, pow_mul]
    have hNs : ((n + 1 : ℕ) : ℝ) = N + 1 := by dsimp only [N]; push_cast; ring
    have hNt : ((2 * n + 1 : ℕ) : ℝ) = 2 * N + 1 := by dsimp only [N]; push_cast; ring
    have h0s0 : (1 - r) * Ssum 0 (n + 1) r = sp0_0 r + sp1_0 (N + 1) r * (r ^ n * r) := by
      have := Ssum_closed_0 (n + 1) r; rw [hrn1] at this; unfold sp0_0 sp1_0; linear_combination this
    have h2s0 : (1 - r) ^ 3 * Ssum 2 (n + 1) r = sp0_2 r + sp1_2 (N + 1) r * (r ^ n * r) := by
      have := Ssum_closed_2 (n + 1) r; rwa [hrn1, hNs] at this
    have h3s0 : (1 - r) ^ 4 * Ssum 3 (n + 1) r = sp0_3 r + sp1_3 (N + 1) r * (r ^ n * r) := by
      have := Ssum_closed_3 (n + 1) r; rwa [hrn1, hNs] at this
    have h0s : (1 - r) ^ 9 * Ssum 0 (n + 1) r = (1 - r) ^ 8 * (sp0_0 r + sp1_0 (N + 1) r * (r ^ n * r)) :=
      lift (d := 1) (by simpa using h0s0) (by decide)
    have h1s : (1 - r) ^ 9 * Ssum 1 (n + 1) r = (1 - r) ^ 7 * (sp0_1 r + sp1_1 (N + 1) r * (r ^ n * r)) := by
      have := lift (Ssum_closed_1 (n + 1) r) (by decide); rwa [hrn1, hNs] at this
    have h2s : (1 - r) ^ 9 * Ssum 2 (n + 1) r = (1 - r) ^ 6 * (sp0_2 r + sp1_2 (N + 1) r * (r ^ n * r)) := lift h2s0 (by decide)
    have h3s : (1 - r) ^ 9 * Ssum 3 (n + 1) r = (1 - r) ^ 5 * (sp0_3 r + sp1_3 (N + 1) r * (r ^ n * r)) := lift h3s0 (by decide)
    have h4s : (1 - r) ^ 9 * Ssum 4 (n + 1) r = (1 - r) ^ 4 * (sp0_4 r + sp1_4 (N + 1) r * (r ^ n * r)) := by
      have := lift (Ssum_closed_4 (n + 1) r) (by decide); rwa [hrn1, hNs] at this
    have h5s : (1 - r) ^ 9 * Ssum 5 (n + 1) r = (1 - r) ^ 3 * (sp0_5 r + sp1_5 (N + 1) r * (r ^ n * r)) := by
      have := lift (Ssum_closed_5 (n + 1) r) (by decide); rwa [hrn1, hNs] at this
    have h6s : (1 - r) ^ 9 * Ssum 6 (n + 1) r = (1 - r) ^ 2 * (sp0_6 r + sp1_6 (N + 1) r * (r ^ n * r)) := by
      have := lift (Ssum_closed_6 (n + 1) r) (by decide); rwa [hrn1, hNs] at this
    have h7s : (1 - r) ^ 9 * Ssum 7 (n + 1) r = (1 - r) * (sp0_7 r + sp1_7 (N + 1) r * (r ^ n * r)) := by
      have h := lift (Ssum_closed_7 (n + 1) r) (by decide)
      rwa [hrn1, hNs, show (9 - 8 : ℕ) = 1 by rfl, pow_one] at h
    have h0t : (1 - r) ^ 9 * Ssum 0 (2 * n + 1) r = (1 - r) ^ 8 * (sp0_0 r + sp1_0 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have := lift (d := 1) (by simpa using Ssum_closed_0 (2 * n + 1) r) (by decide)
      rw [hr2n1] at this; unfold sp0_0 sp1_0; linear_combination this
    have h1t : (1 - r) ^ 9 * Ssum 1 (2 * n + 1) r = (1 - r) ^ 7 * (sp0_1 r + sp1_1 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have := lift (Ssum_closed_1 (2 * n + 1) r) (by decide); rwa [hr2n1, hNt] at this
    have h2t : (1 - r) ^ 9 * Ssum 2 (2 * n + 1) r = (1 - r) ^ 6 * (sp0_2 r + sp1_2 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have := lift (Ssum_closed_2 (2 * n + 1) r) (by decide); rwa [hr2n1, hNt] at this
    have h3t : (1 - r) ^ 9 * Ssum 3 (2 * n + 1) r = (1 - r) ^ 5 * (sp0_3 r + sp1_3 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have := lift (Ssum_closed_3 (2 * n + 1) r) (by decide); rwa [hr2n1, hNt] at this
    have h4t : (1 - r) ^ 9 * Ssum 4 (2 * n + 1) r = (1 - r) ^ 4 * (sp0_4 r + sp1_4 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have := lift (Ssum_closed_4 (2 * n + 1) r) (by decide); rwa [hr2n1, hNt] at this
    have h5t : (1 - r) ^ 9 * Ssum 5 (2 * n + 1) r = (1 - r) ^ 3 * (sp0_5 r + sp1_5 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have := lift (Ssum_closed_5 (2 * n + 1) r) (by decide); rwa [hr2n1, hNt] at this
    have h6t : (1 - r) ^ 9 * Ssum 6 (2 * n + 1) r = (1 - r) ^ 2 * (sp0_6 r + sp1_6 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have := lift (Ssum_closed_6 (2 * n + 1) r) (by decide); rwa [hr2n1, hNt] at this
    have h7t : (1 - r) ^ 9 * Ssum 7 (2 * n + 1) r = (1 - r) * (sp0_7 r + sp1_7 (2 * N + 1) r * ((r ^ n) ^ 2 * r)) := by
      have h := lift (Ssum_closed_7 (2 * n + 1) r) (by decide)
      rwa [hr2n1, hNt, show (9 - 8 : ℕ) = 1 by rfl, pow_one] at h
    rw [hrn3, hr2n1]
    set rn := r ^ n
    have hX0c : (1 - r) * (Ssum 0 (n + 1) r - 1) = r - rn * r := by
      unfold sp0_0 sp1_0 at h0s0; linear_combination h0s0
    have hX2cube : (1 - r) ^ 9 * Ssum 2 (n + 1) r ^ 3 = (sp0_2 r + sp1_2 (N + 1) r * (rn * r)) ^ 3 := by
      rw [show (1 - r) ^ 9 = ((1 - r) ^ 3) ^ 3 by ring, ← mul_pow, h2s0]
    have hX3sqX0 : (1 - r) ^ 9 * (Ssum 3 (n + 1) r ^ 2 * (Ssum 0 (n + 1) r - 1)) =
        (sp0_3 r + sp1_3 (N + 1) r * (rn * r)) ^ 2 * (r - rn * r) := by
      calc _ = ((1 - r) ^ 4 * Ssum 3 (n + 1) r) ^ 2 * ((1 - r) * (Ssum 0 (n + 1) r - 1)) := by ring
        _ = _ := by rw [h3s0, hX0c]
    have hLHS : (1 - r) ^ 9 * (210 * ((r ^ 2 + 4 * r + 1) ^ 2 * Ssum 2 (n + 1) r ^ 3 -
          (r + 1) ^ 3 * Ssum 3 (n + 1) r ^ 2 * (Ssum 0 (n + 1) r - 1))) =
        210 * (r ^ 2 + 4 * r + 1) ^ 2 * ((1 - r) ^ 9 * Ssum 2 (n + 1) r ^ 3) -
        210 * (r + 1) ^ 3 * ((1 - r) ^ 9 * (Ssum 3 (n + 1) r ^ 2 * (Ssum 0 (n + 1) r - 1))) := by ring
    rw [hLHS, hX2cube, hX3sqX0]
    have hpull0 : ∀ (a b : ℝ), (1 - r) ^ 9 * (a * b) = a * ((1 - r) ^ 9 * b) := fun a b => by ring
    have hpullS : ∀ (c : ℝ) (k m : ℕ), (1 - r) ^ 9 * (c * Ssum k m r) = c * ((1 - r) ^ 9 * Ssum k m r) :=
      fun c k m => by ring
    rw [hpull0 (N * (rn * r ^ 3))]
    simp only [mul_add, mul_sub, hpullS]
    rw [h0n, h1n, h2n, h3n, h4n, h5n, h6n, h7n, h0t, h1t, h2t, h3t, h4t, h5t, h6t, h7t,
      h0s, h1s, h2s, h3s, h4s, h5s, h6s, h7s]
    linear_combination r222_slice0 r + rn * r222_slice1 r N + rn ^ 2 * r222_slice2 r N + rn ^ 3 * r222_slice3 r N
  have hrhs_nn : 0 ≤ (1 - r) ^ 9 * (N * r ^ (n + 3) * ∑ k ∈ range (2 * n + 2), ck k * r ^ k) :=
    mul_nonneg (le_of_lt h1mr) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_of_lt hr0) _))
      (sum_nonneg fun k hk => mul_nonneg (hck_nn k (mem_range.mp hk)) (pow_nonneg (le_of_lt hr0) k)))
  rw [← hid] at hrhs_nn
  have h210 := nonneg_of_mul_nonneg_right hrhs_nn h1mr
  linarith

-- ### Part 3: `leRDerivative1` and `leRRational1` (`cwang11.tex` lines 1846–1884)

/-- **Chen Wang Lemma `leRDerivative1`:** for `r ∈ (0, 1)` and real `x ≥ 1`,
    `((1 - r^x)*(1 - r^((x-1)/2))) / (1 - r)^2 ≤ deriv (fun t => (1 - t^x)/(1 - t)) r ≤ (1 - r^x)^2 / (1 - r)^2`. -/
theorem leRDerivative1 {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 1 ≤ x) :
    let d := deriv (fun t : ℝ => (1 - t ^ x) / (1 - t)) r
    (1 - r ^ x) * (1 - r ^ ((x - 1) / 2)) / (1 - r) ^ 2 ≤ d ∧ d ≤ (1 - r ^ x) ^ 2 / (1 - r) ^ 2 := by
  intro d
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hd_val : HasDerivAt (fun t : ℝ => (1 - t ^ x) / (1 - t))
      ((-x * r ^ (x - 1) * (1 - r) + (1 - r ^ x)) / (1 - r) ^ 2) r := by
    have hnum : HasDerivAt (fun t : ℝ => 1 - t ^ x) (-(x * r ^ (x - 1))) r := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr0))).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    exact (hnum.div hden h1mr).congr_deriv (by ring)
  have hd_eq : d = ((1 - r ^ x) - x * r ^ (x - 1) * (1 - r)) / (1 - r) ^ 2 := by
    dsimp only [d]; rw [hd_val.deriv]; ring
  rw [hd_eq]
  set u := -Real.log r
  have hu : 0 < u := by dsimp only [u]; linarith [Real.log_neg hr0 hr1]
  have hr_exp : r = Real.exp (-u) := by dsimp only [u]; rw [neg_neg, Real.exp_log hr0]
  have hrp_exp : ∀ a : ℝ, r ^ a = Real.exp (-a * u) := fun a => by
    rw [Real.rpow_def_of_pos hr0]; congr 1; dsimp only [u]; ring
  constructor
  · -- Lower bound: `x * sinh(u/2) ≤ sinh(x * u / 2)`!
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    -- Check algebra: `((1 - r^x) - x r^(x-1) (1 - r)) - (1 - r^x)(1 - r^((x-1)/2))`
    -- `= r^(x - 1/2) * (r^(-x/2) - r^(x/2) - x * (r^(-1/2) - r^(1/2)))`
    -- `= 2 * r^(x - 1/2) * (sinh(x*u/2) - x * sinh(u/2))`!
    have hsinh_ineq : x * Real.sinh (u / 2) ≤ Real.sinh (x * (u / 2)) := by
      set v := u / 2
      have hv : 0 < v := by positivity
      -- First prove `sinh v ≤ v * cosh v`:
      have hvc : Real.sinh v ≤ v * Real.cosh v := by
        have hm : MonotoneOn (fun s => s * Real.cosh s - Real.sinh s) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun s _ => ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s) |>.sub (Real.hasDerivAt_sinh s)).continuousAt.continuousWithinAt)
            (fun s _ => ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s) |>.sub (Real.hasDerivAt_sinh s)).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
              have hd : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (s * Real.sinh s) s :=
                ((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s) |>.sub (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
              rw [hd.deriv]; exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0))
        have := hm (le_refl (0 : ℝ)) (le_of_lt hv) (le_of_lt hv)
        simp only [zero_mul, Real.sinh_zero, sub_zero] at this
        linarith
      -- Next `s ↦ sinh(s * v) - s * sinh v` is monotone on `[1, ∞)`:
      have hm2 : MonotoneOn (fun s => Real.sinh (s * v) - s * Real.sinh v) (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun s _ => (by
            have d1 : HasDerivAt (fun t => Real.sinh (t * v)) (v * Real.cosh (s * v)) s := by
              simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (s * v)).comp s ((hasDerivAt_id' s).mul_const v)).congr_deriv (by ring)
            have d2 : HasDerivAt (fun t => t * Real.sinh v) (Real.sinh v) s := by
              simpa using (hasDerivAt_id' s).mul_const (Real.sinh v)
            exact (d1.sub d2).continuousAt.continuousWithinAt))
          (fun s _ => (by
            have d1 : HasDerivAt (fun t => Real.sinh (t * v)) (v * Real.cosh (s * v)) s := by
              simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (s * v)).comp s ((hasDerivAt_id' s).mul_const v)).congr_deriv (by ring)
            have d2 : HasDerivAt (fun t => t * Real.sinh v) (Real.sinh v) s := by
              simpa using (hasDerivAt_id' s).mul_const (Real.sinh v)
            exact (d1.sub d2).differentiableAt.differentiableWithinAt))
          (fun s hs => by
            have hs1 : 1 ≤ s := le_of_lt (by simpa using hs)
            have d1 : HasDerivAt (fun t => Real.sinh (t * v)) (v * Real.cosh (s * v)) s := by
              simpa [Function.comp_def] using ((Real.hasDerivAt_sinh (s * v)).comp s ((hasDerivAt_id' s).mul_const v)).congr_deriv (by ring)
            have d2 : HasDerivAt (fun t => t * Real.sinh v) (Real.sinh v) s := by
              simpa using (hasDerivAt_id' s).mul_const (Real.sinh v)
            have hd : HasDerivAt (fun t => Real.sinh (t * v) - t * Real.sinh v) (v * Real.cosh (s * v) - Real.sinh v) s :=
              d1.sub d2
            rw [hd.deriv]
            have hcm : Real.cosh v ≤ Real.cosh (s * v) := by
              rw [Real.cosh_le_cosh, abs_of_pos hv, abs_of_pos (by nlinarith)]
              nlinarith
            nlinarith)
      have := hm2 (le_refl (1 : ℝ)) hx hx
      simp only [one_mul, sub_self] at this
      linarith
    have hid : ((1 - r ^ x) - x * r ^ (x - 1) * (1 - r)) - (1 - r ^ x) * (1 - r ^ ((x - 1) / 2)) =
        2 * Real.exp (-(x - 1 / 2) * u) * (Real.sinh (x * (u / 2)) - x * Real.sinh (u / 2)) := by
      rw [hrp_exp x, hrp_exp (x - 1), hrp_exp ((x - 1) / 2), hr_exp, Real.sinh_eq, Real.sinh_eq]
      have e1 : Real.exp (-(x - 1 / 2) * u) * Real.exp (x * (u / 2)) = Real.exp (-((x - 1) / 2) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(x - 1 / 2) * u) * Real.exp (-(x * (u / 2))) = Real.exp (-x * u) * Real.exp (-((x - 1) / 2) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (-(x - 1 / 2) * u) * Real.exp (u / 2) = Real.exp (-(x - 1) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have e4 : Real.exp (-(x - 1 / 2) * u) * Real.exp (-(u / 2)) = Real.exp (-(x - 1) * u) * Real.exp (-u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination -e1 + e2 + x * e3 - x * e4
    have hnn : 0 ≤ 2 * Real.exp (-(x - 1 / 2) * u) * (Real.sinh (x * (u / 2)) - x * Real.sinh (u / 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · -- Upper bound: `r * (1 - r^x) ≤ x * (1 - r)`!
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h1 : 1 - r ^ x ≤ x * u := by
      rw [hrp_exp x]
      have := Real.add_one_le_exp (-x * u)
      linarith
    have h2 : r * u ≤ 1 - r := by
      rw [hr_exp]
      have h3 := Real.add_one_le_exp u
      have hmul : Real.exp (-u) * (u + 1) ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos _))
      have he1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hrx_le : r * (1 - r ^ x) ≤ x * (1 - r) := by
      calc r * (1 - r ^ x) ≤ r * (x * u) := mul_le_mul_of_nonneg_left h1 (le_of_lt hr0)
        _ = x * (r * u) := by ring
        _ ≤ x * (1 - r) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have hrxm1 : r ^ (x - 1) * r = r ^ x := by
      rw [← Real.rpow_add_one (ne_of_gt hr0), sub_add_cancel]
    have hid : (1 - r ^ x) ^ 2 - ((1 - r ^ x) - x * r ^ (x - 1) * (1 - r)) =
        r ^ (x - 1) * (x * (1 - r) - r * (1 - r ^ x)) := by
      linear_combination (1 - r ^ x) * hrxm1
    have hnn : 0 ≤ r ^ (x - 1) * (x * (1 - r) - r * (1 - r ^ x)) :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hr0 _)) (by linarith)
    linarith

end WangMod3b

theorem OMA.solution : OMA.R_mo_29233_R1_H2_R1_H1_R1.H2 := by
  refine ⟨?_, ?_⟩
  · intro n hn r hr0 hr1
    have h000_2 := WangMod3b.eqIneqR000_2 n hn hr0 hr1
    have hX0_nn : 0 ≤ WangMod3b.Xsum 0 n r :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg (le_of_lt hr0) _)
    have h2 : r ^ 3 * WangMod3b.Xsum 2 n r ≤ 2 * WangMod3b.Xsum 0 n r ^ 3 := by
      calc r ^ 3 * WangMod3b.Xsum 2 n r
          = r * (r ^ 2 * WangMod3b.Xsum 2 n r) := by ring
        _ ≤ r * ((r + 1) * WangMod3b.Xsum 0 n r ^ 3) := mul_le_mul_of_nonneg_left h000_2 (le_of_lt hr0)
        _ = (r ^ 2 + r) * WangMod3b.Xsum 0 n r ^ 3 := by ring
        _ ≤ 2 * WangMod3b.Xsum 0 n r ^ 3 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hX0_nn 3)
    exact ⟨WangMod3b.eqIneqR2_000 n hn hr0 hr1, h2,
      WangMod3b.eqIneqR02_3 n hn hr0 hr1, WangMod3b.eqIneqR002_4 n hn hr0 hr1,
      WangMod3b.eqIneqR22_04 n hn hr0 hr1, WangMod3b.eqIneqR222_033 n hn hr0 hr1⟩
  · intro r x hr0 hr1 hx
    exact WangMod3b.leRDerivative1 hr0 hr1 hx
