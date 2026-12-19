import OMAReductions.R_mo_107534_R1
-- Step mo-107534.R1.H2: hypothesis H2 of reduction mo-107534.R1
-- Credit: @muhuuh

/-! Proof of the region `n ≥ 1201`, `x ≤ -1`.
Write `P = ∑ k^x`, `Q = ∑ k^x log k`, `R = ∑ k^x log² k` over `k = 1..n`, `a = (n+1)^x`,
`l = log (n+1)`. Adding the point `l` with weight `a` does not lower the variance as soon as
`R ≤ l Q`, `Q ≤ l P` (both because `0 ≤ log k ≤ l`) and `Q (2P + a) ≤ l P²` (`core`).
The last inequality: `Q ≤ (l/2 - 7/100) P` and `a Q ≤ (14/100) P²`. For the first, the weights
`k^x = k^{-1} · k^{x+1}` with `k^{x+1}` decreasing in `k` move mass to small `k`, so a sign-change
argument (`pointwise`) reduces it to `x = -1`: `∑ log k / k ≤ (l/2 - 7/100) ∑ 1/k`, which follows
from `∑ log k / k ≤ (log n)²/2 + 1/2` and `∑ 1/k ≥ log (n+1) + 3/10` (both by induction). -/

open Finset

namespace WCJ107534H2

/-- The algebraic core: adding the point `l` with weight `a` does not decrease the variance. -/
lemma core (P Q R a l : ℝ) (hP : 0 < P) (ha : 0 < a) (hRQ : R ≤ l * Q) (hQP : Q ≤ l * P)
    (hkey : Q * (2 * P + a) ≤ l * P ^ 2) :
    (R * P - Q ^ 2) / P ^ 2 ≤ ((R + a * l ^ 2) * (P + a) - (Q + a * l) ^ 2) / (P + a) ^ 2 := by
  have hPa : 0 < P + a := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hA : 0 ≤ l * P - Q := by linarith
  have h1 : 0 ≤ l * P ^ 2 - Q * (2 * P + a) := by linarith
  have h2 : 0 ≤ l * Q - R := by linarith
  have hprod : 0 ≤ a * ((l * P - Q) * (l * P ^ 2 - Q * (2 * P + a))
        + P * (P + a) * (l * Q - R)) :=
    mul_nonneg ha.le (add_nonneg (mul_nonneg hA h1) (mul_nonneg (mul_nonneg hP.le hPa.le) h2))
  have e : ((R + a * l ^ 2) * (P + a) - (Q + a * l) ^ 2) * P ^ 2 - (R * P - Q ^ 2) * (P + a) ^ 2
      = a * ((l * P - Q) * (l * P ^ 2 - Q * (2 * P + a)) + P * (P + a) * (l * Q - R)) := by
    ring
  linarith

/-- Sign change: for `x ≤ -1`, `e^{ux} (u - c) ≤ e^{(x+1)c} e^{-u} (u - c)` for all `u`. -/
lemma pointwise (x c u : ℝ) (hx : x ≤ -1) :
    Real.exp (u * x) * (u - c) ≤ Real.exp ((x + 1) * c) * (Real.exp (-u) * (u - c)) := by
  have hsplit : Real.exp (u * x) = Real.exp ((x + 1) * u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, mul_assoc]
  rcases le_total c u with h | h
  · have hE : Real.exp ((x + 1) * u) ≤ Real.exp ((x + 1) * c) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0:ℝ) ≤ -(x + 1) by linarith)])
    have h0 : 0 ≤ Real.exp (-u) * (u - c) := mul_nonneg (Real.exp_pos _).le (by linarith)
    exact mul_le_mul_of_nonneg_right hE h0
  · have hE : Real.exp ((x + 1) * c) ≤ Real.exp ((x + 1) * u) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0:ℝ) ≤ -(x + 1) by linarith)])
    have h0 : Real.exp (-u) * (u - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    exact mul_le_mul_of_nonpos_right hE h0

lemma cast_pos_of_mem {n k : ℕ} (hk : k ∈ Icc 1 n) : (0 : ℝ) < k := by
  have := (mem_Icc.mp hk).1
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this

/-- The weights `k^x`, `x ≤ -1`, compared with the weights `1/k`. -/
lemma sum_shift (n : ℕ) (x c : ℝ) (hx : x ≤ -1) :
    ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * (Real.log k - c) ≤
      Real.exp ((x + 1) * c) * ∑ k ∈ Icc 1 n, (Real.log k - c) / k := by
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hk0 : (0 : ℝ) < k := cast_pos_of_mem hk
  have h := pointwise x c (Real.log k) hx
  rw [Real.rpow_def_of_pos hk0]
  have e : Real.exp (-Real.log k) * (Real.log k - c) = (Real.log k - c) / k := by
    rw [Real.exp_neg, Real.exp_log hk0, div_eq_inv_mul]
  rw [← e]
  exact h

/-- One induction step of `sum_log_div_le`, as real algebra: with `d = L1 - L0 ∈ [q, p]`,
`p - q = p q` and `L1 ≥ p/2`. -/
lemma step_alg (L0 L1 p q : ℝ) (hpq : p - q = p * q) (hd1 : q ≤ L1 - L0) (hd2 : L1 - L0 ≤ p)
    (hL : p / 2 ≤ L1) (hq0 : 0 ≤ q) : L1 * q ≤ (L1 ^ 2 - L0 ^ 2) / 2 + (p - q) / 2 := by
  have hprod : 0 ≤ (L1 - L0 - q) * (L1 - p / 2) := mul_nonneg (by linarith) (by linarith)
  have hd0 : 0 ≤ L1 - L0 := by linarith
  have hsq : (L1 - L0) ^ 2 ≤ (L1 - L0) * p := by nlinarith
  nlinarith

/-- `∑_{k ≤ n} log k / k ≤ (log n)² / 2 + (1 - 1/n) / 2`. -/
lemma sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, Real.log k / k ≤ Real.log n ^ 2 / 2 + (1 - 1 / (n : ℝ)) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmp : (0 : ℝ) < m := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hpq : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / (m : ℝ) * (1 / ((m : ℝ) + 1)) := by
      field_simp; ring
    have hd1 : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log m := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m / (m + 1) by positivity)
      rw [Real.log_div hmp.ne' hm1.ne'] at h
      have : (m : ℝ) / (m + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
      linarith
    have hd2 : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m + 1) / m by positivity)
      rw [Real.log_div hm1.ne' hmp.ne'] at h
      have : ((m : ℝ) + 1) / m - 1 = 1 / (m : ℝ) := by field_simp; ring
      linarith
    have hL : 1 / (m : ℝ) / 2 ≤ Real.log ((m : ℝ) + 1) := by
      have h2 : Real.log 2 ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
      have hl2 := Real.log_two_gt_d9
      have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hmp]; exact hm0
      linarith
    have hstep := step_alg (Real.log m) (Real.log ((m : ℝ) + 1)) (1 / (m : ℝ))
      (1 / ((m : ℝ) + 1)) hpq hd1 hd2 hL (by positivity)
    have e : Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) =
        Real.log ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by ring
    rw [e]
    linarith

/-- `∑_{k ≤ n} 1/k ≥ log (n+1) + 3/10`. -/
lemma harm_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) + 3 / 10 ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) / k := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + 1 + 1) / (m + 1) by positivity)
    rw [Real.log_div (by positivity) hmp.ne'] at h
    have : ((m : ℝ) + 1 + 1) / (m + 1) - 1 = 1 / ((m : ℝ) + 1) := by field_simp; ring
    linarith

/-- `log (n+1) ≥ 7` for `n ≥ 1201`. -/
lemma log_ge_seven (n : ℕ) (hn : 1201 ≤ n) : 7 ≤ Real.log ((n : ℝ) + 1) := by
  have hn' : (1201 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 7
  have h3 : (2.7182818286 : ℝ) ^ 7 ≤ 1202 := by norm_num
  linarith

/-- `log (n+1) ≤ (14/100) (n+1)` for `n ≥ 1201` (any `n ≥ 24` works). -/
lemma log_le_frac (n : ℕ) (hn : 1201 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ 14 / 100 * ((n : ℝ) + 1) := by
  have hn' : (1201 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 50 by positivity)
  rw [Real.log_div hy.ne' (by norm_num)] at h
  have h50 : Real.log 50 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    have h3 : (50 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
    linarith
  linarith

/-- The `x = -1` inequality: `∑ (log k - c)/k ≤ 0` for `c = log(n+1)/2 - 7/100`. -/
lemma base_ineq (n : ℕ) (hn : 1201 ≤ n) :
    ∑ k ∈ Icc 1 n, (Real.log k - (Real.log ((n : ℝ) + 1) / 2 - 7 / 100)) / k ≤ 0 := by
  have hn1 : 1 ≤ n := by omega
  have hS := sum_log_div_le n hn1
  have hH := harm_ge n hn1
  have h7 := log_ge_seven n hn
  have hnp : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hnp
  have hlognl : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  generalize Real.log ((n : ℝ) + 1) = l at hH h7 hlognl ⊢
  have e : ∑ k ∈ Icc 1 n, (Real.log k - (l / 2 - 7 / 100)) / k =
      ∑ k ∈ Icc 1 n, Real.log k / k - (l / 2 - 7 / 100) * ∑ k ∈ Icc 1 n, (1 : ℝ) / k := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [e]
  have hsq : Real.log n ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hlogn0 hlognl 2
  have hc : 0 ≤ l / 2 - 7 / 100 := by linarith
  have hcH := mul_le_mul_of_nonneg_left hH hc
  have hinv : 0 ≤ 1 / (n : ℝ) := by positivity
  nlinarith

end WCJ107534H2

open WCJ107534H2 in
theorem OMA.solution : OMA.R_mo_107534_R1.H2 := by
  intro n hn x hx
  have hn1 : 1 ≤ n := by omega
  unfold OMA.S_mo_107534.powerSum
  simp only [sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
  -- notation
  set P := ∑ k ∈ Icc 1 n, (k : ℝ) ^ x with hP
  set Q := ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k with hQ
  set R := ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * Real.log k ^ 2 with hR
  set a := (((n + 1 : ℕ) : ℝ)) ^ x with ha_def
  set l := Real.log (((n + 1 : ℕ) : ℝ)) with hl_def
  have hNc : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := Nat.cast_succ n
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hl : l = Real.log ((n : ℝ) + 1) := by rw [hl_def, hNc]
  -- facts on the terms
  have hlog : ∀ k ∈ Icc 1 n, 0 ≤ Real.log k ∧ Real.log k ≤ l := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
    refine ⟨Real.log_nonneg hk1, ?_⟩
    rw [hl]
    exact Real.log_le_log (by linarith) (by linarith)
  have hw : ∀ k ∈ Icc 1 n, (0 : ℝ) ≤ (k : ℝ) ^ x := fun k hk =>
    (Real.rpow_pos_of_pos (cast_pos_of_mem hk) x).le
  -- P ≥ 1
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℕ) ∈ Icc 1 n := mem_Icc.mpr ⟨le_refl 1, hn1⟩
    have := single_le_sum (f := fun k : ℕ => (k : ℝ) ^ x) hw h1
    rw [hP]
    simpa using this
  have hPpos : 0 < P := by linarith
  have ha : 0 < a := Real.rpow_pos_of_pos (by rw [hNc]; exact hN) x
  -- a ≤ 1/(n+1)
  have ha_le : a ≤ 1 / ((n : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    have h := Real.rpow_le_rpow_of_exponent_le h1 hx
    calc a = (((n + 1 : ℕ) : ℝ)) ^ x := rfl
      _ ≤ (((n + 1 : ℕ) : ℝ)) ^ (-1 : ℝ) := h
      _ = 1 / ((n : ℝ) + 1) := by rw [Real.rpow_neg_one, hNc, one_div]
  -- R ≤ l Q and Q ≤ l P and 0 ≤ Q
  have hRQ : R ≤ l * Q := by
    rw [hR, hQ, mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨h0, h1⟩ := hlog k hk
    have := mul_nonneg (mul_nonneg (hw k hk) h0) (sub_nonneg.mpr h1)
    nlinarith
  have hQP : Q ≤ l * P := by
    rw [hQ, hP, mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨h0, h1⟩ := hlog k hk
    have := mul_nonneg (hw k hk) (sub_nonneg.mpr h1)
    nlinarith
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact sum_nonneg fun k hk => mul_nonneg (hw k hk) (hlog k hk).1
  -- Q ≤ (l/2 - 7/100) P
  have hQc : Q ≤ (l / 2 - 7 / 100) * P := by
    have e : Q - (l / 2 - 7 / 100) * P =
        ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * (Real.log k - (l / 2 - 7 / 100)) := by
      rw [hQ, hP, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      ring
    have h1 := sum_shift n x (l / 2 - 7 / 100) hx
    have h2 := base_ineq n hn
    rw [← hl] at h2
    have h3 : Real.exp ((x + 1) * (l / 2 - 7 / 100)) *
        ∑ k ∈ Icc 1 n, (Real.log k - (l / 2 - 7 / 100)) / k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h2
    linarith
  -- a Q ≤ (14/100) P²
  have haQ : a * Q ≤ 14 / 100 * P ^ 2 := by
    have hl5 := log_le_frac n hn
    rw [← hl] at hl5
    have hl0 : 0 ≤ l := by rw [hl]; exact Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h1 : a * Q ≤ a * (l * P) := mul_le_mul_of_nonneg_left hQP ha.le
    have h2 : a * (l * P) ≤ 1 / ((n : ℝ) + 1) * (l * P) :=
      mul_le_mul_of_nonneg_right ha_le (mul_nonneg hl0 hPpos.le)
    have h3 : 1 / ((n : ℝ) + 1) * l ≤ 14 / 100 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
      exact hl5
    have h4 : 1 / ((n : ℝ) + 1) * (l * P) ≤ 14 / 100 * P := by
      have := mul_le_mul_of_nonneg_right h3 hPpos.le
      linarith [this]
    have h5 : P ≤ P ^ 2 := by nlinarith
    linarith
  have hkey : Q * (2 * P + a) ≤ l * P ^ 2 := by
    have := mul_le_mul_of_nonneg_left hQc hPpos.le
    linarith
  exact core P Q R a l hPpos ha hRQ hQP hkey
