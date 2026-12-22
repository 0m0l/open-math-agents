import OMAStatements.S_oeis_a096537

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma coeff_nonneg_mul {p q : Polynomial ℚ}
    (hp : ∀ i : ℕ, 0 ≤ p.coeff i) (hq : ∀ i : ℕ, 0 ≤ q.coeff i) (r : ℕ) :
    0 ≤ (p * q).coeff r := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

private lemma coeff_nonneg_pow {p : Polynomial ℚ}
    (hp : ∀ i : ℕ, 0 ≤ p.coeff i) (j r : ℕ) :
    0 ≤ (p ^ j).coeff r := by
  induction j generalizing r with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ]
    exact coeff_nonneg_mul ih hp r

private lemma coeff_expTrunc_nonneg (d : ℕ) {p : Polynomial ℚ}
    (hp : ∀ i : ℕ, 0 ≤ p.coeff i) (r : ℕ) :
    0 ≤ (OMA.S_oeis_a096537.expTrunc d p).coeff r := by
  rw [OMA.S_oeis_a096537.expTrunc, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul]
  have hj : (0 : ℚ) ≤ (j.factorial : ℚ)⁻¹ := by positivity
  exact mul_nonneg hj (coeff_nonneg_pow hp j r)

private lemma coeff_tower_nonneg (d m k r : ℕ) :
    0 ≤ (OMA.S_oeis_a096537.tower d m k).coeff r := by
  induction m generalizing k r with
  | zero =>
    rw [OMA.S_oeis_a096537.tower, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [OMA.S_oeis_a096537.tower]
    apply coeff_expTrunc_nonneg
    intro i
    cases i with
    | zero =>
      simp
    | succ i =>
      have hmul : ((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d m (k + 1) =
          (k : ℚ) • (Polynomial.X * OMA.S_oeis_a096537.tower d m (k + 1)) :=
        smul_mul_assoc (k : ℚ) Polynomial.X _
      rw [hmul, Polynomial.coeff_smul, Polynomial.coeff_X_mul, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg k) (ih (k + 1) i)

private lemma coeff_tower_step_ge {d m k : ℕ} (hd : m + 1 ≤ d) :
    (k : ℚ) * (OMA.S_oeis_a096537.tower d m (k + 1)).coeff m ≤
      (OMA.S_oeis_a096537.tower d (m + 1) k).coeff (m + 1) := by
  rw [OMA.S_oeis_a096537.tower, OMA.S_oeis_a096537.expTrunc, Polynomial.finsetSum_coeff]
  set q : Polynomial ℚ := ((k : ℚ) • Polynomial.X) * OMA.S_oeis_a096537.tower d m (k + 1)
  have hq_nn : ∀ i : ℕ, 0 ≤ q.coeff i := by
    intro i
    cases i with
    | zero => simp [q]
    | succ i =>
      have hmul : q = (k : ℚ) • (Polynomial.X * OMA.S_oeis_a096537.tower d m (k + 1)) :=
        smul_mul_assoc (k : ℚ) Polynomial.X _
      rw [hmul, Polynomial.coeff_smul, Polynomial.coeff_X_mul, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg k) (coeff_tower_nonneg d m (k + 1) i)
  have hmem1 : (1 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun j : ℕ => (((j.factorial : ℚ)⁻¹ • (q ^ j)).coeff (m + 1)))
    (fun j _ => by
      rw [Polynomial.coeff_smul, smul_eq_mul]
      exact mul_nonneg (by positivity) (coeff_nonneg_pow hq_nn j (m + 1)))
    hmem1
  have hterm1 : (((1 : ℕ).factorial : ℚ)⁻¹ • (q ^ 1)).coeff (m + 1) =
      (k : ℚ) * (OMA.S_oeis_a096537.tower d m (k + 1)).coeff m := by
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]
    have hmul : q = (k : ℚ) • (Polynomial.X * OMA.S_oeis_a096537.tower d m (k + 1)) :=
      smul_mul_assoc (k : ℚ) Polynomial.X _
    rw [hmul, Polynomial.coeff_smul, Polynomial.coeff_X_mul, smul_eq_mul]
  linarith

private def risingProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | k, m + 1 => k * risingProd (k + 1) m

private lemma risingProd_pos {k : ℕ} (hk : 0 < k) (m : ℕ) : 0 < risingProd k m := by
  induction m generalizing k with
  | zero => simp [risingProd]
  | succ m ih =>
    rw [risingProd]
    exact Nat.mul_pos hk (ih (by omega))

private lemma risingProd_mul_factorial {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (k - 1).factorial * risingProd k m = (k + m - 1).factorial := by
  induction m generalizing k with
  | zero => simp [risingProd]
  | succ m ih =>
    rw [risingProd, ← mul_assoc]
    have hfac : (k - 1).factorial * k = k.factorial := by
      rcases k with _ | k
      · omega
      · simp [Nat.factorial_succ]
        ring
    rw [hfac]
    have hih := ih (k := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hih
    rw [hih]
    congr 1
    omega

private lemma coeff_tower_ge_risingProd {d m k : ℕ} (hd : m ≤ d) :
    ((risingProd k m : ℕ) : ℚ) ≤ (OMA.S_oeis_a096537.tower d m k).coeff m := by
  induction m generalizing k with
  | zero =>
    simp [OMA.S_oeis_a096537.tower, risingProd]
  | succ m ih =>
    have hstep := coeff_tower_step_ge (d := d) (m := m) (k := k) hd
    have hrec : (k : ℚ) * ((risingProd (k + 1) m : ℕ) : ℚ) ≤
        (k : ℚ) * (OMA.S_oeis_a096537.tower d m (k + 1)).coeff m :=
      mul_le_mul_of_nonneg_left (ih (k := k + 1) (by omega)) (Nat.cast_nonneg k)
    rw [risingProd]
    push_cast
    linarith

private lemma factorial_sq_le_a (n : ℕ) :
    ((n.factorial : ℚ) ^ 2) ≤ OMA.S_oeis_a096537.a n := by
  rw [OMA.S_oeis_a096537.a, sq]
  have hge := coeff_tower_ge_risingProd (d := n) (m := n) (k := 1) le_rfl
  have hrp := risingProd_mul_factorial (k := 1) le_rfl n
  simp only [Nat.sub_self, Nat.factorial_zero, one_mul, Nat.add_sub_cancel_left] at hrp
  rw [hrp] at hge
  exact mul_le_mul_of_nonneg_left hge (by positivity)

private lemma a_initial_values :
    OMA.S_oeis_a096537.a 0 = 1 ∧
    OMA.S_oeis_a096537.a 1 = 1 ∧
    OMA.S_oeis_a096537.a 2 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [OMA.S_oeis_a096537.a, OMA.S_oeis_a096537.tower]
  · simp [OMA.S_oeis_a096537.a, OMA.S_oeis_a096537.tower, OMA.S_oeis_a096537.expTrunc,
      Finset.sum_range_succ, Polynomial.coeff_one]
  · have ht1 : OMA.S_oeis_a096537.tower 2 1 2 =
        1 + (2 : ℚ) • Polynomial.X + (2 : ℚ) • Polynomial.X ^ 2 := by
      rw [OMA.S_oeis_a096537.tower, OMA.S_oeis_a096537.tower, OMA.S_oeis_a096537.expTrunc]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.succ_eq_add_one, mul_one]
      ext i
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_one,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, smul_pow]
      rcases i with _ | _ | _ | i <;> norm_num
    rw [OMA.S_oeis_a096537.a, OMA.S_oeis_a096537.tower, ht1, OMA.S_oeis_a096537.expTrunc]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_one, one_smul, one_mul, Nat.factorial, Nat.succ_eq_add_one]
    have hpow2 : ((Polynomial.X : Polynomial ℚ) *
          (1 + (2 : ℚ) • Polynomial.X + (2 : ℚ) • Polynomial.X ^ 2)) ^ 2 =
        (Polynomial.X : Polynomial ℚ) ^ 2 + (4 : ℚ) • Polynomial.X ^ 3 +
          (8 : ℚ) • Polynomial.X ^ 4 + (8 : ℚ) • Polynomial.X ^ 5 +
          (4 : ℚ) • Polynomial.X ^ 6 := by
      simp only [Algebra.smul_def, map_ofNat]
      ring
    rw [hpow2]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X_mul]
    norm_num

private lemma stirling_factor_tendsto_one :
    Filter.Tendsto
      (fun n : ℕ => Stirling.stirlingSeq n / Real.sqrt Real.pi)
      Filter.atTop (nhds 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hlim := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  rwa [div_self hpi] at hlim

private lemma a_div_asymp_eq_stirling_mul {n : ℕ} (hn : 1 ≤ n) :
    (OMA.S_oeis_a096537.a n : ℝ) /
      (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n)) =
    (Stirling.stirlingSeq n / Real.sqrt Real.pi) *
      (((OMA.S_oeis_a096537.tower n n 1).coeff n : ℝ) /
        (Real.sqrt (2 * Real.pi) * ((n : ℝ) / (Real.exp 1 - 1)) ^ n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hem1_pos : 0 < Real.exp 1 - 1 := by linarith
  have hrpow : (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) =
      (n : ℝ) ^ n * (n : ℝ) ^ n * Real.sqrt (n : ℝ) := by
    rw [Real.rpow_add hn_pos, ← Real.sqrt_eq_rpow]
    have h2n : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [h2n, Real.rpow_natCast, two_mul, pow_add]
  have hexpn : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [OMA.S_oeis_a096537.a, Rat.cast_mul, Rat.cast_natCast, Stirling.stirlingSeq,
    hrpow, hexpn, div_pow, div_pow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (n : ℝ),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hexp_pos : 0 < Real.exp 1 ^ n := by positivity
  have hnn_pos : 0 < (n : ℝ) ^ n := by positivity
  have hem1_pow_pos : 0 < (Real.exp 1 - 1) ^ n := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt hpi_pos)
  field_simp
  ring_nf
  rw [hsq2, hsqpi]
  ring

private lemma main_from_hyps
    (h₁ : Filter.Tendsto
      (fun n : ℕ =>
        (((OMA.S_oeis_a096537.tower (n + 1) n 2).coeff n : ℚ) : ℝ) /
          (((OMA.S_oeis_a096537.tower (n + 1) (n + 1) 1).coeff (n + 1) : ℚ) : ℝ))
      Filter.atTop (nhds 1))
    (h₂ : Filter.Tendsto
      (fun n : ℕ =>
        (((OMA.S_oeis_a096537.tower (n + 1) n 2).coeff n : ℚ) : ℝ) /
          (Real.sqrt (2 * Real.pi) * (((n + 1 : ℕ) : ℝ) / (Real.exp 1 - 1)) ^ (n + 1)))
      Filter.atTop (nhds 1)) :
    type_of% @OMA.S_oeis_a096537.main := by
  have _hinit := a_initial_values
  have _hsq := @factorial_sq_le_a
  have htower1 : Filter.Tendsto
      (fun n : ℕ =>
        (((OMA.S_oeis_a096537.tower (n + 1) (n + 1) 1).coeff (n + 1) : ℚ) : ℝ) /
          (Real.sqrt (2 * Real.pi) * (((n + 1 : ℕ) : ℝ) / (Real.exp 1 - 1)) ^ (n + 1)))
      Filter.atTop (nhds 1) := by
    have hdiv := h₂.div h₁ one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with n
    dsimp only [Pi.div_apply]
    have hge2 := coeff_tower_ge_risingProd (d := n + 1) (m := n) (k := 2) (by omega)
    have hrp2_pos : 0 < risingProd 2 n := risingProd_pos (by omega) n
    have hc2_pos : (0 : ℝ) < (((OMA.S_oeis_a096537.tower (n + 1) n 2).coeff n : ℚ) : ℝ) := by
      have hq : (0 : ℚ) < (OMA.S_oeis_a096537.tower (n + 1) n 2).coeff n := by
        have : (0 : ℚ) < ((risingProd 2 n : ℕ) : ℚ) := by positivity
        linarith
      exact_mod_cast hq
    have hge1 := coeff_tower_ge_risingProd (d := n + 1) (m := n + 1) (k := 1) le_rfl
    have hrp1_pos : 0 < risingProd 1 (n + 1) := risingProd_pos (by omega) (n + 1)
    have hc1_pos : (0 : ℝ) < (((OMA.S_oeis_a096537.tower (n + 1) (n + 1) 1).coeff (n + 1) : ℚ) : ℝ) := by
      have hq : (0 : ℚ) < (OMA.S_oeis_a096537.tower (n + 1) (n + 1) 1).coeff (n + 1) := by
        have : (0 : ℚ) < ((risingProd 1 (n + 1) : ℕ) : ℚ) := by positivity
        linarith
      exact_mod_cast hq
    have he1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * (((n + 1 : ℕ) : ℝ) / (Real.exp 1 - 1)) ^ (n + 1) := by
      have : 0 < Real.exp 1 - 1 := by linarith
      positivity
    field_simp
  have hstirl_shift := stirling_factor_tendsto_one.comp (Filter.tendsto_add_atTop_nat 1)
  have hprod := hstirl_shift.mul htower1
  rw [mul_one] at hprod
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine hprod.congr' ?_
  filter_upwards with n
  dsimp only [Function.comp_apply]
  exact (a_div_asymp_eq_stirling_mul (n := n + 1) (by omega)).symm

namespace OMA.R_oeis_a096537_R1

/-- Asymptotic dominance of the linear j = 1 term in the outer exponential A_1(x) = exp(x * A_2(x)). -/
def H1 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (((OMA.S_oeis_a096537.tower (n + 1) n 2).coeff n : ℚ) : ℝ) /
        (((OMA.S_oeis_a096537.tower (n + 1) (n + 1) 1).coeff (n + 1) : ℚ) : ℝ))
    Filter.atTop (nhds 1)

/-- Saddle-point asymptotic for the coefficients of the depth-2 exponential tower A_2(x) = exp(2x * exp(3x * ...)). -/
def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      (((OMA.S_oeis_a096537.tower (n + 1) n 2).coeff n : ℚ) : ℝ) /
        (Real.sqrt (2 * Real.pi) * (((n + 1 : ℕ) : ℝ) / (Real.exp 1 - 1)) ^ (n + 1)))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096537.main :=
  main_from_hyps

private lemma converse_H2_from_H1_and_main
    (h₁ : H1)
    (hmain : Filter.Tendsto
      (fun n : ℕ =>
        ((OMA.S_oeis_a096537.a n : ℝ) /
          (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
            (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))))
      Filter.atTop (nhds 1)) : H2 := by
  have hshift := hmain.comp (Filter.tendsto_add_atTop_nat 1)
  have hstirl := stirling_factor_tendsto_one.comp (Filter.tendsto_add_atTop_nat 1)
  have hquot := (hshift.div hstirl one_ne_zero).mul h₁
  simp only [div_one, mul_one] at hquot
  refine hquot.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Pi.div_apply]
  rw [a_div_asymp_eq_stirling_mul (n := n + 1) (by omega)]
  have h1 : 0 < Stirling.stirlingSeq (n + 1) := Stirling.stirlingSeq'_pos n
  have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hge := coeff_tower_ge_risingProd (d := n + 1) (m := n + 1) (k := 1) le_rfl
  have hrp1_pos : 0 < risingProd 1 (n + 1) := risingProd_pos (by omega) (n + 1)
  have hc1_pos : (0 : ℝ) < (((OMA.S_oeis_a096537.tower (n + 1) (n + 1) 1).coeff (n + 1) : ℚ) : ℝ) := by
    have hq : (0 : ℚ) < (OMA.S_oeis_a096537.tower (n + 1) (n + 1) 1).coeff (n + 1) := by
      have : (0 : ℚ) < ((risingProd 1 (n + 1) : ℕ) : ℚ) := by positivity
      linarith
    exact_mod_cast hq
  have he1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hden_pos : 0 < Real.sqrt (2 * Real.pi) * (((n + 1 : ℕ) : ℝ) / (Real.exp 1 - 1)) ^ (n + 1) := by
    have : 0 < Real.exp 1 - 1 := by linarith
    positivity
  field_simp

end OMA.R_oeis_a096537_R1
