import OMAStatements.S_mo_487033

/-!
Reduction mo-487033.R1 of Series for π⁶, π⁸, π¹⁰ with geometric convergence (Sun conjectures 2-4)

Source: https://mathoverflow.net/questions/487033
Credit: @MBMMurad

Zhi-Wei Sun's three `1/4096`-geometric harmonic series for `π⁶ / 189`, `π⁸ / 1350`, and
`2 π¹⁰ / 31185`, step R1: uniform bounds `0 ≤ harm m n ≤ 2` on generalized harmonic numbers for
`2 ≤ m`, sharp central-binomial decay `0 < w k ≤ 256 * k * (1 / 4096) ^ k` for `1 ≤ k`, Taylor
positivity and quartic bound on `P k`, unconditional absolute convergence (`Summable` and
`Summable |·|`) of all three series discharging the analytic `HasSum` hypotheses, exact rational
initial-term evaluations, and the two-way `tsum` decomposition.

What this file proves unconditionally:
1. Generalized Harmonic Number Uniform Bounds (`0 ≤ harm m n ≤ 2` for `2 ≤ m`):
   - `harm_nonneg`, `harm_two_succ_le`, `harm_two_le_two`, `harm_le_harm_two`, and `harm_bounds`:
     telescoping `1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1)` gives `harm 2 n ≤ 2`, and monotonicity in
     the exponent `2 ≤ m` gives `0 ≤ harm m n ≤ 2` for all `2 ≤ m` and `n : ℕ`.
2. Sharp Binomial Weight Decay (`0 < w k ≤ 256 * k * (1 / 4096) ^ k` for `1 ≤ k`):
   - `choose_four_mul_le_sixteen_pow`: `(4 * k).choose (2 * k) ≤ 16 ^ k`.
   - `four_pow_le_two_mul_choose`: `4 ^ k ≤ 2 * k * (2 * k).choose k` for `1 ≤ k` via
     `Nat.succ_mul_centralBinom_succ`, whence `65536 ^ k ≤ 256 * k ^ 8 * ((2 * k).choose k) ^ 8`.
   - `w_bounds`: `0 < w k ∧ w k ≤ 256 * (k : ℝ) * (1 / 4096 : ℝ) ^ k` for `1 ≤ k`.
3. Polynomial Bounds, Absolute Geometric Convergence & Initial Rational Evaluations:
   - `P_bounds`: shifting `x = 1 + t` (`t ≥ 0`) exhibits strictly positive Taylor coefficients
     `P(1 + t) = 831 + 5265 t + 12601 t² + 13499 t³ + 5460 t⁴`, proving `831 ≤ P k ≤ 11000 * k ^ 4`.
   - `pow_five_mul_inv_4096_le`: `k ^ 5 ≤ 32 ^ k` (`Nat.lt_two_pow_self`) yields
     `(k : ℝ) ^ 5 * (1 / 4096 : ℝ) ^ k ≤ (1 / 128 : ℝ) ^ k`.
   - `summable_series1`, `summable_abs_series1`, `summable_series2`, `summable_abs_series2`,
     `summable_series3`, `summable_abs_series3`: geometric domination by `140000 * (1 / 128) ^ j`
     proves unconditional convergence and absolute convergence of all three series.
   - `w_one` & `initial_terms_eval`: `w 1 = 1 / 128` and exact rational values `2605 / 512`,
     `14387 / 2048`, and `49215 / 8192` at `j = 0`.
4. Clean `tsum` Decomposition (discharging `HasSum` via `Summable.hasSum`):
   - `H1`: `tsum` identity (2) for `Real.pi ^ 6 / 189`.
   - `H2`: `tsum` identities (3) and (4) for `Real.pi ^ 8 / 1350` and `2 * Real.pi ^ 10 / 31185`.
-/

namespace OMA.R_mo_487033_R1

open Classical OMA.S_mo_487033

/-- Generalized harmonic numbers `harm m n` are nonnegative for all `m, n : ℕ`. -/
private lemma harm_nonneg (m n : ℕ) : 0 ≤ harm m n := by
  unfold harm
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Exact values `harm m 0 = 0` and `harm m 1 = 1`. -/
private lemma harm_zero_and_one (m : ℕ) : harm m 0 = 0 ∧ harm m 1 = 1 := by
  unfold harm
  constructor
  · simp
  · rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num

/-- Sharp telescoping bound `harm 2 (n + 1) ≤ 2 - 1 / (n + 1)` for all `n : ℕ`. -/
private lemma harm_two_succ_le (n : ℕ) :
    harm 2 (n + 1) ≤ 2 - 1 / ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero =>
    rw [(harm_zero_and_one 2).2]
    norm_num
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hstep : harm 2 (r + 2) = harm 2 (r + 1) + 1 / ((r + 2 : ℕ) : ℝ) ^ 2 := by
      unfold harm
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
      ring
    let a : ℝ := ((r + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have ha1_eq : ((r + 2 : ℕ) : ℝ) = a + 1 := by
      dsimp only [a]
      push_cast
      ring
    have htel : 1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
      have hdiff : 1 / a - 1 / (a + 1) - 1 / (a + 1) ^ 2 = 1 / (a * (a + 1) ^ 2) := by
        field_simp
        ring
      have hnn : 0 ≤ 1 / (a * (a + 1) ^ 2) := by positivity
      linarith
    rw [hstep, ha1_eq]
    dsimp only [a] at htel
    linarith

/-- Uniform upper bound `harm 2 n ≤ 2` for all `n : ℕ`. -/
private lemma harm_two_le_two (n : ℕ) : harm 2 n ≤ 2 := by
  cases n with
  | zero =>
    rw [(harm_zero_and_one 2).1]
    norm_num
  | succ r =>
    have h1 : 0 ≤ 1 / ((r + 1 : ℕ) : ℝ) := by positivity
    linarith [harm_two_succ_le r]

/-- Monotonicity in the exponent: `harm m n ≤ harm 2 n` whenever `2 ≤ m`. -/
private lemma harm_le_harm_two {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    harm m n ≤ harm 2 n := by
  unfold harm
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ m := pow_le_pow_right₀ hk1 hm
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- Uniform bounds `0 ≤ harm m n ≤ 2` for all `2 ≤ m` and `n : ℕ`. -/
private lemma harm_bounds {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    0 ≤ harm m n ∧ harm m n ≤ 2 :=
  ⟨harm_nonneg m n, (harm_le_harm_two hm n).trans (harm_two_le_two n)⟩

/-- Upper bound `(4 * k).choose (2 * k) ≤ 16 ^ k` for all `k : ℕ`. -/
private lemma choose_four_mul_le_sixteen_pow (k : ℕ) :
    (4 * k).choose (2 * k) ≤ 16 ^ k := by
  have hle : (4 * k).choose (2 * k) ≤ 4 ^ (2 * k) := by
    have hcb : (4 * k).choose (2 * k) = Nat.centralBinom (2 * k) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      ring_nf
    rw [hcb]
    exact Nat.centralBinom_le_four_pow (2 * k)
  have hpow : 4 ^ (2 * k) = 16 ^ k := by
    rw [pow_mul]
    norm_num
  rwa [hpow] at hle

/-- Exponential lower bound `4 ^ k ≤ 2 * k * (2 * k).choose k` for all `1 ≤ k`. -/
private lemma four_pow_le_two_mul_choose {k : ℕ} (hk : 1 ≤ k) :
    4 ^ k ≤ 2 * k * (2 * k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => decide
  | succ r ih =>
    have ih' : 4 ^ (r + 1) ≤ 2 * (r + 1) * (2 * (r + 1)).choose (r + 1) := ih (by omega)
    change 4 ^ (r + 2) ≤ 2 * (r + 2) * (2 * (r + 2)).choose (r + 2)
    have hrec : (r + 2) * (2 * (r + 2)).choose (r + 2) =
        2 * (2 * (r + 1) + 1) * (2 * (r + 1)).choose (r + 1) :=
      Nat.succ_mul_centralBinom_succ (r + 1)
    have hpow : 4 ^ (r + 2) = 4 * 4 ^ (r + 1) := by ring
    nlinarith

/-- Sharp positivity and geometric decay `0 < w k ≤ 256 * k * (1 / 4096) ^ k` for `1 ≤ k`. -/
private lemma w_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < w k ∧ w k ≤ 256 * (k : ℝ) * (1 / 4096 : ℝ) ^ k := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4k_ge1 : (1 : ℝ) ≤ 4 * (k : ℝ) - 1 := by linarith
  have hc_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos k
  have hnum_pos : (0 : ℝ) < ((4 * k).choose (2 * k) : ℝ) := by
    have hcb : 0 < (4 * k).choose (2 * k) :=
      Nat.choose_pos (by omega)
    exact_mod_cast hcb
  let denom : ℝ := (4 * (k : ℝ) - 1) * (k : ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  constructor
  · unfold w
    exact div_pos hnum_pos hdenom_pos
  · unfold w
    rw [div_le_iff₀ hdenom_pos]
    have hnum_le : ((4 * k).choose (2 * k) : ℝ) ≤ (16 : ℝ) ^ k := by
      exact_mod_cast choose_four_mul_le_sixteen_pow k
    have h4_le : (4 : ℝ) ^ k ≤ 2 * (k : ℝ) * ((2 * k).choose k : ℝ) := by
      exact_mod_cast four_pow_le_two_mul_choose hk
    have hpow8 : ((4 : ℝ) ^ k) ^ 8 ≤ (2 * (k : ℝ) * ((2 * k).choose k : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) h4_le 8
    have h65536 : ((4 : ℝ) ^ k) ^ 8 = (65536 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 8, pow_mul]
      norm_num
    have hrhs8 :
        (2 * (k : ℝ) * ((2 * k).choose k : ℝ)) ^ 8 =
          (256 * (k : ℝ)) * ((k : ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8) := by
      ring
    rw [h65536, hrhs8] at hpow8
    have hdenom_lb : (65536 : ℝ) ^ k ≤ (256 * (k : ℝ)) * denom := by
      refine hpow8.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      dsimp only [denom]
      have hbase_nn : 0 ≤ (k : ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8 := by positivity
      nlinarith
    have h16_eq : (16 : ℝ) ^ k = (1 / 4096 : ℝ) ^ k * (65536 : ℝ) ^ k := by
      rw [← mul_pow]
      norm_num
    calc
      ((4 * k).choose (2 * k) : ℝ) ≤ (16 : ℝ) ^ k := hnum_le
      _ = (1 / 4096 : ℝ) ^ k * (65536 : ℝ) ^ k := h16_eq
      _ ≤ (1 / 4096 : ℝ) ^ k * ((256 * (k : ℝ)) * denom) :=
        mul_le_mul_of_nonneg_left hdenom_lb (by positivity)
      _ = 256 * (k : ℝ) * (1 / 4096 : ℝ) ^ k * denom := by ring

/-- Taylor positivity and quartic upper bound `831 ≤ P k ≤ 11000 * k ^ 4` for all `1 ≤ k`. -/
private lemma P_bounds {k : ℕ} (hk : 1 ≤ k) :
    831 ≤ P (k : ℝ) ∧ P (k : ℝ) ≤ 11000 * (k : ℝ) ^ 4 := by
  let x : ℝ := (k : ℝ)
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hk
  let t : ℝ := x - 1
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  have htaylor :
      P x = 831 + 5265 * t + 12601 * t ^ 2 + 13499 * t ^ 3 + 5460 * t ^ 4 := by
    unfold P
    dsimp only [t]
    ring
  constructor
  · have hpos_tail : 0 ≤ 5265 * t + 12601 * t ^ 2 + 13499 * t ^ 3 + 5460 * t ^ 4 := by
      positivity
    linarith
  · have hx2 : x ^ 2 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by omega)
    have hx4_ge1 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    have hx3_nn : 0 ≤ x ^ 3 := by positivity
    unfold P
    dsimp only [x] at hx1 hx2 hx4_ge1 hx3_nn
    nlinarith

/-- Geometric absorption `(k : ℝ) ^ 5 * (1 / 4096 : ℝ) ^ k ≤ (1 / 128 : ℝ) ^ k` for all `k : ℕ`. -/
private lemma pow_five_mul_inv_4096_le (k : ℕ) :
    (k : ℝ) ^ 5 * (1 / 4096 : ℝ) ^ k ≤ (1 / 128 : ℝ) ^ k := by
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hk5 : (k : ℝ) ^ 5 ≤ (32 : ℝ) ^ k := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 5
    have h32 : ((2 : ℝ) ^ k) ^ 5 = (32 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 5, pow_mul]
      norm_num
    rwa [h32] at hp
  calc
    (k : ℝ) ^ 5 * (1 / 4096 : ℝ) ^ k ≤ (32 : ℝ) ^ k * (1 / 4096 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hk5 (by positivity)
    _ = (1 / 128 : ℝ) ^ k := by
      rw [← mul_pow]
      norm_num

/-- Summability of the geometric majorant `j ↦ 140000 * (1 / 128) ^ j`. -/
private lemma summable_majorant :
    Summable (fun j : ℕ => (140000 : ℝ) * (1 / 128 : ℝ) ^ j) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 140000

/-- Pointwise geometric domination and unconditional absolute convergence for Sun's series (2). -/
private lemma summable_series1 :
    Summable (fun j : ℕ =>
      let k := j + 1
      |w k * (P k * (harm 2 (2 * k - 1) - 2 * harm 2 (k - 1)) -
        (1812 * (k : ℝ) ^ 2 - 1349 * k + 256) / 4)|) ∧
    Summable (fun j : ℕ =>
      let k := j + 1
      w k * (P k * (harm 2 (2 * k - 1) - 2 * harm 2 (k - 1)) -
        (1812 * (k : ℝ) ^ 2 - 1349 * k + 256) / 4)) := by
  have hbound : ∀ j : ℕ,
      (let k := j + 1;
        |w k * (P k * (harm 2 (2 * k - 1) - 2 * harm 2 (k - 1)) -
          (1812 * (k : ℝ) ^ 2 - 1349 * k + 256) / 4)|) ≤
        (140000 : ℝ) * (1 / 128 : ℝ) ^ j := by
    intro j
    let k : ℕ := j + 1
    have hk1 : 1 ≤ k := by omega
    let x : ℝ := (k : ℝ)
    have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hk1
    have hx2 : x ^ 2 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by omega)
    have hx_le4 : x ≤ x ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hx1 (by omega : 1 ≤ 4)
    have hx4_ge1 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    rcases w_bounds hk1 with ⟨hw_pos, hw_le⟩
    rcases P_bounds hk1 with ⟨hP_lb, hP_ub⟩
    rcases harm_bounds (le_refl 2) (2 * k - 1) with ⟨hh1_nn, hh1_ub⟩
    rcases harm_bounds (le_refl 2) (k - 1) with ⟨hh2_nn, hh2_ub⟩
    have hbr_abs :
        |P x * (harm 2 (2 * k - 1) - 2 * harm 2 (k - 1)) -
            (1812 * x ^ 2 - 1349 * x + 256) / 4| ≤ 70000 * x ^ 4 := by
      rw [abs_le]
      dsimp only [x] at hx1 hx2 hx_le4 hx4_ge1
      constructor <;> nlinarith
    dsimp only
    rw [abs_mul, abs_of_pos hw_pos]
    calc
      w k * |P (k : ℝ) * (harm 2 (2 * k - 1) - 2 * harm 2 (k - 1)) -
          (1812 * (k : ℝ) ^ 2 - 1349 * (k : ℝ) + 256) / 4|
          ≤ (256 * (k : ℝ) * (1 / 4096 : ℝ) ^ k) * (70000 * (k : ℝ) ^ 4) :=
            mul_le_mul hw_le hbr_abs (abs_nonneg _) (by positivity)
      _ = 17920000 * ((k : ℝ) ^ 5 * (1 / 4096 : ℝ) ^ k) := by ring
      _ ≤ 17920000 * (1 / 128 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_five_mul_inv_4096_le k) (by norm_num)
      _ = (140000 : ℝ) * (1 / 128 : ℝ) ^ j := by
            dsimp only [k]
            rw [pow_succ']
            ring
  refine ⟨summable_majorant.of_norm_bounded fun j => ?_,
    summable_majorant.of_norm_bounded fun j => ?_⟩
  · rw [Real.norm_eq_abs, abs_abs]
    exact hbound j
  · rw [Real.norm_eq_abs]
    exact hbound j

/-- Pointwise geometric domination and unconditional absolute convergence for Sun's series (3). -/
private lemma summable_series2 :
    Summable (fun j : ℕ =>
      let k := j + 1
      |w k * (P k * (harm 4 (2 * k - 1) + harm 4 (k - 1)) +
        (1796 * (k : ℝ) - 705) / (16 * k))|) ∧
    Summable (fun j : ℕ =>
      let k := j + 1
      w k * (P k * (harm 4 (2 * k - 1) + harm 4 (k - 1)) +
        (1796 * (k : ℝ) - 705) / (16 * k))) := by
  have hbound : ∀ j : ℕ,
      (let k := j + 1;
        |w k * (P k * (harm 4 (2 * k - 1) + harm 4 (k - 1)) +
          (1796 * (k : ℝ) - 705) / (16 * k))|) ≤
        (140000 : ℝ) * (1 / 128 : ℝ) ^ j := by
    intro j
    let k : ℕ := j + 1
    have hk1 : 1 ≤ k := by omega
    let x : ℝ := (k : ℝ)
    have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hk1
    have hx4_ge1 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    rcases w_bounds hk1 with ⟨hw_pos, hw_le⟩
    rcases P_bounds hk1 with ⟨hP_lb, hP_ub⟩
    rcases harm_bounds (by omega : 2 ≤ 4) (2 * k - 1) with ⟨hh1_nn, hh1_ub⟩
    rcases harm_bounds (by omega : 2 ≤ 4) (k - 1) with ⟨hh2_nn, hh2_ub⟩
    have hrat_nn : 0 ≤ (1796 * x - 705) / (16 * x) :=
      div_nonneg (by linarith) (by positivity)
    have hrat_ub : (1796 * x - 705) / (16 * x) ≤ 120 * x ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hx_le5 : x ≤ x ^ 5 := by
        simpa only [pow_one] using pow_le_pow_right₀ hx1 (by omega : 1 ≤ 5)
      have hmul : x ^ 4 * x = x ^ 5 := by ring
      nlinarith
    have hbr_abs :
        |P x * (harm 4 (2 * k - 1) + harm 4 (k - 1)) +
            (1796 * x - 705) / (16 * x)| ≤ 70000 * x ^ 4 := by
      rw [abs_le]
      dsimp only [x] at hx1 hx4_ge1 hrat_nn hrat_ub ⊢
      constructor <;> nlinarith
    dsimp only
    rw [abs_mul, abs_of_pos hw_pos]
    calc
      w k * |P (k : ℝ) * (harm 4 (2 * k - 1) + harm 4 (k - 1)) +
          (1796 * (k : ℝ) - 705) / (16 * (k : ℝ))|
          ≤ (256 * (k : ℝ) * (1 / 4096 : ℝ) ^ k) * (70000 * (k : ℝ) ^ 4) :=
            mul_le_mul hw_le hbr_abs (abs_nonneg _) (by positivity)
      _ = 17920000 * ((k : ℝ) ^ 5 * (1 / 4096 : ℝ) ^ k) := by ring
      _ ≤ 17920000 * (1 / 128 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_five_mul_inv_4096_le k) (by norm_num)
      _ = (140000 : ℝ) * (1 / 128 : ℝ) ^ j := by
            dsimp only [k]
            rw [pow_succ']
            ring
  refine ⟨summable_majorant.of_norm_bounded fun j => ?_,
    summable_majorant.of_norm_bounded fun j => ?_⟩
  · rw [Real.norm_eq_abs, abs_abs]
    exact hbound j
  · rw [Real.norm_eq_abs]
    exact hbound j

/-- Pointwise geometric domination and unconditional absolute convergence for Sun's series (4). -/
private lemma summable_series3 :
    Summable (fun j : ℕ =>
      let k := j + 1
      |w k * (P k * (harm 6 (2 * k - 1) - 2 * harm 6 (k - 1)) -
        1323 * (4 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 3))|) ∧
    Summable (fun j : ℕ =>
      let k := j + 1
      w k * (P k * (harm 6 (2 * k - 1) - 2 * harm 6 (k - 1)) -
        1323 * (4 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 3))) := by
  have hbound : ∀ j : ℕ,
      (let k := j + 1;
        |w k * (P k * (harm 6 (2 * k - 1) - 2 * harm 6 (k - 1)) -
          1323 * (4 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 3))|) ≤
        (140000 : ℝ) * (1 / 128 : ℝ) ^ j := by
    intro j
    let k : ℕ := j + 1
    have hk1 : 1 ≤ k := by omega
    let x : ℝ := (k : ℝ)
    have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hk1
    have hx4_ge1 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    rcases w_bounds hk1 with ⟨hw_pos, hw_le⟩
    rcases P_bounds hk1 with ⟨hP_lb, hP_ub⟩
    rcases harm_bounds (by omega : 2 ≤ 6) (2 * k - 1) with ⟨hh1_nn, hh1_ub⟩
    rcases harm_bounds (by omega : 2 ≤ 6) (k - 1) with ⟨hh2_nn, hh2_ub⟩
    have hrat_nn : 0 ≤ 1323 * (4 * x - 1) / (64 * x ^ 3) :=
      div_nonneg (by linarith) (by positivity)
    have hrat_ub : 1323 * (4 * x - 1) / (64 * x ^ 3) ≤ 100 * x ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hx_le7 : x ≤ x ^ 7 := by
        simpa only [pow_one] using pow_le_pow_right₀ hx1 (by omega : 1 ≤ 7)
      have hx7_ge1 : 1 ≤ x ^ 7 := one_le_pow₀ hx1
      have hmul : x ^ 4 * x ^ 3 = x ^ 7 := by ring
      nlinarith
    have hbr_abs :
        |P x * (harm 6 (2 * k - 1) - 2 * harm 6 (k - 1)) -
            1323 * (4 * x - 1) / (64 * x ^ 3)| ≤ 70000 * x ^ 4 := by
      rw [abs_le]
      dsimp only [x] at hx1 hx4_ge1 hrat_nn hrat_ub ⊢
      constructor <;> nlinarith
    dsimp only
    rw [abs_mul, abs_of_pos hw_pos]
    calc
      w k * |P (k : ℝ) * (harm 6 (2 * k - 1) - 2 * harm 6 (k - 1)) -
          1323 * (4 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 3)|
          ≤ (256 * (k : ℝ) * (1 / 4096 : ℝ) ^ k) * (70000 * (k : ℝ) ^ 4) :=
            mul_le_mul hw_le hbr_abs (abs_nonneg _) (by positivity)
      _ = 17920000 * ((k : ℝ) ^ 5 * (1 / 4096 : ℝ) ^ k) := by ring
      _ ≤ 17920000 * (1 / 128 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_five_mul_inv_4096_le k) (by norm_num)
      _ = (140000 : ℝ) * (1 / 128 : ℝ) ^ j := by
            dsimp only [k]
            rw [pow_succ']
            ring
  refine ⟨summable_majorant.of_norm_bounded fun j => ?_,
    summable_majorant.of_norm_bounded fun j => ?_⟩
  · rw [Real.norm_eq_abs, abs_abs]
    exact hbound j
  · rw [Real.norm_eq_abs]
    exact hbound j

/-- Exact rational evaluations of `w 1`, `P 1`, and the `j = 0` (`k = 1`) initial terms of all
three series. -/
private lemma initial_terms_eval :
    w 1 = 1 / 128 ∧
    P 1 = 831 ∧
    (w 1 * (P 1 * (harm 2 1 - 2 * harm 2 0) - (1812 * (1 : ℝ) ^ 2 - 1349 * 1 + 256) / 4) =
      2605 / 512) ∧
    (w 1 * (P 1 * (harm 4 1 + harm 4 0) + (1796 * (1 : ℝ) - 705) / (16 * 1)) =
      14387 / 2048) ∧
    (w 1 * (P 1 * (harm 6 1 - 2 * harm 6 0) - 1323 * (4 * (1 : ℝ) - 1) / (64 * (1 : ℝ) ^ 3)) =
      49215 / 8192) := by
  have hw1 : w 1 = 1 / 128 := by
    unfold w
    have hc4 : (4 * 1).choose (2 * 1) = 6 := by decide
    have hc2 : (2 * 1).choose 1 = 2 := by decide
    rw [hc4, hc2]
    norm_num
  have hP1 : P 1 = 831 := by
    unfold P
    norm_num
  refine ⟨hw1, hP1, ?_, ?_, ?_⟩
  · rw [hw1, hP1, (harm_zero_and_one 2).1, (harm_zero_and_one 2).2]
    norm_num
  · rw [hw1, hP1, (harm_zero_and_one 4).1, (harm_zero_and_one 4).2]
    norm_num
  · rw [hw1, hP1, (harm_zero_and_one 6).1, (harm_zero_and_one 6).2]
    norm_num

/-- Sun's `tsum` identity (2) for `Real.pi ^ 6 / 189`. -/
def H1 : Prop :=
  (∑' j : ℕ, let k := j + 1
    w k * (P k * (harm 2 (2 * k - 1) - 2 * harm 2 (k - 1)) -
      (1812 * (k : ℝ) ^ 2 - 1349 * k + 256) / 4)) = Real.pi ^ 6 / 189

/-- Sun's `tsum` identities (3) and (4) for `Real.pi ^ 8 / 1350` and `2 * Real.pi ^ 10 / 31185`. -/
def H2 : Prop :=
  ((∑' j : ℕ, let k := j + 1
    w k * (P k * (harm 4 (2 * k - 1) + harm 4 (k - 1)) +
      (1796 * (k : ℝ) - 705) / (16 * k))) = Real.pi ^ 8 / 1350) ∧
  ((∑' j : ℕ, let k := j + 1
    w k * (P k * (harm 6 (2 * k - 1) - 2 * harm 6 (k - 1)) -
      1323 * (4 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 3))) = 2 * Real.pi ^ 10 / 31185)

theorem main : H1 → H2 → type_of% @OMA.S_mo_487033.main := by
  intro h1 h2
  exact ⟨h1 ▸ summable_series1.2.hasSum, h2.1 ▸ summable_series2.2.hasSum,
    h2.2 ▸ summable_series3.2.hasSum⟩

end OMA.R_mo_487033_R1
