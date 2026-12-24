import OMAStatements.S_mo_146403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146403.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Elliptic curve local Euler factor coefficients
    intro q a P₀ P₁ P₂
    have hmul : P₀ * P₂ = 1 - Polynomial.C (q + 1) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 := by
      simp only [P₀, P₂, map_add, map_one]; ring
    rw [hmul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · have hq1 : (q : Polynomial ℤ).coeff 1 = 0 := by rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_ne_zero (by decide)]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hq1]
    · simp [P₁, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · simp [P₁, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    · simp [P₁, Polynomial.coeff_one, Polynomial.coeff_X_pow]; ring
  · -- 2. Bad-prime ratio depends only on finite set S
    intro ι _ S T a b hST hb hagree
    rw [← Finset.prod_div_distrib]
    symm
    refine Finset.prod_subset hST fun p _ hpS ↦ ?_
    rw [hagree p hpS, div_self (hb p (by assumption))]
  · -- 3. Functional-equation multiplicativity of alternating product
    intro d L L' ε hε hL hfe
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmd : m ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hfe m hmd, mul_zpow]
  · -- 4. Non-vanishing of elliptic curve Euler factor for sigma >= 2 under Hasse bound
    intro q a σ hq hhasse hσ
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    set t : ℝ := (q : ℝ) ^ ((1 : ℝ) / 2 - σ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hq_pos _
    have ht_bound : t ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
      have h1 : (q : ℝ) ^ ((1 : ℝ) / 2 - σ) ≤ (q : ℝ) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (q : ℝ) ^ (-(3 : ℝ) / 2) ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge2 (by norm_num)
      exact le_trans h1 h2
    have htsq_le : t ^ 2 ≤ 1 / 8 := by
      have h1 : t ^ 2 ≤ ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by nlinarith
      have h2 : ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = (1 : ℝ) / 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      linarith
    have hsqrt_t : Real.sqrt q * (q : ℝ) ^ (-σ) = t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]; simp only [t, sub_eq_add_neg]
    have hq_pow : (q : ℝ) ^ (1 - 2 * σ) = t ^ 2 := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]; congr 1; push_cast; ring
    have hterm1 : |a| * (q : ℝ) ^ (-σ) ≤ 2 * t := by
      calc |a| * (q : ℝ) ^ (-σ)
          ≤ (2 * Real.sqrt q) * (q : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right hhasse (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
        _ = 2 * (Real.sqrt q * (q : ℝ) ^ (-σ)) := by ring
        _ = 2 * t := by rw [hsqrt_t]
    rw [hq_pow]
    have ht_lt : t < 2 / 5 := by nlinarith
    nlinarith
