import OMAStatements.S_mo_287773
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_287773.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (C (√2) : ℝ[X]) * C (√2) = 2 := by
      rw [← C_mul, Real.mul_self_sqrt (by norm_num)]
      rfl
    simp only [Fin.prod_univ_four, OMA.S_mo_287773.rts]
    simp
    linear_combination (-(2 * X ^ 2 - C (√2) ^ 2 - 2)) * h
  · intro i
    fin_cases i
    · simpa [OMA.S_mo_287773.rts] using irrational_sqrt_two
    · simpa [OMA.S_mo_287773.rts] using irrational_sqrt_two
    · simpa [OMA.S_mo_287773.rts] using irrational_sqrt_two
    · simpa [OMA.S_mo_287773.rts] using irrational_sqrt_two
  · refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) ?_
    refine Finset.prod_eq_zero (i := (1 : Fin 4)) (by simp) ?_
    simp [OMA.S_mo_287773.rts]
  · rintro ⟨c, hc, h⟩
    -- the key bound: for every N > 0, c * N^(-1/3) ≤ 4 / (N + 1)
    have key : ∀ N : ℕ, 0 < N → c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / ((N : ℝ) + 1) := by
      intro N hN
      obtain ⟨k, hk0, hkN, hk⟩ := Real.exists_nat_abs_mul_sub_round_le (√2) hN
      have h1 := h k hk0
      set j : ℤ := round ((k : ℝ) * √2) with hj
      have hp : |√2 * (k : ℝ) - round (√2 * (k : ℝ))| ≤ 1 / ((N : ℝ) + 1) := by
        refine (round_le (√2 * (k : ℝ)) j).trans ?_
        rwa [mul_comm]
      have hm : |-√2 * (k : ℝ) - round (-√2 * (k : ℝ))| ≤ 1 / ((N : ℝ) + 1) := by
        refine (round_le (-√2 * (k : ℝ)) (-j)).trans ?_
        have : -√2 * (k : ℝ) - ((-j : ℤ) : ℝ) = -((k : ℝ) * √2 - (j : ℝ)) := by
          push_cast; ring
        rw [this, abs_neg]
        exact hk
      have hsum : ∑ i, |OMA.S_mo_287773.rts i * (k : ℝ) - round (OMA.S_mo_287773.rts i * (k : ℝ))|
          ≤ 4 / ((N : ℝ) + 1) := by
        simp only [Fin.sum_univ_four, OMA.S_mo_287773.rts]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at *
        have : (4 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)
            + 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
        rw [this]
        gcongr
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
      have hmono : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hkpos (by exact_mod_cast hkN) (by norm_num)
      calc c * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ c * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by gcongr
        _ ≤ _ := h1
        _ ≤ _ := hsum
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / c + 1)
    have hMpos : (0 : ℝ) < M := by
      have : (0 : ℝ) < 4 / c := by positivity
      linarith
    have hM0 : 0 < M := by exact_mod_cast hMpos
    have h2 := key (M ^ 3) (by positivity)
    have hpow : (((M ^ 3 : ℕ) : ℝ)) ^ (-(1 / 3 : ℝ)) = (M : ℝ)⁻¹ := by
      push_cast
      rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hMpos.le]
      norm_num
      exact Real.rpow_neg_one _
    rw [hpow] at h2
    push_cast at h2
    have h3 : c * ((M : ℝ) ^ 3 + 1) ≤ 4 * M := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (M : ℝ) * ((M : ℝ) ^ 3 + 1))
      have e1 : c * (M : ℝ)⁻¹ * ((M : ℝ) * ((M : ℝ) ^ 3 + 1)) = c * ((M : ℝ) ^ 3 + 1) := by
        field_simp
      have e2 : 4 / ((M : ℝ) ^ 3 + 1) * ((M : ℝ) * ((M : ℝ) ^ 3 + 1)) = 4 * M := by
        field_simp
      linarith
    have h4 : 4 < c * M := by
      have : 4 / c < M := by linarith
      rw [div_lt_iff₀ hc] at this
      linarith
    have h5 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
    nlinarith [mul_pos hc hMpos, mul_nonneg (mul_nonneg hc.le hMpos.le) (sub_nonneg.2 h5),
      mul_nonneg (mul_nonneg hc.le hMpos.le) (mul_nonneg hMpos.le hMpos.le), sq_nonneg ((M : ℝ) - 1)]
