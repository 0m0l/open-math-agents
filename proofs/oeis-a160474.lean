import OMAStatements.S_oeis_a160474
import Mathlib

open Polynomial OMA.S_oeis_a160474

theorem OMA.rd_pos : ∀ r, 0 < rowDenominator r
  | 0 => by simp [rowDenominator]
  | 1 => by
      simp only [rowDenominator]
      exact_mod_cast Rat.den_pos _
  | r + 2 => by
      have ih := OMA.rd_pos (r + 1)
      simp only [rowDenominator, rationalLcm]
      set x : ℚ := rowDenominator (r + 1) * (((r : ℚ) + 2) * (2 * r + 5) / 2) with hx
      set y : ℚ := ((constantInput (r + 2)).den : ℚ) with hy
      have xpos : 0 < x := by rw [hx]; positivity
      have ypos : 0 < y := by rw [hy]; exact_mod_cast Rat.den_pos _
      apply div_pos
      · have h1 : x.num.natAbs * y.den ≠ 0 := by
          apply Nat.mul_ne_zero
          · exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr xpos.ne')
          · exact (Rat.den_pos _).ne'
        have h2 : y.num.natAbs * x.den ≠ 0 := by
          apply Nat.mul_ne_zero
          · exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ypos.ne')
          · exact (Rat.den_pos _).ne'
        exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1 h2)
      · have := Rat.den_pos x
        have := Rat.den_pos y
        positivity

noncomputable def OMA.Q (r : ℕ) : ℚ[X] := ∑ j ∈ Finset.Icc 1 r,
    C (constantInput j) * ∏ k ∈ Finset.Ioc j r,
      (C (stepScale k) * (X - C ((k : ℚ) ^ 2)))

theorem OMA.Q_succ (r : ℕ) : OMA.Q (r + 1) =
    (C (stepScale (r+1)) * (X - C (((r+1 : ℕ) : ℚ) ^ 2))) * OMA.Q r + C (constantInput (r+1)) := by
  unfold OMA.Q
  rw [Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.prod_Ioc_succ_top (by omega)]
    ring
  · simp

theorem OMA.coeff_step (a b : ℚ) (p : ℚ[X]) (s : ℕ) :
    ((C a * (X - C b)) * p).coeff (s + 1) = a * (p.coeff s - b * p.coeff (s+1)) := by
  rw [mul_assoc, coeff_C_mul, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

theorem OMA.zl_eq (t : ℕ) : zl (t + 3) =
    rowDenominator (t+2) / rowDenominator (t+1) * stepScale (t+2) := by
  have h1 := OMA.rd_pos (t+1)
  unfold zl a160476 stepScale
  have e1 : t + 3 - 1 = t + 2 := by omega
  have e2 : 2 * (t + 3) - 3 = 2 * t + 3 := by omega
  have e3 : 2 * (t + 3) - 1 = 2 * t + 5 := by omega
  have e4 : t + 3 - 1 - 1 = t + 1 := by omega
  have e5 : 2 * (t + 3 - 1) - 3 = 2 * t + 1 := by omega
  have e6 : 2 * (t + 3 - 1) - 1 = 2 * t + 3 := by omega
  have e7 : t + 2 - 1 = t + 1 := by omega
  have e8 : 2 * (t + 2) - 3 = 2 * t + 1 := by omega
  have e9 : 2 * (t + 2) - 1 = 2 * t + 3 := by omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  rw [show 2 * t + 5 = (2 * t + 3) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  have := Nat.factorial_pos (2*t+3)
  push_cast
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a160474.main := by
  intro n m hn hm
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
  have hP : ∀ r, zetaPolynomial r = C (rowDenominator r) * OMA.Q r := fun r => rfl
  have h1 := OMA.rd_pos (t+1)
  rw [OMA.zl_eq]
  unfold zeta
  have e1 : t + 3 - 1 = (t + 1) + 1 := by omega
  have e2 : t + 3 - 1 - 1 = t + 1 := by omega
  have e3 : s + 2 - 1 = s + 1 := by omega
  have e4 : s + 2 - 1 - 1 = s := by omega
  have e5 : t + 1 + 1 - 1 = t + 1 := by omega
  simp only [e1, e2, e3, e4, e5]
  rw [hP, hP, coeff_C_mul, coeff_C_mul, coeff_C_mul, OMA.Q_succ, coeff_add,
    OMA.coeff_step, coeff_C_succ]
  push_cast
  field_simp
  ring
