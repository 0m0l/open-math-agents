import OMAStatements.S_mo_395437

/-! Compute the two colossally abundant integers using floor bounds and compare their normalized divisor sums. -/

set_option maxHeartbeats 4000000 in
open OMA.S_mo_395437 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395437.main) := by
  let Fl (ε : ℝ) (q : ℕ) : ℤ :=
    ⌊Real.log (((q : ℝ) ^ (1 + ε) - 1) / ((q : ℝ) ^ ε - 1)) / Real.log q⌋

  have L1 (ε : ℝ) (q : ℕ) : kq ε q = (Fl ε q - 1).toNat := rfl

  have L2 (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (b : ℕ) (hb : 0 < b) (hεb : ε * b = 1)
      (k : ℕ) : ((k : ℤ) + 1 ≤ Fl ε q) ↔
        (q : ℝ) * ((q : ℝ) ^ (k + 1) - q) ^ b ≤ ((q : ℝ) ^ (k + 1) - 1) ^ b := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have hq0 : (0 : ℝ) < q := by linarith
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hε : 0 < ε := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hx1 : (1 : ℝ) < (q : ℝ) ^ ε := Real.one_lt_rpow hq1 hε
    have hxb : ((q : ℝ) ^ ε) ^ b = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, hεb, Real.rpow_one]
    have hpow : (q : ℝ) ^ (1 + ε) = q * (q : ℝ) ^ ε := by
      rw [Real.rpow_add hq0, Real.rpow_one]
    unfold Fl
    rw [hpow]
    generalize (q : ℝ) ^ ε = x at hx1 hxb ⊢
    have hlogq : 0 < Real.log q := Real.log_pos hq1
    have hden : 0 < x - 1 := by linarith
    have hnum : 0 < (q : ℝ) * x - 1 := by nlinarith
    have hR : 0 < ((q : ℝ) * x - 1) / (x - 1) := div_pos hnum hden
    have hAq : (q : ℝ) ≤ (q : ℝ) ^ (k + 1) := by
      calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ (k + 1) := pow_le_pow_right₀ hq1.le (by omega)
    have hlogA : ((k : ℝ) + 1) * Real.log q = Real.log ((q : ℝ) ^ (k + 1)) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    generalize hA : (q : ℝ) ^ (k + 1) = A at hAq hlogA ⊢
    have hApos : 0 < A := by linarith
    rw [Int.le_floor]
    push_cast
    rw [le_div_iff₀ hlogq, hlogA, Real.log_le_log_iff hApos hR, le_div_iff₀ hden]
    have e1 : A * (x - 1) ≤ (q : ℝ) * x - 1 ↔ x * (A - q) ≤ A - 1 := by
      constructor <;> intro h <;> nlinarith
    have h1 : 0 ≤ x * (A - q) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ A - 1 := by linarith
    rw [e1, ← pow_le_pow_iff_left₀ h1 h2 hb.ne', mul_pow, hxb]

  have L3 (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (b : ℕ) (hb : 0 < b) (hεb : ε * b = 1) (k : ℕ)
      (h1 : q * (q ^ (k + 1) - q) ^ b ≤ (q ^ (k + 1) - 1) ^ b)
      (h2 : (q ^ (k + 1 + 1) - 1) ^ b < q * (q ^ (k + 1 + 1) - q) ^ b) :
      kq ε q = k := by
    have c1 : q ≤ q ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (show q > 0 by omega) (show 1 ≤ k + 1 by omega)
    have c2 : 1 ≤ q ^ (k + 1) := le_trans (by omega) c1
    have c3 : q ≤ q ^ (k + 1 + 1) := by
      simpa using Nat.pow_le_pow_right (show q > 0 by omega) (show 1 ≤ k + 1 + 1 by omega)
    have c4 : 1 ≤ q ^ (k + 1 + 1) := le_trans (by omega) c3
    have r1 : (q : ℝ) * ((q : ℝ) ^ (k + 1) - q) ^ b ≤ ((q : ℝ) ^ (k + 1) - 1) ^ b := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      push_cast [Nat.cast_sub c1, Nat.cast_sub c2] at this
      exact this
    have r2 : ((q : ℝ) ^ (k + 1 + 1) - 1) ^ b < (q : ℝ) * ((q : ℝ) ^ (k + 1 + 1) - q) ^ b := by
      have := (Nat.cast_lt (α := ℝ)).2 h2
      push_cast [Nat.cast_sub c3, Nat.cast_sub c4] at this
      exact this
    have a1 := (L2 q hq ε b hb hεb k).2 r1
    have a2 : ¬ (((k + 1 : ℕ) : ℤ) + 1 ≤ Fl ε q) := fun h =>
      absurd ((L2 q hq ε b hb hεb (k + 1)).1 h) (not_le.2 r2)
    rw [L1]
    omega

  have L4 (q : ℕ) (hq : 37 ≤ q) (b : ℕ) (hb' : b ≤ 133) :
      ((q : ℝ) ^ (0 + 1 + 1) - 1) ^ b < (q : ℝ) * ((q : ℝ) ^ (0 + 1 + 1) - q) ^ b := by
    have hq' : (37 : ℝ) ≤ q := by exact_mod_cast hq
    have e1 : (q : ℝ) ^ (0 + 1 + 1) - 1 = (q - 1) * (q + 1) := by ring
    have e2 : (q : ℝ) ^ (0 + 1 + 1) - q = q * (q - 1) := by ring
    rw [e1, e2, mul_pow, mul_pow]
    have hpos : 0 < ((q : ℝ) - 1) ^ b := pow_pos (by linarith) _
    have hqb : 0 < (q : ℝ) ^ b := pow_pos (by linarith) _
    have h38 : ((q : ℝ) + 1) / q ≤ 38 / 37 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hge : 0 ≤ ((q : ℝ) + 1) / q := by positivity
    have hc : (((q : ℝ) + 1) / q) ^ b ≤ (38 / 37 : ℝ) ^ 133 :=
      calc (((q : ℝ) + 1) / q) ^ b ≤ (38 / 37 : ℝ) ^ b := pow_le_pow_left₀ hge h38 b
        _ ≤ (38 / 37 : ℝ) ^ 133 := pow_le_pow_right₀ (by norm_num) hb'
    have hn : (38 / 37 : ℝ) ^ 133 < 37 := by norm_num
    have ht : (((q : ℝ) + 1) / q) ^ b < q := by linarith
    have hsplit : ((q : ℝ) + 1) ^ b = (((q : ℝ) + 1) / q) ^ b * (q : ℝ) ^ b := by
      rw [div_pow, div_mul_cancel₀ _ hqb.ne']
    have key : ((q : ℝ) + 1) ^ b < (q : ℝ) * (q : ℝ) ^ b := by
      rw [hsplit]; exact mul_lt_mul_of_pos_right ht hqb
    calc ((q : ℝ) - 1) ^ b * ((q : ℝ) + 1) ^ b
          < ((q : ℝ) - 1) ^ b * ((q : ℝ) * (q : ℝ) ^ b) := mul_lt_mul_of_pos_left key hpos
      _ = (q : ℝ) * ((q : ℝ) ^ b * ((q : ℝ) - 1) ^ b) := by ring

  have L5 (ε : ℝ) (b : ℕ) (hb : 0 < b) (hb' : b ≤ 133) (hεb : ε * b = 1) :
      ∀ q : ℕ, 37 ≤ q → kq ε q = 0 := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have r1 : (q : ℝ) * ((q : ℝ) ^ (0 + 1) - q) ^ b ≤ ((q : ℝ) ^ (0 + 1) - 1) ^ b := by
      simp only [zero_add, pow_one, sub_self, zero_pow hb.ne', mul_zero]
      exact pow_nonneg (by linarith) _
    have a1 := (L2 q (by omega) ε b hb hεb 0).2 r1
    have a2 : ¬ (((0 + 1 : ℕ) : ℤ) + 1 ≤ Fl ε q) := fun h =>
      absurd ((L2 q (by omega) ε b hb hεb (0 + 1)).1 h) (not_le.2 (L4 q hq b hb'))
    rw [L1]
    omega

  have L6 (ε : ℝ) (htail : ∀ q : ℕ, 37 ≤ q → kq ε q = 0)
      (a2 a3 a5 a7 : ℕ) (h2 : kq ε 2 = a2) (h3 : kq ε 3 = a3) (h5 : kq ε 5 = a5)
      (h7 : kq ε 7 = a7) (h11 : kq ε 11 = 1) (h13 : kq ε 13 = 1) (h17 : kq ε 17 = 1)
      (h19 : kq ε 19 = 1) (h23 : kq ε 23 = 1) (h29 : kq ε 29 = 1) (h31 : kq ε 31 = 1) :
      N ε = 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * (11 * 13 * 17 * 19 * 23 * 29 * 31) := by
    have hN : N ε = ∏ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), q ^ kq ε q := by
      unfold N
      apply finprod_cond_eq_prod_of_cond_iff
      intro x hx
      have hx' : x ^ kq ε x ≠ 1 := hx
      constructor
      · intro hp
        by_contra hmem
        by_cases h37 : 37 ≤ x
        · exact hx' (by rw [htail x h37, pow_zero])
        · push Not at h37
          revert hp hmem
          interval_cases x <;> norm_num
      · intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    rw [hN, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton,
      h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31]
    all_goals first | ring1 | simp

  have L7 : kq (1 / 110) 2 = 6 :=
    L3 2 (by decide) _ 110 (by decide) (by norm_num) 6 (by decide) (by decide)
  have L8 : kq (1 / 110) 3 = 3 :=
    L3 3 (by decide) _ 110 (by decide) (by norm_num) 3 (by decide) (by decide)
  have L9 : kq (1 / 110) 5 = 2 :=
    L3 5 (by decide) _ 110 (by decide) (by norm_num) 2 (by decide) (by decide)
  have L10 : kq (1 / 110) 7 = 2 :=
    L3 7 (by decide) _ 110 (by decide) (by norm_num) 2 (by decide) (by decide)
  have L11 : kq (1 / 110) 11 = 1 :=
    L3 11 (by decide) _ 110 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L12 : kq (1 / 110) 13 = 1 :=
    L3 13 (by decide) _ 110 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L13 : kq (1 / 110) 17 = 1 :=
    L3 17 (by decide) _ 110 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L14 : kq (1 / 110) 19 = 1 :=
    L3 19 (by decide) _ 110 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L15 : kq (1 / 110) 23 = 1 :=
    L3 23 (by decide) _ 110 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L16 : kq (1 / 110) 29 = 1 :=
    L3 29 (by decide) _ 110 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L17 : kq (1 / 110) 31 = 1 :=
    L3 31 (by decide) _ 110 (by decide) (by norm_num) 1 (by decide) (by decide)

  have L18 : kq (1 / 133) 2 = 6 :=
    L3 2 (by decide) _ 133 (by decide) (by norm_num) 6 (by decide) (by decide)
  have L19 : kq (1 / 133) 3 = 4 :=
    L3 3 (by decide) _ 133 (by decide) (by norm_num) 4 (by decide) (by decide)
  have L20 : kq (1 / 133) 5 = 2 :=
    L3 5 (by decide) _ 133 (by decide) (by norm_num) 2 (by decide) (by decide)
  have L21 : kq (1 / 133) 7 = 2 :=
    L3 7 (by decide) _ 133 (by decide) (by norm_num) 2 (by decide) (by decide)
  have L22 : kq (1 / 133) 11 = 1 :=
    L3 11 (by decide) _ 133 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L23 : kq (1 / 133) 13 = 1 :=
    L3 13 (by decide) _ 133 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L24 : kq (1 / 133) 17 = 1 :=
    L3 17 (by decide) _ 133 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L25 : kq (1 / 133) 19 = 1 :=
    L3 19 (by decide) _ 133 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L26 : kq (1 / 133) 23 = 1 :=
    L3 23 (by decide) _ 133 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L27 : kq (1 / 133) 29 = 1 :=
    L3 29 (by decide) _ 133 (by decide) (by norm_num) 1 (by decide) (by decide)
  have L28 : kq (1 / 133) 31 = 1 :=
    L3 31 (by decide) _ 133 (by decide) (by norm_num) 1 (by decide) (by decide)

  have N110 : N (1 / 110) = 2021649740510400 := by
    refine Eq.trans (L6 (1 / 110) (L5 (1 / 110) 110 (by norm_num) (by norm_num) (by norm_num))
      6 3 2 2 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17) ?_
    norm_num

  have N133 : N (1 / 133) = 6064949221531200 := by
    refine Eq.trans (L6 (1 / 133) (L5 (1 / 133) 133 (by norm_num) (by norm_num) (by norm_num))
      6 4 2 2 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28) ?_
    norm_num

  have L29 (j m : ℕ) (hm : Nat.Coprime 3 m) :
      ArithmeticFunction.sigma 1 (3 ^ j * m) =
        (∑ i ∈ Finset.range (j + 1), 3 ^ i) * ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_left j hm),
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]

  have cop3 : Nat.Coprime 3 74875916315200 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by norm_num)

  have sig1 : ArithmeticFunction.sigma 1 2021649740510400 =
      40 * ArithmeticFunction.sigma 1 74875916315200 := by
    have h := L29 3 74875916315200 cop3
    have e1 : (3 : ℕ) ^ 3 * 74875916315200 = 2021649740510400 := by norm_num
    have e2 : (∑ i ∈ Finset.range (3 + 1), (3 : ℕ) ^ i) = 40 := by
      norm_num [Finset.sum_range_succ]
    rw [e1, e2] at h
    exact h

  have sig3 : ArithmeticFunction.sigma 1 6064949221531200 =
      121 * ArithmeticFunction.sigma 1 74875916315200 := by
    have h := L29 4 74875916315200 cop3
    have e1 : (3 : ℕ) ^ 4 * 74875916315200 = 6064949221531200 := by norm_num
    have e2 : (∑ i ∈ Finset.range (4 + 1), (3 : ℕ) ^ i) = 121 := by
      norm_num [Finset.sum_range_succ]
    rw [e1, e2] at h
    exact h

  have L30 : 121 * Real.log (Real.log (2021649740510400 : ℝ)) <
      120 * Real.log (Real.log (6064949221531200 : ℝ)) := by
    have hA : Real.log (2021649740510400 : ℝ) < 141 / 4 := by
      have h1 : Real.log ((2021649740510400 : ℝ) ^ 4) < Real.log ((2.7182818283 : ℝ) ^ 141) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have h2 : Real.log (2.7182818283 : ℝ) < 1 := by
        have := Real.log_lt_log (by norm_num) Real.exp_one_gt_d9
        rwa [Real.log_exp] at this
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hB : 109 / 3 < Real.log (6064949221531200 : ℝ) := by
      have h1 : Real.log ((2.7182818286 : ℝ) ^ 109) < Real.log ((6064949221531200 : ℝ) ^ 3) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have h2 : 1 < Real.log (2.7182818286 : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_d9
        rwa [Real.log_exp] at this
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hpos : 0 < Real.log (2021649740510400 : ℝ) := Real.log_pos (by norm_num)
    have hC : Real.log (Real.log (2021649740510400 : ℝ)) < Real.log (141 / 4) :=
      Real.log_lt_log hpos hA
    have hD : Real.log (109 / 3) < Real.log (Real.log (6064949221531200 : ℝ)) :=
      Real.log_lt_log (by norm_num) hB
    have hE : 121 * Real.log (141 / 4 : ℝ) < 120 * Real.log (109 / 3) := by
      have := Real.log_lt_log (by norm_num) (show ((141 / 4 : ℝ)) ^ 121 < (109 / 3) ^ 120 by norm_num)
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
    linarith

  have s_lt : s 6064949221531200 < s 2021649740510400 := by
    unfold s
    rw [sig1, sig3, Nat.cast_mul, Nat.cast_mul]
    simp only [Nat.cast_ofNat]
    have hS : (0 : ℝ) < (ArithmeticFunction.sigma 1 74875916315200 : ℕ) := by
      exact_mod_cast ArithmeticFunction.sigma_pos 1 74875916315200 (by norm_num)
    have hL := L30
    have hl1 : 0 < Real.log (Real.log (2021649740510400 : ℝ)) := by
      apply Real.log_pos
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl2 : 0 < Real.log (Real.log (6064949221531200 : ℝ)) := by
      apply Real.log_pos
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    apply Real.log_lt_log
    · exact div_pos (mul_pos (by norm_num) hS) (mul_pos (by norm_num) hl2)
    · rw [div_lt_div_iff₀ (mul_pos (by norm_num) hl2) (mul_pos (by norm_num) hl1)]
      linarith [mul_lt_mul_of_pos_left hL hS]
  intro h
  have h1 := h (1 / 133) (1 / 110) (by norm_num) (by norm_num) (by norm_num)
  rw [N110, N133] at h1
  exact absurd h1 (not_le.2 s_lt)
