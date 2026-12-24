import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step mo-235576.R3.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction mo-235576.R3.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @orangekj
-- Proof: write b ^ 2 = prod p ^ (2 e_p) and sigma(b ^ 2) = prod sigma(p ^ (2 e_p)) over the five primes.
-- The hypothesis b ^ 2 - 1 = 2 (sigma(b ^ 2) - b ^ 2) means 2 sigma(b ^ 2) = 3 b ^ 2 - 1, so it fails as soon
-- as 3 b ^ 2 < 2 sigma(b ^ 2) or 2 sigma(b ^ 2) + 1 < 3 b ^ 2. Since sigma(p ^ k) / p ^ k grows with k, the
-- exponents forced by the hypotheses (5 ^ 3, 13 ^ 2, 19 ^ 2, p ^ 2 for p = 23, 263, 43 by the square condition,
-- p ^ 1 otherwise) already give 3 b ^ 2 < 2 sigma(b ^ 2) for the sets with 251, 257 and 263.
-- For {5, 13, 19, 41, 43}: if e_5 = 3 then sigma(b ^ 2) / b ^ 2 < (19531 / 15625) (13/12) (19/18) (41/40) (43/42),
-- which is below 3/2 by more than 1 / (2 b ^ 2); if e_41 = 1 then 1723 = sigma(41 ^ 2) divides sigma(b ^ 2);
-- otherwise e_5 >= 4 and e_41 >= 2 give 3 b ^ 2 < 2 sigma(b ^ 2) again.

namespace OMA.P_mo_235576_H3_orangekj

open ArithmeticFunction

theorem geo (p k : ℕ) (hp : p.Prime) : sigma 1 (p ^ k) * (p - 1) + 1 = p ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
    ring

theorem low (p m k : ℕ) (hp : p.Prime) (hmk : m ≤ k) :
    sigma 1 (p ^ m) * p ^ k ≤ sigma 1 (p ^ k) * p ^ m := by
  have g1 := geo p m hp
  have g2 := geo p k hp
  have hpk : p ^ m ≤ p ^ k := Nat.pow_le_pow_right hp.pos hmk
  have hq : 0 < p - 1 := by have := hp.two_le; omega
  have e : (sigma 1 (p ^ m) * (p - 1) + 1) * p ^ k = (sigma 1 (p ^ k) * (p - 1) + 1) * p ^ m := by
    rw [g1, g2, ← pow_add, ← pow_add]
    congr 1
    omega
  refine Nat.le_of_mul_le_mul_left ?_ hq
  nlinarith [e, hpk]

theorem upp (p k : ℕ) (hp : p.Prime) : sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  have g := geo p k hp
  calc sigma 1 (p ^ k) * (p - 1) ≤ sigma 1 (p ^ k) * (p - 1) + 1 := Nat.le_succ _
    _ = p ^ (k + 1) := g
    _ = p * p ^ k := by ring

theorem rep (b : ℕ) (hb : b ≠ 0) :
    b ^ 2 = ∏ p ∈ b.primeFactors, p ^ (2 * b.factorization p) ∧
    sigma 1 (b ^ 2) = ∏ p ∈ b.primeFactors, sigma 1 (p ^ (2 * b.factorization p)) := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hf : (b ^ 2).factorization = 2 • b.factorization := Nat.factorization_pow b 2
  have hs : (b ^ 2).primeFactors = b.primeFactors := Nat.primeFactors_pow b two_ne_zero
  constructor
  · have h := (Nat.prod_factorization_pow_eq_self hb2).symm
    rw [Finsupp.prod, Nat.support_factorization, hs] at h
    rw [h]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [hf]
  · rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hb2,
      Finsupp.prod, Nat.support_factorization, hs]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [hf]

theorem lower_gen (b : ℕ) (hb : b ≠ 0) (m : ℕ → ℕ)
    (hm : ∀ p ∈ b.primeFactors, m p ≤ 2 * b.factorization p)
    (hnum : 3 * ∏ p ∈ b.primeFactors, p ^ m p <
      2 * ∏ p ∈ b.primeFactors, ∑ i ∈ Finset.range (m p + 1), p ^ i) :
    3 * b ^ 2 < 2 * sigma 1 (b ^ 2) := by
  obtain ⟨hB, hS⟩ := rep b hb
  have hC : ∏ p ∈ b.primeFactors, sigma 1 (p ^ m p) =
      ∏ p ∈ b.primeFactors, ∑ i ∈ Finset.range (m p + 1), p ^ i :=
    Finset.prod_congr rfl fun p hp => sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
  rw [← hC] at hnum
  have key : (∏ p ∈ b.primeFactors, sigma 1 (p ^ m p)) * b ^ 2 ≤
      sigma 1 (b ^ 2) * ∏ p ∈ b.primeFactors, p ^ m p := by
    rw [hS, hB, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      fun p hp => low p (m p) _ (Nat.prime_of_mem_primeFactors hp) (hm p hp)
  have hBpos : 0 < b ^ 2 := by positivity
  have h1 : 3 * (∏ p ∈ b.primeFactors, p ^ m p) * b ^ 2 <
      2 * (∏ p ∈ b.primeFactors, sigma 1 (p ^ m p)) * b ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hnum hBpos
  have h2 : 3 * b ^ 2 * (∏ p ∈ b.primeFactors, p ^ m p) <
      2 * sigma 1 (b ^ 2) * (∏ p ∈ b.primeFactors, p ^ m p) := by
    nlinarith [key, h1]
  exact Nat.lt_of_mul_lt_mul_right h2

theorem fac_ge (b p k : ℕ) (hb : b ≠ 0) (hp : p.Prime) (h : p ^ k ∣ b) : k ≤ b.factorization p :=
  (hp.pow_dvd_iff_le_factorization hb).mp h

theorem fin_lo (B s : ℕ) (h : 3 * B < 2 * s) (heq : B - 1 = 2 * (s - B)) : False := by
  omega

theorem fin_hi (B s : ℕ) (hB : 2 ≤ B) (h : 2 * s + 1 < 3 * B) (heq : B - 1 = 2 * (s - B)) : False := by
  omega

theorem s56 : sigma 1 (5 ^ 6) = 19531 := by
  rw [sigma_one_apply_prime_pow (by norm_num)]
  simp [Finset.sum_range_succ]

theorem s412 : sigma 1 (41 ^ 2) = 1723 := by
  rw [sigma_one_apply_prime_pow (by norm_num)]
  simp [Finset.sum_range_succ]

theorem p5 : Nat.Prime 5 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p23 : Nat.Prime 23 := by norm_num
theorem p41 : Nat.Prime 41 := by norm_num
theorem p43 : Nat.Prime 43 := by norm_num
theorem p251 : Nat.Prime 251 := by norm_num
theorem p257 : Nat.Prime 257 := by norm_num
theorem p263 : Nat.Prime 263 := by norm_num

/-- The case `{5, 13, 19, 41, 43}` with `e_5 = 3`: an upper bound for `sigma (b ^ 2)`. -/
theorem upper_case (b : ℕ) (hb : b ≠ 0) (hS : b.primeFactors = {5, 13, 19, 41, 43})
    (e5 : b.factorization 5 = 3) (e13 : 2 ≤ b.factorization 13) :
    2 * sigma 1 (b ^ 2) + 1 < 3 * b ^ 2 := by
  obtain ⟨hB, hSig⟩ := rep b hb
  rw [hS, Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
    Finset.prod_singleton] at hB hSig
  rw [e5] at hB hSig
  have c5 : sigma 1 (5 ^ (2 * 3)) = 19531 := s56
  have d5 : (5 : ℕ) ^ (2 * 3) = 15625 := by norm_num
  rw [c5] at hSig
  rw [d5] at hB
  set k13 := 2 * b.factorization 13 with hk13
  set k19 := 2 * b.factorization 19
  set k41 := 2 * b.factorization 41
  set k43 := 2 * b.factorization 43
  have u13 : sigma 1 (13 ^ k13) * 12 ≤ 13 * 13 ^ k13 := upp 13 k13 p13
  have u19 : sigma 1 (19 ^ k19) * 18 ≤ 19 * 19 ^ k19 := upp 19 k19 p19
  have u41 : sigma 1 (41 ^ k41) * 40 ≤ 41 * 41 ^ k41 := upp 41 k41 p41
  have u43 : sigma 1 (43 ^ k43) * 42 ≤ 43 * 43 ^ k43 := upp 43 k43 p43
  have hP : sigma 1 (13 ^ k13) * (sigma 1 (19 ^ k19) * (sigma 1 (41 ^ k41) * sigma 1 (43 ^ k43))) * 362880
      ≤ 435461 * (13 ^ k13 * (19 ^ k19 * (41 ^ k41 * 43 ^ k43))) := by
    calc sigma 1 (13 ^ k13) * (sigma 1 (19 ^ k19) * (sigma 1 (41 ^ k41) * sigma 1 (43 ^ k43))) * 362880
        = (sigma 1 (13 ^ k13) * 12) * ((sigma 1 (19 ^ k19) * 18) *
            ((sigma 1 (41 ^ k41) * 40) * (sigma 1 (43 ^ k43) * 42))) := by ring
      _ ≤ (13 * 13 ^ k13) * ((19 * 19 ^ k19) * ((41 * 41 ^ k41) * (43 * 43 ^ k43))) :=
          Nat.mul_le_mul u13 (Nat.mul_le_mul u19 (Nat.mul_le_mul u41 u43))
      _ = 435461 * (13 ^ k13 * (19 ^ k19 * (41 ^ k41 * 43 ^ k43))) := by ring
  have hX : 28561 ≤ 13 ^ k13 * (19 ^ k19 * (41 ^ k41 * 43 ^ k43)) := by
    have a : 13 ^ 4 ≤ 13 ^ k13 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b1 : 1 ≤ 19 ^ k19 := Nat.one_le_pow _ _ (by norm_num)
    have b2 : 1 ≤ 41 ^ k41 := Nat.one_le_pow _ _ (by norm_num)
    have b3 : 1 ≤ 43 ^ k43 := Nat.one_le_pow _ _ (by norm_num)
    calc 28561 = 13 ^ 4 * (1 * (1 * 1)) := by norm_num
      _ ≤ 13 ^ k13 * (19 ^ k19 * (41 ^ k41 * 43 ^ k43)) :=
          Nat.mul_le_mul a (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b3))
  rw [hSig, hB]
  generalize sigma 1 (13 ^ k13) * (sigma 1 (19 ^ k19) * (sigma 1 (41 ^ k41) * sigma 1 (43 ^ k43))) = SP at hP ⊢
  generalize 13 ^ k13 * (19 ^ k19 * (41 ^ k41 * 43 ^ k43)) = XP at hP hX ⊢
  omega

set_option maxHeartbeats 1000000 in
theorem caseA (b : ℕ) (hb : b ≠ 0) (hS : b.primeFactors = {5, 13, 19, 23, 251})
    (e5 : 3 ≤ b.factorization 5) (e13 : 2 ≤ b.factorization 13)
    (e19 : 2 ≤ b.factorization 19) (e23 : 2 ≤ b.factorization 23) (e251 : 1 ≤ b.factorization 251) :
    3 * b ^ 2 < 2 * sigma 1 (b ^ 2) := by
  refine lower_gen b hb (fun p => if p = 5 then 6 else if p = 251 then 2 else 4) ?_ ?_
  · rw [hS]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · rw [hS]
    simp [Finset.prod_insert, Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
theorem caseB (b : ℕ) (hb : b ≠ 0) (hS : b.primeFactors = {5, 13, 19, 23, 257})
    (e5 : 3 ≤ b.factorization 5) (e13 : 2 ≤ b.factorization 13)
    (e19 : 2 ≤ b.factorization 19) (e23 : 2 ≤ b.factorization 23) (e257 : 1 ≤ b.factorization 257) :
    3 * b ^ 2 < 2 * sigma 1 (b ^ 2) := by
  refine lower_gen b hb (fun p => if p = 5 then 6 else if p = 257 then 2 else 4) ?_ ?_
  · rw [hS]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · rw [hS]
    simp [Finset.prod_insert, Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
theorem caseC (b : ℕ) (hb : b ≠ 0) (hS : b.primeFactors = {5, 13, 19, 23, 263})
    (e5 : 3 ≤ b.factorization 5) (e13 : 2 ≤ b.factorization 13)
    (e19 : 2 ≤ b.factorization 19) (e23 : 2 ≤ b.factorization 23) (e263 : 2 ≤ b.factorization 263) :
    3 * b ^ 2 < 2 * sigma 1 (b ^ 2) := by
  refine lower_gen b hb (fun p => if p = 5 then 6 else 4) ?_ ?_
  · rw [hS]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · rw [hS]
    simp [Finset.prod_insert, Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
theorem caseD (b : ℕ) (hb : b ≠ 0) (hS : b.primeFactors = {5, 13, 19, 41, 43})
    (e5 : 4 ≤ b.factorization 5) (e13 : 2 ≤ b.factorization 13)
    (e19 : 2 ≤ b.factorization 19) (e41 : 2 ≤ b.factorization 41) (e43 : 2 ≤ b.factorization 43) :
    3 * b ^ 2 < 2 * sigma 1 (b ^ 2) := by
  refine lower_gen b hb (fun p => if p = 5 then 8 else 4) ?_ ?_
  · rw [hS]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · rw [hS]
    simp [Finset.prod_insert, Finset.sum_range_succ]

theorem case41 (b : ℕ) (hb : b ≠ 0) (hS : b.primeFactors = {5, 13, 19, 41, 43})
    (h41 : b.factorization 41 = 1) : 1723 ∣ sigma 1 (b ^ 2) := by
  obtain ⟨_, hSig⟩ := rep b hb
  rw [hSig]
  have h : sigma 1 (41 ^ (2 * b.factorization 41)) ∣
      ∏ p ∈ b.primeFactors, sigma 1 (p ^ (2 * b.factorization p)) :=
    Finset.dvd_prod_of_mem (fun p => sigma 1 (p ^ (2 * b.factorization p)))
      (show 41 ∈ b.primeFactors by rw [hS]; simp)
  rw [h41, sigma_one_apply_prime_pow p41] at h
  have e : ∑ i ∈ Finset.range (2 * 1 + 1), 41 ^ i = 1723 := by simp [Finset.sum_range_succ]
  rw [e] at h
  exact h

theorem main3 : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro b hodd _ h125 _ _ h169 h361 hS hsq _ _ _ _ _ _ _ _ _ h1723 heq
  have hb : b ≠ 0 := by rintro rfl; revert hodd; decide
  have hb125 : 125 ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) h125
  have hB2 : 2 ≤ b ^ 2 := by nlinarith
  have e5 : 3 ≤ b.factorization 5 := fac_ge b 5 3 hb p5 (by norm_num; exact h125)
  have e13 : 2 ≤ b.factorization 13 := fac_ge b 13 2 hb p13 (by norm_num; exact h169)
  have e19 : 2 ≤ b.factorization 19 := fac_ge b 19 2 hb p19 (by norm_num; exact h361)
  have mem : ∀ p, p ∈ b.primeFactors → p ∣ b := fun p hp => Nat.dvd_of_mem_primeFactors hp
  have one : ∀ p, p ∈ b.primeFactors → 1 ≤ b.factorization p := fun p hp =>
    fac_ge b p 1 hb (Nat.prime_of_mem_primeFactors hp) (by rw [pow_one]; exact mem p hp)
  have two : ∀ p, p ∈ b.primeFactors → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      2 ≤ b.factorization p := fun p hp hc =>
    fac_ge b p 2 hb (Nat.prime_of_mem_primeFactors hp)
      (hsq p (Nat.prime_of_mem_primeFactors hp) (mem p hp) hc)
  rcases hS with hS | hS | hS | hS
  · exact fin_lo _ _ (caseA b hb hS e5 e13 e19 (two 23 (by rw [hS]; simp) (by norm_num))
      (one 251 (by rw [hS]; simp))) heq
  · exact fin_lo _ _ (caseB b hb hS e5 e13 e19 (two 23 (by rw [hS]; simp) (by norm_num))
      (one 257 (by rw [hS]; simp))) heq
  · exact fin_lo _ _ (caseC b hb hS e5 e13 e19 (two 23 (by rw [hS]; simp) (by norm_num))
      (two 263 (by rw [hS]; simp) (by norm_num))) heq
  · have e41 := one 41 (by rw [hS]; simp)
    have e43 := two 43 (by rw [hS]; simp) (by norm_num)
    by_cases h53 : b.factorization 5 = 3
    · exact fin_hi _ _ hB2 (upper_case b hb hS h53 e13) heq
    by_cases h41 : b.factorization 41 = 1
    · exact h1723 (case41 b hb hS h41)
    exact fin_lo _ _ (caseD b hb hS (by omega) e13 e19 (by omega) e43) heq

end OMA.P_mo_235576_H3_orangekj

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_235576_H3_orangekj.main3
