import OMAReductions.R_mo_253899_R1

namespace OMA.Proof_mo_253899_R1_H2

open ArithmeticFunction

private def S (m j : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) *
    ((if j % d = 1 % d then 1 else 0) + (if (j + 1) % d = 0 then 1 else 0))

private def P (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ)

private def phiInt : ArithmeticFunction ℤ where
  toFun n := (n.totient : ℤ)
  map_zero' := by simp

private lemma phiInt_isMultiplicative : phiInt.IsMultiplicative := by
  refine ⟨by simp [phiInt], fun {m n} h => ?_⟩
  simp only [phiInt, ArithmeticFunction.coe_mk]
  exact_mod_cast Nat.totient_mul h

private lemma P_eq_mul (m : ℕ) : P m = (phiInt * moebius) m := by
  rw [P, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => phiInt x * moebius y)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [phiInt, ArithmeticFunction.coe_mk, mul_comm]

private lemma P_one : P 1 = 1 := by
  simp [P]

private lemma P_mul {a b : ℕ} (h : Nat.Coprime a b) : P (a * b) = P a * P b := by
  rw [P_eq_mul, P_eq_mul, P_eq_mul]
  exact (phiInt_isMultiplicative.mul isMultiplicative_moebius).map_mul_of_coprime h

private lemma moebius_abs_le_one (n : ℕ) : |moebius n| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [moebius_apply_of_squarefree h]
    simp [abs_pow]
  · rw [moebius_eq_zero_of_not_squarefree h]
    norm_num

private lemma moebius_bounds (n : ℕ) : -1 ≤ moebius n ∧ moebius n ≤ 1 :=
  abs_le.mp (moebius_abs_le_one n)

private lemma moebius_eq_zero_of_sq_dvd {p m : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ m) :
    moebius m = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hsq
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using h)))

private lemma P_prime {p : ℕ} (hp : p.Prime) : P p = (p : ℤ) - 2 := by
  rw [P, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  have hdiv1 : p / 1 = p := Nat.div_one p
  have hdivp : p / p = 1 := Nat.div_self hp.pos
  rw [hdiv1, hdivp, moebius_apply_prime hp, moebius_apply_one, Nat.totient_one, Nat.totient_prime hp]
  have hp1 : 1 ≤ p := hp.one_le
  omega

private lemma P_prime_pow_ge_two {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    P (p ^ k) = ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ (k - 2) := by
  rw [P, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range (m + 1), moebius (p ^ (m + 2) / p ^ i) * ((p ^ i).totient : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdiv : p ^ (m + 2) / p ^ i = p ^ (m + 2 - i) := Nat.pow_div (by omega) hp.pos
    rw [hdiv, moebius_eq_zero_of_sq_dvd hp (pow_dvd_pow p (by omega)), zero_mul]
  rw [hzero, zero_add]
  have hd1 : p ^ (m + 2) / p ^ (m + 1) = p := by
    rw [Nat.pow_div (by omega) hp.pos]
    simp
  have hd2 : p ^ (m + 2) / p ^ (m + 2) = 1 := Nat.div_self (pow_pos hp.pos _)
  rw [hd1, hd2, moebius_apply_prime hp, moebius_apply_one]
  rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
  have hp1 : 1 ≤ p := hp.one_le
  push_cast [hp1]
  rw [pow_succ]
  ring

private lemma P_prime_pow_ge_one_of_odd {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : 1 ≤ P (p ^ k) := by
  rcases k with _ | _ | k
  · simp [P_one]
  · rw [pow_one, P_prime hp]; omega
  · rw [P_prime_pow_ge_two hp (by omega)]
    rw [show k + 1 + 1 - 2 = k by omega]
    have hpz : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by linarith)
    nlinarith

private lemma P_prime_pow_ge_three_of_ge_five {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    3 ≤ P (p ^ k) := by
  rcases k with _ | _ | k
  · omega
  · rw [pow_one, P_prime hp]; omega
  · rw [P_prime_pow_ge_two hp (by omega)]
    rw [show k + 1 + 1 - 2 = k by omega]
    have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by linarith)
    nlinarith

private lemma P_prime_pow_ge_nine_of_ge_eleven {p k : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hk : 1 ≤ k) :
    9 ≤ P (p ^ k) := by
  rcases k with _ | _ | k
  · omega
  · rw [pow_one, P_prime hp]; omega
  · rw [P_prime_pow_ge_two hp (by omega)]
    rw [show k + 1 + 1 - 2 = k by omega]
    have hpz : (11 : ℤ) ≤ p := by exact_mod_cast hp11
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by linarith)
    nlinarith

private lemma odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : Odd b) : Odd a := by
  rw [Nat.odd_iff] at hb ⊢
  by_contra h
  have h2a : 2 ∣ a := by omega
  have h2b : 2 ∣ b := dvd_trans h2a hab
  omega

private lemma P_pos_of_odd : ∀ m : ℕ, Odd m → 1 ≤ P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; simp [P_one]
    have hm0 : m ≠ 0 := by rintro rfl; exact (by simp : ¬ Odd (0 : ℕ)) hm
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp_odd : Odd p := odd_of_dvd_odd hpm hm
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      have := Nat.odd_iff.mp hp_odd
      omega
    set a := p ^ m.factorization p
    set b := m / a
    have hsplit : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp hm0).pow_left (m.factorization p)
    have hfk : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hpm
    have hproj_gt : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
    have hcompl_lt : b < m := by
      have hpos : 0 < b := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hsplit; exact hm0 hsplit.symm)
      nlinarith
    have hcompl_odd : Odd b := odd_of_dvd_odd (Nat.ordCompl_dvd m p) hm
    rw [← hsplit, P_mul hcop]
    have h1 : 1 ≤ P a := P_prime_pow_ge_one_of_odd hp hp3
    have h2 : 1 ≤ P b := ih b hcompl_lt hcompl_odd
    nlinarith

private lemma P_ge_three_of_odd_gt_three {m : ℕ} (hm : Odd m) (h3 : 3 < m) : 3 ≤ P m := by
  have hm0 : m ≠ 0 := by omega
  by_cases h5 : ∃ p ∈ m.primeFactors, 5 ≤ p
  · rcases h5 with ⟨p, hpm, hp5⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    have hfk : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hdvd
    set a := p ^ m.factorization p
    set b := m / a
    have hsplit : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp hm0).pow_left (m.factorization p)
    have hcompl_odd : Odd b := odd_of_dvd_odd (Nat.ordCompl_dvd m p) hm
    rw [← hsplit, P_mul hcop]
    have h1 : 3 ≤ P a := P_prime_pow_ge_three_of_ge_five hp hp5 hfk
    have h2 : 1 ≤ P b := P_pos_of_odd b hcompl_odd
    nlinarith
  · push Not at h5
    set b := m / 3 ^ m.factorization 3
    have hcompl1 : b = 1 := by
      by_contra hne
      have hq : b.minFac.Prime := Nat.minFac_prime hne
      have hqd : b.minFac ∣ b := Nat.minFac_dvd b
      have hqm : b.minFac ∣ m := dvd_trans hqd (Nat.ordCompl_dvd m 3)
      have hq_mem : b.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0⟩
      have hq5 : b.minFac < 5 := h5 _ hq_mem
      have hq_odd : Odd b.minFac := odd_of_dvd_odd hqm hm
      have hq_ne3 : b.minFac ≠ 3 := by
        intro heq
        have h3d : 3 ∣ b := heq ▸ hqd
        have hcop3 : Nat.Coprime 3 b := Nat.coprime_ordCompl (by decide : Nat.Prime 3) hm0
        have := Nat.dvd_gcd (dvd_refl 3) h3d
        rw [hcop3.gcd_eq_one] at this
        omega
      have := hq.two_le
      have := Nat.odd_iff.mp hq_odd
      omega
    have hm_eq : m = 3 ^ m.factorization 3 := by
      have := Nat.ordProj_mul_ordCompl_eq_self m 3
      change 3 ^ m.factorization 3 * b = m at this
      rw [hcompl1, mul_one] at this
      exact this.symm
    have hk2 : 2 ≤ m.factorization 3 := by
      by_contra hk
      have : m.factorization 3 ≤ 1 := by omega
      interval_cases h : m.factorization 3 <;> omega
    rw [hm_eq, P_prime_pow_ge_two (by decide : Nat.Prime 3) hk2]
    have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ (m.factorization 3 - 2) := one_le_pow₀ (by norm_num)
    norm_num
    nlinarith

private lemma P_ge_six_of_odd {m : ℕ} (hm : Odd m) (hm7 : 7 ≤ m)
    (hn7 : m ≠ 7) (hn9 : m ≠ 9) (hn15 : m ≠ 15) (hn21 : m ≠ 21) : 6 ≤ P m := by
  have hm0 : m ≠ 0 := by omega
  by_cases h11 : ∃ p ∈ m.primeFactors, 11 ≤ p
  · rcases h11 with ⟨p, hpm, hp11⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    have hfk : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hdvd
    set a := p ^ m.factorization p
    set b := m / a
    have hsplit : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp hm0).pow_left (m.factorization p)
    have hcompl_odd : Odd b := odd_of_dvd_odd (Nat.ordCompl_dvd m p) hm
    rw [← hsplit, P_mul hcop]
    have h1 : 9 ≤ P a := P_prime_pow_ge_nine_of_ge_eleven hp hp11 hfk
    have h2 : 1 ≤ P b := P_pos_of_odd b hcompl_odd
    nlinarith
  · push Not at h11
    set m1 := m / 3 ^ m.factorization 3
    set m2 := m1 / 5 ^ m1.factorization 5
    set m3 := m2 / 7 ^ m2.factorization 7
    have hm1_dvd : m1 ∣ m := Nat.ordCompl_dvd m 3
    have hm2_dvd : m2 ∣ m1 := Nat.ordCompl_dvd m1 5
    have hm3_dvd : m3 ∣ m2 := Nat.ordCompl_dvd m2 7
    have hm1_ne0 : m1 ≠ 0 := by
      intro h
      have := Nat.ordProj_mul_ordCompl_eq_self m 3
      change 3 ^ m.factorization 3 * m1 = m at this
      rw [h, mul_zero] at this
      exact hm0 this.symm
    have hm2_ne0 : m2 ≠ 0 := by
      intro h
      have := Nat.ordProj_mul_ordCompl_eq_self m1 5
      change 5 ^ m1.factorization 5 * m2 = m1 at this
      rw [h, mul_zero] at this
      exact hm1_ne0 this.symm
    have hm3_eq1 : m3 = 1 := by
      by_contra hne
      have hq : m3.minFac.Prime := Nat.minFac_prime hne
      have hqd3 : m3.minFac ∣ m3 := Nat.minFac_dvd m3
      have hqd2 : m3.minFac ∣ m2 := dvd_trans hqd3 hm3_dvd
      have hqd1 : m3.minFac ∣ m1 := dvd_trans hqd2 hm2_dvd
      have hqdm : m3.minFac ∣ m := dvd_trans hqd1 hm1_dvd
      have hq11 : m3.minFac < 11 := h11 _ (Nat.mem_primeFactors.mpr ⟨hq, hqdm, hm0⟩)
      have hq_odd : Odd m3.minFac := odd_of_dvd_odd hqdm hm
      have hne3 : m3.minFac ≠ 3 := by
        intro heq
        have hcop3 : Nat.Coprime 3 m1 := Nat.coprime_ordCompl (by decide : Nat.Prime 3) hm0
        have := Nat.dvd_gcd (dvd_refl 3) (heq ▸ hqd1)
        rw [hcop3.gcd_eq_one] at this; omega
      have hne5 : m3.minFac ≠ 5 := by
        intro heq
        have hcop5 : Nat.Coprime 5 m2 := Nat.coprime_ordCompl (by decide : Nat.Prime 5) hm1_ne0
        have := Nat.dvd_gcd (dvd_refl 5) (heq ▸ hqd2)
        rw [hcop5.gcd_eq_one] at this; omega
      have hne7 : m3.minFac ≠ 7 := by
        intro heq
        have hcop7 : Nat.Coprime 7 m3 := Nat.coprime_ordCompl (by decide : Nat.Prime 7) hm2_ne0
        have := Nat.dvd_gcd (dvd_refl 7) (heq ▸ hqd3)
        rw [hcop7.gcd_eq_one] at this; omega
      have hq9 : m3.minFac ≠ 9 := by intro heq; rw [heq] at hq; exact (by decide : ¬ Nat.Prime 9) hq
      have := hq.two_le
      have := Nat.odd_iff.mp hq_odd
      omega
    set a := m.factorization 3
    set b := m1.factorization 5
    set c := m2.factorization 7
    have hm2_eq : m2 = 7 ^ c := by
      have := Nat.ordProj_mul_ordCompl_eq_self m2 7
      change 7 ^ c * m3 = m2 at this
      rw [hm3_eq1, mul_one] at this
      exact this.symm
    have hm1_eq : m1 = 5 ^ b * 7 ^ c := by
      have := Nat.ordProj_mul_ordCompl_eq_self m1 5
      change 5 ^ b * m2 = m1 at this
      rw [hm2_eq] at this
      exact this.symm
    have hm_eq : m = 3 ^ a * (5 ^ b * 7 ^ c) := by
      have := Nat.ordProj_mul_ordCompl_eq_self m 3
      change 3 ^ a * m1 = m at this
      rw [hm1_eq] at this
      exact this.symm
    have hcop1 : Nat.Coprime (3 ^ a) (5 ^ b * 7 ^ c) :=
      Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 5).pow a b) ((by decide : Nat.Coprime 3 7).pow a c)
    have hcop2 : Nat.Coprime (5 ^ b) (7 ^ c) := (by decide : Nat.Coprime 5 7).pow b c
    have hPm : P m = P (3 ^ a) * (P (5 ^ b) * P (7 ^ c)) := by
      rw [hm_eq, P_mul hcop1, P_mul hcop2]
    have hPa : 1 ≤ P (3 ^ a) := P_prime_pow_ge_one_of_odd (by decide : Nat.Prime 3) (by omega)
    have hPb : 1 ≤ P (5 ^ b) := P_prime_pow_ge_one_of_odd (by decide : Nat.Prime 5) (by omega)
    have hPc : 1 ≤ P (7 ^ c) := P_prime_pow_ge_one_of_odd (by decide : Nat.Prime 7) (by omega)
    have hPbc : 1 ≤ P (5 ^ b) * P (7 ^ c) := by nlinarith
    by_cases ha3 : 3 ≤ a
    · have h12 : 12 ≤ P (3 ^ a) := by
        rw [P_prime_pow_ge_two (by decide : Nat.Prime 3) (by omega)]
        have : (3 : ℤ) ≤ (3 : ℤ) ^ (a - 2) := by
          calc (3 : ℤ) = (3 : ℤ) ^ 1 := by ring
            _ ≤ (3 : ℤ) ^ (a - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num
        nlinarith
      rw [hPm]; nlinarith
    by_cases hb2 : 2 ≤ b
    · have h16 : 16 ≤ P (5 ^ b) := by
        rw [P_prime_pow_ge_two (by decide : Nat.Prime 5) hb2]
        have : (1 : ℤ) ≤ (5 : ℤ) ^ (b - 2) := one_le_pow₀ (by norm_num)
        norm_num
        nlinarith
      have hPbc16 : 16 ≤ P (5 ^ b) * P (7 ^ c) := by nlinarith
      rw [hPm]; nlinarith
    by_cases hc2 : 2 ≤ c
    · have h36 : 36 ≤ P (7 ^ c) := by
        rw [P_prime_pow_ge_two (by decide : Nat.Prime 7) hc2]
        have : (1 : ℤ) ≤ (7 : ℤ) ^ (c - 2) := one_le_pow₀ (by norm_num)
        norm_num
        nlinarith
      have hPbc36 : 36 ≤ P (5 ^ b) * P (7 ^ c) := by nlinarith
      rw [hPm]; nlinarith
    have ha' : a < 3 := by omega
    have hb' : b < 2 := by omega
    have hc' : c < 2 := by omega
    have hP3 : P 3 = 1 := by rw [P_prime (by decide : Nat.Prime 3)]; norm_num
    have hP9 : P (3 ^ 2) = 4 := by rw [P_prime_pow_ge_two (by decide : Nat.Prime 3) (by omega)]; norm_num
    have hP5 : P 5 = 3 := by rw [P_prime (by decide : Nat.Prime 5)]; norm_num
    have hP7 : P 7 = 5 := by rw [P_prime (by decide : Nat.Prime 7)]; norm_num
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      simp only [pow_zero, pow_one, one_mul, mul_one, P_one, hP3, hP9, hP5, hP7] at hm_eq hPm <;>
      omega

private lemma S_one_of_four_dvd {m : ℕ} (hm0 : m ≠ 0) (h4 : 4 ∣ m) :
    S m 1 = P m + moebius (m / 2) := by
  have hsplit : S m 1 = P m + ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if 2 % d = 0 then 1 else 0) := by
    rw [S, P, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [ite_true]
    ring
  rw [hsplit]
  have h2m : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) h4
  have h2mem : 2 ∈ m.divisors := Nat.mem_divisors.mpr ⟨h2m, hm0⟩
  have hsum : ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if 2 % d = 0 then 1 else 0) =
      moebius (m / 2) := by
    rw [Finset.sum_eq_single 2]
    · simp
    · intro d hd hd2
      by_cases hd1 : d = 1
      · subst hd1
        have hmu0 : moebius m = 0 := moebius_eq_zero_of_sq_dvd (by decide : Nat.Prime 2) h4
        simp [hmu0]
      · have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        have hnd : ¬ 2 % d = 0 := by
          intro h0
          have hdd2 : d ∣ 2 := Nat.dvd_of_mod_eq_zero h0
          have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hdd2
          omega
        simp [hnd]
    · intro habs; exact absurd h2mem habs
  rw [hsum]

private lemma S_one_of_odd {m : ℕ} (hm : Odd m) : S m 1 = P m + moebius m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (by simp : ¬ Odd (0 : ℕ)) hm
  have hsplit : S m 1 = P m + ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if 2 % d = 0 then 1 else 0) := by
    rw [S, P, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [ite_true]
    ring
  rw [hsplit]
  have h1mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
  have hsum : ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if 2 % d = 0 then 1 else 0) = moebius m := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d hd hd1
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hnd : ¬ 2 % d = 0 := by
        intro h0
        have hdd2 : d ∣ 2 := Nat.dvd_of_mod_eq_zero h0
        have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hdd2
        have hd2 : d = 2 := by omega
        subst hd2
        have h2m : 2 ∣ m := Nat.dvd_of_mem_divisors hd
        have := Nat.odd_iff.mp hm
        omega
      simp [hnd]
    · intro habs; exact absurd h1mem habs
  rw [hsum]

private lemma S_two_of_odd {m : ℕ} (hm : Odd m) :
    S m 2 = 2 * moebius m + if 3 ∣ m then 2 * moebius (m / 3) else 0 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (by simp : ¬ Odd (0 : ℕ)) hm
  have h1mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
  have hterm : ∀ d ∈ m.divisors,
      moebius (m / d) * (d.totient : ℤ) * ((if 2 % d = 1 % d then 1 else 0) + (if 3 % d = 0 then 1 else 0)) =
      (if d = 1 then 2 * moebius m else 0) + (if d = 3 then 2 * moebius (m / 3) else 0) := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    by_cases hd1 : d = 1
    · subst hd1; simp; ring
    by_cases hd3 : d = 3
    · subst hd3
      have hphi3 : (3 : ℕ).totient = 2 := by decide
      simp [hphi3]
      ring
    have h21 : 2 % d ≠ 1 % d := by
      have hd2 : 2 ≤ d := by omega
      have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1d]
      by_cases hde2 : d = 2
      · subst hde2; decide
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h30 : 3 % d ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h0)
      have hd2 : d = 2 := by omega
      subst hd2; norm_num at h0
    simp [hd1, hd3, h21, h30]
  rw [S, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' m.divisors 1 (fun _ => 2 * moebius m), if_pos h1mem]
  rw [Finset.sum_ite_eq' m.divisors 3 (fun _ => 2 * moebius (m / 3))]
  simp [Nat.mem_divisors, hm0]

private lemma abs_S_two_le_two {m : ℕ} (hm : Odd m) : |S m 2| ≤ 2 := by
  rw [S_two_of_odd hm]
  by_cases h3 : 3 ∣ m
  · rw [if_pos h3]
    by_cases h9 : 9 ∣ m
    · have hmu0 : moebius m = 0 := moebius_eq_zero_of_sq_dvd (by decide : Nat.Prime 3) h9
      rw [hmu0]
      have := moebius_bounds (m / 3)
      rw [abs_le]; omega
    · have hcop : Nat.Coprime 3 (m / 3) := by
        rw [(by decide : Nat.Prime 3).coprime_iff_not_dvd]
        intro h3d
        apply h9
        rcases h3 with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left _ (by decide)] at h3d
        rcases h3d with ⟨l, rfl⟩
        exact ⟨l, by ring⟩
      have hmul : moebius m = moebius 3 * moebius (m / 3) := by
        have hm3 : m = 3 * (m / 3) := (Nat.mul_div_cancel' h3).symm
        conv_lhs => rw [hm3]
        exact isMultiplicative_moebius.map_mul_of_coprime hcop
      rw [hmul, moebius_apply_prime (by decide : Nat.Prime 3)]
      norm_num
  · rw [if_neg h3, add_zero]
    have := moebius_bounds m
    rw [abs_le]; omega

private lemma S_four_sub_S_two {m : ℕ} (hm : Odd m) :
    S m 4 - S m 2 = if 5 ∣ m then 4 * moebius (m / 5) else 0 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (by simp : ¬ Odd (0 : ℕ)) hm
  rw [S, S, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ m.divisors,
      moebius (m / d) * (d.totient : ℤ) * ((if 4 % d = 1 % d then 1 else 0) + (if (4 + 1) % d = 0 then 1 else 0)) -
      moebius (m / d) * (d.totient : ℤ) * ((if 2 % d = 1 % d then 1 else 0) + (if (2 + 1) % d = 0 then 1 else 0)) =
      if d = 5 then 4 * moebius (m / 5) else 0 := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have h43 : (4 % d = 1 % d) ↔ (3 % d = 0) := by
      by_cases hd1 : d = 1
      · subst hd1; decide
      by_cases hd2 : d = 2
      · subst hd2; decide
      by_cases hd3 : d = 3
      · subst hd3; decide
      by_cases hd4 : d = 4
      · subst hd4; decide
      have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
      have h4d : 4 % d = 4 := Nat.mod_eq_of_lt (by omega)
      have h3d : 3 % d = 3 := Nat.mod_eq_of_lt (by omega)
      rw [h1d, h4d, h3d]; omega
    by_cases hd5 : d = 5
    · subst hd5
      have hphi5 : (5 : ℕ).totient = 4 := by decide
      simp [hphi5]
      ring
    · by_cases hd1 : d = 1
      · subst hd1; simp
      · have h21 : 2 % d ≠ 1 % d := by
          by_cases hd2 : d = 2
          · subst hd2; decide
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have h50 : 5 % d ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h0)
          interval_cases d <;> norm_num at h0 <;> omega
        simp only [hd5, ite_false, show 4 + 1 = 5 from rfl, show 2 + 1 = 3 from rfl, h43, h21, h50]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' m.divisors 5 (fun _ => 4 * moebius (m / 5))]
  simp [Nat.mem_divisors, hm0]

private lemma S_four_sub_S_two_sq_le {m : ℕ} (hm : Odd m) : (S m 4 - S m 2) ^ 2 ≤ 16 := by
  rw [S_four_sub_S_two hm]
  split_ifs
  · have := moebius_bounds (m / 5)
    nlinarith
  · norm_num

private lemma four_dvd_case {m : ℕ} (hm7 : 7 ≤ m) (h4 : 4 ∣ m) : S m 1 ≠ 0 := by
  have hm0 : m ≠ 0 := by omega
  rw [S_one_of_four_dvd hm0 h4]
  set k := m.factorization 2
  set r := m / 2 ^ k
  have hsplit : 2 ^ k * r = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hcop2r : Nat.Coprime 2 r := Nat.coprime_ordCompl (by decide : Nat.Prime 2) hm0
  have hcop : Nat.Coprime (2 ^ k) r := hcop2r.pow_left k
  have hr_odd : Odd r := by
    rw [Nat.odd_iff]
    by_contra h
    have h2r : 2 ∣ r := by omega
    have := Nat.dvd_gcd (dvd_refl 2) h2r
    rw [hcop2r.gcd_eq_one] at this
    omega
  have hk2 : 2 ≤ k :=
    ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hm0).mp h4
  have hPm : P m = P (2 ^ k) * P r := by
    rw [← hsplit, P_mul hcop]
  have hPr : 1 ≤ P r := P_pos_of_odd r hr_odd
  by_cases hk3 : 3 ≤ k
  · have h8 : 8 ∣ m := by
      have : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk3
      exact dvd_trans this ⟨r, hsplit.symm⟩
    have h4half : 2 ^ 2 ∣ m / 2 := by
      rcases h8 with ⟨q, rfl⟩
      exact ⟨q, by omega⟩
    have hmu0 : moebius (m / 2) = 0 := moebius_eq_zero_of_sq_dvd (by decide : Nat.Prime 2) h4half
    have hP2 : 2 ≤ P (2 ^ k) := by
      rw [P_prime_pow_ge_two (by decide : Nat.Prime 2) hk2]
      have : (2 : ℤ) ≤ (2 : ℤ) ^ (k - 2) := by
        calc (2 : ℤ) = (2 : ℤ) ^ 1 := by ring
          _ ≤ (2 : ℤ) ^ (k - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num
      nlinarith
    rw [hmu0, add_zero, hPm]
    nlinarith
  · have hk_eq : k = 2 := by omega
    rw [hk_eq] at hsplit hPm
    have hP4 : P (2 ^ 2) = 1 := by
      rw [P_prime_pow_ge_two (by decide : Nat.Prime 2) (by omega)]
      norm_num
    by_cases hr3 : r = 3
    · have hm12 : m = 12 := by omega
      subst hm12
      have hmu6 : moebius (12 / 2) = 1 := by
        change moebius (2 * 3) = 1
        rw [isMultiplicative_moebius.map_mul_of_coprime (by decide),
          moebius_apply_prime (by decide : Nat.Prime 2),
          moebius_apply_prime (by decide : Nat.Prime 3)]
        norm_num
      rw [hPm, hP4, hr3, P_prime (by decide : Nat.Prime 3), hmu6]
      norm_num
    · have hr_gt3 : 3 < r := by
        have := Nat.odd_iff.mp hr_odd
        omega
      have hPr3 : 3 ≤ P r := P_ge_three_of_odd_gt_three hr_odd hr_gt3
      have hmu := moebius_bounds (m / 2)
      rw [hPm, hP4, one_mul]
      omega

private lemma moebius_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcop : Nat.Coprime p q) :
    moebius (p * q) = 1 := by
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp, moebius_apply_prime hq]
  norm_num

private lemma small_odd_cases {m : ℕ} (hm : m ∈ ({7, 9, 15, 21} : Finset ℕ)) :
    2 * (S m 1 - S m 2) * S m 1 - (S m 4 - S m 2) ^ 2 ≠ 0 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have hodd : Odd 7 := by decide
    rw [S_four_sub_S_two hodd, S_one_of_odd hodd, S_two_of_odd hodd,
      P_prime hp7, moebius_apply_prime hp7]
    norm_num
  · have hodd : Odd 9 := by decide
    have hmu9 : moebius 9 = 0 := moebius_eq_zero_of_sq_dvd hp3 (dvd_refl 9)
    have hP9 : P 9 = 4 := by
      change P (3 ^ 2) = 4
      rw [P_prime_pow_ge_two hp3 (by omega)]; norm_num
    rw [S_four_sub_S_two hodd, S_one_of_odd hodd, S_two_of_odd hodd, hP9, hmu9,
      show 9 / 3 = 3 from rfl, moebius_apply_prime hp3]
    norm_num
  · have hodd : Odd 15 := by decide
    have hmu15 : moebius 15 = 1 := moebius_mul_primes hp3 hp5 (by decide)
    have hP15 : P 15 = 3 := by
      change P (3 * 5) = 3
      rw [P_mul (by decide), P_prime hp3, P_prime hp5]; norm_num
    rw [S_four_sub_S_two hodd, S_one_of_odd hodd, S_two_of_odd hodd, hP15, hmu15,
      show 15 / 3 = 5 from rfl, show 15 / 5 = 3 from rfl,
      moebius_apply_prime hp3, moebius_apply_prime hp5]
    norm_num
  · have hodd : Odd 21 := by decide
    have hmu21 : moebius 21 = 1 := moebius_mul_primes hp3 hp7 (by decide)
    have hP21 : P 21 = 5 := by
      change P (3 * 7) = 5
      rw [P_mul (by decide), P_prime hp3, P_prime hp7]; norm_num
    have hS1 : S 21 1 = 6 := by rw [S_one_of_odd hodd, hP21, hmu21]; norm_num
    have hS2 : -2 ≤ S 21 2 ∧ S 21 2 ≤ 2 := abs_le.mp (abs_S_two_le_two hodd)
    have hsq : (S 21 4 - S 21 2) ^ 2 ≤ 16 := S_four_sub_S_two_sq_le hodd
    nlinarith

private lemma odd_case {m : ℕ} (hm7 : 7 ≤ m) (hm : Odd m) :
    2 * (S m 1 - S m 2) * S m 1 - (S m 4 - S m 2) ^ 2 ≠ 0 := by
  by_cases hsmall : m ∈ ({7, 9, 15, 21} : Finset ℕ)
  · exact small_odd_cases hsmall
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsmall
    have hP6 : 6 ≤ P m := P_ge_six_of_odd hm hm7 hsmall.1 hsmall.2.1 hsmall.2.2.1 hsmall.2.2.2
    have hS1 : S m 1 = P m + moebius m := S_one_of_odd hm
    have hmu := moebius_bounds m
    have hS1_ge5 : 5 ≤ S m 1 := by omega
    have hS2 : -2 ≤ S m 2 ∧ S m 2 ≤ 2 := abs_le.mp (abs_S_two_le_two hm)
    have hsq : (S m 4 - S m 2) ^ 2 ≤ 16 := S_four_sub_S_two_sq_le hm
    nlinarith

end OMA.Proof_mo_253899_R1_H2

theorem OMA.solution : OMA.R_mo_253899_R1.H2 := by
  intro m hm
  exact ⟨OMA.Proof_mo_253899_R1_H2.four_dvd_case hm, OMA.Proof_mo_253899_R1_H2.odd_case hm⟩
