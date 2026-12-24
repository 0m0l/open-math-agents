import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one_aux {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lower2_aux {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  have h2e : 2 ≤ 2 * e := by omega
  have hsub : ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) ⊆ Finset.range (2 * e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : 2 * e - 2 ∉ ({2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h2 : 2 * e - 1 ∉ ({2 * e} : Finset ℕ) := by simp; omega
  have hsum : p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e) ≤
      ∑ i ∈ Finset.range (2 * e + 1), p ^ i := by
    calc p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e)
        = ∑ i ∈ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), p ^ i := by
          rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (p ^ 2) hsum
  have hpow1 : p ^ 2 * p ^ (2 * e - 2) = p ^ (2 * e) := by
    rw [← pow_add, show 2 + (2 * e - 2) = 2 * e by omega]
  have hpow2 : p ^ 2 * p ^ (2 * e - 1) = p * p ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 2 + (2 * e - 1) = 2 * e + 1 by omega]
  calc (p ^ 2 + p + 1) * p ^ (2 * e)
      = p ^ 2 * p ^ (2 * e) + p * p ^ (2 * e) + p ^ (2 * e) := by ring
    _ = p ^ 2 * (p ^ (2 * e - 2) + p ^ (2 * e - 1) + p ^ (2 * e)) := by
        rw [mul_add, mul_add, hpow1, hpow2]; ring
    _ ≤ p ^ 2 * ∑ i ∈ Finset.range (2 * e + 1), p ^ i := hmul

private lemma prime_pow_sigma_lower4_aux {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  have h2e : 4 ≤ 2 * e := by omega
  have hsub : ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) ⊆
      Finset.range (2 * e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : 2 * e - 4 ∉ ({2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h2 : 2 * e - 3 ∉ ({2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h3 : 2 * e - 2 ∉ ({2 * e - 1, 2 * e} : Finset ℕ) := by simp; omega
  have h4 : 2 * e - 1 ∉ ({2 * e} : Finset ℕ) := by simp; omega
  have hsum : p ^ (2 * e - 4) + p ^ (2 * e - 3) + p ^ (2 * e - 2) +
      p ^ (2 * e - 1) + p ^ (2 * e) ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := by
    calc _ = ∑ i ∈ ({2 * e - 4, 2 * e - 3, 2 * e - 2, 2 * e - 1, 2 * e} : Finset ℕ), p ^ i := by
            rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
              Finset.sum_insert h4, Finset.sum_singleton]; ring
      _ ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub
  have hmul := Nat.mul_le_mul_left (p ^ 4) hsum
  have hp4 : p ^ 4 * p ^ (2 * e - 4) = p ^ (2 * e) := by
    rw [← pow_add, show 4 + (2 * e - 4) = 2 * e by omega]
  have hp3 : p ^ 4 * p ^ (2 * e - 3) = p * p ^ (2 * e) := by
    rw [← pow_add, ← pow_succ', show 4 + (2 * e - 3) = 2 * e + 1 by omega]
  have hp2 : p ^ 4 * p ^ (2 * e - 2) = p ^ 2 * p ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 2) = 2 + 2 * e by omega]
  have hp1 : p ^ 4 * p ^ (2 * e - 1) = p ^ 3 * p ^ (2 * e) := by
    rw [← pow_add, ← pow_add, show 4 + (2 * e - 1) = 3 + 2 * e by omega]
  calc (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e)
      = p ^ 4 * (p ^ (2 * e - 4) + p ^ (2 * e - 3) + p ^ (2 * e - 2) +
          p ^ (2 * e - 1) + p ^ (2 * e)) := by
        rw [mul_add, mul_add, mul_add, mul_add, hp4, hp3, hp2, hp1]; ring
    _ ≤ p ^ 4 * ∑ i ∈ Finset.range (2 * e + 1), p ^ i := hmul

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro b hodd _ h25 h49 h11 _ _ _ _ _ _ _ heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one_aux (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  set e5 := b.factorization 5
  set e7 := b.factorization 7
  set e11 := b.factorization 11
  have he5 : 2 ≤ e5 := by
    have h := (hp5.pow_dvd_iff_le_factorization hb0).mp (by simpa using h25 : 5 ^ 2 ∣ b)
    exact h
  have he7 : 2 ≤ e7 := by
    have h := (hp7.pow_dvd_iff_le_factorization hb0).mp (by simpa using h49 : 7 ^ 2 ∣ b)
    exact h
  have he11 : 1 ≤ e11 := (hp11.dvd_iff_one_le_factorization hb0).mp h11
  have h5_dvd : 5 ^ e5 ∣ b := Nat.ordProj_dvd b 5
  have h7_dvd : 7 ^ e7 ∣ b := Nat.ordProj_dvd b 7
  have h11_dvd : 11 ^ e11 ∣ b := Nat.ordProj_dvd b 11
  have hcop57 : Nat.Coprime (5 ^ e5) (7 ^ e7) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp5 hp7).mpr (by decide))
  have hcop511 : Nat.Coprime (5 ^ e5) (11 ^ e11) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp5 hp11).mpr (by decide))
  have hcop711 : Nat.Coprime (7 ^ e7) (11 ^ e11) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp7 hp11).mpr (by decide))
  have hcop57_11 : Nat.Coprime (5 ^ e5 * 7 ^ e7) (11 ^ e11) :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop511, hcop711⟩
  have hdvd_P : 5 ^ e5 * 7 ^ e7 * 11 ^ e11 ∣ b :=
    hcop57_11.mul_dvd_of_dvd_of_dvd (hcop57.mul_dvd_of_dvd_of_dvd h5_dvd h7_dvd) h11_dvd
  set m := b / (5 ^ e5 * 7 ^ e7 * 11 ^ e11)
  have hbm : b = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * m := (Nat.mul_div_cancel' hdvd_P).symm
  have hm0 : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hbm; exact hb0 hbm
  have h5nd_m : ¬ 5 ∣ m := by
    intro h5m
    have hpow : 5 ^ (e5 + 1) ∣ b := by
      have hm_dvd : 5 ^ e5 * 5 ∣ 5 ^ e5 * m := mul_dvd_mul_left (5 ^ e5) h5m
      rw [pow_succ]
      calc 5 ^ e5 * 5 ∣ 5 ^ e5 * m := hm_dvd
        _ ∣ (5 ^ e5 * m) * (7 ^ e7 * 11 ^ e11) := dvd_mul_right _ _
        _ = b := by rw [hbm]; ring
    have hle := (hp5.pow_dvd_iff_le_factorization hb0).mp hpow
    omega
  have h7nd_m : ¬ 7 ∣ m := by
    intro h7m
    have hpow : 7 ^ (e7 + 1) ∣ b := by
      have hm_dvd : 7 ^ e7 * 7 ∣ 7 ^ e7 * m := mul_dvd_mul_left (7 ^ e7) h7m
      rw [pow_succ]
      calc 7 ^ e7 * 7 ∣ 7 ^ e7 * m := hm_dvd
        _ ∣ (7 ^ e7 * m) * (5 ^ e5 * 11 ^ e11) := dvd_mul_right _ _
        _ = b := by rw [hbm]; ring
    have hle := (hp7.pow_dvd_iff_le_factorization hb0).mp hpow
    omega
  have h11nd_m : ¬ 11 ∣ m := by
    intro h11m
    have hpow : 11 ^ (e11 + 1) ∣ b := by
      have hm_dvd : 11 ^ e11 * 11 ∣ 11 ^ e11 * m := mul_dvd_mul_left (11 ^ e11) h11m
      rw [pow_succ]
      calc 11 ^ e11 * 11 ∣ 11 ^ e11 * m := hm_dvd
        _ ∣ (11 ^ e11 * m) * (5 ^ e5 * 7 ^ e7) := dvd_mul_right _ _
        _ = b := by rw [hbm]; ring
    have hle := (hp11.pow_dvd_iff_le_factorization hb0).mp hpow
    omega
  have hcop5m : Nat.Coprime (5 ^ e5) m := Nat.Coprime.pow_left _ (hp5.coprime_iff_not_dvd.mpr h5nd_m)
  have hcop7m : Nat.Coprime (7 ^ e7) m := Nat.Coprime.pow_left _ (hp7.coprime_iff_not_dvd.mpr h7nd_m)
  have hcop11m : Nat.Coprime (11 ^ e11) m := Nat.Coprime.pow_left _ (hp11.coprime_iff_not_dvd.mpr h11nd_m)
  have hcop57_2 : Nat.Coprime (5 ^ (2 * e5)) (7 ^ (2 * e7)) := by convert hcop57.pow 2 2 using 1 <;> ring
  have hcop5711_2 : Nat.Coprime (5 ^ (2 * e5) * 7 ^ (2 * e7)) (11 ^ (2 * e11)) := by
    convert hcop57_11.pow 2 2 using 1 <;> ring
  have hcop_all_m : Nat.Coprime (5 ^ (2 * e5) * 7 ^ (2 * e7) * 11 ^ (2 * e11)) (m ^ 2) := by
    have h : Nat.Coprime (5 ^ e5 * 7 ^ e7 * 11 ^ e11) m :=
      Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop5m, hcop7m⟩, hcop11m⟩
    convert h.pow 2 2 using 1 <;> ring
  have hbsq : b ^ 2 = 5 ^ (2 * e5) * 7 ^ (2 * e7) * 11 ^ (2 * e11) * m ^ 2 := by
    conv_lhs => rw [hbm]
    ring
  have hsig_eq : sigma 1 (b ^ 2) =
      sigma 1 (5 ^ (2 * e5)) * sigma 1 (7 ^ (2 * e7)) * sigma 1 (11 ^ (2 * e11)) * sigma 1 (m ^ 2) := by
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop_all_m,
      isMultiplicative_sigma.map_mul_of_coprime hcop5711_2,
      isMultiplicative_sigma.map_mul_of_coprime hcop57_2]
  have hl5 := prime_pow_sigma_lower4_aux hp5 he5
  have hl7 := prime_pow_sigma_lower4_aux hp7 he7
  have hl11 := prime_pow_sigma_lower2_aux hp11 he11
  have hlm : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one_aux (pow_ne_zero 2 hm0)
  have hprod_le :
      (781 * 2801 * 133) * b ^ 2 ≤ (625 * 2401 * 121) * sigma 1 (b ^ 2) := by
    have h12 : ((5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1) * 5 ^ (2 * e5)) *
        ((7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1) * 7 ^ (2 * e7)) ≤
        (5 ^ 4 * sigma 1 (5 ^ (2 * e5))) * (7 ^ 4 * sigma 1 (7 ^ (2 * e7))) :=
      Nat.mul_le_mul hl5 hl7
    have h123 := Nat.mul_le_mul h12 hl11
    have h1234 := Nat.mul_le_mul h123 hlm
    calc (781 * 2801 * 133) * b ^ 2
        = ((5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1) * 5 ^ (2 * e5)) *
            ((7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1) * 7 ^ (2 * e7)) *
            ((11 ^ 2 + 11 + 1) * 11 ^ (2 * e11)) * m ^ 2 := by
          rw [hbsq]; norm_num; ring
      _ ≤ (5 ^ 4 * sigma 1 (5 ^ (2 * e5))) * (7 ^ 4 * sigma 1 (7 ^ (2 * e7))) *
            (11 ^ 2 * sigma 1 (11 ^ (2 * e11))) * sigma 1 (m ^ 2) := h1234
      _ = (625 * 2401 * 121) * sigma 1 (b ^ 2) := by
          rw [hsig_eq]; norm_num; ring
  have h2mul := Nat.mul_le_mul_left 2 hprod_le
  have hlt_rhs : (625 * 2401 * 121) * (2 * sigma 1 (b ^ 2)) <
      (625 * 2401 * 121) * (3 * b ^ 2) := by
    have hb2_pos : 0 < 3 * b ^ 2 := by positivity
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  have hb2_pos : 0 < b ^ 2 := pow_pos hb_pos 2
  have hcmp : 3 * (625 * 2401 * 121) < 2 * (781 * 2801 * 133) := by norm_num
  have hbig : 3 * (625 * 2401 * 121) * b ^ 2 < 2 * (781 * 2801 * 133) * b ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hcmp hb2_pos
  linarith only [h2mul, hlt_rhs, hbig]
