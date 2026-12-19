-- Credit: @MBimrose
import OMAReductions.R_oeis_a281622_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a281622_R1_H1_R1_H2_R1.H1 := by
  intro n hn hlocal hseven hlow hupper heq
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact absurd hn (by decide)
  have hs0 : sigma 1 n ≠ 0 := ne_of_gt (sigma_pos 1 n hn0)
  -- decompose s = sigma 1 n = 2^k * m with m odd
  obtain ⟨k, m, hm_odd, hs⟩ := Nat.exists_eq_two_pow_mul_odd hs0
  -- k >= 1 because s is even and m odd
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exfalso
      have hsodd : Odd (sigma 1 n) := by
        rw [hs, hk0, pow_zero, one_mul]
        exact hm_odd
      exact (Nat.not_even_iff_odd.mpr hsodd) hseven
    · exact hkpos
  have h2k : 2 ≤ 2 ^ k := by
    have h : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa using h
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ, mul_comm]
  -- D = 2^(k+1) - 1 = sigma 1 (2^k)
  have hD : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    have h := OMA.R_oeis_a281622_R1.sigma_two_pow k
    omega
  -- multiplicativity
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm_odd)
  have hmul : sigma 1 (sigma 1 n) = (2 ^ (k + 1) - 1) * sigma 1 m := by
    rw [hs, isMultiplicative_sigma.map_mul_of_coprime hcop, hD]
  -- heq : sigma 1 (sigma 1 n) = 2 * n
  have hDeq : (2 ^ (k + 1) - 1) * sigma 1 m = 2 * n := by
    rw [← hmul]
    exact heq
  set D := 2 ^ (k + 1) - 1 with hDdef
  have hDge3 : 3 ≤ D := by omega
  have hDodd : Odd D := by
    refine ⟨2 ^ k - 1, ?_⟩
    omega
  have hDcop : Nat.Coprime D 2 := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_two_left.mpr hDodd
  -- D divides n
  have hDdvd2 : D ∣ 2 * n := ⟨sigma 1 m, hDeq.symm⟩
  have hDdvd : D ∣ n := hDcop.dvd_of_dvd_mul_left hDdvd2
  obtain ⟨t, ht⟩ := hDdvd
  have hDpos : 0 < D := by omega
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | htp
    · exfalso
      rw [ht0, mul_zero] at ht
      omega
    · exact htp
  -- sigma 1 m = 2 * t
  have hmsig : sigma 1 m = 2 * t := by
    have hcancel : D * sigma 1 m = D * (2 * t) := by
      rw [hDeq, ht]
      ring
    exact Nat.eq_of_mul_eq_mul_left hDpos hcancel
  -- m >= 3
  have hm_ge : 3 ≤ m := by
    have hne1 : m ≠ 1 := by
      intro h1
      rw [h1] at hmsig
      simp at hmsig
      omega
    obtain ⟨r, hr⟩ := hm_odd
    omega
  -- sigma 1 m >= m + 1
  have hsigm_ge : m + 1 ≤ sigma 1 m :=
    OMA.R_oeis_a281622_R1.sigma_ge m 1 (by omega) (one_dvd m) (by omega)
  -- t >= 2
  have ht_ge : 2 ≤ t := by omega
  -- t is a proper divisor of n
  have htdvd : t ∣ n := ⟨D, by rw [ht]; ring⟩
  have htne : t ≠ n := by
    intro h
    have hn_eq : n = D * n := by
      calc n = D * t := ht
        _ = D * n := by rw [h]
    have h1 : n * 1 = n * D := by
      rw [mul_one, mul_comm n D]
      exact hn_eq
    have hD1 : 1 = D := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) h1
    omega
  -- sigma 1 n >= n + t = 2^(k+1) * t
  have hnt : n + t ≤ sigma 1 n :=
    OMA.R_oeis_a281622_R1.sigma_ge n t hn0 htdvd htne
  have hnt_eq : n + t = 2 ^ (k + 1) * t := by
    rw [ht, hDdef]
    have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
    have hsub : (2 ^ (k + 1) - 1) * t + t = (2 ^ (k + 1) - 1 + 1) * t := by ring
    rw [hsub]
    congr 1
    omega
  have hbound : 2 ^ (k + 1) * t ≤ 2 ^ k * m := by
    rw [← hnt_eq, ← hs]
    exact hnt
  -- cancel 2^k: m >= 2t
  have hm_ge_2t : 2 * t ≤ m := by
    have hpowpos : 0 < 2 ^ k := pow_pos (by norm_num) k
    have hle : 2 ^ k * (2 * t) ≤ 2 ^ k * m := by
      calc 2 ^ k * (2 * t) = 2 ^ (k + 1) * t := by rw [hpow]; ring
        _ ≤ 2 ^ k * m := hbound
    exact Nat.le_of_mul_le_mul_left hle hpowpos
  -- contradiction: 2t = sigma 1 m >= m+1 >= 2t+1
  omega
