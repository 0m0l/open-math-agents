import OMAStatements.S_mo_378402
import Mathlib

namespace OMA.Aux378402

theorem geom_mod_two (q : ℕ) (hq : q % 2 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), q ^ i) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : q ^ (k + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hq]
      simp
    omega

theorem geom_split (q k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), q ^ i = q * (∑ i ∈ Finset.range k, q ^ i) + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, mul_comm]

end OMA.Aux378402

theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hq4 hk4 hcop hodd hperf hdiv
  have hcop' : Nat.Coprime (q ^ k) (n ^ 2) := Nat.Coprime.pow k 2 hcop
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop'
  rw [hmul] at hperf
  have hs : ArithmeticFunction.sigma 1 (q ^ k) = ∑ i ∈ Finset.range (k + 1), q ^ i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hq
  generalize ArithmeticFunction.sigma 1 (q ^ k) = s at *
  generalize ArithmeticFunction.sigma 1 (n ^ 2) = t at *
  have hq2 : q % 2 = 1 := by omega
  have hs2 : s % 2 = 0 := by
    rw [hs, OMA.Aux378402.geom_mod_two q hq2 k]
    omega
  obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
  have hsq : ¬ q ∣ s := by
    rw [hs, OMA.Aux378402.geom_split]
    intro hd
    have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q _)).mp hd
    have h2 := hq.one_lt
    have h3 := Nat.le_of_dvd one_pos h1
    omega
  have hcsq : Nat.Coprime q s := (Nat.Prime.coprime_iff_not_dvd hq).mpr hsq
  have hus : u ∣ s := ⟨2, by omega⟩
  have hcuq : Nat.Coprime u (q ^ k) := by
    apply Nat.Coprime.pow_right
    exact (Nat.Coprime.coprime_dvd_right hus hcsq).symm
  have hut : u * t = q ^ k * n ^ 2 := by
    rw [hu] at hperf
    nlinarith [hperf]
  have hodd_ut : Odd (u * t) := by
    rw [hut]
    exact hodd
  have ht_odd : Odd t := (Nat.odd_mul.mp hodd_ut).2
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp at hodd
    · exact h0
  obtain ⟨t', ht'⟩ := hdiv
  have hut' : u * t' = q ^ k * n := by
    have h4 : n * (u * t') = n * (q ^ k * n) := by
      rw [ht'] at hut
      nlinarith [hut]
    exact Nat.eq_of_mul_eq_mul_left hn_pos h4
  have hun : u ∣ n := by
    have h5 : u ∣ q ^ k * n := ⟨t', hut'.symm⟩
    exact hcuq.dvd_of_dvd_mul_left h5
  have hutd : u ∣ t := hun.trans ⟨t', ht'⟩
  have h2t : Nat.Coprime 2 t := Nat.coprime_two_left.mpr ht_odd
  rw [hu, Nat.Coprime.gcd_mul_left_cancel u h2t, Nat.gcd_eq_left hutd]
  omega
