import OMAReductions.R_Hall_weak_hall_conjecture_R3_H2_R1

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R3_H2_R1.H2 := by
  intro x y z hx hxo hco hz h
  have hzy : z < y := by
    by_contra hc; push Not at hc
    have : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hc 2
    have : 0 < x ^ 3 := by positivity
    omega
  set u := y - z with hu
  set v := y + z with hv
  have huv : u * v = x ^ 3 := by
    have : (y - z) * (y + z) = y ^ 2 - z ^ 2 := by
      rw [sq, sq, Nat.mul_comm, ← Nat.mul_self_sub_mul_self_eq]
    rw [hu, hv, this]; omega
  have hcop : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpu : p ∣ u := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpv : p ∣ v := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpx : p ∣ x := hp.dvd_of_dvd_pow (huv ▸ Dvd.dvd.mul_right hpu v)
    have hp2 : p ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hxo) (even_iff_two_dvd.mpr hpx)
    have h2y : p ∣ 2 * y := by
      have : 2 * y = u + v := by omega
      rw [this]; exact dvd_add hpu hpv
    have hpy : p ∣ y := (Nat.Coprime.dvd_of_dvd_mul_left
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp2) h2y)
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hco hpx hpy)
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) huv
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
    ((Nat.mul_comm v u).trans huv)
  have hab : x = a * b := by
    have : x ^ 3 = (a * b) ^ 3 := by rw [← huv, ha, hb, mul_pow]
    exact Nat.pow_left_injective (by norm_num) this
  have hao : Odd a := by
    rw [hab] at hxo; exact (Nat.odd_mul.mp hxo).1
  have hbo : Odd b := by
    rw [hab] at hxo; exact (Nat.odd_mul.mp hxo).2
  have hlt : a < b := by
    have : u < v := by omega
    rw [ha, hb] at this
    exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) this
  have hb2 : a + 2 ≤ b := by
    obtain ⟨i, rfl⟩ := hao; obtain ⟨j, rfl⟩ := hbo; omega
  have hz2 : 2 * z = b ^ 3 - a ^ 3 := by rw [← ha, ← hb]; omega
  have ha1 : 1 ≤ a := hao.pos
  have key : 6 * (a * b) ≤ b ^ 3 - a ^ 3 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = a + 2 + c := ⟨b - (a + 2), by omega⟩
    have e : (a + 2 + c) ^ 3 = a ^ 3 + (3 * a ^ 2 * (2 + c) + 3 * a * (2 + c) ^ 2 + (2 + c) ^ 3) := by ring
    have h1 : 6 * a ^ 2 ≤ 3 * a ^ 2 * (2 + c) := by nlinarith [Nat.zero_le (a ^ 2 * c)]
    have h2 : 6 * a * (2 + c) ≤ 3 * a * (2 + c) ^ 2 := by nlinarith [Nat.zero_le (a * (2 + c) * c)]
    have h3 : 6 * (a * (a + 2 + c)) = 6 * a ^ 2 + 6 * a * (2 + c) := by ring
    have : a ^ 3 + 6 * (a * (a + 2 + c)) ≤ (a + 2 + c) ^ 3 := by rw [e, h3]; omega
    omega
  omega
