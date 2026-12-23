import OMAReductions.R_oeis_a225057_R1_H2_R2

private theorem two_pow_dvd_of_odd_pow_sub (z : ℤ) (n e : ℕ) (he : Odd e)
    (h : (2 : ℤ)^n ∣ z^e - 1) : (2 : ℤ)^n ∣ z - 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have htwo : (2 : ℤ) ∣ z^e - 1 := (dvd_pow_self _ hn).trans h
  have he0 : e ≠ 0 := by obtain ⟨k,hk⟩ := he; omega
  have hz : ¬ (2 : ℤ) ∣ z := by
    intro hzd
    have hp : (2 : ℤ) ∣ z^e := hzd.trans (dvd_pow_self _ he0)
    have h1 : (2 : ℤ) ∣ 1 := by
      have eq : z^e - (z^e - 1) = 1 := by ring
      rw [← eq]
      exact dvd_sub hp htwo
    norm_num at h1
  have hz2 : (2 : ℤ) ∣ z - 1 := by omega
  have he2 : ¬ (2 : ℤ) ∣ (e : ℤ) := by obtain ⟨k,hk⟩ := he; omega
  have hp : Prime (2 : ℤ) := by norm_num
  have hm := emultiplicity_pow_sub_pow_of_prime hp (y := (1 : ℤ)) hz2 hz he2
  rw [one_pow] at hm
  rw [pow_dvd_iff_le_emultiplicity, hm] at h
  exact pow_dvd_of_le_emultiplicity h

theorem OMA.solution : OMA.R_oeis_a225057_R1_H2_R2.H2 := by
  intro n x e hx he hd
  have hx2 : 2 ≤ x := hx.two_le
  have hxe : 1 ≤ x ^ e := Nat.one_le_pow e x hx.pos
  rcases hd with hd | hd
  · have hd' : (2:ℤ)^n ∣ (x:ℤ)^e+1 := by exact_mod_cast hd
    have hneg : (2:ℤ)^n ∣ (-(x:ℤ))^e-1 := by
      rw [he.neg_pow, show -(x:ℤ)^e - 1 = -((x:ℤ)^e + 1) by ring]
      exact dvd_neg.mpr hd'
    have h := two_pow_dvd_of_odd_pow_sub (-(x:ℤ)) n e he hneg
    have hplus : (2:ℤ)^n ∣ (x:ℤ)+1 := by
      have neg : - (-(x:ℤ) - 1) = (x:ℤ)+1 := by ring
      rw [← neg]
      exact dvd_neg.mpr h
    have hnat : 2^n ∣ x+1 := by exact_mod_cast hplus
    have := Nat.le_of_dvd (by omega : 0 < x+1) hnat
    omega
  · have hd' : (2:ℤ)^n ∣ (x:ℤ)^e-1 := by
      exact_mod_cast hd
    have h := two_pow_dvd_of_odd_pow_sub (x:ℤ) n e he hd'
    have hnat : 2^n ∣ x-1 := by
      rw [← Int.natCast_dvd_natCast]
      push_cast [Nat.cast_sub (by omega : 1 ≤ x)]
      exact h
    have := Nat.le_of_dvd (by omega : 0 < x-1) hnat
    omega

