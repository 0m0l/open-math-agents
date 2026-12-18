import OMAReductions.R_oeis_a348033_R1
-- Credit: @Olinkai (original proof).

open ArithmeticFunction OMA.R_oeis_a348033_R1 in
theorem OMA.solution : OMA.R_oeis_a348033_R1.H1 := by
  intro x hx he hs
  obtain ⟨r,m,hm,rfl⟩ := factor_two_pow x (by omega)
  by_cases h : m = 1
  · exact ⟨r, by simp [h]⟩
  have hr : r ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (by simpa using he)
  have hQ : 1 < 2^(r+1)-1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ r+1 by omega)
    omega
  have hcop := Nat.Coprime.pow_left r (Nat.coprime_two_left.mpr hm)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two_pow] at hs
  have hm' := sigma_gt_self (show 1 < m from by have := hm.pos; omega)
  have hQ' := sigma_gt_self hQ
  have htop := sigma_mul_ge_mul_sigma (a := 2^(r+1)-1) (k := sigma 1 m) (by omega)
  rw [hs] at htop
  have hb : (m+1)*2^(r+1) ≤ sigma 1 m * sigma 1 (2^(r+1)-1) :=
    Nat.mul_le_mul hm' (by omega)
  have hg := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m)
    (show 0 < 2^(r+1) by positivity)
  rw [show m*2^(r+1) = 2*(2^r*m) by ring] at hg
  exact ((not_lt_of_ge (hb.trans htop)) hg).elim
