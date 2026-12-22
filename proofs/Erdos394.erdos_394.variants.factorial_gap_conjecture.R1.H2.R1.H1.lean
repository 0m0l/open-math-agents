import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1

open scoped Nat

theorem OMA.solution : OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos n).ne'
  have d2 : 2 ∣ n ! := Nat.dvd_factorial (by decide) (by omega)
  have d3 : 3 ∣ n ! := Nat.dvd_factorial (by decide) hn
  rw [he] at d3
  have dm : 3 ∣ m := (Nat.prime_three.dvd_mul.mp d3).resolve_left fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hk : k ≠ 0 := by
    intro h
    rw [he, h, pow_zero, one_mul] at d2
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr d2)
  have co : Nat.Coprime (2 ^ k) m := hm.coprime_two_left.pow_left k
  let r := Nat.chineseRemainder co 0 (m - 1)
  have hr := Nat.chineseRemainder_lt_mul co 0 (m - 1) (by positivity) hm.pos.ne'
  have left : 2 ^ k ∣ r.val := Nat.modEq_zero_iff_dvd.mp r.property.1
  have right : m ∣ r.val + 1 := by
    have h := r.property.2.add_right 1
    rw [Nat.sub_add_cancel hm.pos] at h
    exact (h.dvd_iff (dvd_refl m)).mpr (dvd_refl m)
  have evenR : 2 ∣ r.val := (dvd_pow_self 2 hk).trans left
  have threeR := dm.trans right
  change r.val < _ at hr
  rw [he] at d2 ⊢
  exact ⟨r.val, by omega, by omega, Nat.mul_dvd_mul left right⟩
