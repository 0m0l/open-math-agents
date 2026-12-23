import OMAReductions.R_mo_161095_R2_H1_R1

-- Step mo-161095.R2.H1.R1.H1: hypothesis H1 of reduction mo-161095.R2.H1.R1
-- If n^2 divides (a+n)(b+n) with a, b coprime, the coprime divisors y | a+n, z | b+n
-- with y*z = n^2 are squares d^2, e^2; d, e > 1 since a+n, b+n < n^2.

theorem OMA.solution : OMA.R_mo_161095_R2_H1_R1.H1 := by
  intro a b n L hn hab ha hb hL
  have hdvd : n^2 ∣ (a+n)*(b+n) := ⟨L, by rw [hL]; ring⟩
  obtain ⟨y, z, hy, hz, hyz⟩ := dvd_mul.mp hdvd
  have hcop : Nat.Coprime y z := by
    apply Nat.coprime_of_dvd
    intro p hp hpy hpz
    have hpn2 : p ∣ n^2 := hyz ▸ dvd_mul_of_dvd_left hpy z
    have hpn : p ∣ n := hp.dvd_of_dvd_pow hpn2
    have hpa : p ∣ a := (Nat.dvd_add_left hpn).mp (hpy.trans hy)
    have hpb : p ∣ b := (Nat.dvd_add_left hpn).mp (hpz.trans hz)
    have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hab] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) hyz.symm
  obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
    (by rw [mul_comm]; exact hyz.symm)
  subst hd he
  have hden : d * e = n := by
    have h2 : (d*e)^2 = n^2 := by rw [mul_pow]; exact hyz.symm
    exact Nat.pow_left_injective (by norm_num) h2
  have hcde : Nat.Coprime d e := by
    have := hcop
    rw [Nat.coprime_pow_left_iff (by norm_num), Nat.coprime_pow_right_iff (by norm_num)] at this
    exact this
  have hd0 : d ≠ 0 := by rintro rfl; simp at hden; omega
  have he0 : e ≠ 0 := by rintro rfl; simp at hden; omega
  have hd1 : d ≠ 1 := by
    rintro rfl
    have hen : e = n := by simpa using hden
    subst hen
    have := Nat.le_of_dvd (by omega) hz
    omega
  have he1 : e ≠ 1 := by
    rintro rfl
    have hdn : d = n := by simpa using hden
    subst hdn
    have := Nat.le_of_dvd (by omega) hy
    omega
  obtain ⟨U, hU⟩ := hy
  obtain ⟨V, hV⟩ := hz
  refine ⟨d, e, U, V, by omega, by omega, hcde, hden, ?_, hU, hV⟩
  have hpos : 0 < (d*e)^2 := by positivity
  rw [hU, hV, ← hden] at hL
  have : (d*e)^2 * (U*V) = (d*e)^2 * L := by rw [mul_comm _ L, ← hL]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos this
