import OMAReductions.R_oeis_a302174_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a302174_R1_H2_R1_H3_R1.H3 := by
  intro a b t ha hb ht h
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨x, y, hx, hy, hxy⟩ := extract_gcd a b
  change a = g * x at hx
  change b = g * y at hy
  have hprod : g^2 * (x*y) = (2*t)^2 := by
    calc
      _ = (g*x) * (g*y) := by ring
      _ = _ := by rw [← hx, ← hy, h]
  have hd : g ∣ 2*t := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨x*y, hprod.symm⟩
  obtain ⟨u, hu⟩ := hd
  rw [hu, mul_pow] at hprod
  have hsq := Nat.eq_of_mul_eq_mul_left (pow_pos hg 2) hprod
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow hxy hsq
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (a := y) (b := x) (c := u) (k := 2)
    (by rw [gcd_comm]; exact hxy) (by rw [mul_comm]; exact hsq)
  have hvs : u = v*s := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    rw [mul_pow, ← hv, ← hs, hsq]
  have he : 2 ∣ v := by
    have h2 : 2 ∣ g * s * v := ⟨t, by rw [hu, hvs]; ring⟩
    refine (Nat.prime_two.dvd_mul.mp h2).resolve_left ?_
    intro hd'
    apply hb.not_two_dvd_nat
    rw [hy, hs, pow_two, ← mul_assoc]
    exact dvd_mul_of_dvd_left hd' _
  obtain ⟨r, hr⟩ := he
  have hrt : t = g * r * s := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hu, hvs, hr]
    ring
  refine ⟨r, s, ?_, ?_, ?_, hy.trans (by rw [hs]), ?_, hrt⟩
  · by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hrt
    omega
  · by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hrt
    omega
  · change a = 4 * g * r^2
    exact hx.trans (by rw [hv, hr]; ring)
  · have hcop : x.Coprime y := Nat.isUnit_iff.mp hxy
    apply Nat.Coprime.of_dvd _ _ hcop
    · rw [hv, hr, pow_two]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [hs, pow_two]
      exact dvd_mul_right _ _
