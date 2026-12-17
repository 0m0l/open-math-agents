import OMAReductions.R_oeis_a275169_R1_H2_R1

-- Thue's argument (Dirichlet approximation) plus -2 a square mod p for p = 1, 3 mod 8.

namespace OMA.F1A275169

/-- Thue's argument via Dirichlet approximation: a prime with `-2` a square mod `p`
is of the form `2 y^2 + z^2`. -/
theorem rep_of_dvd (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : (p : ℤ) ∣ a ^ 2 + 2) :
    ∃ y z : ℕ, p = 2 * y ^ 2 + z ^ 2 := by
  set n := Nat.sqrt p with hn
  have hn0 : 0 < n := Nat.sqrt_pos.mpr hp.pos
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ((a : ℝ) / p) hn0
  set x : ℤ := k * a - j * p with hxdef
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- |x| * (n + 1) ≤ p
  have hxR : |(x : ℝ)| * ((n : ℝ) + 1) ≤ p := by
    have e : (k : ℝ) * ((a : ℝ) / p) - j = (x : ℝ) / p := by
      rw [hxdef]; push_cast; field_simp
    rw [e, abs_div, abs_of_pos hpR, div_le_div_iff₀ hpR (by positivity)] at hjk
    linarith
  have hxZ : |x| * ((n : ℤ) + 1) ≤ p := by
    have : ((|x| * ((n : ℤ) + 1) : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by push_cast; exact hxR
    exact_mod_cast this
  have hsq : (p : ℤ) < ((n : ℤ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' p
    rw [← hn] at this
    exact_mod_cast this
  -- x^2 < p
  have hx2 : x ^ 2 < p := by
    set A := |x|
    set N : ℤ := (n : ℤ) + 1
    have hA : 0 ≤ A := abs_nonneg x
    have hN : 0 < N := by positivity
    have hAx : A ^ 2 = x ^ 2 := sq_abs x
    have h3 : (A * N) ^ 2 ≤ (p : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) hxZ 2
    by_contra hcon
    push Not at hcon
    have h4 : (p : ℤ) * N ^ 2 ≤ A ^ 2 * N ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hAx]; exact hcon) (by positivity)
    have h5 : (p : ℤ) * N ^ 2 ≤ p * p := by nlinarith
    have h6 : N ^ 2 ≤ p := le_of_mul_le_mul_left h5 hp0
    linarith
  -- k^2 < p
  have hk2 : k ^ 2 < p := by
    have hns : ∀ t : ℕ, t * t ≠ p := by
      intro t ht
      rcases Nat.prime_mul_iff.mp (ht ▸ hp) with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        exact Nat.not_prime_one h1
    obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, (Int.toNat_of_nonneg hk0.le).symm⟩
    have hkn' : kn ≤ n := by exact_mod_cast hkn
    have h1 : kn * kn ≤ n * n := Nat.mul_le_mul hkn' hkn'
    have h2 : n * n ≤ p := Nat.sqrt_le p
    have h3 : kn * kn < p := lt_of_le_of_ne (h1.trans h2) (hns kn)
    have : ((kn * kn : ℕ) : ℤ) < p := by exact_mod_cast h3
    push_cast at this
    nlinarith
  have hdiv : (p : ℤ) ∣ x ^ 2 + 2 * k ^ 2 := by
    have e : x ^ 2 + 2 * k ^ 2 = k ^ 2 * (a ^ 2 + 2) + p * (j ^ 2 * p - 2 * j * k * a) := by
      rw [hxdef]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := hdiv
  have hkpos : 0 < k ^ 2 := pow_pos hk0 2
  have hxnn : 0 ≤ x ^ 2 := sq_nonneg x
  have hm0 : 0 < m := by
    by_contra h
    push Not at h
    have : (p : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le h
    linarith
  have hm3 : m < 3 := by
    by_contra h
    push Not at h
    have : (p : ℤ) * 3 ≤ p * m := mul_le_mul_of_nonneg_left h hp0.le
    linarith
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · refine ⟨k.natAbs, x.natAbs, ?_⟩
    have : ((2 * k.natAbs ^ 2 + x.natAbs ^ 2 : ℕ) : ℤ) = p := by
      push_cast [sq_abs]; linarith
    exact_mod_cast this.symm
  · have hxe : Even x := by
      have h2 : (2 : ℤ) ∣ x ^ 2 := ⟨p - k ^ 2, by linarith⟩
      exact (Int.even_pow.mp (even_iff_two_dvd.mpr h2)).1
    obtain ⟨w, hw⟩ := hxe
    refine ⟨w.natAbs, k.natAbs, ?_⟩
    have hw2 : x ^ 2 = 4 * w ^ 2 := by rw [hw]; ring
    have : ((2 * w.natAbs ^ 2 + k.natAbs ^ 2 : ℕ) : ℤ) = p := by
      push_cast [sq_abs]; linarith
    exact_mod_cast this.symm

theorem H1_holds : OMA.R_oeis_a275169_R1_H2_R1.H1 := by
  intro p hp hmod
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hmod
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hmod
  refine rep_of_dvd p hp (r.val : ℤ) ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination -hr

end OMA.F1A275169

theorem OMA.solution : OMA.R_oeis_a275169_R1_H2_R1.H1 := OMA.F1A275169.H1_holds
