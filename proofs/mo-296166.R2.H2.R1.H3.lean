import OMAReductions.R_mo_296166_R2_H2_R1

/-!
Proof of `mo-296166.R2.H2.R1.H3`:
Vacuously true since no even composite integer is a base-2 strong probable prime.
-/

theorem OMA.solution : OMA.R_mo_296166_R2_H2_R1.H3 := by
  intro m heven hspp hnotp
  rcases hspp with rfl | ⟨hmpos, d, s, hodd, _hms, hmod⟩
  · exact absurd Nat.prime_two hnotp
  · exfalso
    have h2m : 2 ∣ m := even_iff_two_dvd.1 heven
    have h1lt : 1 < m := by obtain ⟨k, rfl⟩ := h2m; omega
    have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hodd; omega
    rcases hmod with h1 | ⟨r, _, h2⟩
    · have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      have h1mod : 2 ^ d % m = 1 := by
        have : 2 ^ d % m = 1 % m := h1
        rwa [Nat.mod_eq_of_lt h1lt] at this
      have h2rem : 2 ∣ 2 ^ d % m := (Nat.dvd_mod_iff h2m).2 h2d
      rw [h1mod] at h2rem
      omega
    · have h2z : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h2m
      have hpos : d * 2 ^ r ≠ 0 := by positivity
      have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ (d * 2 ^ r) := dvd_pow_self (2 : ℤ) hpos
      have hdvd_sub : (m : ℤ) ∣ (2 : ℤ) ^ (d * 2 ^ r) - (-1 : ℤ) := h2.symm.dvd
      have h2sub : (2 : ℤ) ∣ (2 : ℤ) ^ (d * 2 ^ r) - (-1 : ℤ) := dvd_trans h2z hdvd_sub
      have h2one : (2 : ℤ) ∣ (1 : ℤ) := by
        have := dvd_sub h2sub h2pow
        simpa using this
      omega
