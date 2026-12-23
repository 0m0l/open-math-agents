-- Credit: @GusEllerm
import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R4

/-!
# Rational exponent case for `Mathoverflow17560.mathoverflow_17560.R4.H1`

If `x > 0` is rational and `2 ^ x` is a natural number, then `x` is a natural number.
-/

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R4.H1 := by
  intro x hx ⟨q, hqx⟩ ⟨m, hm⟩ _
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (hqx.symm ▸ hx)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hb_pos : 0 < b := q.pos
  have hcop : Nat.Coprime a b := by
    have h1 := q.reduced
    have h2 : q.num.natAbs = a := by omega
    rwa [h2] at h1
  have hx_eq : x = (a : ℝ) / (b : ℝ) := by
    rw [← hqx, Rat.cast_def, ← ha_cast]
    simp [b]
  have hxb : x * (b : ℝ) = (a : ℝ) := by
    rw [hx_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne')]
  have hpow_r : ((m : ℝ) ^ b) = ((2 : ℝ) ^ a) := by
    calc (m : ℝ) ^ b = ((2 : ℝ) ^ x) ^ b := by rw [hm]
      _ = (2 : ℝ) ^ (x * (b : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ x) b, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (a : ℝ) := by rw [hxb]
      _ = (2 : ℝ) ^ a := Real.rpow_natCast 2 a
  have hpow_n : m ^ b = 2 ^ a := by exact_mod_cast hpow_r
  have hm_dvd : m ∣ 2 ^ a := by
    rw [← hpow_n]
    exact dvd_pow_self m hb_pos.ne'
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd
  have hkb : k * b = a := by
    rw [← pow_mul] at hpow_n
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow_n
  have hbdvd : b ∣ a := ⟨k, by linarith⟩
  have hb1 : b = 1 := Nat.eq_one_of_dvd_coprimes hcop hbdvd dvd_rfl
  refine ⟨a, ?_⟩
  rw [hx_eq, hb1]
  simp
