import OMAReductions.R_mo_418864_R1

theorem OMA.solution : OMA.R_mo_418864_R1.H2 := by
  intro a b p s hp hp2 hs hpa _hpb h1 h2 hk m
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd1 : (p : ℤ) ^ s ∣ a ^ (p - 1) - 1 := h1.symm.dvd
  have hndvd1 : ¬ (p : ℤ) ^ (s + 1) ∣ a ^ (p - 1) - 1 := fun h => h2 (Int.modEq_of_dvd h).symm
  have hxdvd : (p : ℤ) ∣ a ^ (p - 1) - 1 := dvd_trans (dvd_pow_self (p : ℤ) hs.ne') hdvd1
  have hxnd : ¬ (p : ℤ) ∣ a ^ (p - 1) := fun h => hpa (hpZ.dvd_of_dvd_pow h)
  have hmult : emultiplicity (p : ℤ) (a ^ (p - 1) - 1) = (s : ℕ∞) :=
    emultiplicity_eq_coe.mpr ⟨hdvd1, hndvd1⟩
  have key : ∀ n : ℕ, ∃ w : ℤ,
      a ^ ((p - 1) * p ^ n) = 1 + (p : ℤ) ^ (s + n) * w ∧ ¬ (p : ℤ) ∣ w := by
    intro n
    have hL := emultiplicity_pow_prime_pow_sub_pow_prime_pow hpZ hodd hxdvd hxnd n
    rw [hmult, one_pow, ← Nat.cast_add] at hL
    obtain ⟨⟨w, hw⟩, hnot⟩ := emultiplicity_eq_coe.mp hL
    refine ⟨w, ?_, ?_⟩
    · rw [pow_mul a (p - 1) (p ^ n)]
      linear_combination hw
    · rintro ⟨c, rfl⟩
      exact hnot ⟨c, by linear_combination hw⟩
  have lin : ∀ e : ℕ, 1 ≤ e → ∀ (w : ℤ) (j : ℕ), ∃ z : ℤ,
      (1 + (p : ℤ) ^ e * w) ^ j = 1 + (j : ℤ) * (p : ℤ) ^ e * w + (p : ℤ) ^ (e + 1) * z := by
    intro e he w j
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z + (j : ℤ) * (p : ℤ) ^ f * w ^ 2 + (p : ℤ) ^ (f + 1) * z * w, ?_⟩
      rw [pow_succ (1 + (p : ℤ) ^ (f + 1) * w) j, hz]
      push_cast
      ring
  have lift : ∀ n : ℕ, ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ (s + n)] := by
    intro n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      obtain ⟨k, hk'⟩ := ih
      obtain ⟨w, hw, hw2⟩ := key n
      obtain ⟨t, ht⟩ := hk'.dvd
      have hwa : ((w * a ^ k : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        rcases hpZ.dvd_or_dvd h0 with h3 | h3
        · exact hw2 h3
        · exact hpa (hpZ.dvd_of_dvd_pow h3)
      obtain ⟨j, q, hq⟩ : ∃ j : ℕ, (p : ℤ) ∣ (j : ℤ) * (w * a ^ k) - t := by
        refine ⟨((t : ZMod p) * ((w * a ^ k : ℤ) : ZMod p)⁻¹).val, ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hwa, sub_self]
      obtain ⟨z, hz⟩ := lin (s + n) (by omega) w j
      refine ⟨k + (p - 1) * p ^ n * j, Int.modEq_of_dvd ⟨-(q + z * a ^ k), ?_⟩⟩
      rw [pow_add a k ((p - 1) * p ^ n * j), pow_mul a ((p - 1) * p ^ n) j, hw, hz]
      linear_combination ht - (p : ℤ) ^ (s + n) * hq
  obtain ⟨k, hk2⟩ := lift m
  exact ⟨k, Int.ModEq.of_dvd (pow_dvd_pow (p : ℤ) (by omega)) hk2⟩
