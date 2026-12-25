import OMAStatements.S_mo_271623
import Mathlib

private lemma mult_indep_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (k l : ℤ) (heq : (p : ℚ) ^ k * (q : ℚ) ^ l = 1) : k = 0 ∧ l = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hcop : ∀ m n : ℕ, p ^ m = q ^ n → m = 0 ∧ n = 0 := by
    intro m n h
    have hm : m = 0 := by
      by_contra hm0
      have hd : p ∣ q ^ n := ⟨p ^ (m - 1), by rw [← h]; cases m with | zero => omega | succ m' => simp [pow_succ']⟩
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
    have hn : n = 0 := by
      rw [hm, pow_zero] at h
      by_contra hn0
      have : 1 < q ^ n := one_lt_pow₀ hq.one_lt hn0
      omega
    exact ⟨hm, hn⟩
  by_cases hk : 0 ≤ k <;> by_cases hl : 0 ≤ l
  · lift k to ℕ using hk
    lift l to ℕ using hl
    have hnat : p ^ k * q ^ l = 1 := by exact_mod_cast heq
    have hk0 : p ^ k = 1 := Nat.eq_one_of_dvd_one ⟨q ^ l, hnat.symm⟩
    have hl0 : q ^ l = 1 := Nat.eq_one_of_dvd_one ⟨p ^ k, by rw [mul_comm]; exact hnat.symm⟩
    exact ⟨by exact_mod_cast (hcop k 0 (by simpa using hk0)).1,
           by exact_mod_cast (hcop 0 l (by simpa using hl0.symm)).2⟩
  · push Not at hl
    lift k to ℕ using hk
    obtain ⟨l', hl'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -l by omega)
    have hQ : (p : ℚ) ^ k = (q : ℚ) ^ l' := by
      have : (q : ℚ) ^ l = ((q : ℚ) ^ l')⁻¹ := by
        rw [show l = -(l' : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [this, zpow_natCast] at heq
      have hql : (q : ℚ) ^ l' ≠ 0 := pow_ne_zero l' hq0
      field_simp [hql] at heq; exact heq
    have ⟨hk0, hl0⟩ := hcop k l' (by exact_mod_cast hQ)
    omega
  · push Not at hk
    lift l to ℕ using hl
    obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hQ : (p : ℚ) ^ k' = (q : ℚ) ^ l := by
      have : (p : ℚ) ^ k = ((p : ℚ) ^ k')⁻¹ := by
        rw [show k = -(k' : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [this, zpow_natCast] at heq
      have hpk : (p : ℚ) ^ k' ≠ 0 := pow_ne_zero k' hp0
      field_simp [hpk] at heq; exact heq.symm
    have ⟨hk0, hl0⟩ := hcop k' l (by exact_mod_cast hQ)
    omega
  · push Not at hk hl
    obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    obtain ⟨l', hl'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -l by omega)
    have hQ : (p : ℚ) ^ k' * (q : ℚ) ^ l' = 1 := by
      have h1 : (p : ℚ) ^ k = ((p : ℚ) ^ k')⁻¹ := by
        rw [show k = -(k' : ℤ) by omega, zpow_neg, zpow_natCast]
      have h2 : (q : ℚ) ^ l = ((q : ℚ) ^ l')⁻¹ := by
        rw [show l = -(l' : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [h1, h2, ← mul_inv, inv_eq_one] at heq; exact heq
    have hnat : p ^ k' * q ^ l' = 1 := by exact_mod_cast hQ
    have hk0 : p ^ k' = 1 := Nat.eq_one_of_dvd_one ⟨q ^ l', hnat.symm⟩
    have hl0 : q ^ l' = 1 := Nat.eq_one_of_dvd_one ⟨p ^ k', by rw [mul_comm]; exact hnat.symm⟩
    have := (hcop k' 0 (by simpa using hk0)).1
    have := (hcop 0 l' (by simpa using hl0.symm)).2
    omega

theorem OMA.solution : type_of% @OMA.S_mo_271623.main := by
  refine ⟨mult_indep_primes, ?_, ?_, ?_⟩
  · intro p q hp hq hne
    rintro ⟨r, hr⟩
    have hlq : Real.log (q : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'
    have hlog : Real.log (p : ℝ) = (r : ℝ) * Real.log (q : ℝ) := by
      rw [hr, div_mul_cancel₀ _ hlq]
    have hmul : (r.den : ℝ) * Real.log (p : ℝ) = (r.num : ℝ) * Real.log (q : ℝ) := by
      rw [hlog, ← mul_assoc]
      congr 1
      have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
      have := Rat.cast_def (K := ℝ) r
      rw [this, mul_div_cancel₀ _ hden]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hexp : ((p : ℝ) ^ (r.den : ℤ)) * ((q : ℝ) ^ (-r.num)) = 1 := by
      have hpos : 0 < ((p : ℝ) ^ (r.den : ℤ)) * ((q : ℝ) ^ (-r.num)) :=
        mul_pos (zpow_pos hp0 _) (zpow_pos hq0 _)
      rw [← Real.exp_log hpos, Real.log_mul (zpow_ne_zero _ hp0.ne') (zpow_ne_zero _ hq0.ne'),
        Real.log_zpow, Real.log_zpow]
      have : ((r.den : ℤ) : ℝ) * Real.log (p : ℝ) + ((-r.num : ℤ) : ℝ) * Real.log (q : ℝ) = 0 := by
        push_cast; linarith
      rw [this, Real.exp_zero]
    have hqR : (((p : ℚ) ^ (r.den : ℤ) * (q : ℚ) ^ (-r.num)) : ℝ) = 1 := by
      push_cast; exact hexp
    have hqeq : (p : ℚ) ^ (r.den : ℤ) * (q : ℚ) ^ (-r.num) = 1 := by exact_mod_cast hqR
    have ⟨hd0, _⟩ := mult_indep_primes p q hp hq hne (r.den : ℤ) (-r.num) hqeq
    exact r.den_pos.ne' (by exact_mod_cast hd0)
  · intro a b c ha hb hc k l
    rw [Real.log_div (mul_pos (zpow_pos ha k) (zpow_pos hb l)).ne' hc.ne',
      Real.log_mul (zpow_ne_zero k ha.ne') (zpow_ne_zero l hb.ne'),
      Real.log_zpow, Real.log_zpow]
  · intro p hp _ u v
    have hd := Subgroup.card_subgroup_dvd_card (Subgroup.closure ({u, v} : Set (ZMod p)ˣ))
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    rwa [hcard] at hd
