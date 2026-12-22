import OMAStatements.S_mo_391092
import Mathlib

-- Problem: mo-391092
-- Upstream: https://mathoverflow.net/questions/391092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_391092

open Real OMA.S_mo_391092

lemma threshold (T : ℝ) :
    ∃ B : ℝ, exp 1 < B ∧ ∀ D ≥ B, 0 < log D ∧ T < log (log D) := by
  refine ⟨exp (exp (|T| + 1)), exp_lt_exp.mpr ?_, ?_⟩
  · exact one_lt_exp_iff.mpr (by positivity)
  intro D hD
  have h := log_le_log (exp_pos _) hD
  rw [log_exp] at h
  have h' := log_le_log (exp_pos _) h
  rw [log_exp] at h'
  exact ⟨lt_of_lt_of_le (exp_pos _) h, by linarith [le_abs_self T]⟩

lemma grow (c M : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, exp 1 < B ∧ ∀ D ≥ B, M < goldfeldBound c 3 1 D := by
  obtain ⟨B,hB,H⟩ := threshold (2 * (M / c) + 1323)
  refine ⟨B,hB,fun D hD => ?_⟩
  obtain ⟨hp,ht⟩ := H D hD
  let t := log (log D)
  have ht0 : 0 ≤ t := by
    have h1 := log_le_log (exp_pos _) (hB.trans_le hD).le
    rw [log_exp] at h1
    exact log_nonneg h1
  have hs := Real.sq_sqrt (show 0 ≤ 3 * t by positivity)
  have he : M / c < exp (t + -21 * √(3 * t)) := by
    apply lt_of_lt_of_le _ (add_one_le_exp _)
    change 2 * (M / c) + 1323 < t at ht
    nlinarith [sq_nonneg (√(3 * t) - 63)]
  rw [exp_add, show exp t = log D from exp_log hp] at he
  norm_num only [goldfeldBound, pow_one, mul_assoc, Nat.cast_ofNat]
  exact (div_lt_iff₀' hc).mp he

end OMA.Aux_mo_391092

open OMA.Aux_mo_391092 OMA.S_mo_391092 Real

theorem OMA.solution : type_of% @OMA.S_mo_391092.main := by
  have sign : ∀ (p m : ℕ) (χ : ℤ → ℤ),
      (∀ x y : ℤ, χ (x * y) = χ x * χ y) →
      χ (-1) = -1 → (χ m = 1 ∨ χ m = -1) →
      χ (-((p * m * m : ℕ) : ℤ)) = -χ p := by
    intro p m χ hm hn h
    rw [← neg_one_mul, hm, hn, Nat.cast_mul, Nat.cast_mul, hm, hm]
    rcases h with h | h <;> simp [h]
  have bound : ∀ (p h D : ℕ) (a b : ℤ),
      Nat.Prime p → 1 ≤ h → 1 ≤ D →
      a * a + (D : ℤ) * (b * b) = 4 * ((p ^ h : ℕ) : ℤ) →
      ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) →
      b ≠ 0 ∧ D ≤ 4 * p ^ h := by
    intro p h D a b hp hh hD he hn
    have hb : b ≠ 0 := by
      intro hz
      subst b
      rw [mul_zero, mul_zero, add_zero, Nat.cast_pow, ← pow_two] at he
      apply hn
      refine ⟨(Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2) ?_, dvd_zero _⟩
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hb1 : 1 ≤ b * b := by
      have := mul_self_pos.mpr hb
      omega
    refine ⟨hb, ?_⟩
    have hle : (D : ℤ) ≤ 4 * ((p ^ h : ℕ) : ℤ) := by
      nlinarith [mul_le_mul_of_nonneg_left hb1 (Int.natCast_nonneg D), mul_self_nonneg a]
    exact_mod_cast hle
  refine ⟨sign, ?_, ?_, grow, ?_⟩
  · intro p h D a b hp hh hD he hn
    obtain ⟨hb,hle⟩ := bound p h D a b hp hh hD he hn
    refine ⟨hb,hle,fun _ => ?_⟩
    apply (div_le_iff₀ (log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt))).mpr
    rw [← log_pow]
    apply log_le_log (by positivity)
    have : (D : ℝ) ≤ 4 * (p : ℝ) ^ h := by exact_mod_cast hle
    linarith
  · intro c ε hc hε
    obtain ⟨B,hB,H⟩ := threshold ((c / ε)^2)
    refine ⟨B,hB,fun D hD => ?_⟩
    obtain ⟨_,ht⟩ := H D hD
    let t := log (log D)
    change (c / ε)^2 < t at ht
    have ht0 : 0 < t := lt_of_le_of_lt (sq_nonneg _) ht
    have hs : c / ε < √(3 * t) := by
      nlinarith [sq_sqrt (show 0 ≤ 3 * t by positivity), sqrt_nonneg (3 * t)]
    have he : c / ε < exp (21 * √(3 * t)) := by
      linarith [add_one_le_exp (21 * √(3 * t)), sqrt_nonneg (3 * t)]
    norm_num only [goldfeldBound, pow_zero, mul_one, Nat.cast_ofNat, neg_mul, exp_neg, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith [(div_lt_iff₀ hε).mp he])
  · intro p m n c L hp hn hc
    obtain ⟨B,_,H⟩ := grow c n hc
    obtain ⟨k,hk⟩ := exists_nat_gt (max L B)
    refine ⟨max k (4 * p ^ n), ?_⟩
    intro D χ hD hm hneg hm' hp' hg hs
    rcases hp' with h | h
    · obtain ⟨a,b,he,hne⟩ := hs h
      exact le_max_of_le_right (bound p n D a b hp hn hD he hne).2
    · apply le_max_of_le_left
      by_contra! hlt
      have hd := hk.trans (show (k : ℝ) < D by exact_mod_cast hlt)
      rw [sign p m χ hm hneg hm', h, neg_neg] at hg
      exact (H D (le_trans (le_max_right _ _) hd.le)).not_gt
        (hg rfl (le_trans (le_max_left _ _) hd.le))
