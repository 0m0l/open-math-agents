import OMAStatements.S_mo_358480
import Mathlib

open OMA.S_mo_358480

private lemma modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (M : ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem OMA.solution : type_of% @OMA.S_mo_358480.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p m n k₁ k₂ hp hk1 hk12 hdvd
    dsimp only [sigmaP]
    refine modEq_sum _ _ _ (p ^ (m + 1)) fun d hd ↦ ?_
    have hndvd : ¬ p ∣ d := (Finset.mem_filter.mp hd).2
    have hcop_p : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hcop : Nat.Coprime d (p ^ (m + 1)) := hcop_p.pow_right (m + 1)
    have htot : Nat.totient (p ^ (m + 1)) = (p - 1) * p ^ m := by
      rw [Nat.totient_prime_pow hp (by omega : 0 < m + 1)]
      simp [mul_comm]
    obtain ⟨t, ht⟩ := hdvd
    have hpow_eq : k₂ - 1 = (k₁ - 1) + ((p - 1) * p ^ m) * t := by omega
    rw [hpow_eq, pow_add d, pow_mul d, ← htot]
    have heul : d ^ Nat.totient (p ^ (m + 1)) ≡ 1 [MOD p ^ (m + 1)] :=
      Nat.ModEq.pow_totient hcop
    have hpow_t : (d ^ Nat.totient (p ^ (m + 1))) ^ t ≡ 1 [MOD p ^ (m + 1)] := by
      simpa using heul.pow t
    simpa using Nat.ModEq.mul_left (d ^ (k₁ - 1)) hpow_t.symm
  · intro p hp k m
    have hsimp : ((k + ((p : ℤ) - 1) * (p : ℤ) ^ m) - k : ℤ) = ((p : ℤ) - 1) * (p : ℤ) ^ m := by ring
    rw [hsimp]
    push_cast
    have hppow : ∀ (q : ℚ) (r : ℕ), padicNorm p (q ^ r) = (padicNorm p q) ^ r := fun q r ↦ by
      induction r with
      | zero => simp [padicNorm.one]
      | succ j ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]
    rw [padicNorm.mul, hppow]
    have hp_eq : padicNorm p (p : ℚ) = (p : ℚ)⁻¹ := padicNorm.padicNorm_p_of_prime
    have hp1 : padicNorm p ((p : ℚ) - 1) ≤ 1 := by
      have : ((p : ℚ) - 1) = (((p : ℤ) - 1 : ℤ) : ℚ) := by push_cast; rfl
      rw [this]
      exact padicNorm.of_int _
    have hpm_nn : (0 : ℚ) ≤ (p : ℚ) ^ (-(m : ℤ)) := by positivity
    calc padicNorm p ((p : ℚ) - 1) * (padicNorm p (p : ℚ)) ^ m
        = padicNorm p ((p : ℚ) - 1) * (p : ℚ) ^ (-(m : ℤ)) := by
            rw [hp_eq, inv_pow, zpow_neg, zpow_natCast]
      _ ≤ 1 * (p : ℚ) ^ (-(m : ℤ)) := mul_le_mul_of_nonneg_right hp1 hpm_nn
      _ = (p : ℚ) ^ (-(m : ℤ)) := one_mul _
  · intro k₁ k₂ hne
    have h1 : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have hR : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by exact_mod_cast h1
    have hC : (1 : ℝ) ≤ ‖(k₁ : ℂ) - (k₂ : ℂ)‖ := by
      rw [show (k₁ : ℂ) - (k₂ : ℂ) = ((k₁ - k₂ : ℤ) : ℂ) by push_cast; rfl,
        Complex.norm_intCast]
      exact_mod_cast h1
    exact ⟨hR, hC⟩
  · intro p r n hp hn
    constructor
    · intro hndvd
      dsimp only [sigmaP]
      congr 1
      ext d
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hd hpd
      exact hndvd (dvd_trans hpd (Nat.dvd_of_mem_divisors hd))
    · intro hpd
      have hsplit : ∑ d ∈ n.divisors, d ^ r =
          sigmaP p r n + ∑ d ∈ n.divisors.filter (fun d ↦ p ∣ d), d ^ r := by
        dsimp only [sigmaP]
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ p ∣ d) (fun d ↦ d ^ r)).symm
      rw [hsplit]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ ↦ d / p) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hdn, hdp⟩ := Finset.mem_filter.mp hd
        refine Nat.mem_divisors.mpr ⟨?_, by
          intro h0
          have : p * (n / p) = n := Nat.mul_div_cancel' hpd
          rw [h0, mul_zero] at this; omega⟩
        obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hdn
        obtain ⟨t, rfl⟩ := hdp
        refine ⟨k, ?_⟩
        have hnp : p * (n / p) = n := Nat.mul_div_cancel' hpd
        have : p * (t * k) = p * (n / p) := by linarith
        have htk : t * k = n / p := mul_left_cancel₀ hp.ne_zero this
        rw [Nat.mul_div_cancel_left t hp.pos]; exact htk.symm
      · intro d1 hd1 d2 hd2 heq
        have h1 : p * (d1 / p) = d1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd1).2
        have h2 : p * (d2 / p) = d2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd2).2
        rw [← h1, ← h2, heq]
      · intro e he
        refine ⟨p * e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, dvd_mul_right p e⟩,
          Nat.mul_div_cancel_left e hp.pos⟩
        have hed : e ∣ n / p := Nat.dvd_of_mem_divisors he
        have hnp : p * (n / p) = n := Nat.mul_div_cancel' hpd
        exact hnp ▸ mul_dvd_mul_left p hed
      · intro d hd
        have hmul : p * (d / p) = d := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
        rw [← mul_pow, hmul]
