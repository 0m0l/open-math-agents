import OMAStatements.S_mo_358480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358480.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p m n k₁ k₂ hp h1 h12 hd
    unfold OMA.S_mo_358480.sigmaP
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    refine Finset.sum_congr rfl fun d hd' => ?_
    rw [Finset.mem_filter] at hd'
    have hc : Nat.Coprime d (p ^ (m+1)) :=
      Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 hd'.2).symm)
    have he := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime_pow_succ hp, mul_comm] at he
    rw [← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    obtain ⟨t, ht⟩ := hd
    have : k₂ - 1 = (k₁ - 1) + (p - 1) * p ^ m * t := by omega
    rw [this, pow_add (d : ZMod (p^(m+1))), pow_mul (d : ZMod (p^(m+1))) ((p-1) * p^m), he, one_pow, mul_one]
  · intro p _ k m
    have hp : p.Prime := Fact.out
    have h : (((k + ((p : ℤ) - 1) * (p : ℤ) ^ m) - k : ℤ)) = ((p : ℤ) - 1) * (p : ℤ) ^ m := by ring
    rw [h]
    exact (padicNorm.dvd_iff_norm_le (p := p) (n := m) (z := ((p : ℤ) - 1) * (p : ℤ) ^ m)).1
      (by push_cast; exact dvd_mul_left _ _)
  · intro a b hab
    have h : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.2 hab)
    have h' : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast h
    refine ⟨h', ?_⟩
    have e : (a : ℂ) - (b : ℂ) = (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact h'
  · intro p r n hp hn
    unfold OMA.S_mo_358480.sigmaP
    constructor
    · intro h
      rw [Finset.filter_true_of_mem]
      intro d hd hpd
      exact h (hpd.trans (Nat.dvd_of_mem_divisors hd))
    · intro h
      rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => ¬ p ∣ d)]
      congr 1
      rw [Finset.mul_sum]
      have himg : n.divisors.filter (fun d => ¬ ¬ p ∣ d) = (n/p).divisors.image (fun d => p * d) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors, not_not]
        have hnp : p * (n / p) = n := Nat.mul_div_cancel' h
        constructor
        · rintro ⟨⟨hd, _⟩, ⟨e, rfl⟩⟩
          refine ⟨e, ⟨?_, ?_⟩, rfl⟩
          · exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [hnp])
          · intro h0; rw [h0, mul_zero] at hnp; omega
        · rintro ⟨e, ⟨he, _⟩, rfl⟩
          refine ⟨⟨?_, by omega⟩, dvd_mul_right _ _⟩
          have := Nat.mul_dvd_mul_left p he
          rwa [hnp] at this
      rw [himg, Finset.sum_image]
      · exact Finset.sum_congr rfl fun d _ => mul_pow _ _ _
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hp.pos hab
