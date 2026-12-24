import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1

-- Step EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R1.H2.R1.H1: hypothesis H1 of reduction EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R1.H2.R1
-- Credit: @minimumnz

/-! The terms off the multiples of p have p-adic norm one before
scaling by p. The final term of every full block cancels exactly.
This parent implication holds at every prime. -/
namespace HarmonicParent

lemma small_num {p : ℕ} [fp : Fact p.Prime] (x : ℚ) :
    padicNorm p x < 1 ↔ (p:ℤ) ∣ x.num := by
  have e : (x.num:ℚ) = x*x.den := by
    exact (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp x.num_div_den
  constructor
  · intro h
    rw [← padicNorm.int_lt_one_iff,e,padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt h
  · intro h
    have hd : ¬ p ∣ x.den := by
      intro hd
      have hn : p ∣ x.num.natAbs := by
        exact_mod_cast (Int.natAbs_dvd_natAbs.mpr h)
      have h1 := Nat.dvd_gcd hn hd
      rw [x.reduced.gcd_eq_one] at h1
      exact fp.out.not_dvd_one h1
    rw [← padicNorm.int_lt_one_iff,e,padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr hd,mul_one] at h
    exact h

lemma block {p : ℕ} [fp : Fact p.Prime] (n r : ℕ) (hr : r < p) :
    padicNorm p ((p:ℚ)*harmonic (p*n+r)-harmonic n) < 1 := by
  have tail_step (m : ℕ) (base : padicNorm p ((p:ℚ)*harmonic (p*m)-harmonic m) < 1)
      (s : ℕ) (hs : s < p) :
      padicNorm p ((p:ℚ)*harmonic (p*m+s)-harmonic m) < 1 := by
    induction s with
    | zero => simpa using base
    | succ s ih =>
      have nd : ¬ p ∣ p*m+s+1 := by
        rw [add_assoc,Nat.dvd_add_right (dvd_mul_right p m)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hs
      have h : padicNorm p ((p:ℚ)/((p*m+s+1:ℕ):ℚ)) < 1 := by
        rw [padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr nd,div_one]
        exact padicNorm.padicNorm_p_lt_one fp.out.one_lt
      rw [← Nat.add_assoc,harmonic_succ,mul_add,add_sub_right_comm,← div_eq_mul_inv]
      exact padicNorm.nonarchimedean.trans_lt (max_lt (ih (by omega)) h)
  suffices h : padicNorm p ((p:ℚ)*harmonic (p*n)-harmonic n) < 1 from tail_step n h r hr
  clear hr r
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := fp.out.pos
    have h := tail_step n ih (p-1) (by omega)
    have he : p*n.succ = p*n+(p-1)+1 := by rw [Nat.mul_succ];omega
    rw [he,harmonic_succ,harmonic_succ n,mul_add]
    have heq : (p:ℚ)*(((p*n.succ:ℕ):ℚ))⁻¹ = ((n.succ:ℕ):ℚ)⁻¹ := by
      rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [← he,heq,add_sub_add_right_eq_sub]
    exact h

end HarmonicParent
open HarmonicParent
theorem OMA.solution : OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1.H1 := by
  intro p hp _ n hn r hr h
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨hn,(small_num (p:=p) _).mp ?_⟩
  have hh := (small_num (p:=p) (harmonic (p*n+r))).mpr h.2
  have h1 : padicNorm p ((p:ℚ)*harmonic (p*n+r)) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat p)).trans_lt hh
  have hs := padicNorm.sub.trans_lt (max_lt h1 (block n r hr))
  rwa [sub_sub_cancel] at hs
