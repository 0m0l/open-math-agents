import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
import Mathlib

/-! For an odd prime p, write (2p-1)(2p+1) = e^2 s with s squarefree. Then n = 2ps is
squarefree (s is odd and prime to p), s is 3 mod 8 (odd squares are 1 mod 8), so n is
6p mod 8, and the right triangle (x^2-1, 2x, x^2+1) with x = 2p, scaled by 1/e, has area n. -/

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H2 := by
  intro p hp hodd
  have hp1 : 1 ≤ p := hp.one_lt.le
  set M : ℕ := (2*p-1)*(2*p+1) with hM
  have hMpos : 0 < M := Nat.mul_pos (by omega) (by omega)
  obtain ⟨s, e, hs0, he0, hes, hsq⟩ := Nat.sq_mul_squarefree_of_pos hMpos
  -- M = 4p^2 - 1 as an integer identity
  have hMeq : M + 1 = 4*p^2 := by
    rw [hM]; zify [show 1 ≤ 2*p by omega]; ring
  -- M is odd and M % 8 = 3
  obtain ⟨k, hk⟩ := hodd
  have hM8 : M % 8 = 3 := by
    have : M + 1 = 16*(k*k+k) + 4 := by rw [hMeq, hk]; ring
    omega
  -- s % 8 = 3
  have hs8 : s % 8 = 3 := by
    have h1 : (e^2*s) % 8 = 3 := by rw [hes]; exact hM8
    rw [Nat.mul_mod, Nat.pow_mod] at h1
    have he8 := Nat.mod_lt e (show 0 < 8 by norm_num)
    have hs8' := Nat.mod_lt s (show 0 < 8 by norm_num)
    interval_cases (e % 8) <;> interval_cases (s % 8) <;> simp_all
  -- p does not divide s
  have hps : ¬ p ∣ s := by
    intro hdvd
    have h1 : p ∣ M := by rw [← hes]; exact Dvd.dvd.mul_left hdvd _
    have h2 : p ∣ M + 1 := by rw [hMeq]; exact Dvd.dvd.mul_left (dvd_pow_self p two_ne_zero) _
    have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  refine ⟨2*p*s, e, by positivity, he0, ?_, ?_, ?_, ?_, ?_⟩
  · calc e^2*(2*p*s) = 2*p*(e^2*s) := by ring
      _ = 2*p*(2*p-1)*(2*p+1) := by rw [hes, hM]; ring
  · rw [Nat.squarefree_mul_iff]
    have hp2 : Nat.Coprime 2 p := by
      rw [Nat.coprime_primes Nat.prime_two hp]; omega
    refine ⟨?_, ?_, hsq⟩
    · apply Nat.Coprime.mul_left
      · rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      · rw [Nat.Prime.coprime_iff_not_dvd hp]; exact hps
    · rw [Nat.squarefree_mul_iff]
      exact ⟨hp2, Nat.prime_two.squarefree, hp.squarefree⟩
  · exact Dvd.dvd.mul_right (Dvd.intro_left 2 rfl) s
  · rw [Nat.mul_mod, hs8]
    rw [hk]; omega
  · -- triangle (x^2-1, 2x, x^2+1) with x = 2p, scaled by 1/e
    have heq : (e:ℚ)^2*((2*p*s : ℕ):ℚ) = 2*p*((2*p:ℚ)^2-1) := by
      have h := congrArg (fun t : ℕ => (t:ℚ)) hes
      simp only [Nat.cast_mul, Nat.cast_pow] at h
      have hM' : (M:ℚ) = (2*p:ℚ)^2 - 1 := by
        have := congrArg (fun t : ℕ => (t:ℚ)) hMeq
        push_cast at this; linarith
      push_cast
      rw [← hM', ← h]; ring
    have he' : (e:ℚ) ≠ 0 := by exact_mod_cast he0.ne'
    refine ⟨((2*p:ℚ)^2-1)/e, 2*(2*p:ℚ)/e, ((2*p:ℚ)^2+1)/e, ?_, ?_⟩
    · field_simp; ring
    · field_simp
      linear_combination heq
