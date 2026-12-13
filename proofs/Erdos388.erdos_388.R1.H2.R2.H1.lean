import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2
import Mathlib.Data.Nat.Choose.Factorization

/-! Erdős problem 388. Use the binomial identity of reduction #147499.
If the length difference is d, the upper binomial coefficient is divisible
by d!. Its 2-adic valuation is therefore at least d/2, rounded down. -/
theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R2.H1 := by
  intro m k x l hl hlk he
  let t := (k-l)/2
  have hpow : 2^t ∣ (2*t).factorial := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr
    rw [Nat.factorization_factorial_mul Nat.prime_two]
    omega
  have hfac : (2*t).factorial ∣ (k-l).factorial :=
    Nat.factorial_dvd_factorial (by dsimp [t]; omega)
  have hbin : (l+1).ascFactorial (k-l) ∣ (x+l).choose l :=
    ⟨(m+k).choose k, (EqualBlocks.block_eq_iff_binomial hlk).mp he⟩
  have hd := hpow.trans (hfac.trans ((Nat.factorial_dvd_ascFactorial (l+1) (k-l)).trans hbin))
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.choose_pos (show l ≤ x+l by omega)).ne').mp hd
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hv).trans
    (Nat.pow_factorization_choose_le (by omega))
