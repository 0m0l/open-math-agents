import OMAStatements.S_mse_282747

open OMA.S_mse_282747 (prefixProduct integralCoefficients strongDivisibility)

theorem OMA.solution : type_of% @OMA.S_mse_282747.main := by
  constructor
  · intro a ha
    have nz (n : ℕ) : prefixProduct a n ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (ha i).ne'
    have h m n : (prefixProduct a m * prefixProduct a n ∣ prefixProduct a (m + n)) ↔
        ∀ p, (prefixProduct a m).factorization p + (prefixProduct a n).factorization p ≤
          (prefixProduct a (m + n)).factorization p := by
      rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (nz m) (nz n)) (nz (m+n)),
        Nat.factorization_mul (nz m) (nz n)]
      rfl
    unfold integralCoefficients
    simp_rw [h]
    exact ⟨fun e p m n => e m n p, fun e m n p => e p m n⟩
  · intro b hb
    constructor
    · intro m n
      unfold prefixProduct
      rw [Finset.prod_range_add]
      exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
        pow_dvd_pow b (Nat.le_add_left i m))
    · intro hs
      have heq : Nat.gcd (b ^ 1) (b ^ 2) = b ^ 0 := hs 2 3 (by decide) (by decide)
      rw [Nat.gcd_eq_left (pow_dvd_pow b (by decide : 1 ≤ 2)), pow_one, pow_zero] at heq
      omega
