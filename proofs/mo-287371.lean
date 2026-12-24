import OMAStatements.S_mo_287371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287371.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. ℓ | (r-1)! <=> ℓ < r for prime ℓ
    intro r ℓ hr hℓ
    rw [hℓ.dvd_factorial]
    omega
  · -- 2. ZMod ℓ unit vs zero and padicValNat
    intro r ℓ hr hℓ
    haveI : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · have hndvd : ¬ ℓ ∣ (r - 1).factorial := by
        rw [hℓ.dvd_factorial]; omega
      have hne : (((r - 1).factorial : ℕ) : ZMod ℓ) ≠ 0 := by
        intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      exact ⟨IsUnit.mk0 _ hne, padicValNat.eq_zero_of_not_dvd hndvd⟩
    · have hdvd : ℓ ∣ (r - 1).factorial := by
        rw [hℓ.dvd_factorial]; omega
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  · -- 3. Exact Newton-Girard power-sum identities in degrees 2, 3, 4
    intro t₁ t₂ t₃ t₄ e₁ e₂ e₃ e₄ p₂ p₃ p₄
    refine ⟨by ring, by ring, by ring,
      fun h1 ↦ by
        have hp2 : p₂ = e₁ ^ 2 - 2 * e₂ := by ring
        rw [hp2, h1]; ring,
      fun h1 h2 ↦ by
        have hp3 : p₃ = e₁ ^ 3 - 3 * e₁ * e₂ + 3 * e₃ := by ring
        rw [hp3, h1, h2]; ring,
      fun h1 h2 h3 ↦ by
        have hp4 : p₄ = e₁ ^ 4 - 4 * e₁ ^ 2 * e₂ + 4 * e₁ * e₃ + 2 * e₂ ^ 2 - 4 * e₄ := by ring
        rw [hp4, h1, h2, h3]; ring⟩
  · -- 4. Integral factor (r-1)! and r! relating ch_r and c_r
    intro r cr chr hr hchr
    have hf : ((r - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
    have hfac : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
      have : r.factorial = r * (r - 1).factorial := by
        cases r with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      exact_mod_cast this
    refine ⟨by rw [hchr]; field_simp [hf], by rw [hfac, hchr]; field_simp [hf]⟩
