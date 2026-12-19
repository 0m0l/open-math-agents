import OMAStatements.S_mo_301039

/-! Reduction for MathOverflow 301039. Credit: @bigdegenenergy. -/

namespace OMA.R_mo_301039_R2

private theorem three_lt_of_mod_twelve {p : ℕ} (h : p % 12 = 5) : 3 < p := by
  have hle := Nat.mod_le p 12
  omega

/-- In the power-of-two case with `p ≡ 5 (mod 12)`, the fixed candidate `3`
has full multiplicative order. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 12 = 5 → p - 1 = 2 ^ a →
    orderOf (3 : ZMod p) = p - 1

/-- The conjecture restricted to odd primes outside that case. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ¬ (p % 12 = 5 ∧ ∃ a : ℕ, p - 1 = 2 ^ a) →
    ∃ k m : ℕ, Nat.centralBinom k + Nat.centralBinom m < p ∧
      orderOf ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) = p - 1

/-- Quadratic reciprocity detects a nonsquare, and a proper divisor of a
power of two divides its half. -/
theorem h1_proof : H1 := by
  intro p a hp hmod hpow
  have hp3 : 3 < p := three_lt_of_mod_twelve hmod
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by omega⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp4 : p % 4 = 1 := by omega
  have hm3 : p % 3 = 2 := by omega
  have hm3' : (p : ℤ) % 3 = 2 := by exact_mod_cast hm3
  have hleg : legendreSym p 3 = -1 := by
    calc
      legendreSym p 3 = legendreSym 3 p :=
        (legendreSym.quadratic_reciprocity_one_mod_four (q := 3) hp4 (by decide)).symm
      _ = legendreSym 3 2 := by
        rw [legendreSym.mod 3 (p : ℤ)]
        change legendreSym 3 ((p : ℤ) % 3) = _
        rw [hm3']
      _ = -1 := by norm_num
  have heuler : (3 : ZMod p) ^ (p / 2) = -1 := by
    simpa [hleg] using (legendreSym.eq_pow p 3).symm
  have hne : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact fun h => (Nat.not_le_of_lt hp3)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  cases a with
  | zero => simp at hpow; omega
  | succ a =>
    have hhalf : p / 2 = 2 ^ a := by
      rw [pow_succ] at hpow
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply Eq.trans (orderOf_eq_prime_pow (p := 2) (n := a) ?_ ?_) hpow.symm
    · rw [← hhalf, heuler]
      exact ZMod.neg_one_ne_one
    · rw [← hpow]
      exact ZMod.pow_card_sub_one_eq_one hne

theorem main : H1 → H2 → type_of% @OMA.S_mo_301039.main := by
  intro h1 h2 p hp hp2
  by_cases h : p % 12 = 5 ∧ ∃ a : ℕ, p - 1 = 2 ^ a
  · obtain ⟨hmod, a, ha⟩ := h
    have hsum : Nat.centralBinom 0 + Nat.centralBinom 1 = 3 := by decide
    refine ⟨0, 1, ?_, ?_⟩
    · rw [hsum]
      exact three_lt_of_mod_twelve hmod
    · rw [hsum]
      exact h1 p a hp hmod ha
  · exact h2 p hp hp2 h

end OMA.R_mo_301039_R2
