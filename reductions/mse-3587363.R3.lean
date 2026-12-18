import OMAStatements.S_mse_3587363

-- Credit: @bigdegenenergy.

namespace OMA.R_mse_3587363_R3

/-- The case where a prime divides `k` exactly once and its square is at most `k`. -/
def H1 : Prop :=
  ∀ n k a b : ℕ, 3 < k → 2 ≤ b → n.factorial + k = a ^ b →
    (∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) → n ≤ k

/-- The remaining case, including prime and square values of `k`. -/
def H2 : Prop :=
  ∀ n k a b : ℕ, 3 < k → 2 ≤ b → n.factorial + k = a ^ b →
    (¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) → n ≤ k

/-- If `k < n`, the witness prime divides `n! + k` exactly once, which is
incompatible with `n! + k` being a power of exponent at least two. -/
theorem prime_witness_case : H1 := by
  intro n k a b _ hb heq hex
  obtain ⟨p, hp, hpbound, hpk, hnot⟩ := hex
  by_contra hn
  have hfac : p ^ 2 ∣ n.factorial :=
    Nat.dvd_factorial (pow_pos hp.pos 2) (hpbound.trans (le_of_lt (lt_of_not_ge hn)))
  have hpp : p ∣ p ^ 2 := (dvd_refl p).pow (by decide)
  have ha : p ∣ a := hp.dvd_of_dvd_pow (heq ▸ dvd_add (hpp.trans hfac) hpk)
  have hpow : p ^ 2 ∣ a ^ b := pow_dvd_pow_of_dvd_of_le ha hb
  have hsum : p ^ 2 ∣ n.factorial + k := heq.symm ▸ hpow
  exact hnot (by simpa using Nat.dvd_sub hsum hfac)

/-- Split on whether `k` admits a prime witness. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_3587363.main := by
  intro h₁ h₂ n k a b hk hb heq
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k
  · exact h₁ n k a b hk hb heq h
  · exact h₂ n k a b hk hb heq h

end OMA.R_mse_3587363_R3
