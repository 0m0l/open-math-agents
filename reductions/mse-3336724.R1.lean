import OMAStatements.S_mse_3336724

-- Reduction: mse-3336724.R1
-- Splits the existence of a composite k^4 + 1 with 3^(k^4) ≡ 1 [MOD k^4 + 1] into:
--   H1: Korselt-type CRT sufficiency for base 3 (squarefree modulus with p ≠ 3 and p - 1 ∣ e)
--   H2: Existence of a Carmichael number of the form k^4 + 1

namespace OMA.R_mse_3336724_R1

def H1 : Prop :=
  ∀ n e : ℕ, Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 3 ∧ p - 1 ∣ e) →
    3 ^ e ≡ 1 [MOD n]

def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ¬ (k ^ 4 + 1).Prime ∧ Squarefree (k ^ 4 + 1) ∧
    ∀ p : ℕ, p.Prime → p ∣ k ^ 4 + 1 → p - 1 ∣ k ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_mse_3336724.main := by
  intro h1 h2
  obtain ⟨k, hkpos, hnotp, hsq, hkor⟩ := h2
  have h3nd : ¬ 3 ∣ k ^ 4 + 1 := by
    have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h with h0 | h1m | h2m
    · have hk : k ^ 4 % 3 = 0 := by rw [Nat.pow_mod, h0]
      omega
    · have hk : k ^ 4 % 3 = 1 := by rw [Nat.pow_mod, h1m]
      omega
    · have hk : k ^ 4 % 3 = 1 := by rw [Nat.pow_mod, h2m]
      omega
  refine ⟨k, hkpos, hnotp, h1 (k ^ 4 + 1) (k ^ 4) hsq ?_⟩
  intro p hp hdvd
  refine ⟨?_, hkor p hp hdvd⟩
  rintro rfl
  exact h3nd hdvd

end OMA.R_mse_3336724_R1
