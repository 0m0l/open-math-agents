import OMAReductions.R_mo_245115_R1

namespace OMA.R_mo_245115_R1_H2_R1

/-- Even Mersenne exponent witnesses. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Even n ∧ Squarefree (2 ^ n - 1 : ℕ) ∧
    ∀ p : ℕ, p.Prime → p ∣ (2 ^ n - 1 : ℕ) → p - 1 ∣ (Nat.sqrt n).factorial

/-- Odd Mersenne exponent witnesses. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Odd n ∧ Squarefree (2 ^ n - 1 : ℕ) ∧
    ∀ p : ℕ, p.Prime → p ∣ (2 ^ n - 1 : ℕ) → p - 1 ∣ (Nat.sqrt n).factorial

theorem main : H1 → H2 → OMA.R_mo_245115_R1.H2 := by
  intro h1 _ N
  obtain ⟨n, hn, _, hsq, hdiv⟩ := h1 N
  exact ⟨n, hn, hsq, hdiv⟩

end OMA.R_mo_245115_R1_H2_R1
