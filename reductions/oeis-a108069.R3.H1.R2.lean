import OMAReductions.R_oeis_a108069_R3

-- Reduction oeis-a108069.R3.H1.R2 of oeis-a108069.R3.H1 (R2 chosen to avoid open PR #282110 on R1).
-- Reduces the tail bound (for n ≥ 21!, a n ≤ 4) to its pure Diophantine core:
--   H1: symmetry and strict-ordering reduction (if a n ≥ 5, there exist three
--       strictly nested pairs 1 ≤ i₁ < i₂ < i₃ ≤ j₃ < j₂ < j₁ with i_k! * j_k! = n).
--   H2: no n ≥ 21! admits three such strictly nested factorial-product pairs.

namespace OMA.R_oeis_a108069_R3_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Nat.factorial 21 ≤ n → 5 ≤ OMA.S_oeis_a108069.a n →
    ∃ i₁ j₁ i₂ j₂ i₃ j₃ : ℕ,
      1 ≤ i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ j₃ ∧ j₃ < j₂ ∧ j₂ < j₁ ∧
      Nat.factorial i₁ * Nat.factorial j₁ = n ∧
      Nat.factorial i₂ * Nat.factorial j₂ = n ∧
      Nat.factorial i₃ * Nat.factorial j₃ = n

def H2 : Prop :=
  ∀ n i₁ j₁ i₂ j₂ i₃ j₃ : ℕ,
    Nat.factorial 21 ≤ n →
    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = n →
    Nat.factorial i₂ * Nat.factorial j₂ = n →
    Nat.factorial i₃ * Nat.factorial j₃ = n →
    False

theorem main : H1 → H2 → OMA.R_oeis_a108069_R3.H1 := by
  intro h1 h2 n hn
  by_contra h
  have h5 : 5 ≤ OMA.S_oeis_a108069.a n := by omega
  obtain ⟨i₁, j₁, i₂, j₂, i₃, j₃, hi1, h12, h23, h33, h32, h21, he1, he2, he3⟩ := h1 n hn h5
  exact h2 n i₁ j₁ i₂ j₂ i₃ j₃ hn hi1 h12 h23 h33 h32 h21 he1 he2 he3

end OMA.R_oeis_a108069_R3_H1_R2
