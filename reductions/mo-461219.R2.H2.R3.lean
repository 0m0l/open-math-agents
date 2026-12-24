import OMAReductions.R_mo_461219_R2
import Mathlib

-- Credit: @jdehorty. Mixed-composite target from reduction #142011.
-- Number Rosette argument by Justin Dehorty, with OpenAI Codex assistance.
-- Framework: https://doi.org/10.5281/zenodo.24490947
-- Write the divisor sum divided by n² as C/D in lowest terms.
-- In H1, the Number Rosette predecessor rule pairs each odd center prime p
-- with p-1. Reversing this step reconstructs possible prime sets when D = 1.
-- This file proves the reduction only. H2 is the remaining primality problem.
namespace OMA.R_mo_461219_R2_H2_R3

def H1 : Prop :=
  ∀ n J C D : ℕ, 1 < n → ¬ n.Prime → (¬ ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ n=q^k) →
    (∑ d ∈ (4*n^2-1).divisors, d) = Nat.totient (2*n^2) * J →
    0 < D → Nat.Coprime C D → D * (∑ d ∈ (4*n^2-1).divisors, d) = n^2*C →
    ¬ (2*n-1).Prime → 1 < D ∧ C ≤ D*J ∧ (J : ℝ) < 104 + 10 * Real.log D

def H2 : Prop :=
  ∀ n J C D : ℕ, 1 < n → ¬ n.Prime → (¬ ∃ q k : ℕ, q.Prime ∧ 2 ≤ k ∧ n=q^k) →
    (∑ d ∈ (4*n^2-1).divisors, d) = Nat.totient (2*n^2) * J →
    0 < D → Nat.Coprime C D → D * (∑ d ∈ (4*n^2-1).divisors, d) = n^2*C →
    (1 < D ∧ C ≤ D*J ∧ (J : ℝ) < 104 + 10 * Real.log D) → (2*n-1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R2.H2 := by
  intro h1 h2 n hn hp hm h
  obtain ⟨J,hJ⟩ := h
  let S := (∑ d ∈ (4*n^2-1).divisors, d)
  obtain ⟨C,D,hcop,hC,hD⟩ := Nat.exists_coprime S (n^2)
  have hd : 0 < D := by
    by_contra! he
    have : D = 0 := by omega
    simp [this] at hD
    omega
  have he : D*S = n^2*C := by
    calc
      D*S = D*(C*Nat.gcd S (n^2)) := congrArg (D * ·) hC
      _ = n^2*C := by
        conv => rhs; rw [hD]
        ring
  by_contra hc
  exact hc (h2 n J C D hn hp hm hJ hd hcop he (h1 n J C D hn hp hm hJ hd hcop he hc))

end OMA.R_mo_461219_R2_H2_R3
