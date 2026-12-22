import OMAReductions.R_oeis_a269904_R1

-- Reduction oeis-a269904.R1.H2.R1 of step oeis-a269904.R1.H2.

/-!
The remaining hypothesis of oeis-a269904.R1 is a conjunction of two independently
known statements: the Green-Tao theorem (arbitrarily long arithmetic progressions of
primes) and the classical existence of index magic squares of every even order n ≥ 4
(doubly even complement constructions, and Strachey/LUX when n ≡ 2 mod 4).
This reduction isolates those two facts as separate residual hypotheses.
-/

namespace OMA.R_oeis_a269904_R1_H2_R1

open OMA.S_oeis_a269904

/-- Green-Tao: arbitrarily long arithmetic progressions of primes. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ p d : ℕ, 0 < d ∧ ∀ k < L, (p + k * d).Prime

/-- Index magic squares of every even order n ≥ 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ N : Fin n → Fin n → ℕ, ∃ s : ℕ,
    (∀ i j, N i j < n ^ 2) ∧
      Function.Injective (fun c : Fin n × Fin n => N c.1 c.2) ∧ IsMagic n N s

theorem main : H1 → H2 → OMA.R_oeis_a269904_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a269904_R1_H2_R1
