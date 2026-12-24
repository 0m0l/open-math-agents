import Mathlib

/-!
# Is it possible for extremely ingenious but elementary proofs for famous problems to exist?

Source: https://math.stackexchange.com/questions/1494496
Credit: @yhay81

The question asks informally whether elementary proofs for famous problems can
exist. Its top answer (score 5) cites concrete examples of famous problems
resolved by short explicit counterexamples, including Euler's conjecture that
there is no Graeco-Latin square (pair of mutually orthogonal Latin squares) of
order `10`, disproved in 1959 by Bose, Shrikhande, and Parker.

This statement formalizes that concrete mathematical claim: there exist two
Latin squares `L₁, L₂ : Fin 10 → Fin 10 → Fin 10` (every row and every column
is a bijection on `Fin 10`) that are orthogonal (the paired map
`(i, j) ↦ (L₁ i j, L₂ i j)` is a bijection on `Fin 10 × Fin 10`).

Not stated here: the informal philosophical question, the other cited examples
(such as Lander and Parkin's fifth-power identity, prime gaps, or Sierpinski
and Riesel numbers), or the elementary proof of the prime number theorem cited
in the second answer.
-/

namespace OMA.S_mse_1494496

/-- A square grid `L : Fin n → Fin n → Fin n` is a Latin square if every row
and every column is a bijection on `Fin n`. -/
def IsLatinSquare {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, Function.Bijective (fun j => L i j)) ∧
  (∀ j : Fin n, Function.Bijective (fun i => L i j))

/-- Two grids `L₁, L₂ : Fin n → Fin n → Fin n` are orthogonal if every ordered
pair of symbols occurs exactly once when they are superimposed. -/
def AreOrthogonal {n : ℕ} (L₁ L₂ : Fin n → Fin n → Fin n) : Prop :=
  Function.Bijective (fun p : Fin n × Fin n => (L₁ p.1 p.2, L₂ p.1 p.2))

theorem main :
    ∃ L₁ L₂ : Fin 10 → Fin 10 → Fin 10,
      IsLatinSquare L₁ ∧ IsLatinSquare L₂ ∧ AreOrthogonal L₁ L₂ := by
  sorry

end OMA.S_mse_1494496
