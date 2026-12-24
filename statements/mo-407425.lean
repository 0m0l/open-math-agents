import Mathlib

/-!
# Probability of a finite cylinder set in a free group

Source: https://mathoverflow.net/questions/407425
Credit: @marcusbuffett

The letters are the generators and their formal inverses. A first-order
Markov word uses an initial distribution and a transition matrix, with
zero probability for a letter immediately followed by its inverse.
A list of observations records positive gaps after the first observed
position. A terminal weight permits either a fixed truncation (weight
one) or termination with a probability depending on the last letter.
The formulas are algebraic and hold also for unnormalized weights.
-/

open scoped BigOperators

namespace OMA.S_mo_407425

abbrev Letter (n : ℕ) := Fin n × Bool

noncomputable def pathWeight {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ) :
    ℕ → Letter n → Letter n → ℝ
  | 0, i, j => if i = j then 1 else 0
  | t + 1, i, j => ∑ z, P i z * pathWeight P t z j

noncomputable def afterObservation {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ)
    (last : Letter n → ℝ) : Letter n → List (ℕ × Letter n) → ℝ
  | i, [] => last i
  | i, (t, j) :: rest => pathWeight P t i j * afterObservation P last j rest

noncomputable def matrixObservations {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ)
    (last : Letter n → ℝ) : Letter n → List (ℕ × Letter n) → ℝ
  | i, [] => last i
  | i, (t, j) :: rest => (P ^ t) i j * matrixObservations P last j rest

theorem main :
    ∀ (n : ℕ) (P : Matrix (Letter n) (Letter n) ℝ) (μ τ : Letter n → ℝ)
      (s k r : ℕ) (i j : Letter n) (rest : List (ℕ × Letter n)),
      (∑ a, μ a * pathWeight P s a i) *
        afterObservation P (fun a => ∑ b, pathWeight P r a b * τ b) i rest =
      (∑ a, μ a * (P ^ s) a i) *
        matrixObservations P (fun a => ∑ b, (P ^ r) a b * τ b) i rest ∧
      ((0 < ∑ a, μ a * pathWeight P (s + k) a j) →
       (0 < ∑ b, pathWeight P r j b * τ b) →
       (∑ a, μ a * (P ^ s) a i) * (P ^ k) i j *
        (∑ b, (P ^ r) j b * τ b) /
        ((∑ a, μ a * pathWeight P (s + k) a j) *
          (∑ b, pathWeight P r j b * τ b)) =
        (∑ a, μ a * (P ^ s) a i) * (P ^ k) i j / (∑ a, μ a * (P ^ (s + k)) a j)
        ) := by
  sorry

end OMA.S_mo_407425
