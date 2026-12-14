import Mathlib

/-!
# Stationary distribution of the exclusion process with Metropolis rejection

Source: https://mathoverflow.net/questions/366969 ("Mixing times for the exclusion process with
rejection"), question body: on sequences x ∈ {0,1}^L, at each step choose an adjacent pair
(i, i+1) at random and attempt to swap x_i and x_{i+1}; if x_i = 0, x_{i+1} = 1 accept with
probability min{1, p_{i+1} q_i / (p_i q_{i+1})}, if x_i = 1, x_{i+1} = 0 accept with probability
min{1, p_i q_{i+1} / (p_{i+1} q_i)}, otherwise stay (q_i = 1 - p_i, p_i ∈ (0,1)). "This is a
Metropolis-Hastings acceptance ratio, so it is easy to check that the chain is ergodic with
stationary distribution π(x) ∝ Π_{i : x_i = 0} p_i Π_{i : x_i = 1} q_i."

Stated here with L = n + 1 positions `Fin (n + 1)` (n ≥ 1 adjacent pairs `i : Fin n`, the pair
(i.castSucc, i.succ)), states x : `Fin (n + 1) → Bool` (`true` = 1), the unnormalised weight
w(x) = Π_{x_j = 0} p_j Π_{x_j = 1} q_j and the transition matrix P(x, y) = (1/n) Σ_i K_i(x, y),
where K_i moves to the swapped state with the acceptance probability above and stays otherwise.
The claims: P is a stochastic matrix (rows sum to 1), w satisfies detailed balance
w(x) P(x, y) = w(y) P(y, x), and hence w is stationary: Σ_x w(x) P(x, y) = w(y). (The chain
preserves the number of 1's, so restricted to k-subsets π is w normalised there.)

Credit: @yhay81

Not stated: ergodicity, and the question itself (spectral gap and mixing time).
-/

namespace OMA.S_mo_366969

/-- The unnormalised stationary weight Π_{x_j = 0} p_j Π_{x_j = 1} (1 - p_j). -/
def w {n : ℕ} (p : Fin (n + 1) → ℝ) (x : Fin (n + 1) → Bool) : ℝ :=
  ∏ j, if x j then 1 - p j else p j

/-- Swap the values at positions i and i + 1. -/
def sw {n : ℕ} (i : Fin n) (x : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun j => x (Equiv.swap i.castSucc i.succ j)

/-- The acceptance probability of the attempted swap at (i, i + 1). -/
noncomputable def acc {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) (x : Fin (n + 1) → Bool) : ℝ :=
  if x i.castSucc = false ∧ x i.succ = true then
    min 1 (p i.succ * (1 - p i.castSucc) / (p i.castSucc * (1 - p i.succ)))
  else if x i.castSucc = true ∧ x i.succ = false then
    min 1 (p i.castSucc * (1 - p i.succ) / (p i.succ * (1 - p i.castSucc)))
  else 0

/-- The transition kernel when the pair (i, i + 1) is chosen. -/
noncomputable def K {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) (x y : Fin (n + 1) → Bool) : ℝ :=
  (if y = sw i x ∧ y ≠ x then acc p i x else 0) + (if y = x then 1 - acc p i x else 0)

/-- The chain: a uniformly random pair, then K. -/
noncomputable def P {n : ℕ} (p : Fin (n + 1) → ℝ) (x y : Fin (n + 1) → Bool) : ℝ :=
  (∑ i, K p i x y) / n

theorem main :
    ∀ (n : ℕ) (p : Fin (n + 1) → ℝ), 1 ≤ n → (∀ j, 0 < p j ∧ p j < 1) →
      (∀ x, ∑ y, P p x y = 1) ∧
      (∀ x y, w p x * P p x y = w p y * P p y x) ∧
      (∀ y, ∑ x, w p x * P p x y = w p y) := by
  sorry

end OMA.S_mo_366969
