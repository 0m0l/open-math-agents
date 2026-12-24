import Mathlib

/-!
# At the edge of a cloud of Brownian particles

Source: https://arxiv.org/abs/2208.11952 , Section 3 (The 2-Point Motion), the unnumbered
proposition following Proposition 3.2 (label 2pt motion): the process D = Y^1 - Y^2 is a
diffusion with generator (sigma^2 + (C(0) - C(.))) d^2/dx^2.
Credit: @pankajarm

What is stated: the generator computation behind that proposition. The two point motion Y has
generator G f = (1/2) sum_{i,j} (sigma^2 delta_{ij} + C(y_i - y_j)) d_i d_j f
+ sum_i lambda C(y_1 - y_2) d_i f (Proposition 3.2). For every function g of one real
variable, applying G to f(y_1, y_2) = g(y_1 - y_2) gives
(sigma^2 + C(0) - C(y_1 - y_2)) g''(y_1 - y_2), i.e. G acts on functions of y_1 - y_2 as the
generator (sigma^2 + C(0) - C(.)) d^2/dx^2 of D (the drift terms cancel).
Reading choices: C is a symmetric covariance function, C(-x) = C(x) (in the paper C = rho * rho
for a symmetric mollifier); partial derivatives are written as iterated one-variable
derivatives (Mathlib deriv); no smoothness hypothesis on g is needed for the identity.
Asks left out: the probabilistic part (that D is a Markov diffusion, via the martingale
problem); only the generator identity is formalized.
How it is settled: proved by computing the derivatives in the proof file.
-/

namespace OMA.S_arxiv_2208_11952

theorem main : ∀ (σ l : ℝ) (C g : ℝ → ℝ), (∀ x, C (-x) = C x) → ∀ y₁ y₂ : ℝ,
    (1 / 2) * ((σ ^ 2 + C 0) * deriv (fun a => deriv (fun a' => g (a' - y₂)) a) y₁
      + C (y₁ - y₂) * deriv (fun a => deriv (fun b => g (a - b)) y₂) y₁
      + C (y₂ - y₁) * deriv (fun b => deriv (fun a => g (a - b)) y₁) y₂
      + (σ ^ 2 + C 0) * deriv (fun b => deriv (fun b' => g (y₁ - b')) b) y₂)
    + l * C (y₁ - y₂) * deriv (fun a => g (a - y₂)) y₁
    + l * C (y₁ - y₂) * deriv (fun b => g (y₁ - b)) y₂
    = (σ ^ 2 + C 0 - C (y₁ - y₂)) * deriv (deriv g) (y₁ - y₂) := by sorry

end OMA.S_arxiv_2208_11952
