import Mathlib

/-!
# A multiplicative equation between the prime and full Dirichlet series

Source: https://mathoverflow.net/questions/247396
Credit: @Cameron-Lyons

In a comment the questioner specifies M(s) = Δ(s) R_f(s). A nontrivial
meromorphic factor must be nonzero arbitrarily far out on the real ray.
We allow even arbitrary factors with that necessary property, to test the
obstruction without prescribing gamma factors. The equation is required
only in a common right half-plane of convergence.

The Fourier coefficients b(n) below are the usual unnormalized ones.
We use the classical theta multiplier j of weight 1/2, characterized by
the transformation of sum_n exp(2πi n²z) and j² = (-1/d)(cz+d).
Vanishing at a cusp is written with the square of the absolute value
after slashing, so there is no square-root convention at other cusps.
The Hecke equations are the coefficient formulas for T(p²) away from
the level and U(p²) at primes dividing the level.
-/

open Complex Filter
open scoped Topology
noncomputable section

namespace OMA.S_mo_247396

def act (a b c d : ℤ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

def sign4 (d : ℤ) : ℂ := if d % 4 = 1 then 1 else -1

def thetaMultiplier (a b c d : ℤ) (z j : ℂ) : Prop :=
  j ^ 2 = sign4 d * (c * z + d) ∧
    jacobiTheta₂ 0 (2 * act a b c d z) = j * jacobiTheta₂ 0 (2 * z)

def cusp (k : ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ a b c d : ℤ, a * d - b * c = 1 →
    Tendsto (fun z : ℂ => ‖F (act a b c d z)‖ ^ 2 / ‖(c : ℂ) * z + d‖ ^ (2*k+1))
      (comap Complex.im atTop) (𝓝 0)

def hecke (k N : ℕ) (χ : DirichletCharacter ℂ (4*N)) (v : ℕ → ℂ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ eigenval : ℂ, ∀ n : ℕ, 0 < n →
    v (p^2 * n) + (if p ∣ 4*N then 0 else
      χ p * (legendreSym p ((-1 : ℤ)^k * n) : ℂ) * (p : ℂ)^((k : ℤ)-1) * v n +
      (χ p)^2 * (p : ℂ)^(2*(k : ℤ)-1) * (if p^2 ∣ n then v (n / p^2) else 0))
      = eigenval * v n

def eigenCusp (k N : ℕ) (χ : DirichletCharacter ℂ (4*N)) (v : ℕ → ℂ) : Prop :=
  v 0 = 0 ∧ (∃ n, v n ≠ 0) ∧ hecke k N χ v ∧
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.im} ∧ cusp k F ∧
    (∀ z : ℂ, 0 < z.im → HasSum (fun n : ℕ => v n * exp (2 * Real.pi * I * n * z)) (F z)) ∧
    ∀ a b c d : ℤ, a*d - b*c = 1 → (4 * (N:ℤ)) ∣ c →
      ∀ z : ℂ, 0 < z.im → ∃ j : ℂ, thetaMultiplier a b c d z j ∧
        F (act a b c d z) = χ d * j^(2*k+1) * F z

def normalized (k : ℕ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  v n / ((n : ℝ) ^ (((k : ℝ) - 1/2) / 2) : ℝ)

def term (k : ℕ) (v : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (‖normalized k v n‖ ^ 2 : ℝ) / (n : ℂ) ^ s

def multiplierEquation (k : ℕ) (v : ℕ → ℂ) : Prop :=
  ∃ Δ : ℂ → ℂ, (∀ σ : ℝ, ∃ x : ℝ, σ < x ∧ Δ x ≠ 0) ∧
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∃ w : ℂ, HasSum (term k v s) w ∧
      HasSum (fun n : ℕ => if n.Prime then term k v s n else 0) (Δ s * w)

theorem main :
    ∀ (k N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ (4*N)) (v : ℕ → ℂ),
      eigenCusp k N χ v → multiplierEquation k v := by
  sorry

end OMA.S_mo_247396
