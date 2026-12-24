import Mathlib

/-!
# ℓ¹-multipliers of A(D³)

Source: https://numdam.org/item/AST_1985__131__279_0.pdf#page=6
Credit: @SkylerIreland

Let `A(D³)` be the tridisc algebra, identified with the continuous functions on `𝕋³` whose
Fourier coefficients vanish at every multi-index with a negative coordinate, and let
`λ = (λ_a)_{a ∈ ℕ³}` be a nonnegative system. Is it true that
`∑_{a ∈ ℕ³} λ_a |f̂(a)| < ∞` for every `f ∈ A(D³)` if and only if `∑_{a ∈ ℕ³} λ_a² < ∞`?

Functions on `𝕋³` are the continuous `ℤ³`-periodic functions on `ℝ³`, with Fourier coefficients
`f̂(a) = ∫_{[0,1]³} f(x) e^{-2πi a·x} dx`. A series of nonnegative terms has a finite sum exactly
when it is summable. The system `λ` is written `w` below.
-/

namespace OMA.S_l1_multipliers_of_a_d3_p_0101

/-- The Fourier coefficient at `a ∈ ℤ³` of a `ℤ³`-periodic function. -/
noncomputable def coeff (f : (Fin 3 → ℝ) → ℂ) (a : Fin 3 → ℤ) : ℂ :=
  ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
    f x * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((a i : ℝ) : ℂ) * (x i : ℂ)))

/-- The tridisc algebra `A(D³)`. -/
def A : Set ((Fin 3 → ℝ) → ℂ) :=
  {f | Continuous f ∧ (∀ (x : Fin 3 → ℝ) (k : Fin 3 → ℤ), f (x + fun i => (k i : ℝ)) = f x) ∧
    ∀ a : Fin 3 → ℤ, (∃ i, a i < 0) → coeff f a = 0}

theorem main : ∀ w : (Fin 3 → ℕ) → ℝ, (∀ a, 0 ≤ w a) →
    ((∀ f ∈ A, Summable fun a : Fin 3 → ℕ => w a * ‖coeff f (fun i => (a i : ℤ))‖) ↔
      Summable fun a : Fin 3 → ℕ => w a ^ 2) := by
  sorry

end OMA.S_l1_multipliers_of_a_d3_p_0101
