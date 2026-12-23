import Mathlib

/-!
# Holomorphic anomaly at genus 1 (the weak limit in (3) on compact tests)

Source: https://mathoverflow.net/questions/380973 (user44895, 11 January 2021)
Credit: @sobrien032

> Now after taking the holomorphic limit of I_F, one would arrive at zero instanton part
> which is nothing but A and other part which is supposed to be,
>
> `I_{F\in M} = \sum_{M\in GL(2,Z)}\frac{\tau_2^2}{|detM|}e^{2\pi it|detM|}\delta(\tau- M(\rho))....(3)`
>
> apart from an infinite constant but I am unable to derive this.

The question ends its Gaussian calculation with “but this is not same as (3)!! Any help??”

Scope: narrower than the question. main states the lattice-summed weak limit of the post's reindexed Gaussian after removing the zero matrix, for compactly supported tests and fixed t with Im t > 0 using the phase in (3). The passage from (1), the infinite constant and the remainder estimates are outside this statement.

`main` gives the sum of Dirac masses `e^(2πit|det M|) (Im p)² / det M` at the
centers `p` for positive determinant. Negative determinant and nonzero singular
matrices have zero weak limit on the upper half-plane.

The columns are `(m₂,m₁)` and `(k₂,k₁)` in the post's displayed order. The complex
lattice point of a column `(x,y)` is `x + ρ y`. Letting `a = k₂ + ρ k₁` and
`b = m₂ + ρ m₁`, the Gaussian uses the post's reindexed quadratic `|a - τ b|²`.
For nonzero determinant, `b ≠ 0` and `p = a / b` satisfies
`Im p = (Im ρ) det M / |b|²`. This places the center in the upper half-plane
exactly for positive determinant. The index set `S` can be all nonzero integer
matrices, just the nonsingular ones, or just the unimodular matrices in the literal
reading of `GL(2,Z)`. The zero matrix is the explicitly identified `A` term.

The tests are real continuous functions with compact topological support in the
upper half-plane, extended by zero to `ℂ`. The pairing uses planar Lebesgue area,
so the Dirac distribution evaluates the test at its center. There `τ₂ = Im p`,
and `|det M| = det M` for the contributing orientation. The integral uses only
`Im τ > 0`, where both imaginary-part denominators are positive.
The rescaling in two real coordinates gives the Jacobian `1/A`, which cancels
the prefactor `A`. The limit is along real `A → +∞`, corresponding to
`t̄ = t - 2iA` for fixed `t`. The phase is the positive-sign exponential in (3).
The hypothesis `Im t > 0` is the positive-area domain at the conjugate value of
`t̄` and ensures exponential damping in the degree. Comparing the phase conventions
between (1), the quoted book formula, and (3), integrating near the cusp, and
regularizing the full partition function are outside the weak limit stated here.
-/

namespace OMA.S_mo_380973

open Filter MeasureTheory
open scoped Topology

abbrev LatticeMatrix := Matrix (Fin 2) (Fin 2) ℤ

/-- The complex lattice point represented by one column. -/
def latticePoint (ρ : ℂ) (x y : ℤ) : ℂ := (x : ℂ) + ρ * (y : ℂ)

/-- The degree factor displayed in (3). -/
noncomputable def instantonPhase (t : ℂ) (M : LatticeMatrix) : ℂ :=
  Complex.exp ((↑(2 * Real.pi) : ℂ) * (t * Complex.I) * (↑|(M.det : ℝ)| : ℂ))

/-- The real Gaussian factor in the reindexed summand. -/
noncomputable def gaussianKernel (ρ : ℂ) (A : ℝ) (M : LatticeMatrix) (τ : ℂ) : ℝ :=
  let a := latticePoint ρ (M 0 1) (M 1 1)
  let b := latticePoint ρ (M 0 0) (M 1 0)
  Real.exp (-Real.pi * A / (τ.im * ρ.im) * ‖a - τ * b‖ ^ 2)

/-- One term of the density, including the prefactor and phase. -/
noncomputable def gaussianTerm (ρ t : ℂ) (A : ℝ) (M : LatticeMatrix) (τ : ℂ) : ℂ :=
  (A : ℂ) * instantonPhase t M * (gaussianKernel ρ A M τ : ℂ)

/-- The Dirac pairing for one matrix, before multiplying by the phase. -/
noncomputable def diracWeight (ρ : ℂ) (f : ℂ → ℝ) (M : LatticeMatrix) : ℝ :=
  if 0 < M.det then
    let p := latticePoint ρ (M 0 1) (M 1 1) / latticePoint ρ (M 0 0) (M 1 0)
    p.im ^ 2 / (M.det : ℝ) * f p
  else 0

/-- The limit in (3) on compactly supported continuous tests. -/
theorem main : ∀ (ρ t : ℂ), 0 < ρ.im → 0 < t.im →
    ∀ (S : Set LatticeMatrix), 0 ∉ S →
    ∀ (f : ℂ → ℝ), Continuous f → HasCompactSupport f →
    tsupport f ⊆ {τ : ℂ | 0 < τ.im} →
    Tendsto (fun A : ℝ => ∫ τ in {τ : ℂ | 0 < τ.im},
      (∑' M : S, gaussianTerm ρ t A M τ) * (f τ : ℂ))
      atTop (𝓝 (∑' M : S, instantonPhase t M * (diracWeight ρ f M : ℂ))) := by
  sorry

end OMA.S_mo_380973
