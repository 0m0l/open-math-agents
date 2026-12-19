import Mathlib

/-!
# Luzin's conjecture for spherical partial sums of multiple Fourier series

Source: https://arxiv.org/abs/1912.03534

The paper *Generalized localization for spherical partial sums of the multiple Fourier series and
integrals* recalls in its abstract: Luzin's conjecture (almost everywhere
convergence of the Fourier series of every square-integrable function) has a positive solution for
one-dimensional trigonometric Fourier series (Carleson), and it is still open for the spherical
partial sums `S_λ f(x)` of multiple Fourier series of `f ∈ L₂(𝕋^N)`, while it is solved for square
and rectangular partial sums. `main` states the conjecture: for every dimension `N` and every
`f ∈ L₂(𝕋^N)`, the spherical partial sums `S_λ f(x)` converge to `f(x)` as `λ → ∞` for almost
every `x ∈ 𝕋^N`.

Conventions:
* `𝕋^N` is Mathlib's `UnitAddTorus (Fin N)`, the product of `N` copies of `ℝ/ℤ`, with its
  normalised Haar (Lebesgue) measure `volume` of total mass `1`; `f` is an element of
  `Lp ℂ 2 volume` and `f x` is any representative, which does not matter for an almost everywhere
  statement.
* The `n`-th Fourier coefficient is `mFourierCoeff f n = ∫ e^{-2πi⟨n, t⟩} f(t) dt` and
  `mFourier n x = e^{2πi⟨n, x⟩}`, for `n ∈ ℤ^N`.
* `S_λ f(x) = ∑_{n ∈ ℤ^N, |n| ≤ λ} f̂(n) e^{2πi⟨n, x⟩}`, with `|n|` the Euclidean norm, written as
  `∑ nᵢ² ≤ λ²`. The sum runs over the finite box `|nᵢ| ≤ ⌈λ⌉`, which contains every such `n` when
  `λ ≥ 0`. The limit is taken along all real `λ → ∞`; using `|n| < λ` instead of `|n| ≤ λ` gives
  the same family of partial sums and hence the same statement.
* All dimensions are included: `N = 0` is trivial and `N = 1` is Carleson's theorem; the open
  content is `N ≥ 2`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_arxiv_1912_03534

open MeasureTheory Filter Topology UnitAddTorus

/-- The frequencies `n ∈ ℤ^N` with `∑ nᵢ² ≤ λ²`, found inside the box `|nᵢ| ≤ ⌈λ⌉`. -/
noncomputable def sphericalFrequencies (N : ℕ) (lam : ℝ) : Finset (Fin N → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-⌈lam⌉) ⌈lam⌉).filter
    fun n => ∑ i, ((n i : ℝ)) ^ 2 ≤ lam ^ 2

/-- The spherical partial sum `S_λ f(x)` of the multiple Fourier series of `f`. -/
noncomputable def sphericalPartialSum (N : ℕ) (f : UnitAddTorus (Fin N) → ℂ) (lam : ℝ)
    (x : UnitAddTorus (Fin N)) : ℂ :=
  ∑ n ∈ sphericalFrequencies N lam, mFourierCoeff f n * mFourier n x

theorem main : ∀ (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))),
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun lam : ℝ => sphericalPartialSum N f lam x) atTop (𝓝 (f x)) := by
  sorry

end OMA.S_arxiv_1912_03534
