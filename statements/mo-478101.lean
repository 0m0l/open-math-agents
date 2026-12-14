import Mathlib

/-!
# On mollifiers acting between $L^2$ and Sobolev spaces

Source: https://mathoverflow.net/questions/478101 (S.Z., 2024-09-03; CC BY-SA).
Credit: @Toolbloxindex

For $s>n/2$, let $S_k$ be the subspace of $H^s(\mathbb{R}^n)$ whose functions
vanish on $[-k,k]^n \cap 2^{-k}\cdot\mathbb{Z}^n$. The source asks, “is it possible to find a sequence of mollifiers
$$J_k: L^2(\mathbb{R}^n) \rightarrow H^s(\mathbb{R}^n)$$ such that the orthogonal projections onto the preimages $J_k^{-1}(S_k)$ converge strongly to 0 in $L^2(\mathbb{R}^n)$ ?”

Conventions: The dimension $n$ is natural, the exponent $s$ is real, and Lean index $k : \mathbb{N}$
represents source index $k+1$. The lattice uses integer coordinate numerators and a positive
dyadic denominator. The domain is real Euclidean space and the functions and kernels are real-valued.
$L^2$ is Mathlib's `Lp` for Lebesgue measure. Sobolev elements are continuous representatives
whose complexifications satisfy Mathlib's Bessel-potential predicate `TemperedDistribution.MemSobolev`
with integrability exponent $2$. Mollification uses Mathlib's `MeasureTheory.convolution`.
The kernels are smooth compactly supported `TestFunction`s on the whole space and their weak
limit is the Dirac delta at the origin in the sense of distributions, tested against all such
functions. The preimages are `ClosedSubmodule`s of $L^2$ with orthogonal projections given by
`Submodule.starProjection`. Strong convergence means $L^2$ norm convergence on every input.

Not stated here: The closedness, nesting and zero intersection of the $S_k$, the strong convergence
of the projections onto $S_k$ in $H^s$, and the analogous statement in $H^s$ using selfadjoint
mollifiers.
-/

namespace OMA.S_mo_478101

open Filter MeasureTheory
open scoped Topology

/-- Real Euclidean space with `n` coordinates. -/
abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real Lebesgue square-integrable functions modulo almost-everywhere equality. -/
noncomputable abbrev L2 (n : ℕ) := Lp ℝ 2 (volume : Measure (Domain n))

/-- Continuous representatives of real-valued Bessel-potential Sobolev functions. -/
def Sobolev (n : ℕ) (s : ℝ) :=
  { u : C(Domain n, ℝ) //
    ∃ g : Lp ℂ 2 (volume : Measure (Domain n)),
      ((fun x => Complex.ofReal (u x)) =ᵐ[volume] g) ∧
        TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution g) }

/-- Smooth, compactly supported real functions on the whole Euclidean space. -/
abbrev SmoothTest (n : ℕ) := TestFunction (⊤ : TopologicalSpace.Opens (Domain n)) ℝ ⊤

/-- The denominator of dyadic coordinates at source index `k + 1`. -/
def dyadicDenominator (k : ℕ) : ℕ := 2 ^ (k + 1)

/-- The integer coordinate numerators in the source cube of radius `k + 1`. -/
def dyadicIndices (k : ℕ) : Finset ℤ :=
  let bound := (k + 1) * dyadicDenominator k
  (Finset.range (2 * bound + 1)).image (fun j : ℕ => (j : ℤ) - (bound : ℤ))

/-- The lattice inside the closed cube at source index `k + 1`. -/
def lattice (n k : ℕ) : Set (Domain n) :=
  { x | ∀ i, ∃ z ∈ dyadicIndices k, x i = (z : ℝ) / (dyadicDenominator k : ℝ) }

/-- The Sobolev functions vanishing at every point of the lattice. -/
def latticeVanishing (n : ℕ) (s : ℝ) (k : ℕ) : Set (Sobolev n s) :=
  { u | ∀ x ∈ lattice n k, u.val x = 0 }

theorem main :
    ∀ (n : ℕ) (s : ℝ), ((n : ℝ) / 2 < s →
      ∃ (J : ℕ → L2 n → Sobolev n s) (ρ : ℕ → SmoothTest n)
        (V : ℕ → ClosedSubmodule ℝ (L2 n)),
        (∀ φ : SmoothTest n,
          Tendsto (fun k => ∫ x, ρ k x * φ x ∂volume) atTop (𝓝 (φ 0))) ∧
        (∀ k f x, (J k f).val x =
          convolution (ρ k : Domain n → ℝ) (f : Domain n → ℝ)
            (ContinuousLinearMap.mul ℝ ℝ) volume x) ∧
        (∀ k f, (f ∈ V k ↔ J k f ∈ latticeVanishing n s k)) ∧
        (∀ f, Tendsto (fun k => (V k).toSubmodule.starProjection f) atTop (𝓝 0))) := by
  sorry

end OMA.S_mo_478101
