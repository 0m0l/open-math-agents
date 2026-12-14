import Mathlib

/-!
# A new characterization of Riemann-Integrability

Source: https://mathoverflow.net/questions/326830 (Mather1, 31 March 2019).
Credit: @Andyi955

Let `a < b` be real numbers, let `f : ℝ → ℝ` be bounded on `[a, b]`, and let
`θ : ℝ → ℝ` map `(0, b - a]` into `[0, 1]`. For a partition
`P : a = x₀ < x₁ < ... < xₙ = b` of `[a, b]` with subinterval lengths
`Δxₖ = xₖ - xₖ₋₁` and mesh `‖P‖ = max_k Δxₖ`, consider the `θ`-tagged Riemann sum
`∑_k f(xₖ₋₁ + θ(Δxₖ) * Δxₖ) * Δxₖ`.

If these `θ`-tagged Riemann sums converge to a finite limit `A : ℝ` as `‖P‖ → 0`,
must `f` be Riemann-integrable on `[a, b]` (in the standard sense that there exists
`I : ℝ` to which all tagged Riemann sums with arbitrary tags `tₖ ∈ [xₖ₋₁, xₖ]`
converge as `‖P‖ → 0`)?
-/

namespace OMA.S_mo_326830

/-- A partition `a = x₀ < x₁ < ... < xₙ = b` of `[a, b]` with `n ≥ 1` subintervals. -/
structure Partition (a b : ℝ) where
  n : ℕ
  n_pos : 0 < n
  pts : Fin (n + 1) → ℝ
  strictMono : StrictMono pts
  left_eq : pts 0 = a
  right_eq : pts (Fin.last n) = b

/-- The length `Δxₖ = xₖ - xₖ₋₁` of the `i`-th subinterval of `P`. -/
def Partition.step {a b : ℝ} (P : Partition a b) (i : Fin P.n) : ℝ :=
  P.pts i.succ - P.pts i.castSucc

/-- The mesh `‖P‖ = max_k Δxₖ` of a partition `P`. -/
def Partition.mesh {a b : ℝ} (P : Partition a b) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.n_pos⟩, Finset.mem_univ _⟩ (fun i => P.step i)

/-- The Riemann sum of `f` over a partition `P` with sample points `t`. -/
def taggedRiemannSum {a b : ℝ} (f : ℝ → ℝ) (P : Partition a b) (t : Fin P.n → ℝ) : ℝ :=
  ∑ i : Fin P.n, f (t i) * P.step i

/-- The `θ`-tagged Riemann sum `∑_k f(xₖ₋₁ + θ(Δxₖ) * Δxₖ) * Δxₖ`. -/
def thetaRiemannSum {a b : ℝ} (f θ : ℝ → ℝ) (P : Partition a b) : ℝ :=
  ∑ i : Fin P.n, f (P.pts i.castSucc + θ (P.step i) * P.step i) * P.step i

/-- A function `f : ℝ → ℝ` is Riemann-integrable on `[a, b]` if there exists `I : ℝ`
such that tagged Riemann sums with arbitrary tags `tᵢ ∈ [xᵢ, xᵢ₊₁]` converge to `I`
as the mesh tends to `0`. -/
def IsRiemannIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ (P : Partition a b), P.mesh < δ →
    ∀ (t : Fin P.n → ℝ), (∀ i : Fin P.n, P.pts i.castSucc ≤ t i ∧ t i ≤ P.pts i.succ) →
      |taggedRiemannSum f P t - I| < ε

/-- If `f` is bounded on `[a, b]`, `θ` maps `(0, b - a]` into `[0, 1]`, and the `θ`-tagged
Riemann sums of `f` converge to a finite limit `A` as the mesh tends to `0`, then `f` is
Riemann-integrable on `[a, b]`. -/
theorem main :
    ∀ (a b : ℝ), a < b →
      ∀ (f θ : ℝ → ℝ),
        (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) →
        (∀ x ∈ Set.Ioc 0 (b - a), θ x ∈ Set.Icc 0 1) →
        (∃ A : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ (P : Partition a b), P.mesh < δ →
          |thetaRiemannSum f θ P - A| < ε) →
        IsRiemannIntegrable f a b := by
  sorry

end OMA.S_mo_326830
