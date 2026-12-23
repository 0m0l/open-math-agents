import Mathlib

/-!
# Convergent Lamperti drift-implicit scheme for correlated Wright–Fisher (Jacobi) diffusions

Source: https://mathoverflow.net/questions/511453/numerical-or-exact-method-for-simulating-correlated-wright-fisher-jacobi-diffu
Credit: @dr-jun

What is stated: MathOverflow 511453 asks for a provably convergent simulation method for a coupled
system of `d` one-dimensional Wright–Fisher (Jacobi) diffusion processes
  `dβ_i(t) = θ_i (μ_i - β_i(t)) dt + σ_i √(β_i(t) (β_{i,max} - β_i(t))) dW_i(t)`
on `(0, β_{i,max})` driven by arbitrarily correlated Wiener processes `⟨dW_i, dW_j⟩ = ρ_{ij} dt`.

Under the Lamperti arcsin transformation `β_i = Φ_i(y_i) = β_{i,max} sin²(y_i / 2)` on `(0, π)^d`,
the state-dependent square-root diffusion matrix transforms identically into constant additive
correlated noise `σ_i dW_i(t)` with monotone singular drift
  `b_i(y) = a_i (cos(y/2) / sin(y/2)) - c_i (sin(y/2) / cos(y/2))`,
where `a_i = θ_i μ_i / β_{i,max} - σ_i² / 4` and `c_i = θ_i (1 - μ_i / β_{i,max}) - σ_i² / 4`.

We formalize the four core analytical pillars establishing well-posedness, domain preservation,
and global stability of the Lamperti drift-implicit Euler–Maruyama method for arbitrary
correlation matrices `ρ`:
1. Exact multidimensional Itô–Lamperti generator equivalence: for every `C²` test function `f`
   on `ℝ^d`, `L_β f (Φ(y)) = L_y (f ∘ Φ)(y)` at every interior point `y ∈ (0, π)^d`.
2. Global unique strict-interior solvability of the drift-implicit step: under the Feller
   non-attainability condition `a_i > 0`, `c_i > 0`, for every step size `h > 0` and every
   arbitrary correlated increment vector `r ∈ ℝ^d`, there exists a unique `y ∈ (0, π)^d`
   solving `y_i - h b_i(y_i) = r_i` for all `i`, and its back-transform satisfies
   `0 < Φ_i(y_i) < β_{i,max}`.
3. Global strict contraction of the implicit resolvent: any two implicit solutions `y, z ∈ (0, π)^d`
   for right-hand sides `r, r' ∈ ℝ^d` satisfy
   `|y_i - z_i| ≤ |r_i - r'_i| / (1 + h (a_i + c_i) / 2)` for every coordinate `i`, uniformly in `ρ`.
4. Global Lipschitz continuity of the inverse Lamperti map: `|Φ_i(y) - Φ_i(z)| ≤ (β_{i,max} / 2) |y - z|`
   for all `y, z ∈ ℝ`, transferring additive-noise contraction directly to the original allele-frequency
   coordinates `β_i`.
-/

namespace OMA.S_mo_511453

open scoped BigOperators

noncomputable section

/-- Coordinate space `ℝ^d` for `d` coupled Wright–Fisher / Jacobi diffusions. -/
abbrev State (d : ℕ) := Fin d → ℝ

/-- Standard `i`-th coordinate basis vector in `ℝ^d`. -/
def stdBasis {d : ℕ} (i : Fin d) : State d :=
  Pi.single i 1

/-- First partial derivative `∂_i g(x)` on `ℝ^d`. -/
def partialD {d : ℕ} (i : Fin d) (g : State d → ℝ) (x : State d) : ℝ :=
  fderiv ℝ g x (stdBasis i)

/-- Second partial derivative `∂_i ∂_j g(x)` on `ℝ^d`. -/
def partialD2 {d : ℕ} (i j : Fin d) (g : State d → ℝ) (x : State d) : ℝ :=
  partialD i (partialD j g) x

/-- Lower Feller boundary parameter `a_i = θ_i μ_i / β_{i,max} - σ_i² / 4`. -/
def fellerLow (θ μ βmax σ : ℝ) : ℝ :=
  θ * μ / βmax - σ ^ 2 / 4

/-- Upper Feller boundary parameter `c_i = θ_i (1 - μ_i / β_{i,max}) - σ_i² / 4`. -/
def fellerHigh (θ μ βmax σ : ℝ) : ℝ :=
  θ * (1 - μ / βmax) - σ ^ 2 / 4

/-- Inverse Lamperti map `Φ(y) = βmax * sin²(y / 2)` mapping `(0, π)` onto `(0, βmax)`. -/
def lampertiInv (βmax y : ℝ) : ℝ :=
  βmax * (Real.sin (y / 2)) ^ 2

/-- Coordinatewise inverse Lamperti map on `ℝ^d`. -/
def lampertiMap {d : ℕ} (βmax : Fin d → ℝ) (y : State d) : State d :=
  fun i => lampertiInv (βmax i) (y i)

/-- Transformed drift `b(y) = a cos(y/2)/sin(y/2) - c sin(y/2)/cos(y/2)` in Lamperti coordinates. -/
def lampertiDrift (θ μ βmax σ y : ℝ) : ℝ :=
  fellerLow θ μ βmax σ * (Real.cos (y / 2) / Real.sin (y / 2)) -
  fellerHigh θ μ βmax σ * (Real.sin (y / 2) / Real.cos (y / 2))

/-- Infinitesimal generator `L_β f(β)` of the `d`-dimensional correlated Wright–Fisher diffusion. -/
def wfGenerator {d : ℕ} (θ μ βmax σ : Fin d → ℝ) (ρ : Fin d → Fin d → ℝ)
    (f : State d → ℝ) (β : State d) : ℝ :=
  (∑ i : Fin d, θ i * (μ i - β i) * partialD i f β) +
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    ρ i j * σ i * σ j *
      Real.sqrt (β i * (βmax i - β i)) *
      Real.sqrt (β j * (βmax j - β j)) *
      partialD2 i j f β

/-- Infinitesimal generator `L_y F(y)` of the additive-noise Lamperti SDE. -/
def lampertiGenerator {d : ℕ} (θ μ βmax σ : Fin d → ℝ) (ρ : Fin d → Fin d → ℝ)
    (F : State d → ℝ) (y : State d) : ℝ :=
  (∑ i : Fin d, lampertiDrift (θ i) (μ i) (βmax i) (σ i) (y i) * partialD i F y) +
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    ρ i j * σ i * σ j * partialD2 i j F y

theorem main :
    (∀ (d : ℕ) (θ μ βmax σ : Fin d → ℝ) (ρ : Fin d → Fin d → ℝ)
      (f : State d → ℝ) (y : State d),
      (∀ i, 0 < βmax i) →
      (∀ i, ρ i i = 1) →
      (∀ i, 0 < y i ∧ y i < Real.pi) →
      ContDiff ℝ 2 f →
      wfGenerator θ μ βmax σ ρ f (lampertiMap βmax y) =
        lampertiGenerator θ μ βmax σ ρ (fun z => f (lampertiMap βmax z)) y) ∧
    (∀ (d : ℕ) (θ μ βmax σ : Fin d → ℝ) (h : ℝ) (r : State d),
      0 < h →
      (∀ i, 0 < βmax i) →
      (∀ i, 0 < fellerLow (θ i) (μ i) (βmax i) (σ i)) →
      (∀ i, 0 < fellerHigh (θ i) (μ i) (βmax i) (σ i)) →
      ∃! y : State d,
        (∀ i, 0 < y i ∧ y i < Real.pi) ∧
        (∀ i, y i - h * lampertiDrift (θ i) (μ i) (βmax i) (σ i) (y i) = r i)) ∧
    (∀ (d : ℕ) (θ μ βmax σ : Fin d → ℝ) (h : ℝ) (y z r r' : State d),
      0 < h →
      (∀ i, 0 < fellerLow (θ i) (μ i) (βmax i) (σ i)) →
      (∀ i, 0 < fellerHigh (θ i) (μ i) (βmax i) (σ i)) →
      (∀ i, 0 < y i ∧ y i < Real.pi) →
      (∀ i, 0 < z i ∧ z i < Real.pi) →
      (∀ i, y i - h * lampertiDrift (θ i) (μ i) (βmax i) (σ i) (y i) = r i) →
      (∀ i, z i - h * lampertiDrift (θ i) (μ i) (βmax i) (σ i) (z i) = r' i) →
      ∀ i, |y i - z i| ≤ |r i - r' i| /
        (1 + h * (fellerLow (θ i) (μ i) (βmax i) (σ i) +
                  fellerHigh (θ i) (μ i) (βmax i) (σ i)) / 2)) ∧
    (∀ (βmax y z : ℝ), 0 < βmax →
      (0 < y → y < Real.pi → 0 < lampertiInv βmax y ∧ lampertiInv βmax y < βmax) ∧
      |lampertiInv βmax y - lampertiInv βmax z| ≤ (βmax / 2) * |y - z|) := by
  sorry

end

end OMA.S_mo_511453
