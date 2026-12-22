import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
Source: https://mathoverflow.net/questions/211693/about-norm-on-h-frac-12m-times-0-1

Let `X = M × {0, 1}` be the disjoint union of two copies of a compact smooth manifold `M`,
so that `L^2(X) = L^2(M) ⊕_2 L^2(M)` and `H^1(X) = H^1(M) ⊕_2 H^1(M)` as Hilbert/normed
spaces. The question asks whether the real interpolation norm `(L^2(X), H^1(X))_{1/2, 2}`
(defined via the J-method or equivalently the K-method) satisfies the Pythagorean identity
  `‖u‖_{H^{1/2}(X)}^2 = ‖u(·, 0)‖_{H^{1/2}(M)}^2 + ‖u(·, 1)‖_{H^{1/2}(M)}^2`.

We prove that for any compatible couple `(A₀, A₁)` of real normed spaces (given by a linear
embedding `ι : A₁ →ₗ[ℝ] A₀`), any real parameter `θ : ℝ` (in particular `θ = 1/2`), and any
`(u₀, u₁) ∈ A₀ × A₀`:
1. The discrete `J_2`-method squared norm on the `l^2`-direct sum couple
   `(A₀ ⊕_2 A₀, A₁ ⊕_2 A₁)` splits exactly as the sum of the squared norms of `u₀` and `u₁`.
2. The continuous `K_2`-method squared norm on `(A₀ ⊕_2 A₀, A₁ ⊕_2 A₁)` also splits exactly
   as the sum of the squared norms of `u₀` and `u₁`.
-/

namespace OMA.S_mo_211693

open MeasureTheory

/-- The discrete `J_2`-method squared interpolation norm for a compatible couple
`ι : A₁ →ₗ[ℝ] A₀` at exponent `θ`, taking the infimum of the weighted `J_2`-energy
`∑' k : ℤ, 2^(-2*θ*k) * (‖ι (v k)‖^2 + (2^k)^2 * ‖v k‖^2)` over all representations
`HasSum (fun k => ι (v k)) u` in `A₀`. -/
noncomputable def j2NormSq {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u : A₀) : ENNReal :=
  ⨅ (v : ℤ → A₁) (_ : HasSum (fun k : ℤ => ι (v k)) u),
    ∑' k : ℤ, ENNReal.ofReal
      ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) *
        (‖ι (v k)‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖v k‖ ^ 2))

/-- The discrete `J_2`-method squared interpolation norm on the `l^2`-direct sum couple
`(A₀ ⊕_2 A₀, A₁ ⊕_2 A₁)`, representing `X = M × {0, 1}`. -/
noncomputable def j2NormSqProd {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u : A₀ × A₀) : ENNReal :=
  ⨅ (v : ℤ → A₁ × A₁) (_ : HasSum (fun k : ℤ => (ι (v k).1, ι (v k).2)) u),
    ∑' k : ℤ, ENNReal.ofReal
      ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) *
        ((‖ι (v k).1‖ ^ 2 + ‖ι (v k).2‖ ^ 2) +
          ((2 : ℝ) ^ k) ^ 2 * (‖(v k).1‖ ^ 2 + ‖(v k).2‖ ^ 2)))

/-- The squared Peetre `K_2`-functional `K_2(t, u)^2 = inf_{a₁ ∈ A₁} (‖u - ι a₁‖^2 + t^2 ‖a₁‖^2)`. -/
noncomputable def k2FuncSq {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (t : ℝ) (u : A₀) : ENNReal :=
  ⨅ a₁ : A₁, ENNReal.ofReal (‖u - ι a₁‖ ^ 2 + t ^ 2 * ‖a₁‖ ^ 2)

/-- The squared Peetre `K_2`-functional on the `l^2`-direct sum couple `(A₀ ⊕_2 A₀, A₁ ⊕_2 A₁)`. -/
noncomputable def k2FuncSqProd {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (t : ℝ) (u : A₀ × A₀) : ENNReal :=
  ⨅ a₁ : A₁ × A₁,
    ENNReal.ofReal
      ((‖u.1 - ι a₁.1‖ ^ 2 + ‖u.2 - ι a₁.2‖ ^ 2) +
        t ^ 2 * (‖a₁.1‖ ^ 2 + ‖a₁.2‖ ^ 2))

/-- The continuous `K_2`-method squared interpolation norm
`∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (-2 * θ - 1)) * K_2(t, u)^2`. -/
noncomputable def k2NormSq {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u : A₀) : ENNReal :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-2 * θ - 1)) * k2FuncSq ι t u

/-- The continuous `K_2`-method squared interpolation norm on `(A₀ ⊕_2 A₀, A₁ ⊕_2 A₁)`. -/
noncomputable def k2NormSqProd {A₀ A₁ : Type*}
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u : A₀ × A₀) : ENNReal :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-2 * θ - 1)) * k2FuncSqProd ι t u

/-- Both the discrete `J_2`-method and continuous `K_2`-method real interpolation squared norms
split additively on the `l^2`-direct sum `(A₀ ⊕_2 A₀, A₁ ⊕_2 A₁)` for every exponent `θ : ℝ`
(in particular `θ = 1/2`). -/
theorem main :
    ∀ {A₀ A₁ : Type*}
      [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
      [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
      (ι : A₁ →ₗ[ℝ] A₀) (θ : ℝ) (u₀ u₁ : A₀),
      j2NormSqProd ι θ (u₀, u₁) = j2NormSq ι θ u₀ + j2NormSq ι θ u₁ ∧
      k2NormSqProd ι θ (u₀, u₁) = k2NormSq ι θ u₀ + k2NormSq ι θ u₁ := by
  sorry

end OMA.S_mo_211693
