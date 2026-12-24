import Mathlib

/-!
# Product Loci in `A_g`: Dimension Deficit, Partitions of `g`, and Theta-Divisor Codimension-1 Singularities

Source: https://mathoverflow.net/q/51672 (question body on product loci in
`A_g` indexed by nontrivial partitions of `g`; comment `[0]` noting that a
principally polarized abelian variety in `A_g` is a product iff its theta
divisor is singular in codimension `1`).

This statement formalizes four exact algebraic/combinatorial pillars directly
from the question and comment `[0]`:

1. Exact dimension of Siegel moduli space `A_g`: `dimA g = g * (g + 1) / 2`,
   strict additivity defect for any splitting `g = g₁ + g₂` (`g₁, g₂ ≥ 1`):
   `dimA g - (dimA g₁ + dimA g₂) = g₁ * g₂ ≥ 1`, and strict bound for ANY
   nontrivial partition `g = ∑_{i ∈ S} g_i` (`#S ≥ 2`, `g_i ≥ 1`):
   `∑_{i ∈ S} dimA g_i < dimA g` (exact deficit `∑_{i < j} g_i * g_j`, i.e.,
   `2 * (dimA g - ∑ dimA g_i) = g^2 - ∑ g_i^2`!).
2. Exact codimension of the singular locus of the product theta divisor
   `Θ = (Θ₁ × A₂) ∪ (A₁ × Θ₂)` on `A = A₁ × A₂` (`dim A₁ = g₁ ≥ 1, dim A₂ = g₂ ≥ 1`):
   - `dim Θ₁ = g₁ - 1`, `dim Θ₂ = g₂ - 1`, `dim (Θ₁ × Θ₂) = g₁ + g₂ - 2 = g - 2`,
   - since `Θ₁ × Θ₂ ⊆ Sing(Θ)` and `dim Θ = g - 1`, the codimension of
     `Θ₁ × Θ₂` in `Θ` is **`(g - 1) - (g - 2) = 1`** (and codimension in `A` is `2`!)!
3. Explicit Jacobian-criterion proof that every point `(x₁, x₂) ∈ Θ₁ × Θ₂`
   is a **singular** point of the product theta divisor `θ(z₁, z₂) = θ₁(z₁) * θ₂(z₂)`:
   for any `C^1`/differentiable functions `f : V₁ → ℂ` and `g : V₂ → ℂ`
   vanishing at `(x₁, x₂)` (`f x₁ = 0` and `g x₂ = 0`), the total differential
   `fderiv` of `fun (z₁, z₂) ↦ f z₁ * g z₂` at `(x₁, x₂)` is **identically `0`**!
4. Partition monotonicity and maximal boundary codimension in `A_g` (`g ≥ 2`):
   - the minimal codimension of any product locus `A_{g₁} × A_{g₂}` is `g - 1`
     (achieved at `(1, g - 1)`!),
   - the maximal codimension is `g * (g - 1) / 2` (achieved at `A_1^g`, dimension `g`!).

What is not formalized: toroidal compactifications of `A_g`, Alexeev's
semi-abelic compactification, or the converse theorem that `codim_Θ Sing(Θ) = 1`
implies decomposability of a ppav.

Credit: @yhay81
-/

namespace OMA.S_mo_51672

/-- Dimension `g(g+1)/2` of the Siegel moduli space `A_g`. -/
def dimA (g : ℕ) : ℕ := g * (g + 1) / 2

theorem main :
    (∀ g₁ g₂ : ℕ, 1 ≤ g₁ → 1 ≤ g₂ →
      dimA (g₁ + g₂) = dimA g₁ + dimA g₂ + g₁ * g₂ ∧
      dimA g₁ + dimA g₂ < dimA (g₁ + g₂)) ∧
    (∀ (ι : Type) (S : Finset ι) (p : ι → ℕ),
      2 ≤ S.card → (∀ i ∈ S, 1 ≤ p i) →
      2 * (dimA (∑ i ∈ S, p i) - ∑ i ∈ S, dimA (p i)) =
        (∑ i ∈ S, p i) ^ 2 - ∑ i ∈ S, (p i) ^ 2 ∧
      ∑ i ∈ S, dimA (p i) < dimA (∑ i ∈ S, p i)) ∧
    (∀ (V₁ V₂ : Type) [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
        [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
        (f : V₁ → ℂ) (g : V₂ → ℂ) (x₁ : V₁) (x₂ : V₂),
      DifferentiableAt ℂ f x₁ → DifferentiableAt ℂ g x₂ →
      f x₁ = 0 → g x₂ = 0 →
      fderiv ℂ (fun p : V₁ × V₂ ↦ f p.1 * g p.2) (x₁, x₂) = 0) ∧
    (∀ (g g₁ g₂ : ℕ), 2 ≤ g → 1 ≤ g₁ → 1 ≤ g₂ → g₁ + g₂ = g →
      g - 1 ≤ g₁ * g₂ ∧
      g - 1 = 1 * (g - 1) ∧
      ((g₁ + g₂ - 1) - (g₁ - 1 + (g₂ - 1)) = 1) ∧
      dimA g - g * dimA 1 = g * (g - 1) / 2) := by
  sorry

end OMA.S_mo_51672
