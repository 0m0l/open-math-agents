import Mathlib

/-!
# Canonical `G`-equivariant orthogonal complement of `α* : ℝ[J] → ℝ[K]`

Source: https://mathoverflow.net/questions/206789 (question body).
Given a finite group `G` and a surjective `G`-equivariant map `α : K → J` of finite `G`-sets,
the question defines the suspension map between permutation representation spheres using the
canonical orthogonal complement of the pullback inclusion `α* : ℝ[J] → ℝ[K]`, and asks when the
resulting map on `G`-fixed points of equivariant loop spaces admits a retraction.

Here we formalize the exact underlying `G`-representation decomposition from the question setup:
for any group `G`, any finite `G`-sets `K` and `J`, and any surjective `G`-equivariant map
`α : K → J`, equipping `J → ℝ` and `K → ℝ` with their standard `G`-invariant dot products
`⟪f, g⟫ = ∑ x, f x * g x` and left action `(g • f) x = f (g⁻¹ • x)`:
1. The pullback `pull : (J → ℝ) →ₗ[ℝ] (K → ℝ)`, `f ↦ f ∘ α`, is injective and `G`-equivariant.
2. The fiber-average map `avg : (K → ℝ) →ₗ[ℝ] (J → ℝ)`,
   `(avg f) j = (∑ k with α k = j, f k) / |{k | α k = j}|`, is `G`-equivariant and is a linear
   retraction of `pull` (`avg (pull f) = f`).
3. The orthogonal complement `W := {f : K → ℝ | ∀ j : J, ∑ k with α k = j, f k = 0}` equals
   `avg.ker`, is `G`-invariant, is orthogonal to `pull.range`, gives a direct-sum decomposition
   `IsCompl pull.range W`, and has `Module.finrank ℝ W = Fintype.card K - Fintype.card J`.

Not stated here: the equivariant loop/suspension spaces `Ω^J Σ^J X`, the Tom Dieck splitting, or
the topological retraction question on `G`-fixed points.

Credit: @yhay81
-/

namespace OMA.S_mo_206789

open Finset

theorem main :
    ∀ (G K J : Type*) [Group G] [Fintype K] [Fintype J] [DecidableEq J]
      [MulAction G K] [MulAction G J]
      (α : K → J), Function.Surjective α → (∀ (g : G) (k : K), α (g • k) = g • α k) →
      let pull : (J → ℝ) →ₗ[ℝ] (K → ℝ) := {
        toFun := fun f k => f (α k)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      let avg : (K → ℝ) →ₗ[ℝ] (J → ℝ) := {
        toFun := fun f j =>
          (∑ k ∈ univ.filter (fun k => α k = j), f k) /
            ((univ.filter (fun k => α k = j)).card : ℝ)
        map_add' := fun f₁ f₂ => by
          ext j; simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
        map_smul' := fun r f => by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
            mul_div_assoc]
      }
      let W : Submodule ℝ (K → ℝ) := avg.ker
      Function.Injective pull ∧
      (∀ (g : G) (f : J → ℝ) (k : K), pull (fun j => f (g⁻¹ • j)) k = pull f (g⁻¹ • k)) ∧
      (∀ (g : G) (f : K → ℝ) (j : J), avg (fun k => f (g⁻¹ • k)) j = avg f (g⁻¹ • j)) ∧
      (∀ f : J → ℝ, avg (pull f) = f) ∧
      (∀ f : K → ℝ, f ∈ W ↔ ∀ j : J, ∑ k ∈ univ.filter (fun k => α k = j), f k = 0) ∧
      (∀ (g : G) (f : K → ℝ), f ∈ W → (fun k => f (g⁻¹ • k)) ∈ W) ∧
      (∀ (f₁ : J → ℝ) (f₂ : K → ℝ), f₂ ∈ W → ∑ k : K, pull f₁ k * f₂ k = 0) ∧
      IsCompl (LinearMap.range pull) W ∧
      Module.finrank ℝ W = Fintype.card K - Fintype.card J := by
  sorry

end OMA.S_mo_206789
