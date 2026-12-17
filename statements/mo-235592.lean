import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Rat.Defs

/-!
# A random question on the local family index theorem

Source: https://mathoverflow.net/questions/235592

The answer contrasts two notions of triviality for the `k`-fold direct sum of a vector bundle
`H → B` (`k ≥ 1`):
1. Topologically (in `K⁰(B)`), a class `x` is torsion (`∃ k > 0, k • x = 0`, corresponding to a
   `k`-fold direct sum being stably trivial) if and only if its image `x ⊗ 1` in `A ⊗_ℤ ℚ`
   vanishes (the Chern character `K⁰(B) ⊗ ℚ ≃ H^{even}(B; ℚ)`), which can happen for `x ≠ 0`.
2. As a bundle with connection (encoded by its parallel-transport/monodromy representation
   `ρ : G →* (V ≃ₗ[K] V)`), the `k`-fold direct sum `ρ^⊕k` (`k ≥ 1`) is trivial if and only if
   `ρ` itself is trivial.
-/

open TensorProduct

namespace OMA.S_mo_235592

/-- The `k`-fold direct sum of a group representation `ρ : G →* (V ≃ₗ[K] V)` on `Fin k → V`. -/
def directSumRep {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (k : ℕ) (ρ : G →* (V ≃ₗ[K] V)) : G →* ((Fin k → V) ≃ₗ[K] (Fin k → V)) where
  toFun g :=
    { toFun := fun v i => ρ g (v i)
      invFun := fun v i => (ρ g).symm (v i)
      left_inv := fun v => funext fun i => (ρ g).symm_apply_apply (v i)
      right_inv := fun v => funext fun i => (ρ g).apply_symm_apply (v i)
      map_add' := fun u v => funext fun i => (ρ g).map_add (u i) (v i)
      map_smul' := fun c v => funext fun i => (ρ g).map_smul c (v i) }
  map_one' := by
    ext v i
    change ρ 1 (v i) = v i
    rw [map_one]
    rfl
  map_mul' g₁ g₂ := by
    ext v i
    change ρ (g₁ * g₂) (v i) = ρ g₁ (ρ g₂ (v i))
    rw [map_mul]
    rfl

/-- Rationalization detects torsion (`x ⊗ 1 = 0` in `A ⊗_ℤ ℚ` iff `∃ k > 0, k • x = 0`, which
occurs for nonzero `x`), whereas for any monodromy representation `ρ` and any `k > 0`, the
`k`-fold direct sum `ρ^⊕k` is trivial iff `ρ` itself is trivial. -/
theorem main :
    (∀ (A : Type) [AddCommGroup A] (x : A),
      (x ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔ ∃ k : ℕ, 0 < k ∧ k • x = 0)) ∧
    (∀ (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V]
      (k : ℕ) (_ : 0 < k) (ρ : G →* (V ≃ₗ[K] V)),
      (∀ g : G, directSumRep k ρ g = LinearEquiv.refl K (Fin k → V)) ↔
      (∀ g : G, ρ g = LinearEquiv.refl K V)) := by
  sorry

end OMA.S_mo_235592
