import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic

/-!
# Einstein metrics on spheres

Source: https://mathoverflow.net/questions/425165

In the comments clarifying Lorentzian special holonomy, the distinction between irreducibility
and indecomposability is explained: a holonomy representation is *irreducible* if it has no
nontrivial proper invariant subspace, and *indecomposable* if it has no nontrivial proper
nondegenerate invariant subspace. Unlike the Riemannian (positive definite) case, where every
subspace is nondegenerate so irreducibility and indecomposability coincide, in Lorentzian
signature there exist reducible (non-irreducible) yet indecomposable isometry representations
preserving a parallel null line.
Here we formalize both halves:
1. For any positive definite symmetric bilinear form `B` on a real vector space `V`, every
   subspace `W ≤ V` is nondegenerate (so reducible implies decomposable).
2. On 3D Minkowski space `(ℝ³, B)` with Lorentzian form `B(x, y) = x₀ y₂ + x₂ y₀ + x₁ y₁`,
   there is a 1-parameter group of `B`-isometries `T : ℝ → (ℝ³ →ₗ[ℝ] ℝ³)` that is reducible
   (it preserves the nontrivial proper null line `ℝ · e₀`) yet indecomposable (every nonzero
   `T`-invariant nondegenerate subspace equals `⊤`).
-/

namespace OMA.S_mo_425165

/-- A subspace `W` is nondegenerate with respect to a bilinear form `B` if its radical
`W ∩ W^⊥` is trivial. -/
def IsNondegenerateOn {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : V → V → ℝ) (W : Submodule ℝ V) : Prop :=
  ∀ w ∈ W, (∀ u ∈ W, B w u = 0) → w = 0

/-- Lorentzian symmetric bilinear form of signature `(1, 2)` on `ℝ³` in null coordinates:
`B(x, y) = x₀ y₂ + x₂ y₀ + x₁ y₁`. -/
def lorentzForm (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 2 + x 2 * y 0 + x 1 * y 1

/-- Positive definiteness forces every subspace to be nondegenerate, whereas 3D Minkowski space
admits a 1-parameter group of Lorentz isometries that is reducible (preserving a null line)
yet indecomposable (no nontrivial proper invariant nondegenerate subspace). -/
theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ),
      (∀ v : V, v ≠ 0 → 0 < B v v) →
      ∀ W : Submodule ℝ V, IsNondegenerateOn B W) ∧
    (∃ T : ℝ → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ t x y, lorentzForm (T t x) (T t y) = lorentzForm x y) ∧
      (T 0 = LinearMap.id ∧ ∀ s t, T (s + t) = (T s).comp (T t)) ∧
      (∃ L : Submodule ℝ (Fin 3 → ℝ),
        L ≠ ⊥ ∧ L ≠ ⊤ ∧ (∀ t, ∀ v ∈ L, T t v ∈ L) ∧ (∀ v ∈ L, lorentzForm v v = 0)) ∧
      (∀ W : Submodule ℝ (Fin 3 → ℝ),
        (∀ t, ∀ v ∈ W, T t v ∈ W) → IsNondegenerateOn lorentzForm W → W ≠ ⊥ → W = ⊤)) := by
  sorry

end OMA.S_mo_425165
