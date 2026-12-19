import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Use the Weil–Deligne definition of the local factor at a finite place,
with F the Frobenius used in that convention, I the inertia operators,
N monodromy and t = q^(-s). The factor is the reciprocal of det(1-tT)
on the inertia-fixed part of ker N. Only the Frobenius conjugation
relations are needed here. We get the coefficient formula in any basis
and show precisely when the quadratic coefficient survives. This uses
the local parameter, not a choice of representation-type labels or a
claim to construct the local Langlands correspondence.
-/
namespace OMA.S_mo_284348

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}

def fixedKernel (I : ι → Module.End ℂ V) (N : Module.End ℂ V) : Submodule ℂ V where
  carrier := {x | N x = 0 ∧ ∀ i, I i x = x}
  zero_mem' := ⟨map_zero _, fun _ => map_zero _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [map_add, hx.1, hy.1, zero_add], fun i => by rw [map_add, hx.2 i, hy.2 i]⟩
  smul_mem' := by
    intro r x hx
    exact ⟨by rw [map_smul, hx.1, smul_zero], fun i => by rw [map_smul, hx.2 i]⟩

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    Module.finrank ℂ V = 2 →
    ∀ (ι : Type) (I : ι → Module.End ℂ V) (N : Module.End ℂ V) (F : V ≃ₗ[ℂ] V),
    (∀ i, ∃ j, ∀ x, I i (F x) = F (I j x)) →
    (∃ c : ℂ, ∀ x, N (F x) = c • F (N x)) →
    ∃ T : fixedKernel I N ≃ₗ[ℂ] fixedKernel I N,
    (∀ x : fixedKernel I N, (T x : V) = F x) ∧
    ∀ (n : ℕ) (b : Module.Basis (Fin n) ℂ (fixedKernel I N)),
      let A := LinearMap.toMatrix b b T.toLinearMap
      n ≤ 2 ∧ (n = 2 ↔ N = 0 ∧ ∀ i, I i = LinearMap.id) ∧
      A.det ≠ 0 ∧
      (∀ t : ℂ, (1 - t • A).det =
        1 - A.trace * t + (if n = 2 then A.det else 0) * t^2) ∧
      (n = 0 → A.trace = 0) ∧ (n = 1 → A.trace ≠ 0) := by
  sorry

end OMA.S_mo_284348
