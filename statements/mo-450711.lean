import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OMA.S_mo_450711

open Module

/-!
# MO 450711. Expected dimension for pairs of bundles

We answer the independent expected-dimension question on the stable
loci (nonempty, genus at least two). This is the determinantal
expectation, not a claim of transversality or nonemptiness.

Use the standard two-term presentation of cohomology on a curve.
On a chart with universal bundles, twist F = E₂ᵛ ⊗ E₁ by a sufficiently
large effective divisor T to kill H¹(F(T)). Then the restriction map
H⁰(F(T)) → H⁰(F(T)|T) has kernel Hom(E₂,E₁) by the divisor sequence.
Its source minus target dimension is χ(F) by Riemann–Roch. The ambient
dimension uses the usual stable bundle formula dim U(r,d) = r²(g−1)+1.

For the expected codimension one varies the restriction matrix freely.
On a chart with an invertible minor of size source dimension minus k,
identify its two coordinate spaces by that minor. This leaves precisely
the block map below, with K of dimension k. We prove that the rank
condition is a graph in the entire D coordinate, so its independent
equations number dim Hom(K,H). This computes the expected dimension
even if the actual family has excess dimension. The chart concerns
k ≥ χ, the nonautomatic range. Below it the kernel automatically has
dimension at least k by rank-nullity and the locus is the full product.
-/

def chi (g r₁ r₂ : ℕ) (d₁ d₂ : ℤ) : ℤ :=
  r₂ * d₁ - r₁ * d₂ + (r₁ : ℤ) * r₂ * (1 - (g : ℤ))

def ambient (g r₁ r₂ : ℕ) : ℤ :=
  ((r₁ : ℤ) * r₁ + (r₂ : ℤ) * r₂) * ((g : ℤ) - 1) + 2

variable {U K H : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup K] [Module ℂ K] [AddCommGroup H] [Module ℂ H]

noncomputable def block (B : K →ₗ[ℂ] U) (C : U →ₗ[ℂ] H) (D : K →ₗ[ℂ] H) :
    U × K →ₗ[ℂ] U × H :=
  (LinearMap.fst ℂ U K + B.comp (LinearMap.snd ℂ U K)).prod
    (C.comp (LinearMap.fst ℂ U K) + D.comp (LinearMap.snd ℂ U K))

theorem main :
    ∀ (U K H : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K]
      [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
      (B : K →ₗ[ℂ] U) (C : U →ₗ[ℂ] H) (D : K →ₗ[ℂ] H)
      (g r₁ r₂ k : ℕ) (d₁ d₂ : ℤ),
      finrank ℂ K = k →
      (finrank ℂ K : ℤ) - finrank ℂ H = chi g r₁ r₂ d₁ d₂ →
      (k ≤ finrank ℂ (LinearMap.ker (block B C D)) ↔ D = C.comp B) ∧
      ambient g r₁ r₂ - finrank ℂ ((Fin k × Fin (finrank ℂ H)) → ℂ) =
        ambient g r₁ r₂ - (k : ℤ) * ((k : ℤ) - chi g r₁ r₂ d₁ d₂) := by
  sorry

end OMA.S_mo_450711
