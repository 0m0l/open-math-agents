import Mathlib

/-!
# Symplectic form on the Clifford algebra from a skew-symmetric unit

Source: https://arxiv.org/abs/2210.13675 (Lemma `lem:spinsymp`, Section 4.1 "The Clifford algebra and GSpin").

Formalizes that for a commutative ring `R` in which `2` is not a zero divisor, a finite free
quadratic lattice `(L, Q)` over `R` with nondegenerate polar bilinear form `Q.polarBilin`, an
`R`-linear reduced trace `Trd : CliffordAlgebra Q →ₗ[R] R` that is symmetric
(`Trd (x * y) = Trd (y * x)`), reversal-invariant (`Trd (reverse x) = Trd x`), and induces a
nondegenerate pairing `(x, y) ↦ Trd (x * y)`, and a unit `δ ∈ (CliffordAlgebra Q)ˣ` with
`reverse δ = -δ`:

1. The bilinear form `ψ(x, y) = Trd (x * δ * reverse y)` is alternating and nondegenerate
   (and defines a bijection `CliffordAlgebra Q → Module.Dual R (CliffordAlgebra Q)` whenever
   `(x, y) ↦ Trd (x * y)` does).
2. For every `g ∈ GSpin(L)` (even units `g ∈ (CliffordAlgebra Q)ˣ` satisfying `g L g⁻¹ = L`,
   i.e. both `g` and `g⁻¹` preserve `range (CliffordAlgebra.ι Q)` under conjugation), the spinor
   norm `ν(g) = reverse g * g` lies in `Rˣ` and satisfies `ψ (g * x) (g * y) = ν(g) * ψ x y`
   for all `x, y`.

Notes on conventions:
- `GSpin(L)` includes evenness `g ∈ CliffordAlgebra.even Q` to match the short exact sequence
  `1 → G_m → GSpin(L) → SO(L) → 1` in the same section (without evenness, for rank 1 and
  `Q(x) = 2x^2` over `ℚ`, the unit `1 + e_1` satisfies `(1 + e_1) L (1 + e_1)⁻¹ = L` while
  `reverse (1 + e_1) * (1 + e_1) = 3 + 2 e_1 ∉ ℚ`).
- `Trd` is supplied with the three properties stated immediately before and used in the proof of
  `lem:spinsymp`, since the paper does not give an explicit construction of `Trd`.
- The reversal anti-involution `c ↦ c*` is `CliffordAlgebra.reverse`.
- `ψ` being symplectic means alternating (`LinearMap.BilinForm.IsAlt`) and nondegenerate
  (`LinearMap.Nondegenerate`), plus unimodularity when the trace pairing is unimodular.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2210_13675

theorem main :
    ∀ (R : Type) [CommRing R] (L : Type) [AddCommGroup L] [Module R L]
      [Module.Free R L] [Module.Finite R L]
      (Q : QuadraticForm R L),
      (∀ r : R, 2 * r = 0 → r = 0) →
      Q.polarBilin.Nondegenerate →
      ∀ (Trd : CliffordAlgebra Q →ₗ[R] R),
        (∀ x y : CliffordAlgebra Q, Trd (x * y) = Trd (y * x)) →
        (∀ x : CliffordAlgebra Q, Trd (CliffordAlgebra.reverse x) = Trd x) →
        (∀ x : CliffordAlgebra Q, (∀ y : CliffordAlgebra Q, Trd (x * y) = 0) → x = 0) →
        ∀ (δ : (CliffordAlgebra Q)ˣ),
          CliffordAlgebra.reverse (δ : CliffordAlgebra Q) = -(δ : CliffordAlgebra Q) →
          let ψ : LinearMap.BilinForm R (CliffordAlgebra Q) :=
            LinearMap.mk₂ R
              (fun x y => Trd (x * (δ : CliffordAlgebra Q) * CliffordAlgebra.reverse y))
              (fun x₁ x₂ y => by simp [add_mul, map_add])
              (fun r x y => by simp [mul_assoc])
              (fun x y₁ y₂ => by simp [mul_add, map_add])
              (fun r x y => by simp [map_smul])
          ψ.IsAlt ∧ ψ.Nondegenerate ∧
            (Function.Bijective
              (LinearMap.mk₂ R (fun x y => Trd (x * y))
                (fun x₁ x₂ y => by simp [add_mul, map_add])
                (fun r x y => by simp)
                (fun x y₁ y₂ => by simp [mul_add, map_add])
                (fun r x y => by simp)) →
              Function.Bijective ψ) ∧
            ∀ g : (CliffordAlgebra Q)ˣ,
              (g : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q →
              (∀ m : L,
                (g : CliffordAlgebra Q) * CliffordAlgebra.ι Q m * (↑g⁻¹ : CliffordAlgebra Q) ∈
                  LinearMap.range (CliffordAlgebra.ι Q)) →
              (∀ m : L,
                (↑g⁻¹ : CliffordAlgebra Q) * CliffordAlgebra.ι Q m * (g : CliffordAlgebra Q) ∈
                  LinearMap.range (CliffordAlgebra.ι Q)) →
              ∃ ν : Rˣ,
                CliffordAlgebra.reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) =
                  algebraMap R (CliffordAlgebra Q) (ν : R) ∧
                ∀ x y : CliffordAlgebra Q,
                  ψ ((g : CliffordAlgebra Q) * x) ((g : CliffordAlgebra Q) * y) =
                    (ν : R) * ψ x y := by
  sorry

end OMA.S_arxiv_2210_13675
