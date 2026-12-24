import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2
import Mathlib

/-!
# Aramata–Brauer step: construct the Galois closure, leave the Galois-pair quotient

`ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R2.H3` asks, for every non-Galois number field `K`,
for a number field `L` that is Galois over both `K` and `ℚ`, together with an entire `F` such that
`ζ_L = ζ_K · F` on `re z > 1`.

This file builds `L` unconditionally: it is the normal closure of `K / ℚ` inside an algebraic
closure of `K`.  The closure is normal over `ℚ` (because the algebraic closure is normal over `ℚ`),
finite over `ℚ` (because `K` is), hence a number field, Galois over `ℚ` (characteristic zero),
and Galois over `K` by the tower property.  What remains is the analytic statement for a fixed
Galois pair `K ⊆ L`.  It is split along the structure of `Gal(L/K)`:

* `H1`: `Gal(L/K)` solvable (the regime of the Uchida–van der Waall method);
* `H2`: `Gal(L/K)` not solvable (where only Brauer induction is available).
-/

open NumberField

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1

private theorem galoisClosure_exists (K : Type) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L), IsGalois ℚ L := by
  let Ω := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have : Normal ℚ Ω :=
    normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let N : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ K Ω
  have : Normal ℚ N := normalClosure.normal ℚ K Ω
  have : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ K Ω
  have : NumberField N := ⟨⟩
  have hG : IsGalois ℚ N := IsGalois.mk
  have : IsGalois K N := IsGalois.tower_top_of_isGalois ℚ K N
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, hG⟩

/-- Entire quotient `ζ_L / ζ_K` for a Galois pair with solvable `Gal(L/K)`. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsGalois ℚ L], Group.IsSolvable (L ≃ₐ[K] L) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z

/-- Entire quotient `ζ_L / ζ_K` for a Galois pair with non-solvable `Gal(L/K)`. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsGalois ℚ L], ¬ Group.IsSolvable (L ≃ₐ[K] L) →
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2.H3 := by
  intro h1 h2 K _ _ _
  obtain ⟨L, iF, iN, iA, iGK, iGQ⟩ := galoisClosure_exists K
  by_cases hs : Group.IsSolvable (L ≃ₐ[K] L)
  · obtain ⟨F, hF, hEq⟩ := h1 K L hs
    exact ⟨L, iF, iN, iA, iGK, iGQ, F, hF, hEq⟩
  · obtain ⟨F, hF, hEq⟩ := h2 K L hs
    exact ⟨L, iF, iN, iA, iGK, iGQ, F, hF, hEq⟩

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R2_H3_R1
