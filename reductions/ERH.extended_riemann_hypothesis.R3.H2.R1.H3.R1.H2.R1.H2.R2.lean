import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Descent to Galois number fields via the normal closure (`3 / 4 < Re s ≤ 31 / 32`)

`ERH.extended_riemann_hypothesis.R3.H2.R1.H3.R1.H2.R1.H2` asks that every Dedekind zeta
continuation `Z` of every number field `K` is zero-free on the upper half-strip
`3 / 4 < Re s ≤ 31 / 32`, `0 ≤ Im s`.

This file proves that it suffices to treat number fields that are Galois over `ℚ`, granted the
Aramata–Brauer divisibility `ζ_K ∣ ζ_L` for Galois pairs.  The proof builds the normal closure `L`
of `K / ℚ` inside an algebraic closure of `K`: it is normal and finite over `ℚ`, hence a Galois
number field, and Galois over `K` by the tower property.  If `ζ_L = ζ_K · F` on `Re s > 1` with
`F` entire, then `Z · F` is a Dedekind zeta continuation for `L`, so a zero of `Z` in the
half-strip would be a zero of a continuation of `ζ_L` there.

* `H1`: the half-strip statement for number fields Galois over `ℚ`;
* `H2`: the Aramata–Brauer divisibility for Galois pairs `K ⊆ L` with `L / ℚ` Galois.
-/

open NumberField

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R2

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

/-- Zero-freeness on the upper half-strip `3 / 4 < Re s ≤ 31 / 32` for Galois number fields. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (Z : ℂ → ℂ), ERH.IsDedekindZeta L Z →
    ∀ s : ℂ, 3 / 4 < s.re → s.re ≤ 31 / 32 → 0 ≤ s.im → Z s ≠ 0

/-- Aramata–Brauer: for a Galois pair `K ⊆ L` with `L / ℚ` Galois, `ζ_L / ζ_K` is entire. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsGalois ℚ L],
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, 1 < z.re → dedekindZeta L z = dedekindZeta K z * F z

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ Z hZ s hre hle him hzero
  obtain ⟨L, iF, iN, iA, iGK, iGQ⟩ := galoisClosure_exists K
  obtain ⟨F, hF, hEq⟩ := h2 K L
  have hZL : ERH.IsDedekindZeta L (fun z => Z z * F z) := by
    refine ⟨hZ.1.mul hF.differentiableOn, fun z hz => ?_⟩
    simp only
    rw [hZ.2 z hz, hEq z hz]
  exact h1 L (fun z => Z z * F z) hZL s hre hle him (by simp [hzero])

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H3_R1_H2_R1_H2_R2
