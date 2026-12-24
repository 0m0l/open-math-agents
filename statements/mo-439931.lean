import Mathlib

/-!
# A common denominator for the standard intertwining integral on SL₂

Source: https://mathoverflow.net/questions/439931/meaning-of-the-meromorphic-continuation-of-intertwining-operators

Fix a non-Archimedean local field and a quasi-character. For the unramified twists
of normalized induction on SL₂, one nonzero Laurent polynomial in the twist parameter
clears the poles of the intertwining integral for every standard section and every
group element. We express continuation as agreement with an entire function after
multiplication, on the domain where the original integral converges absolutely.

Use coordinates adapted to the split torus and the first Borel. The first Borel is
upper triangular, and the second is either equal to it or lower triangular. For
the equal Borels the integral over the trivial quotient is evaluation. For the
opposite Borels the quotient is the additive field with its Haar measure.

The field uses its normalized absolute value as its norm, with `q` equal to the
norm of an inverse uniformizer. The measure scaling hypothesis records the
normalization of that absolute value. The twist parameter used here is `q⁻ˢ`.
Ordinary polynomials in this parameter suffice, since one can clear negative
powers of it by multiplication by a nowhere-zero monomial.
-/

namespace OMA.S_mo_439931

open MeasureTheory
open scoped MatrixGroups

abbrev G (F : Type*) [CommRing F] := SL(2, F)

def lower {F : Type*} [Field F] (x : F) : G F :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

def upper {F : Type*} [Field F] (a : Fˣ) (b : F) : G F :=
  ⟨!![(a : F), b; 0, (↑a : F)⁻¹], by simp [Matrix.det_fin_two, Units.ne_zero]⟩

def rowNorm {F : Type*} [NormedField F] (g : G F) : ℝ :=
  max ‖g 1 0‖ ‖g 1 1‖

/-- A smooth vector in the normalized induction of the fixed character. -/
def IsSection {F : Type*} [NormedField F] (χ : Fˣ →* ℂˣ) (f : G F → ℂ) : Prop :=
  IsLocallyConstant f ∧
    ∀ (a : Fˣ) (b : F) (g : G F),
      f (upper a b * g) = ((‖(a : F)‖ : ℝ) : ℂ) * (χ a : ℂ) * f g

/-- The standard section, constant on the maximal compact subgroup as the twist
varies in the sense that its restriction there is independent of the twist.
The inverse bottom-row norm gives the absolute value of the torus coordinate. -/
noncomputable def twist {F : Type*} [NormedField F] (f : G F → ℂ) (s : ℂ) (g : G F) : ℂ :=
  Complex.exp (-s * (Real.log (rowNorm g) : ℂ)) * f g

noncomputable def parameter (q : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log q : ℂ))

theorem main :
    ∀ {F : Type*} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
    (ρ : Fˣ) (hq : 1 < ‖(ρ : F)‖)
    (hscale : μ.map (fun x : F => (ρ : F) * x) = ENNReal.ofReal ‖(ρ : F)‖⁻¹ • μ)
    (χ : Fˣ →* ℂˣ) (hχ : IsLocallyConstant fun a : Fˣ => (χ a : ℂ))
    (sameBorel : Bool),
    ∃ a : Polynomial ℂ, a ≠ 0 ∧
      ∀ (f : G F → ℂ), IsSection χ f → ∀ g : G F,
        ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
          ∀ s : ℂ, (sameBorel = false → Integrable (fun x => twist f s (lower x * g)) μ) →
            H s = a.eval (parameter ‖(ρ : F)‖ s) *
              (if sameBorel then twist f s g else ∫ x, twist f s (lower x * g) ∂μ) := by
  sorry

end OMA.S_mo_439931
