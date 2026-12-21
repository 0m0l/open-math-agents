import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Is this double integral of Fourier series always real?

Source: https://mathoverflow.net/questions/281083

The question explicitly asserts existence of the iterated integral. Fourier series
are summed in their natural order. The integral convention below includes the
Lebesgue integral and the ordinary improper integral, with separate one-sided
limits at singularities. Existence of the inner integral is an almost-everywhere
condition in the outer variable.
-/

namespace OMA.S_mo_281083

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

/-- A finite integral on the open interval `D`, with endpoint filters `l` and `r`.
For the improper integral the continuous indefinite integral `P` records the finite
one-sided limits at interior singularities. The exceptional points may accumulate
at the endpoints. On every absolutely integrable compact subinterval its increment
is the usual integral. -/
def HasOrdinaryIntegral (g : ℝ → ℂ) (D : Set ℝ) (l r : Filter ℝ) (z : ℂ) : Prop :=
  (IntegrableOn g D ∧ (∫ x in D, g x) = z) ∨
  ∃ P : ℝ → ℂ, ContinuousOn P D ∧
    (∀ a ∈ D, ∀ b ∈ D, {x ∈ Icc a b | ¬ IntegrableAtFilter g (𝓝 x)}.Finite) ∧
    (∀ a ∈ D, ∀ b ∈ D, a ≤ b → IntervalIntegrable g volume a b →
      (∫ x in a..b, g x) = P b - P a) ∧
    Tendsto P l (𝓝 0) ∧ Tendsto P r (𝓝 z)

/-- The `n`th term has frequency `n+1` since `ℕ` starts at zero. -/
noncomputable def fourierTerm (f : ℝ → ℂ) (x y : ℝ) (n : ℕ) : ℂ :=
  f ((n + 1 : ℕ) * x) * Complex.exp ((2 * Real.pi * (n + 1 : ℕ) * y : ℝ) * Complex.I)

noncomputable def weightedTerm (f : ℝ → ℂ) (x y : ℝ) (n : ℕ) : ℂ :=
  (((n + 1 : ℕ) * x : ℝ) : ℂ) ^ 2 * fourierTerm f x y n

noncomputable def integrand (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (∑'[SummationFilter.conditional ℕ] n, weightedTerm f x y n) *
    ∑'[SummationFilter.conditional ℕ] n, conj (fourierTerm f x y n)

theorem main :
    ∀ f : ℝ → ℂ, Tendsto (fun x : ℝ => f x / (x : ℂ)) (𝓝[>] 0) (𝓝 1) →
      HasOrdinaryIntegral f (Ioi 0) (𝓝[>] 0) atTop 0 →
      HasOrdinaryIntegral (fun x : ℝ => (x : ℂ) ^ 2 * f x) (Ioi 0) (𝓝[>] 0) atTop 0 →
      ∃ (J : ℝ → ℂ) (I : ℝ),
        (∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
          (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
            Summable (weightedTerm f x y) (SummationFilter.conditional ℕ) ∧
              Summable (fun n => conj (fourierTerm f x y n)) (SummationFilter.conditional ℕ)) ∧
          HasOrdinaryIntegral (fun x => integrand f x y) (Ioi 0) (𝓝[>] 0) atTop (J y)) ∧
        HasOrdinaryIntegral J (Ioo 0 1) (𝓝[>] 0) (𝓝[<] 1) (I : ℂ) := by
  sorry

end OMA.S_mo_281083
