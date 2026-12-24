import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Source: https://mathoverflow.net/questions/461719
Credit: @Kay0k1

Two issues in estimating the angular twist. In the Gaussian field,
changing a generator by a power of i leaves its angular weight unchanged
exactly for exponents divisible by four. For admissible twists we give
a quantitative zero-free strip reduction for the logarithmic derivative.
Write s = 1 + it and let z j denote s minus a nearby zero, repeated by
multiplicity. Assume a common local partial fraction expansion at s and
s + delta with logarithmic remainder, a zero-free width delta and a
logarithmic bound at the shifted point. The same bound follows at s,
with absolute loss independent of the number of zeros. The shifted
real-part sum is controlled in the proof, not postulated.
The analytic inputs for a particular Hecke L-function are not proved.
-/
namespace OMA.S_mo_461719

noncomputable def D (L : ℂ → ℂ) (s : ℂ) := deriv L s / L s

theorem main :
    (∀ m : ℤ, (∀ (z : ℂ) (k : ℤ), (Complex.I ^ k * z) ^ m = z ^ m) ↔ (4 : ℤ) ∣ m) ∧
    ∀ (L : ℂ → ℂ) (t m C δ : ℝ) (n : ℕ) (z : Fin n → ℂ),
      let s : ℂ := 1 + t * Complex.I
      let B := C * Real.log (t^2 + m^2)
      0 < δ → (∀ j, δ ≤ (z j).re) →
      ‖D L (s + δ)‖ ≤ B →
      ‖D L (s + δ) - ∑ j, (z j + δ)⁻¹‖ ≤ B →
      ‖D L s - ∑ j, (z j)⁻¹‖ ≤ B →
      ‖D L s‖ ≤ 7 * B := by
  sorry

end OMA.S_mo_461719
