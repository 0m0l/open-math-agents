import Mathlib

/-!
For independent uniform choices from the integer range 2 through n,
the zeros of successive derivatives do not always move inward, even
after one allows the disappearance of one zero per frame. Almost surely
arbitrarily late pairs of frames have arbitrarily many distinct zeros
in a fixed disk followed by no zeros in any prescribed larger disk.
This prevents a consistent inward labeling of the proposed kind.
Quantization of an independent uniform unit-interval sample gives the
integer coefficient at each degree n+2. The first two degrees have no
effect on successive high derivatives. The witnesses come from locally
uniform approximation to an exponential minus a constant and its derivative.

Source: https://mathoverflow.net/questions/319541
Credit: @dzako.
-/

namespace OMA.S_mo_319541

open MeasureTheory Filter
open scoped unitInterval

noncomputable section

abbrev Sample := ℕ → unitInterval
def law : Measure Sample := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))
def coeff (ω : Sample) (n : ℕ) : ℕ := 2+min n ⌊((n:ℝ)+1)*(ω n : ℝ)⌋₊
def frame (ω : Sample) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (coeff ω (k+n) : ℂ)*z^n/(n.factorial:ℂ)
def model (z : ℂ) : ℂ := Complex.exp z/2-1/4

theorem main :
    (∀ (ω : Sample) (k : ℕ) (z : ℂ),
      HasDerivAt (frame ω k) (frame ω (k+1) z) z) ∧
    ∀ᵐ ω ∂law,
      (∀ R ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
        ∀ z : ℂ, ‖z‖ ≤ R →
          ‖frame ω k z/((k:ℂ)+1)-model z‖ < ε ∧
          ‖frame ω (k+1) z/((k:ℂ)+1)-Complex.exp z/2‖ < ε) ∧
      ∀ M : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ S : ℝ, R ≤ S → ∃ᶠ k in atTop,
        (∃ roots : Fin M → ℂ, Function.Injective roots ∧
          ∀ j, ‖roots j‖ ≤ R ∧ frame ω k (roots j) = 0) ∧
        ∀ z : ℂ, ‖z‖ ≤ S → frame ω (k+1) z ≠ 0 := by
  sorry

end

end OMA.S_mo_319541
