import Mathlib

/-!
Source: https://mathoverflow.net/questions/295586

The concrete conjecture in the question is that a continuous operator between
two Sobolev spaces on Euclidean space always has a global Sobolev kernel, of
some order determined by the input and output orders and the dimension.
We use the complex inhomogeneous Hilbert Sobolev spaces in Fourier coordinates:
the square of the norm integrates the squared modulus of the Fourier transform
against the weight with exponent s. On the product the squared frequency is
the sum of the two squared frequencies.

The kernel below is its Fourier transform in the output variable and inverse
Fourier transform in the input variable. Reflecting the second frequency in
this convention preserves the Sobolev weight. The integral identity tests the
kernel on bounded inputs of compact frequency support. Such tests suffice
because the weighted square-integrable kernel is square-integrable on each
compact frequency box and the operator is continuous. This formalizes the
specific Hilbert-space conjecture in the final sentence of the question.
The MathOverflow answer by thaya explains the obstruction to a kernel theorem.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_295586

open MeasureTheory

abbrev Freq (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def freqMeasure (n : ℕ) (s : ℝ) : Measure (Freq n) :=
  volume.withDensity fun x => ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s)

noncomputable abbrev Sobolev (n : ℕ) (s : ℝ) := Lp ℂ 2 (freqMeasure n s)

noncomputable def kernelMeasure (n : ℕ) (s : ℝ) : Measure (Freq n × Freq n) :=
  (volume.prod volume).withDensity fun z =>
    ENNReal.ofReal ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ s)

def Represents {n : ℕ} {a b : ℝ} (T : Sobolev n a →L[ℂ] Sobolev n b)
    (k : Freq n × Freq n → ℂ) : Prop :=
  ∀ (u : Sobolev n a) (f : Freq n → ℂ), (u : Freq n → ℂ) =ᵐ[volume] f →
    (∃ R M : ℝ, ∀ x, ‖f x‖ ≤ M ∧ (R < ‖x‖ → f x = 0)) →
    ∀ᵐ x ∂volume, T u x = ∫ y, k (x, y) * f y

theorem main : ∀ n : ℕ, 0 < n → ∀ a b : ℝ, ∃ s : ℝ,
    ∀ T : Sobolev n a →L[ℂ] Sobolev n b, ∃ k : Freq n × Freq n → ℂ,
      MemLp k 2 (kernelMeasure n s) ∧ Represents T k := by
  sorry

end OMA.S_mo_295586

