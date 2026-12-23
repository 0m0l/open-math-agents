import Mathlib

/-!
# MathOverflow 52945: weighted stable local limit convergence

Source: https://mathoverflow.net/questions/52945
The question: for centered aperiodic integer-valued iid variables in the domain of
attraction of an α-stable law, "Is there an analog of this strong local limit theorem
in the case 1 < α < 2? For instance, is it true that" the local limit approximation
converges uniformly even after multiplication by the maximum of one and the α-power of
the normalized lattice position, lim_n sup_k (1 ∨ k^α/B_n^α) |B_n P[S_n = k] - g(k/B_n)| = 0?

What is formalized: only the displayed, precise candidate. `main` states that this
weighted estimate holds for every such law with 1 < α < 2, and it is proved FALSE (a
centered, aperiodic counterexample with index 3/2 whose tail mass is concentrated on
sparse atoms, so k^α P[X = k] is unbounded and the weighted error is unbounded for every
n). NOT addressed: whether some other strong local limit theorem holds for 1 < α < 2 (for
instance with a different weight, or under extra local regularity of P[X = k] such as in
Doney's local large deviation results); the open-ended "Is there an analog" is not
formalized beyond this candidate.

The absolute lattice position is used for the real power, as in the
display where the supremum is over all integers.

The law of a sum is the pushforward of the finite product law. Attraction
is weak convergence of the scaled sum laws in ProbabilityMeasure.
Aperiodicity means that the positive atoms are not contained in one coset
of a proper nontrivial lattice. The stable law is specified by its usual
characteristic function with scale, skewness and location, and its
continuous density is written by Fourier inversion. Uniform convergence
is expressed by an eventual bound for every lattice site.
There was no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_52945

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

noncomputable def sumLaw (p : ProbabilityMeasure ℤ) (n : ℕ) : ProbabilityMeasure ℤ :=
  ProbabilityMeasure.map
    (⟨Measure.pi (fun _ : Fin n => (p : Measure ℤ)), inferInstance⟩ :
      ProbabilityMeasure (Fin n → ℤ))
    (f := fun x : Fin n → ℤ => ∑ i : Fin n, x i)
    ((measurable_of_countable _).aemeasurable)

noncomputable def scaledLaw (p : ProbabilityMeasure ℤ) (B : ℕ → ℝ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (sumLaw p n) (f := fun z : ℤ => (z : ℝ) / B n)
    ((measurable_of_countable _).aemeasurable)

def Aperiodic (p : ProbabilityMeasure ℤ) : Prop :=
  ¬ ∃ (a : ℤ) (d : ℕ), 1 < d ∧
    ∀ k : ℤ, (p : Measure ℤ) {k} ≠ 0 → (d : ℤ) ∣ (k - a)

def StableLaw (α : ℝ) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∃ (A β l : ℝ), 0 < A ∧ |β| ≤ 1 ∧
    ∀ t : ℝ, charFun (ν : Measure ℝ) t =
      Complex.exp (↑(-(A * |t| ^ α)) +
        Complex.I * ↑(l * t + A * |t| ^ α * β * Real.sign t * Real.tan (Real.pi * α / 2)))

noncomputable def stableDensity (ν : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ t : ℝ,
    (charFun (ν : Measure ℝ) t * Complex.exp (↑(-t * x) * Complex.I)).re)

theorem main :
    ∀ (α : ℝ) (p : ProbabilityMeasure ℤ) (B : ℕ → ℝ) (ν : ProbabilityMeasure ℝ),
      1 < α → α < 2 →
      Integrable (fun k : ℤ => (k : ℝ)) (p : Measure ℤ) →
      (∫ k : ℤ, (k : ℝ) ∂(p : Measure ℤ)) = 0 →
      Aperiodic p → (∀ n, 0 < B n) → StableLaw α ν →
      Tendsto (scaledLaw p B) atTop (𝓝 ν) →
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k : ℤ,
        max 1 (|(k : ℝ)| ^ α / (B n) ^ α) *
          |B n * (sumLaw p n : Measure ℤ).real {k} - stableDensity ν ((k : ℝ) / B n)| ≤ ε := by
  sorry

end OMA.S_mo_52945
