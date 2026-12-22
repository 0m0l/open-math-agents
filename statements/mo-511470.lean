import Mathlib

/-!
# Iterating a localized subelliptic estimate

Source: https://mathoverflow.net/questions/511470 (HIH, Question 2)
Credit: @samuelkahessay

Work on a relatively compact open patch where the baseline order -m and
the gain ε are uniform. U χ is the extension by zero of χu. The hypothesis
from the regularization step is a distributionally convergent sequence
with uniformly bounded H^(s+ε) norms whenever the larger cutoff is in H^s.
We write its terms as J^(-(s+ε)) zₖ with zₖ bounded in L², using the Bessel
potential J. This isolates the induction question from the commutator
estimate in Question 1. Smoothness is tested after every localization.
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped Distributions SchwartzMap ContDiff

namespace OMA.S_mo_511470

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Localizes {Ω : TopologicalSpace.Opens E} (u : 𝓓'(Ω, ℂ))
    (U : 𝓓(Ω, ℝ) → 𝓢'(E, ℂ)) : Prop :=
  ∀ (χ : 𝓓(Ω, ℝ)) (φ : E → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
    U χ ((hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hd)) =
    u ⟨fun x => χ x * φ x, χ.contDiff.mul hd, χ.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans χ.tsupport_subset⟩

theorem main : ∀ (Ω : TopologicalSpace.Opens E) (u : 𝓓'(Ω, ℂ))
    (U : 𝓓(Ω, ℝ) → 𝓢'(E, ℂ)) (m ε : ℝ),
    Localizes u U → 0 < m → 0 < ε →
    (∀ χ, MemSobolev (-m) 2 (U χ)) →
    (∀ (χ : 𝓓(Ω, ℝ)) (s : ℝ), -m ≤ s →
      ∃ ψ : 𝓓(Ω, ℝ), (∀ x ∈ tsupport χ, ψ x = 1) ∧
        (MemSobolev s 2 (U ψ) →
          ∃ (z : ℕ → Lp ℂ 2 (volume : Measure E)) (C : ℝ),
            (∀ k, ‖z k‖ ≤ C) ∧
            Tendsto (fun k => besselPotential E ℂ (-(s + ε)) (z k)) atTop (𝓝 (U χ)))) →
    ∀ χ : 𝓓(Ω, ℝ), (∀ s : ℝ, MemSobolev s 2 (U χ)) ∧
      ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧
        ∀ (φ : E → ℝ) (hd : ContDiff ℝ ∞ φ),
          HasCompactSupport φ →
          u ⟨fun x => χ x * φ x, χ.contDiff.mul hd, χ.hasCompactSupport.mul_right,
            tsupport_mul_subset_left.trans χ.tsupport_subset⟩ = ∫ x, φ x • f x := by
  sorry

end OMA.S_mo_511470
