import Mathlib

/-!
# Characterizing relative entropy by local information

Source: https://mathoverflow.net/questions/311248/characterization-of-kl-divergence-for-continuous-variables

We give a local characterization on arbitrary probability spaces. At one
observation, compare two strictly positive densities. The information score
is invariant under a common change of density units and adds when a third
density is inserted as a reference. It varies continuously with the first
density at unit reference. A factor of e supplies one nat.

The divergence is expected local information under the first law. A singular
part or a nonintegrable score gives infinite divergence. The axioms determine
both the local score and the resulting divergence. A Radon–Nikodym derivative
allows continuous laws with different supports and requires no common
Lebesgue density. The proof includes the converse for the logarithmic score.

For a different, categorical characterization on standard Borel spaces see
N. Gagné and P. Panangaden, “A categorical characterization of relative
entropy on standard Borel spaces.” The expected-information interpretation is
due to S. Kullback and R. A. Leibler, “On Information and Sufficiency”
(https://doi.org/10.1214/aoms/1177729694).
-/

namespace OMA.S_mo_311248

open Real MeasureTheory Set
open scoped ENNReal

def Axioms (s : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun a => s a 1) (Ioi 0) ∧ s (exp 1) 1 = 1 ∧
  (∀ a b r : ℝ, 0 < a → 0 < b → 0 < r → s (r*a) (r*b) = s a b) ∧
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → s a c = s a b + s b c)

open scoped Classical in
noncomputable def divergence {Ω : Type*} [MeasurableSpace Ω]
    (s : ℝ → ℝ → ℝ) (μ ν : Measure Ω) : ℝ≥0∞ :=
  let info := fun x => s (μ.rnDeriv ν x).toReal 1
  if μ ≪ ν ∧ Integrable info μ then ENNReal.ofReal (∫ x, info x ∂μ) else ⊤

theorem main : ∀ s : ℝ → ℝ → ℝ,
    (Axioms s ↔ ∀ a b : ℝ, 0 < a → 0 < b → s a b = log a - log b) ∧
    (Axioms s → ∀ {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      divergence s μ ν = InformationTheory.klDiv μ ν) := by
  sorry

end OMA.S_mo_311248
