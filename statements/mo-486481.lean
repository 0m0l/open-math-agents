import Mathlib

/-!
# Generalized real interpolation need not give a Musielak–Orlicz space

Source: https://mathoverflow.net/questions/486481
Credit: @kent234535

The question allows the Young function to depend on the spatial variable.
We refute the proposed general representation on ℝ by taking A(x,t)=t⁴
for x>0 and A(x,t)=t² otherwise. The endpoint exponents are p=2 and q=4.
For each x, A(x,·) on [0,∞) is an N-function. The ratios A(x,t)/t² and
A(x,t)/t⁴ are respectively nondecreasing and nonincreasing for t>0,
so this example meets the stated growth conditions with constant one.

The generalized real K-method takes the L^a(dt/t) norm of K(t,f)/ρ(t).
Any separate power t^θ can be included in the positive function ρ. We
show failure of equality of the underlying spaces for every such ρ and
every fine exponent a, including the one in the question. The result
concerns the spatially dependent setting of the question.
-/

namespace OMA.S_mo_486481

open MeasureTheory Set
open scoped ENNReal

/-- The two endpoint functions must add up to the input almost everywhere. -/
def Decomposition (f u v : ℝ → ℝ) : Prop :=
  MemLp u 2 volume ∧ MemLp v 4 volume ∧ f =ᵐ[volume] u + v

noncomputable def peetreK (t : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  sInf { c | ∃ u v : ℝ → ℝ, Decomposition f u v ∧
    c = eLpNorm u 2 volume + ENNReal.ofReal t * eLpNorm v 4 volume }

noncomputable def timeMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal t⁻¹)

def InRealInterpolation (ρ : ℝ → ℝ) (a : ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  (∃ u v, Decomposition f u v) ∧
    MemLp (fun t => (peetreK t f).toReal / ρ t) a timeMeasure

noncomputable def young (x t : ℝ) : ℝ := if 0 < x then t ^ 4 else t ^ 2

/-- Membership via finiteness of the modular after a positive rescaling. -/
def InMusielakOrlicz (f : ℝ → ℝ) : Prop :=
  AEMeasurable f volume ∧ ∃ c : ℝ, 0 < c ∧
    Integrable (fun x => young x (|f x| / c)) volume

theorem main :
    ∀ (ρ : ℝ → ℝ) (a : ℝ≥0∞), (∀ t > 0, 0 < ρ t) →
      ¬ ∀ f : ℝ → ℝ, InRealInterpolation ρ a f ↔ InMusielakOrlicz f := by
  sorry

end OMA.S_mo_486481
