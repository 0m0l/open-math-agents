import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Singular translations of the three-dimensional quartic field
Source: https://mathoverflow.net/questions/481553/quasi-invariance-of-phi-34-under-translation-by-nonsmooth-shifts
Credit: @Cameron-Lyons

Yes, for every nonzero deterministic distribution on the torus.
Use the interacting measure (nonzero coupling), as in the question.

We use the Fourier test formulation, proving the implication for
every law with the unshifted field estimates below. In the application
X is the additive space of real distributions, P the algebra of real
trigonometric polynomials, I the constant Fourier coefficient and
U n the finite Fourier projector. The forms L f are the nonzero
constant multiple of distributional evaluation against f furnished
by the logarithmic term in the cubic statistic. They separate X.

The positive and negative norms are H^s and H^(-s), s = 7/8.
The three product estimates are just smooth multiplication,
H^s ⊂ L⁴ and Hölder. The second norm is dual to the first for the
integral pairing. Only attainment on polynomials is needed.

We use the unshifted cubic law in M. Hairer's First Proof solution,
§4, with a n the Wick constant and d n the positive diverging
logarithmic coefficient (absorb the sign in L). The other two
estimates are uniform tightness on the H^(-s) test ball for the
linear field and the H^s test ball for the Wick square, respectively.
These apply to deterministic tests. They do not assert sample
regularity in the dual spaces. The proof file details their derivation
from the stationary decomposition and the Gaussian estimates.

There is no regularity assumption on the shift h. The key step is
to deduce a uniform H^s bound on its cutoffs from any overlap of
the two measures, before using it in a product.
-/

namespace OMA.S_mo_481553

open Filter Set Function MeasureTheory
open scoped Classical Topology ENNReal

noncomputable section

variable {P X : Type} [CommRing P] [AddCommGroup X] [MeasurableSpace X]

def testEstimates (I : P →+ ℝ) (pos neg : P → ℝ) : Prop :=
  (∀ f, 0 ≤ pos f) ∧ (∀ f, 0 ≤ neg f) ∧
  (∀ u, ∃ f, neg f ≤ 1 ∧ I (u * f) = pos u) ∧
  ∀ f, ∃ C : ℝ, 0 < C ∧ ∀ u,
    pos (u * f) ≤ C * pos u ∧
    neg (u^2 * f) ≤ C * (pos u)^2 ∧
    |I (u^3 * f)| ≤ C * (pos u)^3

def tight (μ : Measure X) (I : P →+ ℝ) (Y : ℕ → X → P)
    (p : P → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n f,
    μ {x | K * p f < |I (Y n x * f)|} < ε

def cubic (a u : P) : P := u^3 - 3 * a * u

def cubicLaw (μ : Measure X) (I : P →+ ℝ) (U : ℕ → X →+ P)
    (a : ℕ → P) (d : ℕ → ℝ) (L : P → X →+ ℝ) : Prop :=
  Tendsto d atTop atTop ∧ (∀ h : X, h ≠ 0 → ∃ f, L f h ≠ 0) ∧
  ∀ f, ∀ᵐ x ∂μ,
    Tendsto (fun n => I (cubic (a n) (U n x) * f) / d n) atTop (𝓝 (L f x))

theorem main :
    ∀ (P X : Type) [CommRing P] [AddCommGroup X] [MeasurableSpace X]
      [MeasurableAdd X] (μ : Measure X) [IsProbabilityMeasure μ]
      (I : P →+ ℝ) (pos neg : P → ℝ) (U : ℕ → X →+ P)
      (a : ℕ → P) (d : ℕ → ℝ) (L : P → X →+ ℝ),
      testEstimates I pos neg →
      tight μ I (fun n x => U n x) neg →
      tight μ I (fun n x => (U n x)^2 - a n) pos →
      cubicLaw μ I U a d L →
      ∀ h : X, h ≠ 0 → μ ⟂ₘ μ.map (fun x => x + h) := by
  sorry

end

end OMA.S_mo_481553
