import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Infinite divisibility of generalized Gaussian distributions

Source: Goulifet, https://mathoverflow.net/questions/166272 (15 May 2014).
Credit: @DanielSiwecki (AI-assisted).

The complete characterization is Theorem 5 in Analytical properties of
 generalized Gaussian distributions (2018), DOI 10.1186/s40488-018-0088-5.
The symmetric density proportional to exp(-|x|^p) defines an infinitely
 divisible law precisely for 0 < p <= 1 or p = 2. For 0 < p <= 1, the
 density on the positive axis is completely monotone; the corresponding
 symmetric distribution is infinitely divisible. For p > 1 the tail
 decays too rapidly for a non-Gaussian infinitely divisible law. The
 case p = 2 is Gaussian. Positive definiteness of the density kernel
 alone does not imply infinite divisibility of the distribution.
The cited paper uses a scale convention that is equivalent by rescaling.
We normalize by the integral of the density and define divisibility
 via the pushforward of a finite product probability measure under sum.
This is a statement of an existing theorem, not a checked formal proof.
-/

namespace OMA.S_mo_166272

open MeasureTheory

noncomputable def kernel (p x : Real) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(Real.rpow (abs x) p)))

noncomputable def law (p : Real) : Measure Real :=
  volume.withDensity (fun x => kernel p x / lintegral volume (kernel p))

def infinitelyDivisible (mu : Measure Real) : Prop :=
  IsProbabilityMeasure mu /\ forall n : Nat, 0 < n ->
    exists nu : Measure Real, IsProbabilityMeasure nu /\
      Measure.map (fun x : Fin n -> Real => Finset.univ.sum x)
        (Measure.pi (fun _ : Fin n => nu)) = mu

theorem main : forall p : Real, 0 < p ->
    (infinitelyDivisible (law p) <-> p <= 1 \/ p = 2) := by
  sorry

end OMA.S_mo_166272