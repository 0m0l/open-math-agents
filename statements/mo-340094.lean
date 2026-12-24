import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Puncturing a pinching collar
Source: https://mathoverflow.net/questions/340094
Compare the collar argument at https://mathoverflow.net/a/461176.

Use the complete curvature -1 metric in the punctured conformal class.
At distance at least D from the new puncture, the new length element
lies between the old and coth(D/2) times the old. Indeed choose pointed
universal disk covers. The inclusion lifts to a map of unit disks.
The reverse change lifts on the OLD covering disk of Euclidean radius
r = tanh(D/2), since its projection misses the puncture. No embedded
ball of this radius on the surface is needed. The derivative identities
below express pullback of the metrics at the center; a,b are the two
speeds of the same parametrized curve. We derive the bounds by Schwarz.

For the limit use a marked family, including the two new cuffs as
probes in I. For surviving cuffs and transverse length probes on the cut
surface, take the old geodesic. It stays beyond the widening collar of
the pinched curve by the collar lemma. Its old length tends to its
length in the limiting pants, and r tends to one. For each new cuff
take the parallel circle at distance one on its side of the pinched
geodesic. Its old length is cosh(1) times the pinching length, tending
to zero; a fixed positive disk radius now suffices. The inequalities
for new geodesic lengths use the inclusion lower bound (zero suffices
for new cuffs) and the trial curve upper bound.

The final step uses the usual continuous recovery of the remaining
Fenchel–Nielsen coordinates from marked lengths in the cut pieces with
boundary lengths allowed to go to zero. One may take a cuff and two
transversals differing by a Dehn twist: the pants cosine laws recover
cosh of a shifted twist and of that shift plus a positive cuff length,
so both signs are determined continuously. Include both boundary copies
in the lengths. The thrice punctured sphere between them has no moduli.
No convergence of twists about the pinching cuffs is asserted.
-/

open Filter Metric Set MeasureTheory
open scoped Topology

namespace OMA.S_mo_340094

def DiskLift (u v r : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 r) ∧
    MapsTo f (ball 0 r) (closedBall (f 0) 1) ∧ v = ‖deriv f 0‖ * u

theorem main :
    (∀ a b r : ℝ, 0 ≤ a → 0 ≤ b → 0 < r →
      DiskLift b a 1 → DiskLift a b r → a ≤ b ∧ b ≤ a / r) ∧
    ∀ {I Y : Type} [TopologicalSpace Y] (a b : I → ℕ → ℝ → ℝ)
      (lo r newLen : I → ℕ → ℝ) (L R : I → ℝ) (recover : (I → ℝ) → Y),
      (∀ i, Tendsto (lo i) atTop (𝓝 (L i))) →
      (∀ i, Tendsto (fun n => ∫ t in Icc (0:ℝ) 1, a i n t) atTop (𝓝 (L i))) →
      (∀ i, Tendsto (r i) atTop (𝓝 (R i))) →
      (∀ i, 0 < R i ∧ (L i = 0 ∨ R i = 1)) →
      (∀ i, ∀ᶠ n in atTop, 0 < r i n ∧
        IntegrableOn (a i n) (Icc 0 1) ∧ IntegrableOn (b i n) (Icc 0 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a i n t ∧ DiskLift (a i n t) (b i n t) (r i n)) ∧
        lo i n ≤ newLen i n ∧ newLen i n ≤ ∫ t in Icc (0:ℝ) 1, b i n t) →
      ContinuousAt recover L →
      Tendsto (fun n i => newLen i n) atTop (𝓝 L) ∧
      Tendsto (fun n => recover (fun i => newLen i n)) atTop (𝓝 (recover L)) := by
  sorry

end OMA.S_mo_340094
