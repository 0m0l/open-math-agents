import Mathlib

/-!
# Uniquely ergodic uniformly hyperbolic invariant sets
Source: https://mathoverflow.net/questions/154486
Credit: @dzako

Does unique ergodicity force a compact uniformly hyperbolic invariant set to
be a periodic orbit or a Denjoy minimal set? With unique ergodicity in its
usual sense of a unique invariant Borel probability, there is a countably
infinite counterexample on the flat two-torus. The unique probability is
concentrated at the fixed point. Full support on the entire invariant set
would be an additional hypothesis.

The maps below are induced by mutually inverse integer linear maps on the
universal cover. Flat tangent coordinates identify the derivative everywhere
with the derivative of the lift. The two constant eigenlines split the
tangent plane, with one contracting forward and the other backward.
-/
noncomputable section
namespace OMA.S_mo_154486
open Set Filter MeasureTheory
open scoped Topology
abbrev Tor := UnitAddCircle × UnitAddCircle
abbrev Plane := ℝ × ℝ
def wrap (x : Plane) : Tor := ((x.1 : UnitAddCircle),(x.2 : UnitAddCircle))
def A (x : Plane) : Plane := (x.2,x.1+x.2)
def B (x : Plane) : Plane := (x.2-x.1,x.1)
def F (x : Tor) : Tor := (x.2,x.1+x.2)
def G (x : Tor) : Tor := (x.2-x.1,x.1)

def uniformSplitting : Prop :=
  ∃ (L : Plane →L[ℝ] Plane) (s u : ℝ), |s| < 1 ∧ 1 < |u| ∧ s ≠ u ∧
    (∀ x, HasFDerivAt A L x) ∧
    L (1,s) = s • (1,s) ∧ L (1,u) = u • (1,u) ∧
    ∀ x : Plane, ∃ a b : ℝ, x=a • (1,s)+b • (1,u)

def supportedInvariant (K : Set Tor) (μ : Measure Tor) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving F μ μ ∧ μ Kᶜ=0

theorem main : uniformSplitting ∧
    (∀ x : Plane, F (wrap x)=wrap (A x) ∧ G (wrap x)=wrap (B x)) ∧
    Function.LeftInverse G F ∧ Function.RightInverse G F ∧
    ∃ (o : ℤ → Tor) (K : Set Tor),
      Function.Injective o ∧ (∀ n, o n ≠ 0 ∧ F (o n)=o (n+1)) ∧
      Tendsto (fun n : ℕ => o n) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => o (-(n:ℤ))) atTop (𝓝 0) ∧
      K=insert 0 (range o) ∧ IsCompact K ∧ K.Countable ∧ K.Infinite ∧ F '' K=K ∧
      {μ : Measure Tor | supportedInvariant K μ} = {Measure.dirac 0} := by
  sorry
end OMA.S_mo_154486
end
