import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# The Tate uniformization is locally tropicalization
https://mathoverflow.net/questions/357694

Use the analytic uniformization in the question, E_q = G_m^an / q^ℤ.
We work in the Berkovich point model: multiplicative nonarchimedean
seminorms on K[X] extending the absolute value, with positive X-radius,
with the topology of pointwise convergence. This is the punctured
analytic affine line. The base coordinate is log|X| / log|q| modulo ℤ.

We construct the quotient relation explicitly by the analytic monomial
changes of coordinate X ↦ q^n X. On each open interval of length one,
the annulus (the full inverse image of the interval under tropicalization)
maps by an open embedding onto the entire inverse image of the base arc.
These are the uniformizing charts themselves, not arbitrary bijections
of the fibres. Transitions on their overlaps are the indicated rescalings.
All radii occur by the Gauss seminorms.

This is the local tropical torus model meant by a nonarchimedean SYZ
fibration here. It need not be a locally trivial bundle of circles.
The input is the analytic quotient description of the Tate curve, not
an equation of an algebraic cubic whose uniformization must be proved.
-/
noncomputable section
namespace OMA.S_mo_357694
open Polynomial Set Topology

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)
abbrev Torus := {x : K[X] → ℝ // (∀ p, 0 ≤ x p) ∧ (∀ c, x (C c) = v c) ∧
    (∀ p r, x (p*r) = x p * x r) ∧ IsNonarchimedean x ∧ 0 < x X}

def trop (q : K) (x : Torus v) := Real.log (x.val X) / Real.log (v q)
abbrev Circle := AddCircle (1 : ℝ)
def base : ℝ → Circle := (↑)
def strip (q : K) (a : ℝ) := trop v q ⁻¹' Ioo a (a+1)

theorem main : ∀ {K : Type} [Field K] (v : AbsoluteValue K ℝ), IsNonarchimedean v →
    ∀ q : K, q ≠ 0 → v q < 1 →
    Continuous (trop v q) ∧ Function.Surjective (trop v q) ∧
    ∃ Q : Setoid (Torus v), (∀ x y, Q.r x y ↔
      ∃ n : ℤ, ∀ p, y.val p = x.val (p.comp (C (q^n) * X))) ∧
    ∃ ρ : Quotient Q → Circle, Continuous ρ ∧ Function.Surjective ρ ∧
      (∀ x, ρ (Quotient.mk Q x) = base (trop v q x)) ∧
      (∀ t : Circle, ∃ a : ℝ, t ∈ base '' Ioo a (a+1)) ∧
      ∀ a : ℝ, IsOpenEmbedding (fun x : Ioo a (a+1) => base x.val) ∧
        IsOpenEmbedding (fun x : strip v q a => Quotient.mk Q x.val) ∧
        Quotient.mk Q '' strip v q a = ρ ⁻¹' (base '' Ioo a (a+1)) := by
  sorry
end OMA.S_mo_357694
