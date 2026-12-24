import Mathlib

/-!
# Holomorphic foliations of 3-manifolds with boundary

Source: https://mathoverflow.net/questions/330880

The question asks whether a 3-manifold whose boundary is a Riemann surface admits
a nonsingular foliation by Riemann surfaces with its boundary as a leaf. Ben McKay
and Eugene Rabinovich identify the closed 3-ball as a counterexample in the
comments. We state the existence question for this particular manifold, allowing
any complex structure on its boundary, so a negative answer rules out even the
standard Riemann sphere as the boundary leaf.

The atlas uses open subsets of the closed ball and of the complex line times the
closed real half-line. Local plaques have constant transverse coordinate. Their
inclusions have continuous, rank-two real differentials in the plaque direction.
On overlaps the plaque changes of coordinates are holomorphic. The zero
transverse coordinate cuts out precisely the boundary, which is connected.
The separate request for sufficient criteria does not specify a criterion to test.
-/

namespace OMA.S_mo_330880

open Metric

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Ball := closedBall (0 : Space) 1
abbrev Model := ℂ × Set.Ici (0 : ℝ)

noncomputable def cross (u v : Space) : Space :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

structure PlaqueChart where
  coord : OpenPartialHomeomorph Ball Model
  tangent : Ball → ℂ →L[ℝ] Space
  tangent_cont : ContinuousOn tangent coord.source
  tangent_spec : ∀ x ∈ coord.source,
    HasFDerivAt (fun z : ℂ => (coord.symm (z, (coord x).2) : Space))
      (tangent x) (coord x).1
  regular : ∀ x ∈ coord.source, cross (tangent x 1) (tangent x Complex.I) ≠ 0
  boundary : ∀ x ∈ coord.source, ‖(x : Space)‖ = 1 ↔ ((coord x).2 : ℝ) = 0

structure BallFoliation where
  chart : Ball → PlaqueChart
  covers : ∀ x, x ∈ (chart x).coord.source
  change_transverse : ∀ i j x : Ball,
    x ∈ (chart i).coord.source → x ∈ (chart j).coord.source →
    (fun z : ℂ => ((chart j).coord ((chart i).coord.symm
      (z, ((chart i).coord x).2))).2) =ᶠ[nhds ((chart i).coord x).1]
      fun _ => ((chart j).coord x).2
  change_holomorphic : ∀ i j x : Ball,
    x ∈ (chart i).coord.source → x ∈ (chart j).coord.source →
    DifferentiableAt ℂ (fun z : ℂ => ((chart j).coord ((chart i).coord.symm
      (z, ((chart i).coord x).2))).1) ((chart i).coord x).1

theorem main : Nonempty BallFoliation := by
  sorry

end OMA.S_mo_330880
