import Mathlib

/-!
# Voronoi cells of the Valentiner group in SU(3)
Source: https://mathoverflow.net/questions/501779

The question asks whether every closed Voronoi cell for an embedded
central triple cover of the alternating group on six letters is simply connected.
The answer is yes. The two nontrivial scalar cube roots bound the eigenangles
of the identity cell away from the branch cut of the principal logarithm,
which yields a contraction by radial geodesics. Left translation gives the
result for the other cells.

The squared Riemannian distance is described by the least sum of squared
eigenangles of the relative matrix among the lifts whose sum is zero.
Angles are measured in turns. This is the Frobenius bi-invariant distance
formula of Pertici and Dolcetti (arXiv:2402.12209), up to a positive scale.
The topology on the cells is the inherited matrix topology. An embedded
3.A6 is specified by its central quotient with kernel of order three. The
statement also covers split central triple covers. No answer is given on the page.
-/

namespace OMA.S_mo_501779

open scoped BigOperators

abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

abbrev U3 := Matrix.unitaryGroup (Fin 3) ℂ

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

noncomputable def angleMatrix (u : U3) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  u.val * Matrix.diagonal (fun j => phase (a j)) * star u.val

def angleLengths (x : SU3) : Set ℝ :=
  {r | ∃ (u : U3) (a : Fin 3 → ℝ), (∑ j, a j) = 0 ∧
    x.val = angleMatrix u a ∧ r = ∑ j, a j ^ 2}

def IsFrobeniusDistance (m : MetricSpace SU3) : Prop :=
  ∀ x y : SU3, IsLeast (angleLengths (x⁻¹ * y)) (m.dist x y ^ 2)

def IsCentralTripleCover (H : Subgroup SU3) : Prop :=
  ∃ p : H →* alternatingGroup (Fin 6), Function.Surjective p ∧
    Nat.card p.ker = 3 ∧ p.ker ≤ Subgroup.center H

def cell (m : MetricSpace SU3) (H : Subgroup SU3) (c : H) : Set SU3 :=
  {x | ∀ h : H, m.dist x c ≤ m.dist x h}

theorem main : ∀ (m : MetricSpace SU3) (_ : IsFrobeniusDistance m)
    (H : Subgroup SU3) (_ : IsCentralTripleCover H) (c : H),
    SimplyConnectedSpace (cell m H c) := by
  sorry

end OMA.S_mo_501779
