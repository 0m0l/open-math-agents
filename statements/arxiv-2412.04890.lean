import Mathlib

/-!
# The torsion density in Frenet coordinates

Boris Kruglikov, Vladimir S. Matveev and Wijnand Steneker,
*Variationality of conformal geodesics in dimension 3*, the Frenet
calculation and the density identity in Lemma 1.
https://arxiv.org/abs/2412.04890

In the oriented Frenet frame, the arclength velocity, acceleration and
jerk are (1,0,0), (0,κ,0) and (-κ²,κ′,κτ). Under an increasing parameter
change their standard third-order transformation gives the identity
L dt = τ ds, where L is the speed times the oriented volume divided by
the squared area as in equation (12).
-/

namespace OMA.S_arxiv_2412_04890

abbrev Vec := Fin 3 → ℝ

def areaSq (u a : Vec) : ℝ :=
  (∑ i, u i ^ 2) * (∑ i, a i ^ 2) - (∑ i, u i * a i) ^ 2

def volume (u a b : Vec) : ℝ :=
  (Matrix.of ![u, a, b]).det

theorem main : ∀ (κ κ' τ v v' v'' : ℝ), 0 < κ → 0 < v →
    let T : Vec := ![1, 0, 0]
    let A : Vec := ![0, κ, 0]
    let B : Vec := ![-κ ^ 2, κ', κ * τ]
    let u := v • T
    let a := v ^ 2 • A + v' • T
    let b := v ^ 3 • B + (3 * v * v') • A + v'' • T
    areaSq T A = κ ^ 2 ∧ volume T A B = κ ^ 2 * τ ∧
      volume u a b / areaSq u a = τ ∧
      Real.sqrt (∑ i, u i ^ 2) * (volume u a b / areaSq u a) = v * τ := by
  sorry

end OMA.S_arxiv_2412_04890
