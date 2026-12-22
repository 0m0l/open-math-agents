import Mathlib

/-!
# Boundary regularity of Lipschitz harmonic maps
Source: https://mathoverflow.net/questions/374483

The asserted regularity is false for every positive finite k, even for smooth cylinders. The
compact flat cylinder is represented by the closed strip modulo real
translation by 2π. The map in its flat covering coordinates is the angular
shear (x,y) ↦ (x + u(x + iy), y). Periodicity makes it descend. Its height
coordinate stays fixed, so it takes boundary to boundary and interior to
interior. In these flat coordinates, harmonicity of the two components is
equivalent to the extrinsic weak harmonic-map equation for the usual isometric
cylinder embedding (cos θ, sin θ, y): the Laplacian of the embedding has only
the second fundamental form term. The two traces and failure of smoothness
are stated in the covering charts, which are local diffeomorphisms respecting
the boundary. There is no answer on the question page.
-/

namespace OMA.S_mo_374483

open Complex Set

def closedStrip : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ 1}

def openStrip : Set ℂ := {z | 0 < z.im ∧ z.im < 1}

def angularShear (u : ℂ → ℝ) (z : ℂ) : ℂ := ⟨z.re + u z, z.im⟩

theorem main :
    ∀ k : ℕ, 1 ≤ k →
    ∃ (u : ℂ → ℝ) (K : NNReal),
      Function.Periodic u ((2 * Real.pi : ℝ) : ℂ) ∧
      LipschitzOnWith K (angularShear u) closedStrip ∧
      InnerProductSpace.HarmonicOnNhd (angularShear u) openStrip ∧
      ContDiff ℝ k (fun x : ℝ => angularShear u ⟨x, 0⟩) ∧
      ContDiff ℝ k (fun x : ℝ => angularShear u ⟨x, 1⟩) ∧
      ¬ ContDiffOn ℝ k (angularShear u) closedStrip := by
  sorry

end OMA.S_mo_374483
