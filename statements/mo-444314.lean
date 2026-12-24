import Mathlib

/-!
# Neck containment under bubbling rescaling

Source: https://mathoverflow.net/questions/444314/bubbling-off-a-sphere-in-a-splitting-stretching-manifold

The question asks why the image of the rescaled bubble in case 1 lies entirely in the
cylinder. Write (d_i) for the distance of (u_i(z_i)) to the exterior of the neck.
Assume (C_i = |du_i(z_i)|) is the derivative bound and that both (C_i) and (d_i)
tend to infinity. Then for every fixed radius, eventually the rescaling
$w \mapsto u_i(z_i + w/C_i)$ is defined on that disk by restriction to the original
unit disk and takes the disk entirely into the neck. In the split target, every
pointwise limit of the rescaled maps thus has image in the cylinder component.

The paper (Seidel, *The Symplectic Floer Homology of a Dehn Twist*, pp. 832–833)
defines the strips on the entire covering plane with twisted periodicity. In
particular, the unit disk about (z_i) is available even if the chosen representative
of (z_i) is at the edge of a fundamental strip. Integrating the derivative bound
along line segments there gives the stated Lipschitz bound for the target path
metric. This is the geometric part of case 1 and works for all maps with that
bound. Holomorphicity and energy enter the separate steps of producing and
excluding a finite-energy bubble.

The complement of the exterior is identified with the closed neck
$[-R_i,R_i]\times S^1$. The split target records the translated neck coordinates
and distinguishes them from the exterior, whose points can all be represented
by a single point for this containment question. The disk conclusion is local
on the rescaled domain and applies without a lower bound on (d_i/C_i).
-/

namespace OMA.S_mo_444314

open Filter
open scoped NNReal Topology

abbrev Cylinder := ℝ × Circle

/-- Use cylinder coordinates on the neck, with its axial coordinate translated by `a`. -/
noncomputable def splitView {X : Type} (exterior : Set X) {R : ℝ}
    (neck : ↥(exteriorᶜ) ≃ (Set.Icc (-R) R × Circle)) (a : ℝ) (x : X) :
    Cylinder ⊕ Unit := by
  classical
  exact if hx : x ∈ exteriorᶜ then
    let p := neck ⟨x, hx⟩
    Sum.inl ((p.1 : ℝ) - a, p.2)
  else Sum.inr ()

noncomputable def rescale {X : Type} (u : ℂ → X) (z : ℂ) (C : ℝ≥0) (w : ℂ) : X :=
  u (z + w / ((C : ℝ) : ℂ))

theorem main :
    ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)]
    (exterior : ∀ i, Set (X i)) (R : ℕ → ℝ)
    (neck : ∀ i, ↥((exterior i)ᶜ) ≃ (Set.Icc (-(R i)) (R i) × Circle))
    (u : ∀ i, ℂ → X i) (z : ℕ → ℂ) (C : ℕ → ℝ≥0)
    (hLip : ∀ i, LipschitzOnWith (C i) (u i) (Metric.closedBall (z i) 1))
    (hC : Tendsto (fun i => (C i : ℝ)) atTop atTop)
    (hdeep : Tendsto (fun i => Metric.infDist (u i (z i)) (exterior i)) atTop atTop),
    (∀ r : ℝ, ∀ᶠ i in atTop,
      r < (C i : ℝ) ∧
      r < Metric.infDist (u i (z i)) (exterior i) ∧
      Set.MapsTo (rescale (u i) (z i) (C i))
        (Metric.closedBall 0 r) (exterior i)ᶜ) ∧
    (∀ (a : ℕ → ℝ) (bubble : ℂ → Cylinder ⊕ Unit),
      (∀ w, Tendsto (fun i => splitView (exterior i) (neck i) (a i)
        (rescale (u i) (z i) (C i) w)) atTop (𝓝 (bubble w))) →
      Set.range bubble ⊆ Set.range (Sum.inl : Cylinder → Cylinder ⊕ Unit)) := by
  sorry

end OMA.S_mo_444314
