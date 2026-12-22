import OMAReductions.R_Erdos101_erdos_101_R57
import Mathlib

/-!
# Erdos101.erdos_101.R57.H1: Gauss-Bodenmiller powers and the Steiner orthocentre line

Each perpendicularity hypothesis, applied to the other points of the same line, moves one factor of a
power `(H - P)·(H - Q)` along a line, so the three powers of `H` (and of `H'`) agree by linear
combinations. The power differences are affine in the point, which gives the midpoint relations, and
two vectors orthogonal to the same nonzero vector `m` in the plane have zero cross product, by the
identity `(p × q) |m|² = (p·m)(m × q) + (q·m)(p × m)`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R57.H1 := by
  intro S B hB L₁ _ L₂ _ L₃ _ L₄ _ A₁ A₂ B₁ B₂ C₁ C₂ H H' _ _ mC1L1 _ mC2L2 mB2L2 _ mC2L3 mA2L3
    mC1L4 mB2L4 _ p1 p2 p3 p4 p5 p6
  have q1 := p1 A₂ mA2L3
  have q2 := p1 C₂ mC2L3
  have q3 := p2 B₂ mB2L2
  have q4 := p3 C₁ mC1L1
  have r1 := p6 B₂ mB2L2
  have r3 := p5 A₂ mA2L3
  have r4 := p5 C₂ mC2L3
  have r5 := p4 B₂ mB2L4
  have r6 := p4 C₁ mC1L4
  have E1 : (H 0 - A₁ 0) * (H 0 - A₂ 0) + (H 1 - A₁ 1) * (H 1 - A₂ 1) =
      (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) := by
    linear_combination -q1 + q3
  have E2 : (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) =
      (H 0 - C₁ 0) * (H 0 - C₂ 0) + (H 1 - C₁ 1) * (H 1 - C₂ 1) := by
    linear_combination q2 - q3 + q4
  have F1 : (H' 0 - A₁ 0) * (H' 0 - A₂ 0) + (H' 1 - A₁ 1) * (H' 1 - A₂ 1) =
      (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) := by
    linear_combination r1 - r3
  have F2 : (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) =
      (H' 0 - C₁ 0) * (H' 0 - C₂ 0) + (H' 1 - C₁ 1) * (H' 1 - C₂ 1) := by
    linear_combination r4 - r5 + r6
  refine ⟨⟨E1, E2⟩, ⟨F1, F2⟩, ⟨by linear_combination -E1 + F1, by linear_combination -E2 + F2⟩, ?_⟩
  intro H'' hm hH
  have key : ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) *
      (((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) ^ 2 + ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) ^ 2) = 0 := by
    linear_combination
      (((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) * (H'' 1 - H 1) -
        ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) * (H'' 0 - H 0)) * (E1 - F1) +
      ((H' 0 - H 0) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) -
        (H' 1 - H 1) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0))) * (E1 - hH)
  exact (mul_eq_zero.mp key).resolve_right hm
