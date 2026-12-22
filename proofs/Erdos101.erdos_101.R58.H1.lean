import OMAReductions.R_Erdos101_erdos_101_R58
import Mathlib

/-!
# Erdos101.erdos_101.R58.H1: Heron identity, its collinear degeneration, and Ptolemy on a line

Heron's identity is a polynomial identity. Points of a line `line[a, b]` are `lineMap a b x`, which
makes the degenerate Heron identity polynomial too. Distances along `lineMap p₀ p₃` are
`|r - s| * dist p₀ p₃`.
-/

namespace OMA.R58H1Proof

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end OMA.R58H1Proof

open OMA.R58H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  refine ⟨fun A B₀ C => by dsimp only; ring, ?_⟩
  intro S B hB L hL
  obtain ⟨⟨a, _, b, _, _, hLab⟩, _⟩ := hB L hL
  refine ⟨fun X Y Z hX hY hZ => ?_, fun p₀ p₁ p₂ p₃ r₁ r₂ h0 h3 hr1 hr12 hr2 e1 e2 => ?_⟩
  · rw [← hLab] at hX hY hZ
    obtain ⟨x, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
    obtain ⟨y, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
    obtain ⟨z, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
    dsimp only
    simp only [lm]
    ring
  · subst e1 e2
    simp only [dist_left_lineMap, dist_lineMap_lineMap, dist_lineMap_right, Real.norm_eq_abs,
      Real.dist_eq]
    have a1 : |r₁| = r₁ := abs_of_nonneg hr1
    have a2 : |r₂| = r₂ := abs_of_nonneg (by linarith)
    have a3 : |r₁ - r₂| = r₂ - r₁ := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    have a4 : |1 - r₂| = 1 - r₂ := abs_of_nonneg (by linarith)
    have a5 : |1 - r₁| = 1 - r₁ := abs_of_nonneg (by linarith)
    rw [a1, a2, a3, a4, a5]
    constructor <;> ring
