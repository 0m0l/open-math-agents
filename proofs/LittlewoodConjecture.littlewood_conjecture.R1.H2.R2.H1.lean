import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2
import Mathlib

-- Credit: @William7743
/-
# A quantitative Littlewood bound on rational-affine lines

Use both estimates from @i-qedaudit's parent reduction at the same
denominator m. The relation qβ = pα + r makes the error in qmβ at
most |p| times that in mα, since mr is an integer.
-/

open OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2

namespace LittlewoodAffineRate

/-- The pointwise bound before choosing a Dirichlet denominator. -/
lemma at_multiple (α β : ℝ) (q m : ℕ) (p r : ℤ) (h : (q : ℝ) * β = p * α + r) :
    let n := ((q * m : ℕ) : ℝ)
    n * (n * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤
      (q : ℝ) ^ 3 * |(p : ℝ)| * ((m : ℝ) * distToNearestInt (m * α)) ^ 2 := by
  dsimp only
  rw [Nat.cast_mul]
  have ha : distToNearestInt ((q : ℝ) * m * α) ≤ q * distToNearestInt (m * α) := by
    rw [mul_assoc]
    simpa using nearest_affine ((m : ℝ) * α) (q : ℤ) 0
  have hb : distToNearestInt ((q : ℝ) * m * β) ≤ |(p : ℝ)| * distToNearestInt (m * α) := by
    have he : (q : ℝ) * m * β = p * ((m : ℝ) * α) + ((m * r : ℤ) : ℝ) := by
      push_cast
      linear_combination (m : ℝ) * h
    rw [he]
    exact nearest_affine _ _ _
  have hn : 0 ≤ (q : ℝ) * m := by positivity
  calc
    _ ≤ (q : ℝ) * m * (q * m * (q * distToNearestInt (m * α)) *
        (|(p : ℝ)| * distToNearestInt (m * α))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left ha hn) hb (distToNearestInt_nonneg _)
        (mul_nonneg hn (mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _)))) hn
    _ = _ := by ring

end LittlewoodAffineRate

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R2.H1 := by
  intro α β q p r hα hq h N
  obtain ⟨m, hm, hmpos, hgood⟩ := dirichlet_tail α hα N
  refine ⟨q * m, hm.trans (Nat.le_mul_of_pos_left m hq), Nat.mul_pos hq hmpos, ?_⟩
  apply (LittlewoodAffineRate.at_multiple α β q m p r h).trans
  apply mul_le_of_le_one_right (by positivity)
  have hnonneg : 0 ≤ (m : ℝ) * distToNearestInt (m * α) :=
    mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _)
  rw [sq]
  exact (mul_le_of_le_one_right hnonneg hgood).trans hgood
