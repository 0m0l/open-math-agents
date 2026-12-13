import OMAReductions.R_Erdos101_erdos_101_R56
import Mathlib

/-!
# Erdos101.erdos_101.R56.H1: the diagonal dot-product law and perpendicular diagonals

`2 (C - A)·(D - B)` is a signed sum of squared sides, and Lagrange's identity gives the cross product.
A line of `B` through `A ≠ C` is `line[A, C]`, so perpendicularity of the two lines is the vanishing of
`(C - A)·(D - B)`; perpendicular lines have a nonzero cross product and meet in exactly one point
(Cramer's rule).
-/

namespace OMA.R56H1Proof

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq (P Q : EuclideanSpace ℝ (Fin 2)) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma npos (P Q : EuclideanSpace ℝ (Fin 2)) (h : P ≠ Q) :
    0 < (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by
  by_contra hc
  push_neg at hc
  apply h
  apply pt_eq
  · nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
  · nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]

lemma inter (A C B D : EuclideanSpace ℝ (Fin 2))
    (hcr : (C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0) ≠ 0) :
    ∃ P : EuclideanSpace ℝ (Fin 2), P ∈ line[ℝ, A, C] ∧ P ∈ line[ℝ, B, D] ∧
      ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ line[ℝ, A, C] → Q ∈ line[ℝ, B, D] → Q = P := by
  have hi := mul_inv_cancel₀ hcr
  refine ⟨AffineMap.lineMap A C (((B 0 - A 0) * (D 1 - B 1) - (B 1 - A 1) * (D 0 - B 0)) *
      ((C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0))⁻¹),
    AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_, ?_⟩
  · have e : AffineMap.lineMap A C (((B 0 - A 0) * (D 1 - B 1) - (B 1 - A 1) * (D 0 - B 0)) *
        ((C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0))⁻¹) =
        AffineMap.lineMap B D (((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) *
        ((C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0))⁻¹) := by
      apply pt_eq
      · rw [lm, lm]; linear_combination (B 0 - A 0) * hi
      · rw [lm, lm]; linear_combination (B 1 - A 1) * hi
    rw [e]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · intro Q hQ1 hQ2
    obtain ⟨q, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hQ1
    obtain ⟨q', hq'⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hQ2
    have c0 := congrArg (fun P : EuclideanSpace ℝ (Fin 2) => P 0) hq'
    have c1 := congrArg (fun P : EuclideanSpace ℝ (Fin 2) => P 1) hq'
    simp only [lm] at c0 c1
    have hq : q * ((C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)) =
        (B 0 - A 0) * (D 1 - B 1) - (B 1 - A 1) * (D 0 - B 0) := by
      linear_combination (D 0 - B 0) * c1 - (D 1 - B 1) * c0
    rw [← hq, mul_assoc, hi, mul_one]

end OMA.R56H1Proof

open OMA.R56H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56.H1 := by
  intro S B hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hAC hB₀ hD hBD
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hB _ hL₁
  obtain ⟨⟨a', _, b', _, _, rfl⟩, _⟩ := hB _ hL₂
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hA hC hAC,
    ← affineSpan_pair_eq_of_mem_of_mem_of_ne hB₀ hD hBD]
  refine ⟨by ring, by ring, ⟨fun h U hU V hV W hW Z hZ => ?_, fun h => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h
    obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hU
    obtain ⟨v, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hV
    obtain ⟨w, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hW
    obtain ⟨z, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
    simp only [lm]
    linear_combination (v - u) * (z - w) * hdot
  · have := h A (left_mem_affineSpan_pair ℝ A C) C (right_mem_affineSpan_pair ℝ A C)
      B₀ (left_mem_affineSpan_pair ℝ B₀ D) D (right_mem_affineSpan_pair ℝ B₀ D)
    linear_combination (-2 : ℝ) * this
  · have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h
    linear_combination (-((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1))) * hdot
  · have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h
    have hsq : ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) := by
      linear_combination (-((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1))) * hdot
    have hp : 0 < ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 := by
      rw [hsq]; exact mul_pos (npos A C hAC) (npos B₀ D hBD)
    have hcr : (C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0) ≠ 0 := by
      intro h0; rw [h0] at hp; norm_num at hp
    exact inter A C B₀ D hcr
