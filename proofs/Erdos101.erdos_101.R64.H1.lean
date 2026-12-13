import OMAReductions.R_Erdos101_erdos_101_R64
import Mathlib

/-!
# Erdos101.erdos_101.R64.H1: the Apollonius circle of `A, B₀` with ratio `r`

All points lie on the line `A + t (B₀ - A)` with `t₁ = r/(1+r)`, `t₂ = r/(r-1)` and the midpoint
`t₀ = r^2/(r^2-1)`; every claim is a polynomial identity after clearing the denominators
`1 + r`, `r - 1`, `r^2 - 1` (nonzero since `0 < r ≠ 1`). The circle equation uses
`|X-A|^2 - r^2 |X-B₀|^2 = (1 - r^2) (X - D_int)·(X - D_ext)` and
`(X - D_int)·(X - D_ext) = |X - O_r|^2 - |D_int - O_r|^2`. Points of `L ∋ A, B₀` are `lineMap`s.
-/

namespace OMA.E101R64H1

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist2 (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y = Real.sqrt ((X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

end OMA.E101R64H1

open OMA.E101R64H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R64.H1 := by
  intro S B hB A B₀ r hr hr1
  dsimp only
  have h1r : (1 + r) ≠ 0 := by positivity
  have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hr2 : r ^ 2 - 1 ≠ 0 := by
    have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [this]
    exact mul_ne_zero hrm1 (by positivity)
  have h1r2 : 1 - r ^ 2 ≠ 0 := by
    intro h
    apply hr2
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply pt_eq
    · simp only [lm]
      field_simp
      ring
    · simp only [lm]
      field_simp
      ring
  · rw [dist2, dist2, dist2, dist2, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [lm]
    field_simp
    ring
  · simp only [lm]
    field_simp
    ring
  · intro X
    have k1 : (X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 - r ^ 2 * ((X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2) =
        (1 - r ^ 2) *
          ((X 0 - (AffineMap.lineMap A B₀ (r / (1 + r))) 0) *
              (X 0 - (AffineMap.lineMap A B₀ (r / (r - 1))) 0) +
            (X 1 - (AffineMap.lineMap A B₀ (r / (1 + r))) 1) *
              (X 1 - (AffineMap.lineMap A B₀ (r / (r - 1))) 1)) := by
      simp only [lm]
      field_simp
      ring
    have k2 : (X 0 - (AffineMap.lineMap A B₀ (r / (1 + r))) 0) *
              (X 0 - (AffineMap.lineMap A B₀ (r / (r - 1))) 0) +
            (X 1 - (AffineMap.lineMap A B₀ (r / (1 + r))) 1) *
              (X 1 - (AffineMap.lineMap A B₀ (r / (r - 1))) 1) =
        ((X 0 - (AffineMap.lineMap (AffineMap.lineMap A B₀ (r / (1 + r)))
            (AffineMap.lineMap A B₀ (r / (r - 1))) (1 / 2 : ℝ)) 0) ^ 2 +
          (X 1 - (AffineMap.lineMap (AffineMap.lineMap A B₀ (r / (1 + r)))
            (AffineMap.lineMap A B₀ (r / (r - 1))) (1 / 2 : ℝ)) 1) ^ 2) -
        (((AffineMap.lineMap A B₀ (r / (1 + r))) 0 - (AffineMap.lineMap
            (AffineMap.lineMap A B₀ (r / (1 + r))) (AffineMap.lineMap A B₀ (r / (r - 1)))
            (1 / 2 : ℝ)) 0) ^ 2 +
          ((AffineMap.lineMap A B₀ (r / (1 + r))) 1 - (AffineMap.lineMap
            (AffineMap.lineMap A B₀ (r / (1 + r))) (AffineMap.lineMap A B₀ (r / (r - 1)))
            (1 / 2 : ℝ)) 1) ^ 2) := by
      simp only [lm]
      ring
    generalize (X 0 - (AffineMap.lineMap A B₀ (r / (1 + r))) 0) * (X 0 - (AffineMap.lineMap A B₀ (r / (r - 1))) 0) + (X 1 - (AffineMap.lineMap A B₀ (r / (1 + r))) 1) * (X 1 - (AffineMap.lineMap A B₀ (r / (r - 1))) 1) = g at k1 k2 ⊢
    generalize (X 0 - (AffineMap.lineMap (AffineMap.lineMap A B₀ (r / (1 + r))) (AffineMap.lineMap A B₀ (r / (r - 1))) (1 / 2 : ℝ)) 0) ^ 2 + (X 1 - (AffineMap.lineMap (AffineMap.lineMap A B₀ (r / (1 + r))) (AffineMap.lineMap A B₀ (r / (r - 1))) (1 / 2 : ℝ)) 1) ^ 2 = Hx at k2 ⊢
    generalize ((AffineMap.lineMap A B₀ (r / (1 + r))) 0 - (AffineMap.lineMap (AffineMap.lineMap A B₀ (r / (1 + r))) (AffineMap.lineMap A B₀ (r / (r - 1))) (1 / 2 : ℝ)) 0) ^ 2 + ((AffineMap.lineMap A B₀ (r / (1 + r))) 1 - (AffineMap.lineMap (AffineMap.lineMap A B₀ (r / (1 + r))) (AffineMap.lineMap A B₀ (r / (r - 1))) (1 / 2 : ℝ)) 1) ^ 2 = Rr at k2 ⊢
    generalize (X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2 = F at k1 ⊢
    generalize (X 0 - B₀ 0) ^ 2 + (X 1 - B₀ 1) ^ 2 = G at k1 ⊢
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h0 : (1 - r ^ 2) * g = 0 := by rw [← k1, h]; ring
      exact (mul_eq_zero.mp h0).resolve_left h1r2
    · rw [h, mul_zero] at k1
      linarith
    · have h0 : (1 - r ^ 2) * g = 0 := by rw [← k1, h]; ring
      have := (mul_eq_zero.mp h0).resolve_left h1r2
      linarith
    · have hg : g = 0 := by linarith
      rw [hg, mul_zero] at k1
      linarith
  · intro L _ hA hB
    have h1 := AffineMap.lineMap_mem (r / (1 + r)) hA hB
    have h2 := AffineMap.lineMap_mem (r / (r - 1)) hA hB
    exact ⟨h1, h2, AffineMap.lineMap_mem (1 / 2 : ℝ) h1 h2⟩
