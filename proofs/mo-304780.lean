import OMAStatements.S_mo_304780
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_304780.main := by
  intro R _ _ X Y s t
  dsimp only
  let m : Fin 4 → Fin 4 → R := fun i j => X 0 i * X 1 j - X 0 j * X 1 i
  let n : Fin 4 → Fin 4 → R := fun i j => Y 0 i * Y 1 j - Y 0 j * Y 1 i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Plücker identity for `X`.
    ring
  · -- Plücker identity for `Y`.
    ring
  · -- Cauchy–Binet for `2 × 4` times `4 × 2`.
    rw [Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  · -- On the nondegenerate locus, the 6 minor equations imply `X * Yᵀ = 0` and `minors Y ≠ 0`.
    intro hs ht ⟨e1, e2, e3, e4, e5, e6⟩ hmne
    have hn_ne : n 0 1 ≠ 0 ∨ n 0 2 ≠ 0 ∨ n 0 3 ≠ 0 ∨ n 1 2 ≠ 0 ∨ n 1 3 ≠ 0 ∨ n 2 3 ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := h
      dsimp only [n] at h01 h02 h03 h12 h13 h23
      rw [h23, mul_zero, add_zero] at e1
      rw [h02, mul_zero, add_zero] at e2
      rw [h12, mul_zero, sub_zero] at e3
      rw [h03, mul_zero, sub_zero] at e4
      rw [h13, mul_zero, add_zero] at e5
      rw [h01, mul_zero, add_zero] at e6
      have hm01 : m 0 1 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hs)
      have hm13 : m 1 3 = 0 := (mul_eq_zero.mp e2).resolve_left hs
      have hm03 : m 0 3 = 0 := (mul_eq_zero.mp e3).resolve_left hs
      have hm12 : m 1 2 = 0 := (mul_eq_zero.mp e4).resolve_left hs
      have hm02 : m 0 2 = 0 := (mul_eq_zero.mp e5).resolve_left hs
      have hm23 : m 2 3 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp e6).resolve_left hs)
      rcases hmne with h | h | h | h | h | h <;> contradiction
    -- For each `a ∈ Fin 2` and `k ∈ Fin 4`, `(X * Yᵀ) a 0 * Y 1 k - (X * Yᵀ) a 1 * Y 0 k = 0`.
    have hsys : ∀ (a : Fin 2) (k : Fin 4),
        (X * Yᵀ) a 0 * Y 1 k - (X * Yᵀ) a 1 * Y 0 k = 0 := by
      intro a k
      apply (mul_eq_zero.mp ?_).resolve_left ht
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      fin_cases a <;> fin_cases k
      · show t * ((X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 0 2 * Y 0 2 + X 0 3 * Y 0 3) * Y 1 0 -
          (X 0 0 * Y 1 0 + X 0 1 * Y 1 1 + X 0 2 * Y 1 2 + X 0 3 * Y 1 3) * Y 0 0) = 0
        linear_combination -X 0 1 * e6 - X 0 2 * e2 + X 0 3 * e4
      · show t * ((X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 0 2 * Y 0 2 + X 0 3 * Y 0 3) * Y 1 1 -
          (X 0 0 * Y 1 0 + X 0 1 * Y 1 1 + X 0 2 * Y 1 2 + X 0 3 * Y 1 3) * Y 0 1) = 0
        linear_combination X 0 0 * e6 + X 0 2 * e3 - X 0 3 * e5
      · show t * ((X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 0 2 * Y 0 2 + X 0 3 * Y 0 3) * Y 1 2 -
          (X 0 0 * Y 1 0 + X 0 1 * Y 1 1 + X 0 2 * Y 1 2 + X 0 3 * Y 1 3) * Y 0 2) = 0
        linear_combination X 0 0 * e2 - X 0 1 * e3 - X 0 3 * e1
      · show t * ((X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 0 2 * Y 0 2 + X 0 3 * Y 0 3) * Y 1 3 -
          (X 0 0 * Y 1 0 + X 0 1 * Y 1 1 + X 0 2 * Y 1 2 + X 0 3 * Y 1 3) * Y 0 3) = 0
        linear_combination -X 0 0 * e4 + X 0 1 * e5 + X 0 2 * e1
      · show t * ((X 1 0 * Y 0 0 + X 1 1 * Y 0 1 + X 1 2 * Y 0 2 + X 1 3 * Y 0 3) * Y 1 0 -
          (X 1 0 * Y 1 0 + X 1 1 * Y 1 1 + X 1 2 * Y 1 2 + X 1 3 * Y 1 3) * Y 0 0) = 0
        linear_combination -X 1 1 * e6 - X 1 2 * e2 + X 1 3 * e4
      · show t * ((X 1 0 * Y 0 0 + X 1 1 * Y 0 1 + X 1 2 * Y 0 2 + X 1 3 * Y 0 3) * Y 1 1 -
          (X 1 0 * Y 1 0 + X 1 1 * Y 1 1 + X 1 2 * Y 1 2 + X 1 3 * Y 1 3) * Y 0 1) = 0
        linear_combination X 1 0 * e6 + X 1 2 * e3 - X 1 3 * e5
      · show t * ((X 1 0 * Y 0 0 + X 1 1 * Y 0 1 + X 1 2 * Y 0 2 + X 1 3 * Y 0 3) * Y 1 2 -
          (X 1 0 * Y 1 0 + X 1 1 * Y 1 1 + X 1 2 * Y 1 2 + X 1 3 * Y 1 3) * Y 0 2) = 0
        linear_combination X 1 0 * e2 - X 1 1 * e3 - X 1 3 * e1
      · show t * ((X 1 0 * Y 0 0 + X 1 1 * Y 0 1 + X 1 2 * Y 0 2 + X 1 3 * Y 0 3) * Y 1 3 -
          (X 1 0 * Y 1 0 + X 1 1 * Y 1 1 + X 1 2 * Y 1 2 + X 1 3 * Y 1 3) * Y 0 3) = 0
        linear_combination -X 1 0 * e4 + X 1 1 * e5 + X 1 2 * e1
    -- Cramer's rule: if `n i j ≠ 0`, then `(X * Yᵀ) a 0 = 0` and `(X * Yᵀ) a 1 = 0`.
    have hkill : ∀ (a : Fin 2) (i j : Fin 4), n i j ≠ 0 →
        (X * Yᵀ) a 0 = 0 ∧ (X * Yᵀ) a 1 = 0 := by
      intro a i j hnij
      have hi := hsys a i
      have hj := hsys a j
      have h0 : n i j * (X * Yᵀ) a 0 = 0 := by
        dsimp only [n]; linear_combination Y 0 i * hj - Y 0 j * hi
      have h1 : n i j * (X * Yᵀ) a 1 = 0 := by
        dsimp only [n]; linear_combination Y 1 i * hj - Y 1 j * hi
      exact ⟨(mul_eq_zero.mp h0).resolve_left hnij, (mul_eq_zero.mp h1).resolve_left hnij⟩
    have hXY : X * Yᵀ = 0 := by
      have ha : ∀ a : Fin 2, (X * Yᵀ) a 0 = 0 ∧ (X * Yᵀ) a 1 = 0 := by
        intro a
        rcases hn_ne with h | h | h | h | h | h
        · exact hkill a 0 1 h
        · exact hkill a 0 2 h
        · exact hkill a 0 3 h
        · exact hkill a 1 2 h
        · exact hkill a 1 3 h
        · exact hkill a 2 3 h
      ext a b
      fin_cases b
      · exact (ha a).1
      · exact (ha a).2
    exact ⟨hXY, hn_ne⟩
  · -- Degeneration `s = 0, t ≠ 0`.
    intro hs ht
    simp only [hs, zero_mul, zero_add, zero_sub, neg_eq_zero, mul_eq_zero, ht, false_or]
    tauto
  · -- Degeneration `t = 0, s ≠ 0`.
    intro ht hs
    simp only [ht, zero_mul, add_zero, sub_zero, mul_eq_zero, hs, false_or, neg_eq_zero]
    tauto
