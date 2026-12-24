import OMAStatements.S_arxiv_2410_22037
import Mathlib

-- Problem: arXiv 2410.22037, Lemma lem16102024 (isomorphisms between the curves F_i = 0)
-- Credit: @yhay81
-- With W = w^(6m+2) (resp. w^(3m+1)) and a = w^(4m²+2m), a² = -1: all coefficients reduce to
-- W and W·a, and the identities follow from a² = -1.

open OMA.S_arxiv_2410_22037

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22037.main := by
  intro K _ m w l hw hl
  set a := w ^ (4 * m ^ 2 + 2 * m) with ha
  have ha2 : a ^ 2 = -1 := by
    rw [ha, ← pow_mul, show (4 * m ^ 2 + 2 * m) * 2 = 8 * m ^ 2 + 4 * m by ring, hw]
  -- the map μ
  have e1 : ((w ^ 2) ^ (m + 1)) ^ (4 * m + 1) = (w ^ 2) ^ (3 * m + 1) * -1 := by
    rw [← hw, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have e2 : (w ^ 2) ^ (m + 1) * (w ^ 2) ^ (2 * m) = (w ^ 2) ^ (3 * m + 1) := by
    rw [← pow_add]; congr 1; ring
  -- the map δ
  have e3 : (w ^ (m + 1)) ^ (4 * m + 1) = w ^ (3 * m + 1) * a := by
    rw [ha, ← pow_mul, ← pow_add]; congr 1; ring
  have e4 : w ^ (m + 1) * w ^ (2 * m) = w ^ (3 * m + 1) := by
    rw [← pow_add]; congr 1; ring
  refine ⟨fun X Y => ?_, fun X Y => ?_, ?_, fun hla X Y => ?_, fun hla X Y => ?_⟩
  · simp only [F1, F2, mul_pow]
    rw [e1]
    linear_combination (Y * X ^ (2 * m)) * e2
  · simp only [F3, F4, mul_pow]
    rw [e1]
    linear_combination (l * Y * X ^ (2 * m)) * e2
  · have : (l - a) * (l + a) = 0 := by linear_combination hl - ha2
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · simp only [F1, F4, mul_pow]
    rw [e3, hla]
    linear_combination (Y * X ^ (2 * m)) * e4 + (w ^ (3 * m + 1) * Y * X ^ (2 * m) -
      w ^ (3 * m + 1) * X ^ (3 * m + 1)) * ha2
  · simp only [F1, F3, mul_pow]
    rw [e3, hla]
    linear_combination (Y * X ^ (2 * m)) * e4 + (w ^ (3 * m + 1) * Y * X ^ (2 * m) -
      w ^ (3 * m + 1) * X ^ (3 * m + 1)) * ha2
