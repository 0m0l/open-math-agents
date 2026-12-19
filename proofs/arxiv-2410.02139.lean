import OMAStatements.S_arxiv_2410_02139
import Mathlib

open OMA.S_arxiv_2410_02139

private lemma sigma_inv {K : Type*} [Field K] (t : K) (ht : t ≠ 0) :
    (sigma t)⁻¹ = !![0, t⁻¹; 1, 0] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma, ht]

private lemma conj {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (a b c d : K) :
    sigma t * !![1 + t * a, b; t * c, 1 + t * d] * (sigma t)⁻¹ =
      !![1 + t * d, c; t * b, 1 + t * a] := by
  rw [sigma_inv t ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma] <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_02139.main := by
  intro K _ O t _ ht
  refine ⟨?_, conj t ht, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma]
  · rintro M ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    exact ⟨d, hd, c, hc, b, hb, a, ha, conj t ht a b c d⟩
