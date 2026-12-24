import OMAStatements.S_arxiv_2312_02100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p _ _ t D B htD htB hDB hD
  have hcomm : Commute (t * D) B := htB.mul_left hDB
  have h1 : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [add_pow_char_of_commute (p := p) hcomm, htD.mul_pow p, hD]
  constructor
  · exact h1
  · rw [h1, mul_add, ← mul_assoc, pow_sub_one_mul (Fact.out : p.Prime).ne_zero t]
    abel
