import OMAStatements.S_arxiv_2608_25330
import Mathlib
open Matrix OMA.S_arxiv_2608_25330

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330.main := by
  intro d hd β x₁ x hg
  let g := parabolicHeight x₁ x
  have hg' : 0 < g := hg
  let A : Matrix Unit Unit ℝ := of fun _ _ => β - 1
  let B : Matrix Unit (Fin d) ℝ := of fun _ j => -(β - 1) * x j
  let C : Matrix (Fin d) Unit ℝ := of fun i _ => -x i
  let D := (-g) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have fac : hessianEntries β g x = (β * g ^ (β - 2)) • (fromBlocks (1 : Matrix Unit Unit ℝ) 0 C (1 : Matrix (Fin d) (Fin d) ℝ) * fromBlocks A B 0 D) := by
    unfold hessianEntries
    rw [fromBlocks_multiply]
    simp only [one_mul, zero_mul, add_zero, mul_zero]
    congr 2 <;> ext i j <;> simp [A,B,C,D,Matrix.mul_apply] <;> ring
  change (hessianEntries β g x).det = _
  rw [fac, det_smul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_unique A]
  simp only [det_one, one_mul, A, of_apply, D, det_smul, Fintype.card_fin, mul_one, Fintype.card_sum, Fintype.card_unit]
  rw [Nat.add_comm 1 d, mul_pow, neg_eq_neg_one_mul g, mul_pow]
  have ep : (g ^ (β - 2)) ^ (d + 1) * g ^ d =
      g ^ (((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1) := by
    rw [← Real.rpow_natCast (g ^ (β-2)) (d+1)]
    rw [← Real.rpow_mul hg'.le]
    rw [← Real.rpow_natCast g d]
    rw [← Real.rpow_add hg']
    congr 1
    push_cast
    ring
  rw [← ep]
  ring
