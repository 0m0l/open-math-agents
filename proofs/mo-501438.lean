import OMAStatements.S_mo_501438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501438.main := by
  intro U O _ Flat deg hdeg r F L
  have h1 : OMA.S_mo_501438.detLine (OMA.S_mo_501438.twist F L) = OMA.S_mo_501438.detLine F * L ^ r := by
    funext i j
    apply Units.ext
    simp [OMA.S_mo_501438.detLine, OMA.S_mo_501438.twist, Matrix.det_smul, mul_comm]
  refine ⟨h1, ?_, ?_⟩
  · intro hF
    have hdet : OMA.S_mo_501438.IsFlatLine Flat (OMA.S_mo_501438.detLine F) := by
      intro i j
      show (F.g i j).det ∈ Flat i j
      rw [Matrix.det_apply]
      refine Subring.sum_mem _ (fun σ _ => ?_)
      rw [Units.smul_def]
      exact Subring.zsmul_mem _ (Subring.prod_mem _ (fun a _ => hF i j _ _)) _
    refine ⟨hdet, ?_⟩
    rw [h1, ofMul_mul, ofMul_pow, map_add, map_nsmul, hdeg _ hdet]
    simp
  · intro M hM
    refine ⟨?_, ?_⟩
    · intro hF i j a b
      show (M i j : O i j) * F.g i j a b ∈ Flat i j
      exact Subring.mul_mem _ (hM i j) (hF i j a b)
    · cases F with
      | mk g hg =>
        unfold OMA.S_mo_501438.twist
        congr 1
        funext i j
        simp [smul_smul]
