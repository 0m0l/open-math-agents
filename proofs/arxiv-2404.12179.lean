import OMAStatements.S_arxiv_2404_12179
import Mathlib

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_12179.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ m A P
    refine ⟨by rw [Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj P A, Matrix.charpoly_transpose A, fun s => ?_⟩
    have h : P.val * A * (P⁻¹).val - s • (1 : Matrix (Fin m) (Fin m) R)
        = P.val * (A - s • 1) * (P⁻¹).val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Units.mul_inv]
    rw [h, Matrix.det_units_conj]
  · intro A B
    have hA : A.charpoly = (X - 1) ^ 2 := by
      rw [Matrix.charpoly_fin_two]
      simp [A, Matrix.trace_fin_two, Matrix.det_fin_two, one_add_one_eq_two, map_ofNat]
      ring
    have hB : B.charpoly = (X - 1) ^ 2 := by
      rw [Matrix.charpoly_fin_two]
      simp [B, Matrix.trace_fin_two, Matrix.det_fin_two, one_add_one_eq_two, map_ofNat]
      ring
    refine ⟨hA, hB, hA.trans hB.symm, fun P h => ?_⟩
    have h1 : B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B]
    rw [h1, Matrix.mul_one, Units.mul_inv] at h
    have := congrFun (congrFun h 0) 1
    simp [A] at this
  · intro G _ n Gamma charFr charA h1 h2
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * n := by
      rw [Finset.mem_range] at hi
      omega
    rw [h2 i hi', ← h1 i hi', pow_succ, mul_neg_one, _root_.zpow_neg, _root_.inv_zpow]
  · intro R _ m A f
    refine ⟨LinearMap.exact_subtype_ker_map f, LinearMap.exact_map_mkQ_range f,
      Subtype.val_injective, Submodule.mkQ_surjective _⟩
  · intro F _ m A f
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
    omega
