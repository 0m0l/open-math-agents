import OMAStatements.S_mo_246898
import Mathlib

open OMA.S_mo_246898

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246898.main) := by
  intro hmain
  let e : M := !![0, 1; 0, 0]
  let h : M := !![1, 0; 0, -1]
  let f : M := !![0, 0; 1, 0]
  have hnil : ∀ c : ℝ, IsNilpotent (c • e) := by
    intro c
    refine ⟨2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have ht1 : triple e h f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sl, e, Matrix.trace_fin_two]
    · simp [sl, h, Matrix.trace_fin_two]
    · simp [sl, f, Matrix.trace_fin_two]
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [br, e, h, f, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
  have ht2 : triple (-e) h (-f) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sl, e, Matrix.trace_fin_two]
    · simp [sl, h, Matrix.trace_fin_two]
    · simp [sl, f, Matrix.trace_fin_two]
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [br, e, h, f, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
  have hmin : ∀ c : ℝ, c ≠ 0 → minimal (c • e) sl := by
    intro c hc
    refine ⟨Or.inl rfl, by simp [sl, e, Matrix.trace_fin_two], ?_⟩
    intro K hK heK _
    rcases hK with rfl | ⟨t, ht, hdet, rfl⟩
    · exact le_rfl
    · exfalso
      have hcomm := heK.2
      have h00 := congrFun (congrFun hcomm 0) 0
      have h01 := congrFun (congrFun hcomm 0) 1
      simp [e, Matrix.mul_apply, Fin.sum_univ_two, hc] at h00 h01
      have htr : t 0 0 + t 1 1 = 0 := by simpa [sl, Matrix.trace_fin_two] using ht
      rw [Matrix.det_fin_two] at hdet
      have h11 : t 1 1 = t 0 0 := mul_left_cancel₀ hc (h01.trans (mul_comm _ _))
      have hz0 : t 0 0 = 0 := by linarith
      have hz1 : t 1 1 = 0 := by linarith
      apply hdet
      rw [hz0, hz1, h00]
      ring
  have he1 : e = (1 : ℝ) • e := (one_smul _ _).symm
  have he2 : -e = (-1 : ℝ) • e := by simp
  obtain ⟨g, hdet, hg⟩ := hmain e h f (-e) h (-f) (he1 ▸ hnil 1) (he2 ▸ hnil (-1)) ht1 ht2
    ⟨sl, he1 ▸ hmin 1 one_ne_zero, he2 ▸ hmin (-1) (by norm_num)⟩ rfl
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  have h11 := congrFun (congrFun hg 1) 1
  simp [e, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  rw [Matrix.det_fin_two] at hdet
  rw [h01, h00] at hdet
  nlinarith [sq_nonneg (g 1 1)]
