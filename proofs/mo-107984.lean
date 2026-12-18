import OMAStatements.S_mo_107984
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213f

open Matrix

theorem su2_fix (g : Matrix (Fin 2) (Fin 2) ℂ) (hu : g.conjTranspose * g = 1) (hdet : g.det = 1)
    (hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ g.mulVec v = v) : g = 1 := by
  have hinv : g⁻¹ = gᴴ := Matrix.inv_eq_left_inv hu
  have hadj : g⁻¹ = adjugate g := by rw [Matrix.inv_def, hdet]; simp
  rw [hadj, Matrix.adjugate_fin_two] at hinv
  have e00 := congrFun (congrFun hinv 0) 0
  have e01 := congrFun (congrFun hinv 0) 1
  have e10 := congrFun (congrFun hinv 1) 0
  have e11 := congrFun (congrFun hinv 1) 1
  simp [Matrix.conjTranspose_apply] at e00 e01 e10 e11
  have hk : (g - 1).det = 0 := by
    obtain ⟨v, hv0, hgv⟩ := hv
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨v, hv0, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hgv, sub_self]⟩
  rw [Matrix.det_fin_two] at hk
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at hk
  have hd : g 1 1 = starRingEnd ℂ (g 0 0) := e00
  have hb : g 0 1 = -(starRingEnd ℂ (g 1 0)) := by rw [← e01, neg_neg]
  rw [hd, hb] at hk
  have hre := congrArg Complex.re hk
  simp at hre
  have q1 := sq_nonneg ((g 0 0).re - 1)
  have q2 := sq_nonneg (g 0 0).im
  have q3 := sq_nonneg (g 1 0).re
  have q4 := sq_nonneg (g 1 0).im
  have h1 : ((g 0 0).re - 1) ^ 2 = 0 := by nlinarith
  have h2 : (g 0 0).im ^ 2 = 0 := by nlinarith
  have h3 : (g 1 0).re ^ 2 = 0 := by nlinarith
  have h4 : (g 1 0).im ^ 2 = 0 := by nlinarith
  simp only [pow_eq_zero_iff (two_ne_zero), sub_eq_zero] at h1 h2 h3 h4
  have a1 : g 0 0 = 1 := Complex.ext (by simp [h1]) (by simp [h2])
  have c0 : g 1 0 = 0 := Complex.ext (by simp [h3]) (by simp [h4])
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd, hb, a1, c0]

end OMA.X213f

theorem OMA.solution : type_of% @OMA.S_mo_107984.main := by
  refine ⟨OMA.X213f.su2_fix, ?_, ?_⟩
  · intro H hH V
    by_cases hex : ∃ g ∈ H, g ≠ 1
    · left
      obtain ⟨g, hg, hne⟩ := hex
      rw [Submodule.finrank_eq_zero]
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      by_contra hv0
      exact hne (OMA.X213f.su2_fix g (hH g hg).1 (hH g hg).2 ⟨v, hv0, hv g hg⟩)
    · right
      push Not at hex
      have : V = ⊤ := by
        rw [eq_top_iff]
        intro v _ g hg
        rw [hex g hg, Matrix.one_mulVec]
      rw [this, finrank_top, Module.finrank_fin_fun]
  · intro J
    refine ⟨?_, ?_⟩
    · show Matrix.diagonal _ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro W
      have : W = Submodule.span ℝ {![1, 0]} := by
        ext v
        rw [Submodule.mem_span_singleton]
        show J.mulVec v = v ↔ _
        constructor
        · intro h
          have h1 := congrFun h 1
          simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal] at h1
          refine ⟨v 0, ?_⟩
          ext i; fin_cases i <;> simp; linarith
        · rintro ⟨c, rfl⟩
          ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.diagonal]
      rw [this, finrank_span_singleton]
      intro h
      have := congrFun h 0
      simp at this
