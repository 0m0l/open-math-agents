import OMAStatements.S_mo_407255
import Mathlib

namespace OMA.P_mo_407255

open OMA.S_mo_407255

end OMA.P_mo_407255

open OMA.P_mo_407255 OMA.S_mo_407255 in
theorem OMA.solution : type_of% @OMA.S_mo_407255.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [grMul2, clsH],
      ⟨by norm_num [chU, chQ], by norm_num [chU, chQ], by norm_num [chU, chQ], by norm_num [chU, chQ]⟩,
      by simp [grMul2]⟩
  · refine ⟨by unfold gm4Pair; exact (Matrix.det_fin_two _).trans (by norm_num), ?_,
      by norm_num [intH2], by norm_num [intH2], by norm_num [intH2]⟩
    intro v hv
    have hq : ∑ i : Fin 2, ∑ j : Fin 2, v i * (gm4Pair i j : ℝ) * v j =
        2 * (v 0 + v 1) ^ 2 + 2 * v 0 ^ 2 := by
      simp only [Fin.sum_univ_two, gm4Pair, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      push_cast; ring
    rw [hq]
    by_contra hle
    push_neg at hle
    have s0 := sq_nonneg (v 0)
    have s1 := sq_nonneg (v 0 + v 1)
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv01 : v 0 + v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv1 : v 1 = 0 := by linarith
    apply hv; funext i; fin_cases i
    · exact hv0
    · exact hv1
  · refine ⟨by simp only [chQmH, grMul2, chQ, chOmH, GrClass.mk.injEq]; norm_num,
      by simp only [chK4, chU, GrClass.mk.injEq]; norm_num,
      by simp only [chK3, chU, GrClass.mk.injEq]; norm_num⟩
  · exact ⟨by norm_num [chK3, chQmH, grMul2, chQ, chOmH, chU],
      by norm_num [chK3, chQmH, grMul2, chQ, chOmH, chU],
      by norm_num [intH2, chK3, chQmH, grMul2, chQ, chOmH, chU],
      by norm_num [intH2, c2FromCh, chK3, chQmH, grMul2, chQ, chOmH, chU]⟩
  · refine ⟨by norm_num [chK4, chQmH, grMul2, chQ, chOmH, chU],
      by norm_num [chK4, chQmH, grMul2, chQ, chOmH, chU],
      ?_,
      by norm_num [intH2, chK4, chU],
      by norm_num [intH2, chQmH, grMul2, chQ, chOmH],
      by norm_num [intS11, chK4, chU],
      by norm_num [intS11, chQmH, grMul2, chQ, chOmH],
      by norm_num [intH2, c2FromCh, chK4, chU],
      by norm_num [intH2, c2FromCh, chQmH, grMul2, chQ, chOmH]⟩
    intro heq
    have := congrArg GrClass.d2_s11 heq
    norm_num [chK4, chQmH, grMul2, chQ, chOmH, chU] at this
  · norm_num [chiP1]
