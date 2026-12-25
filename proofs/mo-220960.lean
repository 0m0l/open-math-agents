import OMAStatements.S_mo_220960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220960.main := by
  refine ⟨fun R _ α β ↦ ⟨by ring, by ring⟩, fun F _ α β hα hβ ↦ ?_, ?_, ?_⟩
  · field_simp [hα, hβ]; ring
  · intro F _ A
    refine ⟨?_, ?_⟩
    · congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    · have hr := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 3) F F)
      have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin 3) F F) := fun c ↦
        ⟨Matrix.diagonal ![c, 0, 0], by simp [Matrix.traceLinearMap_apply, Matrix.trace_diagonal, Fin.sum_univ_three]⟩
      have hrange : Module.finrank F (LinearMap.range (Matrix.traceLinearMap (Fin 3) F F)) = 1 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
      have htot : Module.finrank F (Matrix (Fin 3) (Fin 3) F) = 9 := by
        simp [Module.finrank_matrix]
      omega
  · intro G _ _ H d
    have hm := H.index_mul_card
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hidx : H.index = Nat.card G / Nat.card H := by
      rw [← hm, Nat.mul_div_cancel _ hpos]
    rw [hidx]
