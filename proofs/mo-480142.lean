import OMAStatements.S_mo_480142
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_480142.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ d A hA
    refine ⟨fun x hx => Matrix.eq_zero_of_mulVec_eq_zero hA hx, ?_⟩
    have h : (A.map (algebraMap R (FractionRing R))).det = algebraMap R (FractionRing R) A.det := by
      rw [RingHom.map_det]; rfl
    rw [h, isUnit_iff_ne_zero]
    exact fun h0 => hA ((IsFractionRing.injective R (FractionRing R)) (by rw [h0, map_zero]))
  · intro R _ d A
    exact Matrix.mulVec_surjective_iff_isUnit.trans (Matrix.isUnit_iff_isUnit_det A)
  · have hd : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 2 := by
      simp [Matrix.det_fin_two_of]
    refine ⟨hd, by rw [hd]; norm_num, ?_⟩
    rintro ⟨x, hx⟩
    have := congrFun hx 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    omega
  · intro K U V _ _ _ _ _ _ _
    exact Module.finrank_tensorProduct
