import OMAStatements.S_mo_436281
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_436281.main := by
  intro E F ι _ _ _ _ _ J D A B P T ord partition invJ invD powers swap hP hT comp bounded s
  let R (i : ι) := (P s).comp ((T i).comp (P (-s)))
  have hz (i : ι) : R i ∈ ord 0 := by
    simpa only [zero_add, add_neg_cancel] using
      comp _ _ _ (hP s) _ (comp _ _ _ (hT i) _ (hP (-s)))
  let K (i : ι) : E × F →L[ℂ] E × F := ⟨R i, bounded _ (hz i)⟩
  have act (i : ι) (x : E) (y : F) :
      K i (J s x, D s y) = (J s (B i y), D s (A i x)) := by
    change P s (T i (P (-s) (J s x, D s y))) = _
    rw [powers (-s), invJ, invD, swap, powers]
  let C := 1 + ∑ i, ‖K i‖
  have total : (∑ i, ‖K i‖) ≤ C := le_add_of_nonneg_left zero_le_one
  refine ⟨C, by unfold C; positivity, fun x => ⟨?_, ?_⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right total (norm_nonneg (J s x)))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have h := (K i).le_opNorm (J s x, D s 0)
    rw [act, map_zero, map_zero, map_zero] at h
    simpa [Prod.norm_def] using h
  · calc
      ‖J s x‖ = ‖∑ i, J s (B i (A i x))‖ := by rw [← map_sum, partition]
      _ ≤ ∑ i, ‖J s (B i (A i x))‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        have h := (K i).le_opNorm (J s 0, D s (A i x))
        rw [act, map_zero, map_zero, map_zero] at h
        have hi' : ‖K i‖ ≤ C :=
          (single_le_sum (f := fun j => ‖K j‖) (fun j _ => norm_nonneg _) hi).trans total
        apply le_trans _ (mul_le_mul_of_nonneg_right hi' (norm_nonneg (D s (A i x))))
        simpa [Prod.norm_def] using h
