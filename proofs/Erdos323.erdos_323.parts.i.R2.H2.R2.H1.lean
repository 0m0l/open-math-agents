import OMAReductions.R_Erdos323_erdos_323_parts_i_R2_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R2.H1 := by
  intro α _ g
  have total : (∑ s ∈ univ.image g, (univ.filter fun a => g a = s).card) =
      Fintype.card α := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem
      (fun a ha => mem_image_of_mem g ha), card_univ]
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, total] using
    sum_mul_sq_le_sq_mul_sq (univ.image g) (fun _ => (1 : ℕ))
      (fun s => (univ.filter fun a => g a = s).card)
