import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1
import Mathlib

open Finset Nat CharP in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro N _ A H F
  have ⟨p, P, q, r⟩ := bertrand (2 * N) ?_
  simp [subset_iff] at H
  have I := natCast_injOn_Iio (ZMod p) p
  refine ⟨(addEnergy_eq_card_filter A A ▸ le_card_add_mul_addEnergy A A).trans_eq' (by ring),
    p, P, q, ?_, card_image_iff.2 (I.mono fun u a => (H a).trans (by omega)), ?_⟩
  swap
  simp_rw [forall_lt_succ_left]
  simp
  intro d D x X y Y Q z Z R w W S
  have : z + x = 2 * y ∧ y + w = 2 * z ∧ x ≠ y := ⟨I ?_ ?_ ?_, I ?_ ?_ ?_, ?_⟩
  refine F ⟨x ⊓ w, x ⊔ y - x ⊓ y, ?_, fun i =>
    (?_ : {x, y, z, w} ⊆ A) (by fin_cases i <;> simp <;> omega)⟩
  all_goals first | omega | simp; linarith [H X, H Y, H Z, H W] | simp [subset_iff, *] <;> ring | intro r; simp_all
