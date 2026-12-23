import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1
import Mathlib

open Finset Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1.H2 := by
  intro q M f
  by_contra hcon
  push_neg at hcon
  have hq : 0 < q := Nat.pos_of_ne_zero (by
    rintro rfl
    exact (f 0).elim0)
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hsum : ∑ c : Fin q, ((Icc 1 M).filter fun n => f n = c).card = M := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Icc 1 M) (t := univ) (f := f)
      (fun _ _ => mem_univ _)]
    simp
  have : ∑ c : Fin q, q * ((Icc 1 M).filter fun n => f n = c).card
      < ∑ _c : Fin q, M :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty (fun c _ => hcon c)
  rw [← Finset.mul_sum, hsum] at this
  simp at this
