import OMAReductions.R_mo_387264_R1
import Mathlib

/-!
Upper bound. A feasible family is either `{∅}` (then `1 ≤ bound n k`), or an intersecting family;
split it by set size and bound each layer by Erdős–Ko–Rado.
-/

open OMA.S_mo_387264 Finset in
theorem OMA.solution : OMA.R_mo_387264_R1.H2 := by
  rintro n k hnk _ ⟨F, ⟨hc, hp⟩, rfl⟩
  by_cases h : (F : Set (Finset (Fin n))) = {⊥}
  · rw [coe_eq_singleton.1 h, card_singleton, bound]
    split_ifs
    · rfl
    rw [Icc_eq_cons_Ioc (by omega), sum_cons]
    simp
  have hF := Set.intersecting_iff_pairwise_not_disjoint.2 ⟨hp, h⟩
  refine (card_eq_sum_card_fiberwise (t := Icc 1 k) fun A hA =>
    mem_Icc.2 ⟨card_pos.2 (nonempty_of_ne_empty (hF.ne_bot hA)), hc A hA⟩).trans_le
    ((sum_le_sum fun r hr => erdos_ko_rado (hF.mono (filter_subset _ _)) (fun A hA => (mem_filter.1 hA).2)
      (by simp at hr; omega)).trans ?_)
  unfold bound
  split_ifs <;> simp_all
