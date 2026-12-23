import FormalConjectures.Wikipedia.LeinsterGroup

-- Based on the accepted kernel-bijection proof by savioxavier and subsequent contributors.
open Nat

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @LeinsterGroup.cyclic_of_perfect_is_leinster := by
  intro G _ _ _ h
  change _ = _
  rw [← (perfect_iff_sum_divisors_eq_two_mul h.2).1 h]
  have c := IsCyclic.card_powMonoidHom_ker G
  refine Finset.sum_nbij' (Nat.card ·.1) (fun d ↦ ⟨(powMonoidHom d).ker, inferInstance⟩)
    ?_ ?_ (fun H _ ↦ Subtype.ext ?_) ?_ ?_ <;>
    simp_all [mem_divisors, gcd_eq_right_iff_dvd]
  · intro H _; simpa using H.card_subgroup_dvd_card
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact fun _ hx ↦ orderOf_dvd_iff_pow_eq_one.1 (H.1.orderOf_dvd_natCard hx)
  · erw [c]; exact gcd_le_right _ card_pos



