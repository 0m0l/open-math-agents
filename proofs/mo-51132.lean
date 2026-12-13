import OMAStatements.S_mo_51132
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_51132.main := by
  rintro (_ | p) Q hP hQ h
  · omega
  have i : Set.InjOn (· * (p + 1) % Q) (range Q) := fun a ha b hb e =>
    (Nat.ModEq.cancel_right_of_coprime h.symm e).eq_of_lt_of_lt (mem_range.1 ha) (mem_range.1 hb)
  have s := sum_image (f := id) i
  rw [eq_of_subset_of_card_le (image_subset_iff.2 fun x _ => mem_range.2 (Nat.mod_lt _ hQ))
    (card_image_of_injOn i).ge] at s
  have d : ∑ j ∈ range Q, j * (p + 1) =
      Q * ∑ j ∈ range Q, j * (p + 1) / Q + ∑ j ∈ range Q, j * (p + 1) % Q := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (Nat.div_add_mod _ _).symm
  rw [← sum_mul] at d
  simp only [id] at s
  rw [← s] at d
  have t := sum_range_id_mul_two Q
  exact Nat.eq_of_mul_eq_mul_left hQ (by rw [Nat.add_sub_cancel]; linarith [congr(p * $t)])
