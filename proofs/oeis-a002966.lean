import OMAStatements.S_oeis_a002966
open Finset Set

-- The two sets coincide: over ℚ each product over univ.erase i is P * (1 / x i) with P the full product, and P > 0.
theorem OMA.solution : type_of% @OMA.S_oeis_a002966.main := fun _ _ =>
  congrArg ncard <| ext fun x => and_congr_right fun _ => and_congr_right fun hp => by
  have : 0 < (∏ i, x i : ℚ) := prod_pos fun _ _ => by simp [hp]
  have h (i) : (∏ j ∈ univ.erase i, x j : ℚ) = (∏ i, x i : ℚ) * (1 / x i : ℚ) := by
    field_simp [(hp i).ne']; simp [prod_erase_mul]
  qify [h, ← mul_sum]
  constructor <;> intro <;> nlinarith
