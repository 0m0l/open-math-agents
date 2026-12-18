import OMAStatements.S_mo_27738

open Finset OMA.S_mo_27738

-- After simp, each coordinate needs |x i| at most |x0|: omega gets it from
-- single_le_sum and Int.natAbs_le_iff_sq_le, and also checks the toNat witness.
theorem OMA.solution : type_of% @OMA.S_mo_27738.main := fun n a x => by
  simp [solve, -Nat.cast_natAbs]
  intro h i
  have := single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  have := @Int.natAbs_le_iff_sq_le (x i) a
  use (x i + a.natAbs).toNat
  omega
