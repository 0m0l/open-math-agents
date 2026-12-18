import OMAStatements.S_mo_83054

open OMA.S_mo_83054

-- Shift the series by one index and write each shifted term as a combination of the exp series
-- and its shifts by 1 and 2; then simp, field_simp and ring check everything.
theorem OMA.solution : type_of% @OMA.S_mo_83054.main := fun x y t => by
  have H : HasSum (fun n : ℕ => t ^ n / n.factorial) (Real.exp t) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp t
  refine ⟨by simpa [lag, div_eq_inv_mul] using H, fun ht => (hasSum_nat_add_iff' 1).mp ?_⟩
  convert ((H.mul_left t).add (((hasSum_nat_add_iff' 1).mpr H).mul_left (1 - x - y))).add
    (((hasSum_nat_add_iff' 2).mpr H).mul_left (x * y / t)) using 2 <;> (try rfl) <;>
    simp [lag, Finset.sum_range_succ, Nat.factorial, add_comm 1] <;> field_simp <;> ring
