import OMAReductions.R_PartitionParity_subbarao_odd_R1
open Filter Asymptotics Real in
theorem OMA.solution : OMA.R_PartitionParity_subbarao_odd_R1.H2 := by
  intro S h
  by_contra hf
  have g : (fun X : ℝ => ({n : ℕ | (n : ℝ) ≤ X ∧ n ∈ S}.ncard : ℝ)) =O[atTop] (fun _ => (1 : ℝ)) :=
    isBigO_of_le' (c := S.ncard) _ fun X => by simpa using (Set.ncard_le_ncard (fun n hn => hn.2) (Set.not_infinite.1 hf) : _ ≤ S.ncard)
  have := ((h.trans g).mul (isBigO_refl log atTop)).trans_isLittleO ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).congr_left fun x => (one_mul _).symm)
  refine isLittleO_irrefl ((eventually_gt_atTop 0).mono fun X hX => (rpow_pos_of_pos hX _).ne').frequently (this.congr' ((eventually_gt_atTop 1).mono fun X hX => ?_) EventuallyEq.rfl)
  simp [div_mul_cancel₀ _ (log_pos hX).ne', sqrt_eq_rpow]
