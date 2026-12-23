import OMAReductions.R_Erdos307_erdos_307_variants_coprime_one_notMem_R1

theorem OMA.solution : OMA.R_Erdos307_erdos_307_variants_coprime_one_notMem_R1.H1 := by
  intro A hA
  refine ⟨?_, fun w hw hwA => ?_⟩
  · rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Nat.cast_div (Finset.dvd_prod_of_mem (fun x => x) ha)
      (Nat.cast_ne_zero.mpr (hA a ha).ne'), Nat.cast_prod, div_eq_mul_inv]
  · have hp : (∏ x ∈ insert w A, x) = w * ∏ x ∈ A, x := Finset.prod_insert hwA
    rw [Finset.sum_insert hwA, hp, Nat.mul_div_cancel_left _ hw, Finset.mul_sum, add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun a ha =>
      Nat.mul_div_assoc w (Finset.dvd_prod_of_mem (fun x => x) ha))
