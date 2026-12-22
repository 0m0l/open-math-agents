import OMAReductions.R_mo_512630_R2

/- Credit: @bigdegenenergy. -/

private lemma shifted_product_factorial (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (k + 1)) = (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m + 1)]
    rw [Finset.prod_insert (by simp), ih]
    exact (Nat.factorial_succ (m + 1)).symm

theorem OMA.solution : OMA.R_mo_512630_R2.H1 := by
  intro n p _ hnp hp
  letI : Fact p.Prime := ⟨hp⟩
  have hsum (k : ℕ) : (∑ j ∈ Finset.range 2, k ^ j) = k + 1 := by
    simp [Finset.sum_range_succ, Nat.add_comm]
  simp_rw [hsum]
  rw [shifted_product_factorial, Nat.mul_comm n p,
    padicValNat_factorial_mul_add n hp.one_lt, padicValNat_factorial_mul]
  have hndvd : ¬ p ∣ n.factorial := fun h => (Nat.not_le_of_gt hnp) (hp.dvd_factorial.mp h)
  rw [padicValNat.eq_zero_of_not_dvd hndvd, zero_add]
