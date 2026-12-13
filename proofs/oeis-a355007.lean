import OMAStatements.S_oeis_a355007

-- h: coefficient k of the product is c^k * stirlingFirst (m+1) (k+1), by induction on m.
open OMA.S_oeis_a355007 Polynomial Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a355007.main := by
  have h (c m k : ℕ) : (∏ j ∈ Icc 1 m, (C j + C c * X)).coeff k = c ^ k * stirlingFirst (m + 1) (k + 1) := by
    induction m generalizing k <;> cases k <;> simp_all [coeff_one, stirlingFirst, prod_Icc_succ_top, mul_add, ← mul_assoc] <;> ring
  rintro (_|m) (_|j) _ _
  iterate 3 omega
  simp only [T, A056856, Nat.add_sub_cancel, h]
  ring
