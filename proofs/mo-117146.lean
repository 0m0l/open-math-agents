import OMAStatements.S_mo_117146

open OMA.S_mo_117146

theorem OMA.solution : type_of% @OMA.S_mo_117146.main := by
  intro n hn ζ hζ
  classical
  let atom (j : Fin n) := AddMonoidAlgebra.single (ζ^j.val) 1
  have words : (∑ x : Fin n → Fin n, if (∑ i, ζ^(x i).val) = 0 then 1 else 0 : ℕ) = ((∑ j, atom j)^n).coeff 0 := by
    rw [Finset.sum_pow']
    simp [atom, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [words, Finset.sum_pow_eq_sum_piAntidiag]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro c _
  have hv : Polynomial.cyclotomic n ℚ ∣ histogram c ↔ (∑ j, c j • ζ^j.val) = 0 := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hn, minpoly.dvd_iff]
    simp [histogram, Polynomial.aeval_monomial, nsmul_eq_mul]
  simp only [Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.cyclotomic.monic n ℚ), hv]
  simp [atom, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, Finsupp.single_apply]
