import OMAStatements.S_arxiv_2009_04585

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  classical
  refine Set.Finite.subset
    (Finset.finite_toSet (Fintype.piFinset fun _ : ι => Finset.range ((q w).toNat + 1))) ?_
  intro a ha
  simp only [Set.mem_setOf_eq] at ha
  have hq2 : ∑ i, (a i : ℤ) * q (v i) = q w := by
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, nsmul_eq_mul]
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  intro i
  have h1 : (a i : ℤ) * q (v i) ≤ ∑ j, (a j : ℤ) * q (v j) :=
    Finset.single_le_sum (f := fun j => (a j : ℤ) * q (v j))
      (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hq j).le) (Finset.mem_univ i)
  have h2 : (a i : ℤ) ≤ (a i : ℤ) * q (v i) :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (hq i)
  omega
