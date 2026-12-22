import OMAStatements.S_arxiv_2009_04585

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : ι => {n : ℕ | n ≤ (q w).toNat}) (fun _ => Set.finite_le_nat _))
  intro a ha
  have ha' : ∑ i, a i • v i = w := ha
  show a ∈ Set.pi Set.univ _
  intro i _
  show a i ≤ (q w).toNat
  have h1 : q w = ∑ j, (a j : ℤ) * q (v j) := by
    rw [← ha']; simp [map_sum]
  have h2 : (a i : ℤ) * q (v i) ≤ ∑ j, (a j : ℤ) * q (v j) :=
    Finset.single_le_sum (f := fun j => (a j : ℤ) * q (v j)) (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hq j).le) (Finset.mem_univ i)
  have h3 : (a i : ℤ) ≤ (a i : ℤ) * q (v i) := le_mul_of_one_le_right (Int.natCast_nonneg _) (hq i)
  omega
