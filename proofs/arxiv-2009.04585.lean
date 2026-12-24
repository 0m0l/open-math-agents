import OMAStatements.S_arxiv_2009_04585
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  refine (Set.Finite.pi (t := fun _ : ι => Set.Iic (q w).toNat) (fun _ => Set.finite_Iic _)).subset ?_
  intro a ha i _
  have ha' : ∑ j, a j • v j = w := ha
  have h : q w = ∑ j, (a j : ℤ) * q (v j) := by
    rw [← ha', map_sum]; simp
  have h1 : (a i : ℤ) * q (v i) ≤ q w := by
    rw [h]
    exact Finset.single_le_sum (f := fun j => (a j : ℤ) * q (v j))
      (fun j _ => mul_nonneg (by positivity) (hq j).le) (Finset.mem_univ i)
  have h2 := hq i
  have : (a i : ℤ) ≤ q w := le_trans (by nlinarith) h1
  simp only [Set.mem_Iic]
  omega
