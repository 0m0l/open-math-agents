import OMAStatements.S_mo_451450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  have hfin : (Set.Icc (fun _ _ => (-1:ℤ)) (fun _ _ => (1:ℤ)) :
      Set (Fin n → Fin n → ℤ)).Finite := Set.finite_Icc _ _
  refine hfin.subset ?_
  rintro (A : Matrix (Fin n) (Fin n) ℤ) ⟨hA, -⟩
  have key : ∀ i j, A i j * A i j ≤ 1 := by
    intro i j
    have h1 : (A * A.transpose) i i = 1 := by rw [hA]; simp
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.transpose_apply] at h1
    exact le_of_le_of_eq (Finset.single_le_sum (f := fun k => A i k * A i k)
      (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)) h1
  refine ⟨?_, ?_⟩
  · intro i j
    show (-1:ℤ) ≤ A i j
    nlinarith [key i j]
  · intro i j
    show A i j ≤ (1:ℤ)
    nlinarith [key i j]
