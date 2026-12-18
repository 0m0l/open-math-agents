import OMAStatements.S_arxiv_2006_08171
import Mathlib

theorem OMA.diag (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℕ → ℕ → ℂ) (z : ℕ → E) (N i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
    ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
  rw [Finset.mem_Icc] at hi
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => ⟨x.1 + x.2 - 1, x.2⟩) (fun x _ => ⟨x.1 + 1 - x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
    omega
  · rintro ⟨j, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
    omega
  · rintro ⟨n, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨j, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨n, k⟩ h
    rfl


theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N _
  refine ⟨fun i hi => OMA.diag E a z N i hi, ?_⟩
  refine Finset.sup_le (fun i hi => ?_)
  rw [OMA.diag E a z N i hi]
  refine (nnnorm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  exact Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
