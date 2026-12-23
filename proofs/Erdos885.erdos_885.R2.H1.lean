import OMAReductions.R_Erdos885_erdos_885_R2

/-! Proof of step Erdos885.erdos_885.R2.H1 (the cases `1 ≤ k ≤ 4`).
`k = 1`: the family `{1}` with common factor difference `0`. The cases `k = 2, 3, 4` are the
proved variants `Erdos885.erdos_885.variants.k_eq_2/3/4` of the FormalConjectures library
(explicit witnesses of Erdős–Rosenfeld, Jiménez-Urroz and Bremner), cited with thanks. -/

namespace OMA.F1Erdos885

open Erdos885

theorem k_eq_1 : ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = 1 ∧
    (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ 1 := by
  refine ⟨{1}, by simp, by simp, ?_⟩
  have hsub : ({0} : Set ℕ) ⊆ ⋂ n ∈ ({1} : Finset ℕ), factorDifferenceSet n := by
    simp only [Set.subset_def, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_singleton]
    rintro d rfl n rfl
    exact ⟨1, 1, by norm_num, by norm_num⟩
  have hfin : (⋂ n ∈ ({1} : Finset ℕ), factorDifferenceSet n).Finite :=
    (factorDifferenceSet_finite (by norm_num : 1 ≤ 1)).subset (Set.iInter₂_subset 1 (by simp))
  have h1 : ({0} : Set ℕ).ncard = 1 := Set.ncard_singleton 0
  have h2 := Set.ncard_le_ncard hsub hfin
  rw [h1] at h2
  exact h2

theorem H1_holds : OMA.R_Erdos885_erdos_885_R2.H1 := by
  intro k hk1 hk4
  interval_cases k
  · exact k_eq_1
  · exact erdos_885.variants.k_eq_2
  · exact erdos_885.variants.k_eq_3
  · exact erdos_885.variants.k_eq_4

end OMA.F1Erdos885

theorem OMA.solution : OMA.R_Erdos885_erdos_885_R2.H1 := OMA.F1Erdos885.H1_holds
