import OMAStatements.S_arxiv_2103_06903
import Mathlib


open OMA.S_arxiv_2103_06903 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06903.main := by
  intro X R H _ _ _ _ _ s coordinate root ρ hs hρ q Htilde hsign A μ
  have key : subsetSum q Htilde A μ =
      -subsetSum q Htilde (A.map s.toEquiv.toEmbedding) (dot s ρ μ) := by
    unfold subsetSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun I => I.map s.toEquiv.toEmbedding)
      (fun J => J.map s.symm.toEquiv.toEmbedding) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_powerset] at hI ⊢
      exact Finset.map_subset_map.mpr hI
    · intro J hJ
      simp only [Finset.mem_powerset] at hJ ⊢
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hJ hy
      rw [Finset.mem_map] at this
      obtain ⟨z, hz, rfl⟩ := this
      simpa using hz
    · intro I _
      ext x
      simp
    · intro J _
      ext x
      simp
    · intro I _
      simp only [Finset.card_map, Finset.sum_map]
      have hsum : ∑ x ∈ I, s.toEquiv.toEmbedding x = s (∑ x ∈ I, x) := by
        rw [map_sum]; rfl
      rw [hsum]
      have hd : dot s ρ μ - s (∑ x ∈ I, x) = dot s ρ (μ - ∑ x ∈ I, x) := by
        unfold dot
        rw [show μ - ∑ x ∈ I, x + ρ = (μ + ρ) - ∑ x ∈ I, x by abel, map_sub]
        abel
      rw [hd, hsign (μ - ∑ x ∈ I, x), smul_neg]
  refine ⟨key, ?_⟩
  intro hA hμ
  have hdot : dot s ρ μ = μ := by
    unfold dot
    rw [hs, map_add, hμ, hρ]
    simp
  rw [← hA, hdot] at key
  have h2 : (2 : ℕ) • subsetSum q Htilde A μ = 0 := by
    rw [two_nsmul]
    nth_rewrite 2 [key]
    simp
  exact (nsmul_eq_zero_iff_right (by norm_num)).mp h2
