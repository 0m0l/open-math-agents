import OMAStatements.S_arxiv_2610_31826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31826.main := by
  intro X _
  funext ξ
  simp only [OMA.S_arxiv_2610_31826.conv, OMA.S_arxiv_2610_31826.one,
    OMA.S_arxiv_2610_31826.unitFn, one_mul]
  have key : ∑ u ∈ ξ.toFinset.powerset, ((-1 : ℤ) ^ u.card) =
      ∑ p ∈ (Multiset.antidiagonal ξ).toFinset, OMA.S_arxiv_2610_31826.delta X p.2 := by
    refine Finset.sum_bij_ne_zero (fun u _ _ => (ξ - u.val, u.val)) ?_ ?_ ?_ ?_
    · intro u hu _
      have hle : u.val ≤ ξ := by
        rw [Multiset.le_iff_subset u.nodup]
        intro x hx
        exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu hx)
      simp [Multiset.mem_antidiagonal, tsub_add_cancel_of_le hle]
    · intro u _ _ v _ _ h
      exact Finset.val_injective (Prod.ext_iff.mp h).2
    · intro p hp hne
      have hnd : p.2.Nodup := by
        by_contra h
        exact hne (by simp [OMA.S_arxiv_2610_31826.delta, h])
      have hp' : p.1 + p.2 = ξ := by simpa [Multiset.mem_antidiagonal] using hp
      refine ⟨⟨p.2, hnd⟩, ?_, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro x hx
        rw [Multiset.mem_toFinset, ← hp']
        exact Multiset.mem_add.mpr (Or.inr hx)
      · simp
      · ext <;> simp [← hp']
    · intro u _ _
      simp [OMA.S_arxiv_2610_31826.delta, u.nodup, Finset.card_val]
  rw [← key, Finset.sum_powerset_neg_one_pow_card]
  simp [Multiset.toFinset_eq_empty]
