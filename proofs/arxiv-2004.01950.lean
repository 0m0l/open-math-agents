import OMAStatements.S_arxiv_2004_01950

open MulAction Subgroup OMA.S_arxiv_2004_01950

-- Normality via le_normalizer_closure_iff (conjugates of fixing elements fix a translated point),
-- the index bound from stabilizer x being inside the subgroup, and the orbit criterion by cancelling a.
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01950.main := fun G X _ _ _ _ =>
  ⟨normalizer_eq_top_iff.1 (eq_top_iff.2 (le_normalizer_closure_iff.2 fun a _ g ⟨x, hx⟩ =>
      subset_closure ⟨a • x, by simp [mul_smul, hx]⟩)),
    fun x => index_stabilizer G x ▸ index_antitone fun _ hx => subset_closure ⟨x, hx⟩,
    fun g x => ⟨fun ⟨⟨a, ha⟩, e⟩ => (mul_mem_cancel_left (inv_mem ha)).1
      (subset_closure ⟨x, by simp [mul_smul, ← e]⟩), (⟨⟨g, ·⟩, rfl⟩)⟩⟩
