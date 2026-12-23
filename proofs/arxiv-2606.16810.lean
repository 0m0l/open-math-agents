import OMAStatements.S_arxiv_2606_16810

-- Stability of the ideal by span_induction with simp-closed cases; the bot case gives sigma = refl.
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16810.main := by
  intro k A _ _ _ D σ hs hc
  refine (hs _ fun a ha => ?_).imp (fun h => AlgEquiv.ext fun a => sub_eq_zero.1 (Ideal.mem_bot.1 ?_)) id
  · refine Submodule.span_induction (fun _ ⟨x, h⟩ => h ▸ by simp [hc]; exact Ideal.subset_span ⟨_, rfl⟩) (by simp) (fun _ _ _ _ => by simpa using add_mem) (fun b x h hx => by simpa [D.leibniz] using add_mem (Ideal.mul_mem_left _ b hx) (Ideal.mul_mem_right (D b) _ h)) ha
  · exact h ▸ Ideal.subset_span ⟨a, rfl⟩

