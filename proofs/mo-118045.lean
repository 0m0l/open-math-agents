import OMAStatements.S_mo_118045

-- The off-diagonal terms vanish when the projector is applied to the sum.
theorem OMA.solution : type_of% @OMA.S_mo_118045.main := by
  classical
  intro ι R M _ _ _ _ p idem orth diag
  refine ⟨⟨fun x i => ⟨p i • x, by rw [← mul_smul, idem]⟩,
    fun v => ∑ i, (v i).1, ?_, ?_⟩, fun _ _ => rfl, fun _ => rfl, ?_⟩
  · intro x
    change (∑ i, p i • x) = x
    rw [← Finset.sum_smul, diag, one_smul]
  · intro v
    funext i
    apply Subtype.ext
    change p i • (∑ j, (v j).1) = (v i).1
    rw [Finset.smul_sum, Finset.sum_eq_single i]
    · exact (v i).2
    · intro j _ h
      rw [← (v j).2, ← mul_smul, orth i j h.symm, zero_smul]
    · simp
  · intro H _ cl h i v j hij
    simpa only [v.2] using (h i v.1 j).2 hij
