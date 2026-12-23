import OMAStatements.S_mo_118045

-- The off-diagonal terms vanish when the projector is applied to the sum.
theorem OMA.solution : type_of% @OMA.S_mo_118045.main := by
  intro ι R M _ _ _ _ p idem orth diag
  refine ⟨⟨fun x i => ⟨p i • x, by rw [← mul_smul, idem]⟩,
    fun v => ∑ i, (v i).val, ?_, ?_⟩, fun _ _ => rfl, fun _ => rfl, ?_⟩
  · intro x
    change (∑ i, p i • x) = x
    rw [← Finset.sum_smul, diag, one_smul]
  · intro v
    funext i
    apply Subtype.ext
    change p i • (∑ j, (v j).val) = (v i).val
    rw [Finset.smul_sum, Finset.sum_eq_single i]
    · grind
    · intro j _ h
      rw [← (v j).property, ← mul_smul, orth i j h.symm, zero_smul]
    · simp
  · grind
