import OMAStatements.S_mo_436174

/-!
Source: https://mathoverflow.net/questions/436174
Credit: @Kay0k1

Projector criterion in an abstract correspondence ring: a quasi-idempotent scaled by an invertible central scalar yields an idempotent with the same image as a right ideal. Applies before realization; no algebraicity claim for arbitrary comparison data.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436174.main := by
  intro R inst a c u hcu huc hau ha
  refine ⟨u*a, ?_, ?_⟩
  · calc
      u*a*(u*a) = u*(a*u)*a := by simp only [mul_assoc]
      _ = u*(u*(a*a)) := by rw [hau]; simp only [mul_assoc]
      _ = u*a := by rw [ha, ← mul_assoc u c a, huc, one_mul]
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨u*y, by rw [← mul_assoc, hau]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨c*y, by rw [← hau, mul_assoc a u, ← mul_assoc u c y, huc, one_mul]⟩
