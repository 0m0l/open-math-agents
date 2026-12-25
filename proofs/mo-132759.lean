import OMAStatements.S_mo_132759

/-!
Source: https://mathoverflow.net/questions/132759
Credit: @Kay0k1

For any product homeomorphism with Euclidean ambient space, the zero slice is closed and hence complete in the restricted ambient metric. No asymptotic classification or intrinsic distance claim.
-/

open OMA.S_mo_132759

theorem OMA.solution : type_of% @OMA.S_mo_132759.main := by
  intro W _ e
  have h : Set.range (fun w => e (0,w)) = {x | (e.symm x).1 = 0} := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      simp
    · intro hx
      change (e.symm x).1 = 0 at hx
      exact ⟨(e.symm x).2, by rw [← hx]; exact e.apply_symm_apply x⟩
  rw [h]
  have hc := isClosed_eq (continuous_fst.comp e.symm.continuous) (continuous_const (y := (0 : ℝ)))
  exact ⟨hc, hc.isComplete⟩
