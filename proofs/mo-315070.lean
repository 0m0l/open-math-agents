import OMAStatements.S_mo_315070
import Mathlib
open OMA.S_mo_315070
theorem OMA.solution : type_of% @OMA.S_mo_315070.main := by
  rintro ⟨e⟩
  have h (b : C₁ _) : Finsupp.liftAddHom (fun _ => .id ℤ) (boundary unitInterval b) = 0 := by
    induction b using Finsupp.induction_linear <;> simp_all [boundary, -Finsupp.liftAddHom_apply, Finsupp.liftAddHom_apply_single]
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff (Finsupp.single (0 : unitInterval) 1)).1 (e.injective (by
    rw [map_zero]
    induction e _ using QuotientAddGroup.induction_on with
    | H a => apply (QuotientAddGroup.eq_zero_iff a).2; exact ⟨(0, a), by simp [identityConeBoundary]⟩))
  simpa [hb] using h b
