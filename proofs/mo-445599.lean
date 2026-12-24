import OMAStatements.S_mo_445599
import Mathlib.SetTheory.Cardinal.Order

open OMA.S_mo_445599

theorem OMA.solution : type_of% @OMA.S_mo_445599.main := by
  intro _ W R Q d
  exfalso
  rcases le_total (Cardinal.mk W) (Cardinal.mk Q) with h | h
  · obtain ⟨f⟩ := (Cardinal.le_def W Q).mp h
    obtain ⟨b, hb⟩ := d.bounded f (fun _ => True) (fun _ _ _ _ e => f.injective e)
    exact d.irr b (hb b trivial)
  · obtain ⟨f⟩ := (Cardinal.le_def Q W).mp h
    exact d.quotient.proper (d.quotient.thin f (fun _ => True)
      (fun _ _ _ _ e => f.injective e))
