import OMAStatements.S_mo_309672
import Mathlib

/-!
Take y = (a + f a)/2: it lies in the interval since a and f a do, and by the midpoint and
involution hypotheses f y = (f a + f (f a))/2 = (f a + a)/2 = y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hf hinv hmid
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa := hf a ha
  refine ⟨(a + f a) / 2, ⟨by linarith [hfa.1], by linarith [hfa.2]⟩, ?_⟩
  rw [hmid a ha (f a) hfa, hinv a ha]
  ring
