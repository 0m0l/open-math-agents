import OMAStatements.S_mo_297275
import Mathlib

-- Problem: mo-297275
-- Upstream: https://mathoverflow.net/questions/297275
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_297275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro h
  have hw : CrossesOnce (n := 1) [(0, true)] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  have he := h 1 [(0, true)] hw
  simp only [braidOf, if_true, mul_one] at he
  let f : Fin 1 → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have hr : ∀ r ∈ {r | BraidRel 1 r}, FreeGroup.lift f r = 1 := by
    intro r hr
    change BraidRel 1 r at hr
    cases hr <;> omega
  have ht := congrArg (PresentedGroup.toGroup hr) he
  rw [map_pow, PresentedGroup.toGroup.of, map_one] at ht
  change (1 : ℤ) + 1 = 0 at ht
  omega
