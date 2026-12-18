import OMAStatements.S_mo_96170
import Mathlib
open OMA.S_mo_96170 MvPolynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96170.main) := by
  intro h
  have := ((h 1 2 one_pos two_pos (X 0 ^ 2) (by simp) ((isHomogeneous_X ℂ 0).pow 2) (fun s hs _ => by ext i; fin_cases i; simpa using hs) 0).1 0 0).image continuous_snd
  exact noncompact_univ ℂ (this.of_isClosed_subset isClosed_univ fun z _ => ⟨(0, z), by simp [U, pderiv_X], rfl⟩)
