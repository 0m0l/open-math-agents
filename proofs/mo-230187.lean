import OMAStatements.S_mo_230187
import Mathlib

open OMA.S_mo_230187

theorem OMA.solution : type_of% @OMA.S_mo_230187.main := by
  intro n hn
  have : (3 : ℤ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨(2,1), ⟨fun _ _ h => isUnit_of_dvd_one h, by decide, ?_, .inr ?_⟩, by norm_num [Crepant]⟩,
    (1,1), (1,2), ⟨fun _ h _ => isUnit_of_dvd_one h, by decide, ?_, .inr ?_⟩,
    ⟨fun _ h _ => isUnit_of_dvd_one h, by decide, ?_, .inl (by decide)⟩, rfl, rfl, by decide⟩ <;>
  dsimp [det] <;> omega
