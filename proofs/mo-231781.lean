import OMAStatements.S_mo_231781
import Mathlib

-- Problem: mo-231781
-- Upstream: https://mathoverflow.net/questions/231781
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_231781.main := by
  constructor
  · rintro T U V shT shU tensor h s hs ⟨t, ht⟩ hinj
    apply ht
    apply hinj
    change tensor (shT t) s = tensor t s
    rw [h, hs]
  · intro T _ sh t ht
    apply strictMono_int_of_lt_succ
    intro n
    rw [zpow_add, zpow_one]
    exact (sh ^ n).strictMono ht
