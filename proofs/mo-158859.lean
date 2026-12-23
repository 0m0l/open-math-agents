import OMAStatements.S_mo_158859
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158859.main := by
  intro Ω E _ X hX t ht
  obtain ⟨δ, hδ, hconst⟩ := hX t ht
  unfold OMA.S_mo_158859.natural
  apply le_antisymm
  · refine le_iInf₂ (fun u hu => ?_)
    refine iSup₂_le (fun s hs => ?_)
    exact le_iSup₂_of_le s ⟨hs.1, hs.2.trans hu.le⟩ le_rfl
  · refine le_trans (iInf₂_le (t + δ) (by linarith)) ?_
    refine iSup₂_le (fun s hs => ?_)
    by_cases h : s ≤ t
    · exact le_iSup₂_of_le s ⟨hs.1, h⟩ le_rfl
    · have e : X s = X t := funext (fun ω => hconst s (le_of_lt (not_le.mp h)) hs.2 ω)
      rw [e]
      exact le_iSup₂_of_le t ⟨ht, le_refl t⟩ le_rfl
