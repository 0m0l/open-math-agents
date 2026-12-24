import OMAStatements.S_mo_34312

open LieAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro K L _ _ _ _ _
  have hle : LieIdeal.killingCompl K L ⊤ ≤ radical K L := killingCompl_top_le_radical K L
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro hbot
    haveI : IsKilling K L := ⟨hbot⟩
    exact HasTrivialRadical.radical_eq_bot
  · intro hrad
    rw [hrad] at hle
    exact le_bot_iff.mp hle
