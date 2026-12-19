import OMAStatements.S_mo_397320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ hG
  exact hG.card_edgeFinset
