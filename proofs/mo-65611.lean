import OMAStatements.S_mo_65611
import Mathlib

open OMA.S_mo_65611

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65611.main) := by
  classical
  intro h
  have hp : packs 1 1 := by
    apply Function.Embedding.nonempty_of_card_le
    norm_num [ball, sphere, Int.card_Icc, Fintype.card_coe]
  obtain ⟨f⟩ := h 1 (by decide) 1 hp
  have hh := Fintype.card_le_of_injective f f.injective
  norm_num [ball, sphere, Int.card_Icc] at hh
