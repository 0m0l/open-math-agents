import OMAStatements.S_mo_352521
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hcard ⟨v, hv⟩ hc
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p⟩ := hc.preconnected v w
  cases p with
  | nil => exact hw rfl
  | cons h _ =>
    have : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).2 ⟨_, h⟩
    omega
