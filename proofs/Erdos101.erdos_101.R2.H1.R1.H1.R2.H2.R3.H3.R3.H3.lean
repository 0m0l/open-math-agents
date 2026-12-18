import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3.H3 := by
  intro ρ hρ S S1 S2 S3 hS T' hT hmem
  have hS' : (0 : ℝ) < S.card := mod_cast hS
  have hpos : (0 : ℝ) < T'.card := lt_of_lt_of_le (mul_pos hρ (pow_pos hS' 2)) hT
  have hne : T'.Nonempty := card_pos.1 (by exact_mod_cast hpos)
  obtain ⟨e, he⟩ := hne
  obtain ⟨h1, h2, h3⟩ := hmem e he
  exact ⟨card_pos.2 ⟨_, h1⟩, card_pos.2 ⟨_, h2⟩, card_pos.2 ⟨_, h3⟩⟩
