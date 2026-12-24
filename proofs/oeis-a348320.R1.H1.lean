import OMAReductions.R_oeis_a348320_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a348320

theorem OMA.solution : OMA.R_oeis_a348320_R1.H1 := by
  intro m k hm hpal hk hn
  exact ⟨⟨m, k, hpal, by omega, rfl⟩, hn⟩

