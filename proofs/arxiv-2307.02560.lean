import OMAStatements.S_arxiv_2307_02560
import Mathlib
open OMA.S_arxiv_2307_02560

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_02560.main) := by
  intro h
  obtain ⟨g, _, hg⟩ := h ℂ 1 2 1 (by decide) (by decide) (by decide) (by decide)
  have hp : predicted 1 2 1 g := hg.1
  obtain ⟨_, hi⟩ := hp
  simp [hilbertRing, show (1 : ℕ) - 3 = 0 by decide] at hi
  omega