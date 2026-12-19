import OMAStatements.S_mo_330895
import Mathlib

open OMA.S_mo_330895

theorem OMA.solution : type_of% @OMA.S_mo_330895.main := by
  intro ε hε
  have hR : primalityRadii 4 = {1} := by decide
  refine ⟨4, by decide, by norm_num, {1}, by rw [hR], ?_, ?_⟩
  · intro a ha b hb c hc d hd _
    simp only [Finset.mem_singleton] at ha hb hc hd
    subst ha hb hc hd
    simp
  · simp only [g, hR, Finset.card_singleton, Nat.cast_one]
    linarith
