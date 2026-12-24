import OMAStatements.S_arxiv_2011_02192
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_02192.main := by
  intro h1 h2 μ a2 a4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_diagonal, Fin.prod_univ_four]
    simp [μ, a2, a4]
    ring
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp [μ, a2, a4]
    ring
  · simp only [a2, a4]
    ring
  · rw [Fin.prod_univ_four]
    have e0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
    have e1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
    have e2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
    have e3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
    rw [e0, e1, e2, e3]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_empty]
    simp [μ, a2, a4]
    ring
