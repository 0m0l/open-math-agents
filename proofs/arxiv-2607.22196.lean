import OMAStatements.S_arxiv_2607_22196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  classical
  have : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have : Finite ℕ := Finite.of_injective F F.injective
    exact not_finite ℕ
  refine ⟨fun n => {Infinite.natEmbedding X n}, fun n => Finset.singleton_nonempty _, ?_⟩
  intro i j hij
  simp only [Function.onFun, Finset.disjoint_singleton]
  exact (Infinite.natEmbedding X).injective.ne hij
