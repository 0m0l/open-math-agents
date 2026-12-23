import OMAStatements.S_arxiv_1804_03165
import Mathlib

open Finset MvPolynomial OMA.S_arxiv_1804_03165

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03165.main := by
  intro I G _ _ _ a b n d curv
  rw [← Matrix.map_mul, curv]
  have : specialize a b n (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i)) = 0 := by
    simp only [map_sum, map_mul, map_sub, specialize, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
    have h : ∀ i, (X (a i) - X (b i) : MvPolynomial I ℚ) * ∑ j ∈ range n, X (a i) ^ j * X (b i) ^ (n - 1 - j)
        = X (a i) ^ n - X (b i) ^ n := fun i => by
      rw [mul_comm]; exact (Commute.all _ _).geom_sum₂_mul n
    simp only [h, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp a (fun i => (X i : MvPolynomial I ℚ) ^ n), Equiv.sum_comp b (fun i => (X i : MvPolynomial I ℚ) ^ n), sub_self]
  ext i j : 1
  rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · exact this
  · simp
