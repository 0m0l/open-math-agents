import OMAStatements.S_mo_129290
import Mathlib
open OMA.S_mo_129290 in
theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  intro V _ G _ hG
  dsimp only
  intro x y
  have hadj : ∀ z, G.Adj z y →
      (G.dist x z : ℤ) ≤ G.dist x y + 1 ∧ (G.dist x y : ℤ) ≤ G.dist x z + 1 := by
    intro z hz
    have h1 := hG.dist_triangle (u := x) (v := y) (w := z)
    have h2 := hG.dist_triangle (u := x) (v := z) (w := y)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hz.symm] at h1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hz] at h2
    constructor <;> omega
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
    neighborCounts, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases h : G.Adj z y
    · have he := hadj z h
      simp only [h, h.symm, true_and, if_true]
      split_ifs with hc
      · rw [hc]; ring
      · rcases (by omega : (G.dist x z : ℤ) = G.dist x y ∨ (G.dist x z : ℤ) = G.dist x y - 1)
          with h' | h' <;> rw [h'] <;> ring
    · have h' : ¬ G.Adj y z := fun hh => h hh.symm
      simp [h, h']
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases h : G.Adj z y
    · have he := hadj z h
      simp only [h, h.symm, true_and, if_true]
      split_ifs with hc
      · rw [hc]; ring
      · rcases (by omega : (G.dist x z : ℤ) = G.dist x y ∨ (G.dist x z : ℤ) = G.dist x y + 1)
          with h' | h' <;> rw [h'] <;> ring
    · have h' : ¬ G.Adj y z := fun hh => h hh.symm
      simp [h, h']
