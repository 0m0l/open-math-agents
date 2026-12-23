import OMAStatements.S_arxiv_2404_17458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have key : ∀ c d : E → ℝ, ∑ e : E, c e * OMA.S_arxiv_2404_17458.shear edge d e
      = ∑ f : F, ∑ j : Fin 3, c (edge (f, j)).1 * (d (edge (f, j + 2)).1 - d (edge (f, j + 1)).1) := by
    intro c d
    have h : ∀ g : F × Fin 3 → ℝ, ∑ e : E, ∑ side : Bool, g (edge.symm (e, side)) = ∑ p : F × Fin 3, g p := by
      intro g
      rw [← Fintype.sum_prod_type (f := fun x : E × Bool => g (edge.symm x))]
      exact Equiv.sum_comp edge.symm g
    have h2 := h (fun p => c (edge p).1 * (d (edge (p.1, p.2 + 2)).1 - d (edge (p.1, p.2 + 1)).1))
    rw [Fintype.sum_prod_type] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold OMA.S_arxiv_2404_17458.shear
    rw [Finset.mul_sum]
    simp
  unfold OMA.S_arxiv_2404_17458.faceForm
  rw [key a b, key b a]
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.sum_univ_three]
    have : ((0:Fin 3)+1) = 1 := rfl
    simp [Fin.isValue]
    ring_nf
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.sum_univ_three]
    simp [Fin.isValue]
    ring_nf
