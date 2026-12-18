import OMAStatements.S_arxiv_2404_17458
import Mathlib

open OMA.S_arxiv_2404_17458

lemma oma2404_key {F E : Type*} [Fintype F] [Fintype E] (edge : F × Fin 3 ≃ E × Bool)
    (c d : E → ℝ) : ∑ e, c e * shear edge d e =
      ∑ f, ∑ j : Fin 3, c (edge (f, j)).1 * (d (edge (f, j + 2)).1 - d (edge (f, j + 1)).1) := by
  unfold shear
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun e side => c e * (d (edge ((edge.symm (e, side)).1,
    (edge.symm (e, side)).2 + 2)).1 - d (edge ((edge.symm (e, side)).1,
    (edge.symm (e, side)).2 + 1)).1))]
  rw [← Equiv.sum_comp edge]
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  constructor
  · unfold faceForm
    rw [oma2404_key, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · unfold faceForm
    rw [oma2404_key, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    ring
