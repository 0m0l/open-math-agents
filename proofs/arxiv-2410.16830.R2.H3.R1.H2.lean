import OMAReductions.R_arxiv_2410_16830_R2_H3_R1
import Mathlib

open Filter MeasureTheory Finset
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2410_16830_R2_H3_R1.H2 := by
  intro N A B W F R hw hr hf h
  let code := fun t : Finset (Fin N) => ((t \ F t,F t \ t),F t)
  let undo := fun q : (Finset (Fin N) × Finset (Fin N)) × Finset (Fin N) =>
    (q.2 \ q.1.2) ∪ q.1.1
  have left : Function.LeftInverse undo code := by
    intro t
    change (F t \ (F t \ t)) ∪ (t \ F t) = t
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  let cost := fun q : (Finset (Fin N) × Finset (Fin N)) × Finset (Fin N) =>
    R q.1 * W q.2
  have sub : B.image code ⊆ univ ×ˢ A := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _,hf t ht⟩
  calc
    _ ≤ ∑ t ∈ B, cost (code t) := sum_le_sum h
    _ = ∑ q ∈ B.image code, cost q := (sum_image left.injective.injOn).symm
    _ ≤ ∑ q ∈ univ ×ˢ A, cost q :=
      sum_le_sum_of_subset_of_nonneg sub fun q _ _ => mul_nonneg (hr _) (hw _)
    _ = _ := by
      rw [sum_product,sum_mul]
      simp only [cost,mul_sum]
