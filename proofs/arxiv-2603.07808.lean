import OMAStatements.S_arxiv_2603_07808
import Mathlib

open OMA.S_arxiv_2603_07808

namespace OMA.ar2603

theorem p1 : ∀ i, P i ⬝ᵥ P i = 50 / 49 := by decide +kernel
theorem p2 : ∀ i, P (i + 24) = -P i := by decide +kernel
theorem p3 : ∀ i j, ∃ k, P i k ≠ 0 ∧ P j k ≠ 0 := by decide +kernel
theorem p4 : ∀ i j, i ≠ j → P i ⬝ᵥ P j ≠ 0 := by decide +kernel
theorem r0' : ∀ v, (G 0).degree v = 23 := by decide +kernel
theorem r0 : (G 0).IsRegularOfDegree 23 := fun v => r0' v
theorem a0 : ∀ i j, ¬ ((G 0).Adj i j ∧ (G 0).Adj (i + 24) j) := by decide +kernel
theorem r19' : ∀ v, (G (19 / 49)).degree v = 10 := by decide +kernel
theorem r19 : (G (19 / 49)).IsRegularOfDegree 10 := fun v => r19' v
theorem r17' : ∀ v, (G (17 / 49)).degree v = 11 := by decide +kernel
theorem r17 : (G (17 / 49)).IsRegularOfDegree 11 := fun v => r17' v
theorem r15' : ∀ v, (G (15 / 49)).degree v = 15 := by decide +kernel
theorem r15 : (G (15 / 49)).IsRegularOfDegree 15 := fun v => r15' v
theorem r11' : ∀ v, (G (11 / 49)).degree v = 23 := by decide +kernel
theorem r11 : (G (11 / 49)).IsRegularOfDegree 23 := fun v => r11' v
theorem pb : ∀ i, ∃ j, Matrix.mulVec b (P i) = P j := by decide +kernel
theorem pc : ∀ i, ∃ j, Matrix.mulVec c (P i) = P j := by decide +kernel

theorem edges (t : ℚ) (d : ℕ) (h : (G t).IsRegularOfDegree d) :
    (G t).edgeFinset.card = 24 * d := by
  have hs := (G t).sum_degrees_eq_twice_card_edges
  have : ∑ v, (G t).degree v = 48 * d := by
    rw [Finset.sum_congr rfl (fun v _ => h v)]
    simp
  omega

end OMA.ar2603

open OMA.ar2603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_07808.main := by
  refine ⟨p1, p2, p3, p4, ⟨r0, a0⟩, ⟨r19, ?_⟩, ⟨r17, ?_⟩, ⟨r15, ?_⟩, ⟨r11, ?_⟩, pb, pc⟩
  · rw [edges _ _ r19]
  · rw [edges _ _ r17]
  · rw [edges _ _ r15]
  · rw [edges _ _ r11]
