import OMAStatements.S_mo_306703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306703.main := by
  intro A B C h
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_not_collinear_set]; exact h
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![A, B, C], hind⟩
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp
  refine ⟨s.circumsphere, ⟨s.mem_circumsphere 0, s.mem_circumsphere 1, s.mem_circumsphere 2⟩, ?_⟩
  rintro S ⟨hA, hB, hC⟩
  refine s.circumsphere_unique_dist_eq.2 S ⟨by rw [hspan]; trivial, ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hA
  · exact hB
  · exact hC
