import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-- Apply smooth approximation with constant tolerance on the whole space,
then restrict the error estimate to the requested compact set. -/
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro K G _ hG η hη
  obtain ⟨g, hg, hdist, _⟩ :=
    hG.exists_contDiff_approx 1 (ε := fun _ => η) continuous_const (fun _ => hη)
  refine ⟨g, hg.differentiable (by simp), ?_⟩
  intro y _
  simpa only [dist_eq_norm] using hdist y
