import OMAStatements.S_mo_169153
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Complex.Basic

open OMA.S_mo_169153

theorem OMA.solution : type_of% @OMA.S_mo_169153.main := by
  intro E _ _ _ D k M_D M_E A C hDense hMD hME hBound
  have hdecomp : ∀ u : D, A u = ∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u)) := by
    intro u
    calc
      A u = ∑ i : Fin k, M_E i (A u) := (hME (A u)).symm
      _ = ∑ i : Fin k, M_E i (A (∑ j : Fin k, M_D j u)) := by rw [hMD u]
      _ = ∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_sum, map_sum]
  have hnorm : ∀ u : D, ‖A u‖ ≤ (∑ i : Fin k, ∑ j : Fin k, C i j) * ‖(u : E)‖ := by
    intro u
    rw [hdecomp u]
    calc
      ‖∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u))‖
        ≤ ∑ i : Fin k, ‖∑ j : Fin k, M_E i (A (M_D j u))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖M_E i (A (M_D j u))‖ :=
          Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, C i j * ‖(u : E)‖ :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hBound i j u))
      _ = (∑ i : Fin k, ∑ j : Fin k, C i j) * ‖(u : E)‖ := by
          simp_rw [← Finset.sum_mul]
  refine ⟨hdecomp, hnorm, ?_⟩
  let B : ℝ := ∑ i : Fin k, ∑ j : Fin k, C i j
  let A_clm : D →L[ℂ] E := A.mkContinuous B (fun u => hnorm u)
  let e : D →L[ℂ] E := D.subtypeL
  have he_dense : DenseRange e := by
    change Dense (Set.range (Subtype.val : D → E))
    rwa [Subtype.range_coe_subtype]
  have he_unif : IsUniformInducing e := ⟨rfl⟩
  let Abar : E →L[ℂ] E := A_clm.extend e
  have hAbar_eq : ∀ u : D, Abar u = A u := by
    intro u
    exact (ContinuousLinearMap.extend_eq A_clm he_dense he_unif u).trans
      (LinearMap.mkContinuous_apply A B _ u)
  have hAbar_norm : ∀ x : E, ‖Abar x‖ ≤ B * ‖x‖ := by
    intro x
    refine he_dense.induction_on x ?_ ?_
    · exact isClosed_le (continuous_norm.comp Abar.continuous)
        (continuous_const.mul continuous_norm)
    · intro u
      change ‖Abar u‖ ≤ B * ‖(u : E)‖
      rw [hAbar_eq u]
      exact hnorm u
  refine ⟨Abar, ⟨hAbar_eq, hAbar_norm⟩, ?_⟩
  intro g ⟨hg_eq, _⟩
  have hcomp : g.comp e = A_clm := by
    ext u
    exact hg_eq u
  exact (ContinuousLinearMap.extend_unique A_clm he_dense he_unif g hcomp).symm
