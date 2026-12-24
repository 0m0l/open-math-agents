import OMAReductions.R_arxiv_2610_06141_R4_H3_R1
import Mathlib
open OMA.S_arxiv_2610_06141

theorem OMA.solution : OMA.R_arxiv_2610_06141_R4_H3_R1.H1 := by
  classical
  intro N V ne
  let E := (Fin N → ℝ) →L[ℝ] V
  let S : Set E := {P | ∀ v : V, P v.val = v}
  have : FiniteDimensional ℝ E := ContinuousLinearMap.finiteDimensional
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have closed : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_eq (by fun_prop) continuous_const
  have someP : S.Nonempty := by
    obtain ⟨W,h⟩ := Submodule.exists_isCompl V
    refine ⟨(V.projectionOnto W h).toContinuousLinearMap,?_⟩
    exact fun v => Submodule.projectionOnto_apply_left h v
  obtain ⟨P,hP,hmin⟩ := closed.exists_infDist_eq_dist someP (0 : E)
  have lower : ‖P‖ ≤ projectionConstant V := by
    unfold projectionConstant
    apply le_csInf
    · exact ⟨‖P‖,P,hP,rfl⟩
    · rintro a ⟨Q,hQ,rfl⟩
      have u := Metric.infDist_le_dist_of_mem (x := (0 : E)) (show Q ∈ S from hQ)
      rw [hmin] at u
      exact (dist_zero_left P).symm.le.trans (u.trans (dist_zero_left Q).le)
  refine ⟨le_trans ?_ lower,P,hP,lower⟩
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have h := P.le_opNorm v.val
  rw [hP v] at h
  change ‖v‖ ≤ ‖P‖ * ‖v‖ at h
  exact le_of_mul_le_mul_right (by simpa using h : 1 * ‖v‖ ≤ ‖P‖ * ‖v‖)
    (norm_pos_iff.mpr hv)
