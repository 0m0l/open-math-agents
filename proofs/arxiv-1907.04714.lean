import OMAStatements.S_arxiv_1907_04714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have hab' : ∀ x : F, a (b x) = x := fun x => by
    have h := DFunLike.congr_fun hab x
    simpa using h
  have hca : ∀ y : E, ‖a y‖ ≤ ‖y‖ := fun y => by
    have h := a.le_of_opNorm_le ha y
    rwa [one_mul] at h
  have hcb : ∀ x : F, ‖b x‖ ≤ ‖x‖ := fun x => by
    have h := b.le_of_opNorm_le hb x
    rwa [one_mul] at h
  have hiso : ∀ x : F, ‖b x‖ = ‖x‖ := fun x => by
    apply le_antisymm (hcb x)
    calc ‖x‖ = ‖a (b x)‖ := by rw [hab' x]
      _ ≤ ‖b x‖ := hca (b x)
  have hadj : ‖ContinuousLinearMap.adjoint a‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ha
  have hca' : ∀ x : F, ‖ContinuousLinearMap.adjoint a x‖ ≤ ‖x‖ := fun x => by
    have h := (ContinuousLinearMap.adjoint a).le_of_opNorm_le hadj x
    rwa [one_mul] at h
  have key : ContinuousLinearMap.adjoint a = b := by
    ext x
    have h1 : inner ℂ (ContinuousLinearMap.adjoint a x) (b x) = inner ℂ x x := by
      rw [ContinuousLinearMap.adjoint_inner_left, hab' x]
    have h2 := norm_sub_sq (𝕜 := ℂ) (ContinuousLinearMap.adjoint a x) (b x)
    rw [h1, inner_self_eq_norm_sq (𝕜 := ℂ), hiso x] at h2
    have h5 : ‖ContinuousLinearMap.adjoint a x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hca' x) 2
    have h6 : ‖ContinuousLinearMap.adjoint a x - b x‖ ^ 2 ≤ 0 := by linarith
    have h4 : ‖ContinuousLinearMap.adjoint a x - b x‖ = 0 := by
      have h7 := sq_nonneg ‖ContinuousLinearMap.adjoint a x - b x‖
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h6 h7)
    exact sub_eq_zero.mp (norm_eq_zero.mp h4)
  refine ⟨?_, ?_⟩
  · exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self b).mp hiso
  · rw [← key, ContinuousLinearMap.adjoint_adjoint]
