import OMAStatements.S_mo_86031
import Mathlib

open OMA.S_mo_86031 InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_86031.main := by
  rintro N hN V hV T hT ⟨x0, ⟨hper, v, a, hd⟩, s, t, hst⟩
  set d : Space N := x0 s - x0 t with hd_def
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hst
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set c : ℝ := ‖d‖ / Real.sqrt N with hc
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hc0 : 0 < c := div_pos (norm_pos_iff.mpr hd0) hsq
  let w : Space N := WithLp.toLp 2 (fun _ => c)
  have hwi : ∀ i, w i = c := fun i => rfl
  have hw : ‖d‖ = ‖w‖ := by
    rw [EuclideanSpace.norm_eq w]
    simp only [hwi, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul hNpos.le, Real.sqrt_sq hc0.le, hc]
    field_simp
  let R := Submodule.reflection (Submodule.span ℝ ({d - w} : Set (Space N)))ᗮ
  have hR : R d = w := Submodule.reflection_sub hw
  refine ⟨fun r => R (x0 r), ⟨?_, fun r => R (v r), fun r => R (a r), fun r => ⟨?_, ?_, ?_⟩⟩,
    fun i => ⟨s, t, ?_⟩⟩
  · intro r
    simp only [hper r]
  · exact (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt r (hd r).1
  · exact (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt r
      (hd r).2.1
  · have hg := (hd r).2.2
    rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
    have h1 : HasFDerivAt V (toDual ℝ (Space N) (-a r)) (R.symm (R (x0 r))) := by
      rw [LinearIsometryEquiv.symm_apply_apply]; exact hg
    have hcomp := h1.comp (R (x0 r))
      (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
    have heqf : (V ∘ ⇑R.symm) = V := by
      funext y
      exact hV _ _ (by simp)
    rw [heqf] at hcomp
    have heq : toDual ℝ (Space N) (-(R (a r))) =
        (toDual ℝ (Space N) (-a r)).comp (R.symm : Space N →L[ℝ] Space N) := by
      ext w'
      rw [ContinuousLinearMap.comp_apply, toDual_apply_apply, toDual_apply_apply,
        ← LinearIsometryEquiv.inner_map_map R (-a r), map_neg]
      simp
    show HasFDerivAt V (toDual ℝ (Space N) (-(R (a r)))) (R (x0 r))
    rw [heq]
    exact hcomp
  · intro h
    have h2 : (R (x0 s) - R (x0 t)) i = 0 := by
      rw [PiLp.sub_apply, h, sub_self]
    rw [← map_sub, ← hd_def, hR, hwi] at h2
    exact hc0.ne' h2
