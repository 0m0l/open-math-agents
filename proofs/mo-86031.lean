import OMAStatements.S_mo_86031

/-!
A fixed orthogonal transformation carries a nonzero difference of two points of
the orbit to a vector whose coordinates are all equal and nonzero. Radial
symmetry and the chain rule preserve the Hamiltonian equation under this
transformation, so the same two times distinguish every coordinate.
-/

open OMA.S_mo_86031
open InnerProductSpace Submodule
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_86031.main := by
  intro n hn V hV T _ horbit
  obtain ⟨x, ⟨hper, v, a, hderiv⟩, s, t, hst⟩ := horbit
  let d : Space n := x s - x t
  have hd : d ≠ 0 := sub_ne_zero.mpr hst
  let ones : Space n := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
  have hones : ones ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Space n => q ⟨0, by omega⟩) h
    exact one_ne_zero hc
  let c : ℝ := ‖d‖ / ‖ones‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr hones)
  have heq : ‖d‖ = ‖c • ones‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (div_mul_cancel₀ ‖d‖ (norm_ne_zero_iff.mpr hones)).symm
  let R := (ℝ ∙ (d - c • ones))ᗮ.reflection
  have hR : R d = c • ones := reflection_sub heq
  have invariant : V ∘ R.symm = V := funext fun y => hV _ _ (R.symm.norm_map y)
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  let Linv := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun u => R (x u), ⟨fun u => congrArg R (hper u), ?_⟩, ?_⟩
  · refine ⟨fun u => R (v u), fun u => R (a u), fun u => ?_⟩
    obtain ⟨hx, hv, hg⟩ := hderiv u
    refine ⟨L.hasFDerivAt.comp_hasDerivAt u hx, L.hasFDerivAt.comp_hasDerivAt u hv, ?_⟩
    have hg' : HasFDerivAt V (toDual ℝ (Space n) (-a u))
        (R.symm (R (x u))) := by
      simpa only [R.symm_apply_apply] using hg.hasFDerivAt
    have h := hg'.comp (R (x u)) Linv.hasFDerivAt
    change HasFDerivAt (V ∘ R.symm) ((toDual ℝ (Space n) (-a u)).comp Linv)
      (R (x u)) at h
    have hdual : (toDual ℝ (Space n) (-a u)).comp Linv =
        toDual ℝ (Space n) (-R (a u)) := by
      ext z
      change ⟪-a u, R.symm z⟫_ℝ = ⟪-R (a u), z⟫_ℝ
      simpa only [map_neg] using (R.inner_map_eq_flip (-a u) z).symm
    rw [invariant, hdual] at h
    exact hasGradientAt_iff_hasFDerivAt.mpr h
  · intro i
    refine ⟨s, t, fun hij => ?_⟩
    have hh := congrArg (fun z : Space n => z i) hR
    change R (x s - x t) i = (c • ones) i at hh
    rw [R.map_sub] at hh
    change R (x s) i - R (x t) i = c * 1 at hh
    rw [hij, sub_self, mul_one] at hh
    exact hc.ne' hh.symm