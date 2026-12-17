import OMAStatements.S_mo_86031

open OMA.S_mo_86031

namespace OMA.P_mo_86031

lemma grad_rot {N : ℕ} (V : Space N → ℝ) (hV : ∀ y z, ‖y‖ = ‖z‖ → V y = V z)
    (R : Space N ≃ₗᵢ[ℝ] Space N) (g p : Space N) (h : HasGradientAt V g p) :
    HasGradientAt V (R g) (R p) := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have h1 : HasFDerivAt V (InnerProductSpace.toDual ℝ (Space N) g) (R.symm (R p)) := by
    rw [R.symm_apply_apply]; exact h
  have hL : HasFDerivAt (fun y : Space N => R.symm y)
      (R.symm.toContinuousLinearEquiv : Space N →L[ℝ] Space N) (R p) :=
    (R.symm.toContinuousLinearEquiv : Space N →L[ℝ] Space N).hasFDerivAt
  have h2 := HasFDerivAt.comp (R p) h1 hL
  have h3 : (InnerProductSpace.toDual ℝ (Space N) g).comp
      (R.symm.toContinuousLinearEquiv : Space N →L[ℝ] Space N)
      = InnerProductSpace.toDual ℝ (Space N) (R g) := by
    refine ContinuousLinearMap.ext fun y => ?_
    show inner ℝ g (R.symm y) = inner ℝ (R g) y
    rw [← R.inner_map_map g (R.symm y), R.apply_symm_apply]
  rw [h3] at h2
  exact h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => hV _ _ (R.symm.norm_map y).symm)

end OMA.P_mo_86031

theorem OMA.solution : type_of% @OMA.S_mo_86031.main := by
  intro N hN V hV T hT hex
  obtain ⟨x, ⟨hper, v, a, hx⟩, s, t, hst⟩ := hex
  have hw : x s - x t ≠ 0 := sub_ne_zero.mpr hst
  obtain ⟨e, he⟩ : ∃ e : Space N, ∀ i, e i = 1 :=
    ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), fun i => rfl⟩
  have hne : e ≠ 0 := by
    intro h
    have h1 := he ⟨0, by omega⟩
    rw [h] at h1
    simp at h1
  have hwn : ‖x s - x t‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hen : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  obtain ⟨u, hu, hun⟩ : ∃ u : Space N, (∀ i, u i = ‖x s - x t‖ / ‖e‖) ∧ ‖x s - x t‖ = ‖u‖ := by
    refine ⟨(‖x s - x t‖ / ‖e‖) • e, fun i => ?_, ?_⟩
    · rw [PiLp.smul_apply, he i, smul_eq_mul, mul_one]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hen]
  obtain ⟨R, hR⟩ : ∃ R : Space N ≃ₗᵢ[ℝ] Space N, R (x s - x t) = u :=
    ⟨_, Submodule.reflection_sub hun⟩
  refine ⟨fun τ => R (x τ), ⟨?_, fun τ => R (v τ), fun τ => R (a τ), fun τ => ⟨?_, ?_, ?_⟩⟩,
    fun i => ⟨s, t, ?_⟩⟩
  · intro τ
    show R (x (τ + T)) = R (x τ)
    rw [hper τ]
  · exact HasFDerivAt.comp_hasDerivAt τ
      (R.toContinuousLinearEquiv : Space N →L[ℝ] Space N).hasFDerivAt (hx τ).1
  · exact HasFDerivAt.comp_hasDerivAt τ
      (R.toContinuousLinearEquiv : Space N →L[ℝ] Space N).hasFDerivAt (hx τ).2.1
  · have h := OMA.P_mo_86031.grad_rot V hV R _ _ (hx τ).2.2
    rw [map_neg] at h
    exact h
  · intro h
    have h1 : R (x s) - R (x t) = u := by rw [← map_sub]; exact hR
    have h2 : u i = 0 := by
      rw [← h1, PiLp.sub_apply]
      exact sub_eq_zero.mpr h
    rw [hu i] at h2
    exact div_ne_zero hwn hen h2
