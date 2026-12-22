import OMAStatements.S_mo_142375
import Mathlib

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_142375.main := by
  intro H _ _ _ A hsym ⟨c, hc, hcoer⟩
  set K : Submodule ℝ H := A.kerᗮ with hK
  have hrange : ∀ u, A u ∈ K := by
    intro u
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hk0 : A k = 0 := hk
    rw [real_inner_comm, hsym, hk0, inner_zero_right]
  let A' : K →L[ℝ] K := (A.comp K.subtypeL).codRestrict K (fun u => hrange u)
  let Bil : K →L[ℝ] K →L[ℝ] ℝ := (innerSL ℝ).comp A'
  have hBil : ∀ u v : K, Bil u v = ⟪A u, v⟫ := fun u v => rfl
  have hcoerB : IsCoercive Bil := by
    refine ⟨c, hc, fun u => ?_⟩
    rw [hBil]
    have := hcoer u u.2
    have hn : ‖(u : H)‖ = ‖u‖ := rfl
    rw [hn] at this
    nlinarith [this]
  let E := hcoerB.continuousLinearEquivOfBilin
  have hE : ∀ u : K, (E u : H) = A u := by
    intro u
    have : E u = A' u := by
      apply ext_inner_right ℝ
      intro w
      rw [IsCoercive.continuousLinearEquivOfBilin_apply]
      rfl
    rw [this]
    rfl
  let P := K.orthogonalProjectionOnto
  let B : H →L[ℝ] H := K.subtypeL.comp (((E.symm : K ≃L[ℝ] K) : K →L[ℝ] K).comp P)
  have hBdef : ∀ f, B f = ((E.symm (P f) : K) : H) := fun f => rfl
  have hAB : ∀ f, A (B f) = K.starProjection f := by
    intro f
    rw [hBdef, ← hE, ContinuousLinearEquiv.apply_symm_apply, Submodule.starProjection_apply]
  have hBK : ∀ f, B f ∈ K := fun f => (E.symm (P f)).2
  have hpinv : OMA.S_mo_142375.IsPinv A ⇑B := by
    intro f
    refine ⟨hBK f, fun v => ?_⟩
    rw [hAB]
    exact Submodule.inner_right_of_mem_orthogonal (hrange v) (K.sub_starProjection_mem_orthogonal f)
  have hkey : ∀ f, ⟪B f, f⟫ = ⟪A (B f), B f⟫ := by
    intro f
    have h1 : ⟪B f, f - K.starProjection f⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hBK f) (K.sub_starProjection_mem_orthogonal f)
    rw [inner_sub_right, ← hAB] at h1
    have := real_inner_comm (B f) (A (B f))
    linarith
  refine ⟨B, hpinv, ?_, ?_, ?_⟩
  · intro B' hB'
    funext f
    obtain ⟨h1, h2⟩ := hB' f
    obtain ⟨h3, h4⟩ := hpinv f
    have hw : B' f - B f ∈ K := K.sub_mem h1 h3
    have hAw : ⟪A (B' f - B f), A (B' f - B f)⟫ = 0 := by
      have e1 := h2 (B' f - B f)
      have e2 := h4 (B' f - B f)
      rw [inner_sub_right] at e1 e2
      rw [map_sub] at e1 e2 ⊢
      rw [inner_sub_right]
      linarith
    have hA0 : A (B' f - B f) = 0 := inner_self_eq_zero.mp hAw
    rw [hK, Submodule.mem_orthogonal] at hw
    have := hw (B' f - B f) hA0
    have h0 : B' f - B f = 0 := inner_self_eq_zero.mp this
    exact sub_eq_zero.mp h0
  · intro f
    rw [hkey]
    have := hcoer (B f) (hBK f)
    nlinarith [sq_nonneg ‖B f‖]
  · refine ⟨c / (‖A‖ ^ 2 + 1), by positivity, ?_⟩
    intro f hf
    have hfK : f ∈ K := by
      obtain ⟨g, rfl⟩ := hf
      exact hrange g
    have hABf : A (B f) = f := by
      rw [hAB, Submodule.starProjection_eq_self_iff.mpr hfK]
    rw [hkey]
    have h1 := hcoer (B f) (hBK f)
    have h2 : ‖f‖ ≤ ‖A‖ * ‖B f‖ := by
      calc ‖f‖ = ‖A (B f)‖ := by rw [hABf]
        _ ≤ ‖A‖ * ‖B f‖ := A.le_opNorm _
    have h3 : ‖f‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B f‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg f) h2 2
      rw [mul_pow] at this
      exact this
    have h4 : c / (‖A‖ ^ 2 + 1) * ‖f‖ ^ 2 ≤ c / (‖A‖ ^ 2 + 1) * (‖A‖ ^ 2 * ‖B f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : c / (‖A‖ ^ 2 + 1) * (‖A‖ ^ 2 * ‖B f‖ ^ 2) ≤ c * ‖B f‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖B f‖, sq_nonneg ‖A‖, mul_nonneg hc.le (sq_nonneg ‖B f‖)]
    linarith
