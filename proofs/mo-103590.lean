import OMAStatements.S_mo_103590

namespace OMA.S_mo_103590
open scoped InnerProductSpace
open Submodule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma scaled_quad (T : H →L[ℂ] H) (s : ℂ) (x : H) :
    ‖⟪s • x,T (s • x)⟫_ℂ‖ = ‖s‖^2 * ‖⟪x,T x⟫_ℂ‖ := by
  simp [pow_two,mul_assoc,mul_comm]

private lemma homogeneous (T : H →L[ℂ] H) (C : ℝ)
    (h : ∀ x : H, ‖x‖=1 → 1 ≤ C*‖⟪x,T x⟫_ℂ‖) (x : H) :
    ‖x‖^2 ≤ C*‖⟪x,T x⟫_ℂ‖ := by
  by_cases hx : x=0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hh := h ((‖x‖⁻¹:ℂ) • x) (norm_smul_inv_norm (𝕜:=ℂ) hx)
  rw [scaled_quad] at hh
  simp only [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hh
  field_simp [hn.ne'] at hh
  linarith

private lemma suff (T : H →L[ℂ] H) (C : ℝ) (hc : 0<C)
    (h : ∀ x : H, ‖x‖^2 ≤ C*‖⟪x,T x⟫_ℂ‖) : uniformBound T C := by
  intro G _ x hx
  refine ⟨x,hx,rfl,?_⟩
  by_cases hz : x=0
  · simp [hz]
  have he := G.starProjection_inner_eq_zero (T x) x hx
  rw [inner_sub_left,sub_eq_zero] at he
  have hi : ‖⟪x,T x⟫_ℂ‖ ≤ ‖x‖*‖G.starProjection (T x)‖ := by
    rw [← norm_inner_symm,he,norm_inner_symm]
    exact norm_inner_le_norm x _
  have hh := (h x).trans (mul_le_mul_of_nonneg_left hi hc.le)
  nlinarith only [hh, norm_pos_iff.mpr hz]

private lemma line_bound (T : H →L[ℂ] H) (C : ℝ) (x : H) (hx : ‖x‖=1)
    (h : liftBound T C (ℂ ∙ x)) (hn : ⟪x,T x⟫_ℂ ≠ 0) : 1 ≤ C*‖⟪x,T x⟫_ℂ‖ := by
  obtain ⟨y,hy,he,hb⟩ := h x (Submodule.mem_span_singleton_self x)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp only [map_smul,Submodule.starProjection_unit_singleton ℂ hx,inner_smul_right] at he
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
  have ha : a * ⟪x,T x⟫_ℂ = ⟪x,T x⟫_ℂ := (smul_left_injective ℂ hx0) he
  have ha1 : a=1 := (mul_right_cancel₀ hn) (ha.trans (one_mul _).symm)
  simpa [ha1,Submodule.starProjection_unit_singleton ℂ hx,norm_smul,hx] using hb

private lemma unit_nonzero (T : H →L[ℂ] H) (hT : T≠0) :
    ∃ x : H, ‖x‖=1 ∧ ⟪x,T x⟫_ℂ ≠ 0 := by
  have hs : ¬ ∀ v : H, ⟪T v,v⟫_ℂ=0 := by
    intro hh
    have hz := (inner_map_self_eq_zero T.toLinearMap).mp hh
    apply hT
    ext x
    exact congrArg (fun L : H →ₗ[ℂ] H => L x) hz
  push Not at hs
  obtain ⟨v,hv⟩ := hs
  have h0 : v ≠ 0 := by intro h; simp [h] at hv
  refine ⟨(‖v‖⁻¹:ℂ) • v,norm_smul_inv_norm (𝕜:=ℂ) h0,?_⟩
  rw [← norm_ne_zero_iff,scaled_quad]
  have hi : ‖⟪v,T v⟫_ℂ‖≠0 := by rw [← norm_inner_symm]; exact norm_ne_zero_iff.mpr hv
  exact mul_ne_zero (pow_ne_zero _ (by simpa using h0)) hi

private lemma necessity (T : H →L[ℂ] H) (C : ℝ)
    (hb : ∀ x : H, ‖x‖=1 → liftBound T C (ℂ ∙ x)) :
    T=0 ∨ ∀ x : H, ‖x‖^2 ≤ C*‖⟪x,T x⟫_ℂ‖ := by
  by_cases hT : T=0
  · exact Or.inl hT
  right
  apply homogeneous
  intro x hx
  obtain ⟨y,hy,hy0⟩ := unit_nonzero T hT
  have hx0 : x≠0 := by intro h; simp [h] at hx
  let _ : Nontrivial H := nontrivial_of_ne x 0 hx0
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  have hr : 1 < Module.rank ℝ H := by
    rw [rank_real_of_complex]
    calc
      1 < 2 * (1:Cardinal) := by norm_num
      _ ≤ 2 * Module.rank ℂ H := by gcongr; exact Cardinal.one_le_iff_ne_zero.mpr (rank_pos.ne')
  let f := fun t : H => C*‖⟪t,T t⟫_ℂ‖
  have hcont : Continuous f := continuous_const.mul (continuous_id.inner T.continuous).norm
  have hby : 1 ≤ f y := line_bound T C y hy (hb y hy) hy0
  by_cases hq : ⟪x,T x⟫_ℂ=0
  · exfalso
    have hd := (isPreconnected_sphere hr (0:H) 1).intermediate_value
      (a:=x) (b:=y) (by simpa [Metric.mem_sphere] using hx)
      (by simpa [Metric.mem_sphere] using hy) hcont.continuousOn
    have hfx : f x=0 := by simp [f,hq]
    obtain ⟨w,hw,hwval⟩ := hd (show (1/2:ℝ) ∈ Set.Icc (f x) (f y) from ⟨by linarith,by linarith⟩)
    have hw' : ‖w‖=1 := by simpa [Metric.mem_sphere] using hw
    have hqw : ⟪w,T w⟫_ℂ ≠ 0 := by intro h; simp [f,h] at hwval
    have hbw : 1 ≤ f w := line_bound T C w hw' (hb w hw') hqw
    linarith
  · exact line_bound T C x hx (hb x hx) hq

private lemma criterion (T : H →L[ℂ] H) (C : ℝ) (hc : 0<C) :
    uniformBound T C ↔ T=0 ∨ ∀ x : H, ‖x‖^2 ≤ C*‖⟪x,T x⟫_ℂ‖ := by
  constructor
  · intro h
    exact necessity T C fun x _ => h (ℂ ∙ x)
  · rintro (rfl|h)
    · intro G _ x _
      exact ⟨0,G.zero_mem,by simp,by simp⟩
    · exact suff T C hc h

private abbrev E := EuclideanSpace ℂ (Fin 2)
private lemma involution : ∃ T : E ≃ₗᵢ[ℂ] E, Function.Involutive T ∧
    ∀ C : ℝ, 0 < C → ∃ x : E, ‖x‖=1 ∧ ¬liftBound T.toLinearIsometry.toContinuousLinearMap C (ℂ ∙ x) := by
  let p := Equiv.swap (0:Fin 2) 1
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p
  refine ⟨T,?_,?_⟩
  · intro x
    ext i
    simp [T,LinearIsometryEquiv.piLpCongrLeft_apply,p]
  · intro C _
    by_contra! hn
    let e₀ := EuclideanSpace.single (0:Fin 2) (1:ℂ)
    have he : ‖e₀‖=1 := by simp [e₀]
    have ht : T e₀=EuclideanSpace.single (1:Fin 2) 1 := by
      simp [T,p,e₀ ]
    have hT : T.toLinearIsometry.toContinuousLinearMap ≠ 0 := by
      intro h
      have hh := congrArg (fun L : E →L[ℂ] E => ‖L e₀‖) h
      change ‖T e₀‖=‖(0:E)‖ at hh
      simp [he] at hh
    have hv := (necessity T.toLinearIsometry.toContinuousLinearMap C hn).resolve_left hT e₀
    change ‖e₀‖^2 ≤ C*‖⟪e₀,T e₀⟫_ℂ‖ at hv
    norm_num [he,ht,e₀,EuclideanSpace.inner_single_left] at hv

end OMA.S_mo_103590
open OMA.S_mo_103590 in
theorem OMA.solution : type_of% @OMA.S_mo_103590.main := by
  exact ⟨fun _ _ _ T C hC => criterion T C hC,involution⟩
