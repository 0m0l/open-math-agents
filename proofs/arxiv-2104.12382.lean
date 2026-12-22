import OMAStatements.S_arxiv_2104_12382

namespace OMA.X_arxiv_2104_12382

open OMA.S_arxiv_2104_12382 Set
open scoped Polynomial

def center (t : ℝ) : Point := ![t, t, t ^ 2]

noncomputable def scale (t : ℝ) := Real.sqrt ((2 + 4 * t ^ 2) / (1 + 4 * t ^ 2))

noncomputable def ruling (b : Bool) (t : ℝ) : Point :=
  if b then ![scale t, 0, 0] else ![0, scale t, 0]

noncomputable def angle (t : ℝ) := Real.arccos (Real.sqrt (2 + 4 * t ^ 2))⁻¹

lemma scale_pos (t : ℝ) : 0 < scale t := by
  unfold scale
  positivity

lemma scale_sq (t : ℝ) : scale t ^ 2 = (2 + 4 * t ^ 2) / (1 + 4 * t ^ 2) :=
  Real.sq_sqrt (by positivity)

lemma smooth_center : ContDiff ℝ ⊤ center := by
  unfold center
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma smooth_scale : ContDiff ℝ ⊤ scale := by
  unfold scale
  apply ContDiff.sqrt
  · apply ContDiff.div
    · fun_prop
    · fun_prop
    · intro t
      positivity
  · intro t
    positivity

lemma smooth_ruling (b : Bool) : ContDiff ℝ ⊤ (ruling b) := by
  rw [contDiff_pi]
  intro i
  cases b <;> fin_cases i <;> simp [ruling]
  all_goals first | exact smooth_scale | fun_prop

lemma deriv_center (t : ℝ) : deriv center t = ![1, 1, 2 * t] := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun x : ℝ => x) (1 : ℝ) t
    exact hasDerivAt_id t
  · change HasDerivAt (fun x : ℝ => x) (1 : ℝ) t
    exact hasDerivAt_id t
  · change HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * t ^ (2 - 1) * 1) t :=
      (hasDerivAt_id t).pow 2
    simpa using hp

lemma deriv_ruling (b : Bool) (t : ℝ) :
    deriv (ruling b) t = if b then ![deriv scale t, 0, 0] else ![0, deriv scale t, 0] := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  have hd := (smooth_scale.differentiable (by simp) t).hasDerivAt
  cases b <;> fin_cases i
  all_goals first
    | change HasDerivAt scale (deriv scale t) t
      exact hd
    | change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
      exact hasDerivAt_const t (0 : ℝ)

lemma center_regular (t : ℝ) : deriv center t ≠ 0 := by
  intro h
  have ht := congrFun h (0 : Fin 3)
  norm_num [deriv_center] at ht

lemma dot_tangent (t : ℝ) :
    dot (deriv center t) (deriv center t) = 2 + 4 * t ^ 2 := by
  simp [dot, deriv_center, Fin.sum_univ_three]
  ring

lemma dot_ruling (b : Bool) (t : ℝ) :
    dot (deriv center t) (ruling b t) = scale t := by
  cases b <;> simp [dot, ruling, deriv_center, Fin.sum_univ_three]

lemma dot_ruling_self (b : Bool) (t : ℝ) :
    dot (ruling b t) (ruling b t) = scale t ^ 2 := by
  cases b <;> simp [dot, ruling, Fin.sum_univ_three, pow_two]

lemma width_eq (b : Bool) (t : ℝ) : spanSq (deriv center t) (ruling b t) = 1 := by
  rw [spanSq, dot_ruling_self, dot_ruling, scale_sq]
  rw [dot_tangent]
  field_simp
  ring

lemma angle_eq (b : Bool) (t : ℝ) : rulingAngle (deriv center t) (ruling b t) = angle t := by
  rw [rulingAngle, dot_ruling, dot_ruling_self, dot_tangent, Real.sqrt_sq_eq_abs,
    abs_of_pos (scale_pos t), angle]
  congr 1
  field_simp [(scale_pos t).ne', show Real.sqrt (2 + 4 * t ^ 2) ≠ 0 by positivity]

lemma angle_range (t : ℝ) : angle t ∈ Ioo 0 Real.pi := by
  unfold angle
  have hs : 1 < Real.sqrt (2 + 4 * t ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [sq_nonneg t]
  have hs0 := zero_lt_one.trans hs
  have hinv : (Real.sqrt (2 + 4 * t ^ 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  exact ⟨Real.arccos_pos.mpr hinv, Real.arccos_lt_pi.mpr (by linarith [inv_pos.mpr hs0])⟩

lemma parametrization_continuous (b : Bool) : Continuous (parametrization center (ruling b)) := by
  unfold parametrization
  exact (smooth_center.continuous.comp continuous_fst).add
    (continuous_snd.smul ((smooth_ruling b).continuous.comp continuous_fst))

lemma embed (b : Bool) : Function.Injective (parametrization center (ruling b)) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ h
  have ht : t = t' := by
    cases b
    · simpa [parametrization, center, ruling] using congrFun h (0 : Fin 3)
    · simpa [parametrization, center, ruling] using congrFun h (1 : Fin 3)
  subst t'
  have hs : s * scale t = s' * scale t := by
    cases b
    · simpa [parametrization, center, ruling] using congrFun h (1 : Fin 3)
    · simpa [parametrization, center, ruling] using congrFun h (0 : Fin 3)
  exact Prod.ext rfl (mul_right_cancel₀ (scale_pos t).ne' hs)

lemma plane_expression (b : Bool) (n : Point) (t s : ℝ) :
    dot n (parametrization center (ruling b) (t, s)) =
      (n 0 + n 1) * t + n 2 * t ^ 2 + s * scale t * (if b then n 0 else n 1) := by
  cases b <;> simp [dot, parametrization, center, ruling, Fin.sum_univ_three] <;> ring

lemma open_two_points (K : Set ℝ) (hK : IsOpen K) (hKn : K.Nonempty) :
    ∃ s₀ ∈ K, ∃ s₁ ∈ K, s₀ ≠ s₁ := by
  obtain ⟨s₀, hs₀⟩ := hKn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hK s₀ hs₀
  refine ⟨s₀, hs₀, s₀ + ε / 2, hb ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, show s₀ + ε / 2 - s₀ = ε / 2 by ring,
    abs_of_pos (by linarith)]
  linarith

lemma open_not_planar (b : Bool) (J K : Set ℝ) (hJ : IsOpen J) (hJn : J.Nonempty)
    (hK : IsOpen K) (hKn : K.Nonempty) (n : Point) (c : ℝ)
    (h : ∀ t ∈ J, ∀ s ∈ K, dot n (parametrization center (ruling b) (t, s)) = c) :
    n = 0 := by
  obtain ⟨t₀, ht₀⟩ := hJn
  obtain ⟨s₀, hs₀, s₁, hs₁, hsne⟩ := open_two_points K hK hKn
  have hsing : (if b then n 0 else n 1) = 0 := by
    have h₀ := h t₀ ht₀ s₀ hs₀
    have h₁ := h t₀ ht₀ s₁ hs₁
    rw [plane_expression] at h₀ h₁
    have he : (s₀ - s₁) * scale t₀ * (if b then n 0 else n 1) = 0 := by
      linear_combination h₀ - h₁
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hsne) (scale_pos t₀).ne')
  let P : ℝ[X] := Polynomial.C (n 2) * Polynomial.X ^ 2 +
    Polynomial.C (n 0 + n 1) * Polynomial.X - Polynomial.C c
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hInf := infinite_of_mem_nhds t₀ (hJ.mem_nhds ht₀)
    apply hInf.mono
    intro t ht
    have he := h t ht s₀ hs₀
    rw [plane_expression, hsing, mul_zero, add_zero] at he
    change P.eval t = 0
    simp [P]
    linarith
  have htwo : n 2 = 0 := by
    have hc := congrArg (fun p : ℝ[X] => p.coeff 2) hP
    simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
  have hone : n 0 + n 1 = 0 := by
    have hc := congrArg (fun p : ℝ[X] => p.coeff 1) hP
    simpa [P, htwo, Polynomial.coeff_C_mul] using hc
  have hzero : n 0 = 0 ∧ n 1 = 0 := by
    cases b <;> simp at hsing <;> constructor <;> linarith
  funext i
  fin_cases i <;> simp [hzero.1, hzero.2, htwo]

lemma is_ribbon (b : Bool) : IsRibbon 1 1 center (ruling b) where
  smooth := smooth_ruling b
  embedded := (embed b).injOn
  compact := (isCompact_Icc.prod isCompact_Icc).image (parametrization_continuous b)
  regular := by
    intro t _ s _ ⟨a, ha⟩
    have hz : (1 : ℝ) = 0 := by
      cases b
      · simpa [deriv_center, deriv_ruling, ruling] using congrFun ha (0 : Fin 3)
      · simpa [deriv_center, deriv_ruling, ruling] using congrFun ha (1 : Fin 3)
    exact one_ne_zero hz
  transverse t _ := by rw [width_eq]; norm_num
  constantWidth t _ := by rw [width_eq]; norm_num
  flat := by
    intro t _
    cases b <;> simp [triple, deriv_center, deriv_ruling, ruling]
  nonplanar J K hJ hJn _ hK hKn _ n c h :=
    open_not_planar b J K hJ hJn hK hKn n c h

lemma different_surfaces : surface 1 center (ruling true) ≠ surface 1 center (ruling false) := by
  let z := parametrization center (ruling true) (0, 1)
  have hz : z ∈ surface 1 center (ruling true) :=
    ⟨(0, 1), by norm_num [strip], rfl⟩
  intro he
  rw [he] at hz
  obtain ⟨⟨t, s⟩, _, h⟩ := hz
  have ht : t ^ 2 = 0 := by
    simpa [z, parametrization, center, ruling] using congrFun h (2 : Fin 3)
  have ht0 : t = 0 := by nlinarith
  have hscale : scale 0 = 0 := by
    simpa [ht0, z, parametrization, center, ruling] using (congrFun h (0 : Fin 3)).symm
  exact (scale_pos 0).ne' hscale

end OMA.X_arxiv_2104_12382

open OMA.X_arxiv_2104_12382 OMA.S_arxiv_2104_12382

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro h
  exact different_surfaces (h 1 1 (by norm_num) (by norm_num) center angle
    smooth_center (fun t _ => center_regular t) (fun t _ => angle_range t)
    (ruling true) (ruling false) (is_ribbon true) (is_ribbon false)
    (fun t _ => angle_eq true t) (fun t _ => angle_eq false t))
