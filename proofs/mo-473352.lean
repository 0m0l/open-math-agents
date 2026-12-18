import OMAStatements.S_mo_473352

open Set Metric MeasureTheory Topology
open scoped RealInnerProductSpace

namespace MO473352Disproof

abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkE (x y : ℝ) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] private lemma mkE_zero (x y : ℝ) : mkE x y 0 = x := by
  simp [mkE]

@[simp] private lemma mkE_one (x y : ℝ) : mkE x y 1 = y := by
  simp [mkE]

private lemma mkE_eta (p : E) : mkE (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

private lemma inner_eq (p q : E) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_mkE (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mkE x₁ y₁, mkE x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq, mkE_zero, mkE_zero, mkE_one, mkE_one]

private lemma norm_sq_eq (p : E) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma norm_mkE_sq (x y : ℝ) : ‖mkE x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq, mkE_zero, mkE_one]

private lemma mkE_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkE x₁ y₁ + mkE x₂ y₂ = mkE (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp

private lemma mkE_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkE x₁ y₁ - mkE x₂ y₂ = mkE (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp

private lemma mkE_smul (c x y : ℝ) :
    c • mkE x y = mkE (c * x) (c * y) := by
  ext i; fin_cases i <;> simp

private lemma mkE_neg (x y : ℝ) :
    -mkE x y = mkE (-x) (-y) := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_mkE {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => mkE (f s) (g s)) (mkE f' g') t := by
  have hL : HasFDerivAt (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap ![f t, g t] :=
    ContinuousLinearMap.hasFDerivAt _
  have hpi : HasDerivAt (fun s => (![f s, g s] : Fin 2 → ℝ)) ![f', g'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact hL.comp_hasDerivAt t hpi

/-! ### Section 1: Explicit convex Zindler curve `γ` and exact trigonometric identities -/

private noncomputable def mx (t : ℝ) : ℝ := Real.cos (4 * t) + 2 * Real.cos (2 * t)
private noncomputable def my (t : ℝ) : ℝ := Real.sin (4 * t) - 2 * Real.sin (2 * t)
private noncomputable def mVec (t : ℝ) : E := mkE (mx t) (my t)

private noncomputable def gx (t : ℝ) : ℝ := mx t + 100 * Real.cos t
private noncomputable def gy (t : ℝ) : ℝ := my t + 100 * Real.sin t
private noncomputable def γ (t : ℝ) : E := mkE (gx t) (gy t)

private noncomputable def dgx (t : ℝ) : ℝ :=
  -4 * Real.sin (4 * t) - 4 * Real.sin (2 * t) - 100 * Real.sin t
private noncomputable def dgy (t : ℝ) : ℝ :=
  4 * Real.cos (4 * t) - 4 * Real.cos (2 * t) + 100 * Real.cos t
private noncomputable def dγ (t : ℝ) : E := mkE (dgx t) (dgy t)
private noncomputable def outN (t : ℝ) : E := mkE (dgy t) (-dgx t)

private lemma hasDerivAt_gx (t : ℝ) : HasDerivAt gx (dgx t) t := by
  unfold gx mx dgx
  have h4 : HasDerivAt (fun s => Real.cos (4 * s)) (-Real.sin (4 * t) * (4 * 1)) t :=
    ((hasDerivAt_id t).const_mul 4).cos
  have h2 : HasDerivAt (fun s => 2 * Real.cos (2 * s)) (2 * (-Real.sin (2 * t) * (2 * 1))) t :=
    (((hasDerivAt_id t).const_mul 2).cos).const_mul 2
  have h1 : HasDerivAt (fun s => 100 * Real.cos s) (100 * -Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_mul 100
  exact ((h4.add h2).add h1).congr_deriv (by ring)

private lemma hasDerivAt_gy (t : ℝ) : HasDerivAt gy (dgy t) t := by
  unfold gy my dgy
  have h4 : HasDerivAt (fun s => Real.sin (4 * s)) (Real.cos (4 * t) * (4 * 1)) t :=
    ((hasDerivAt_id t).const_mul 4).sin
  have h2 : HasDerivAt (fun s => 2 * Real.sin (2 * s)) (2 * (Real.cos (2 * t) * (2 * 1))) t :=
    (((hasDerivAt_id t).const_mul 2).sin).const_mul 2
  have h1 : HasDerivAt (fun s => 100 * Real.sin s) (100 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul 100
  exact ((h4.sub h2).add h1).congr_deriv (by ring)

private lemma hasDerivAt_γ (t : ℝ) : HasDerivAt γ (dγ t) t :=
  hasDerivAt_mkE (hasDerivAt_gx t) (hasDerivAt_gy t)

private lemma continuous_γ : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_γ t).continuousAt

private lemma continuous_dγ : Continuous dγ := by
  have h1 : Continuous dgx := by unfold dgx; fun_prop
  have h2 : Continuous dgy := by unfold dgy; fun_prop
  have hpi : Continuous (fun s => (![dgx s, dgy s] : Fin 2 → ℝ)) :=
    continuous_pi fun i => by fin_cases i <;> [exact h1; exact h2]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private lemma mx_add_pi (t : ℝ) : mx (t + Real.pi) = mx t := by
  unfold mx
  have h4 : 4 * (t + Real.pi) = (4 * t + 2 * Real.pi) + 2 * Real.pi := by ring
  have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  rw [h4, h2, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi]

private lemma my_add_pi (t : ℝ) : my (t + Real.pi) = my t := by
  unfold my
  have h4 : 4 * (t + Real.pi) = (4 * t + 2 * Real.pi) + 2 * Real.pi := by ring
  have h2 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  rw [h4, h2, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]

private lemma mVec_add_pi (t : ℝ) : mVec (t + Real.pi) = mVec t := by
  unfold mVec; rw [mx_add_pi, my_add_pi]

private lemma gx_add_pi (t : ℝ) : gx (t + Real.pi) = mx t - 100 * Real.cos t := by
  unfold gx; rw [mx_add_pi, Real.cos_add_pi]; ring

private lemma gy_add_pi (t : ℝ) : gy (t + Real.pi) = my t - 100 * Real.sin t := by
  unfold gy; rw [my_add_pi, Real.sin_add_pi]; ring

private lemma γ_add_two_pi (t : ℝ) : γ (t + 2 * Real.pi) = γ t := by
  have h : t + 2 * Real.pi = (t + Real.pi) + Real.pi := by ring
  unfold γ
  rw [h, gx_add_pi, gy_add_pi, mx_add_pi, my_add_pi, Real.cos_add_pi, Real.sin_add_pi]
  unfold gx gy
  congr 1 <;> ring

private lemma γ_add_int_two_pi (t : ℝ) (k : ℤ) : γ (t + k * (2 * Real.pi)) = γ t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [h, γ_add_two_pi, ih]
  | pred n ih =>
    have h : t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
        (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [← ih, h, γ_add_two_pi]

private lemma γ_sub_γ_add_pi (t : ℝ) :
    γ t - γ (t + Real.pi) = mkE (200 * Real.cos t) (200 * Real.sin t) := by
  unfold γ
  rw [gx_add_pi, gy_add_pi, mkE_sub]
  unfold gx gy
  congr 1 <;> ring

private lemma γ_sub_mVec (t : ℝ) :
    γ t - mVec t = mkE (100 * Real.cos t) (100 * Real.sin t) := by
  unfold γ mVec gx gy
  rw [mkE_sub]
  congr 1 <;> ring

private lemma γ_add_pi_sub_mVec (t : ℝ) :
    γ (t + Real.pi) - mVec t = mkE (-100 * Real.cos t) (-100 * Real.sin t) := by
  unfold γ mVec
  rw [gx_add_pi, gy_add_pi, mkE_sub]
  congr 1 <;> ring

/-- Key polar-frame tangent identity: `dgx t = -100 sin t - 8 sin(3t) cos t`. -/
private lemma dgx_eq_polar (t : ℝ) :
    dgx t = -100 * Real.sin t - 8 * Real.sin (3 * t) * Real.cos t := by
  unfold dgx
  have h1 : Real.sin (4 * t) = Real.sin (3 * t + t) := by congr 1; ring
  have h2 : Real.sin (2 * t) = Real.sin (3 * t - t) := by congr 1; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

/-- Key polar-frame tangent identity: `dgy t = 100 cos t - 8 sin(3t) sin t`. -/
private lemma dgy_eq_polar (t : ℝ) :
    dgy t = 100 * Real.cos t - 8 * Real.sin (3 * t) * Real.sin t := by
  unfold dgy
  have h1 : Real.cos (4 * t) = Real.cos (3 * t + t) := by congr 1; ring
  have h2 : Real.cos (2 * t) = Real.cos (3 * t - t) := by congr 1; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

private lemma norm_dγ_sq (t : ℝ) :
    ‖dγ t‖ ^ 2 = 100 ^ 2 + (8 * Real.sin (3 * t)) ^ 2 := by
  unfold dγ
  rw [norm_mkE_sq, dgx_eq_polar, dgy_eq_polar]
  have hc := Real.sin_sq_add_cos_sq t
  nlinarith [sq_nonneg (Real.sin (3 * t))]

private lemma norm_dγ_add_pi (t : ℝ) : ‖dγ (t + Real.pi)‖ = ‖dγ t‖ := by
  have hsq : ‖dγ (t + Real.pi)‖ ^ 2 = ‖dγ t‖ ^ 2 := by
    rw [norm_dγ_sq, norm_dγ_sq]
    have h3 : 3 * (t + Real.pi) = 3 * t + Real.pi + 2 * Real.pi := by ring
    rw [h3, Real.sin_add_two_pi, Real.sin_add_pi]
    ring
  nlinarith [norm_nonneg (dγ (t + Real.pi)), norm_nonneg (dγ t)]

private lemma norm_dγ_bounds (t : ℝ) : 100 ≤ ‖dγ t‖ ∧ ‖dγ t‖ ≤ 101 := by
  have hsq := norm_dγ_sq t
  have hs : (Real.sin (3 * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hnn : 0 ≤ ‖dγ t‖ := norm_nonneg _
  constructor
  · nlinarith [sq_nonneg (8 * Real.sin (3 * t))]
  · nlinarith

private lemma norm_dγ_pos (t : ℝ) : 0 < ‖dγ t‖ := by
  linarith [(norm_dγ_bounds t).1]

private lemma norm_outN_eq (t : ℝ) : ‖outN t‖ = ‖dγ t‖ := by
  have hsq : ‖outN t‖ ^ 2 = ‖dγ t‖ ^ 2 := by
    unfold outN dγ
    rw [norm_mkE_sq, norm_mkE_sq]
    ring
  nlinarith [norm_nonneg (outN t), norm_nonneg (dγ t)]

private lemma norm_mVec_le (t : ℝ) : ‖mVec t‖ ≤ 3 := by
  have h1 : ‖mkE (Real.cos (4 * t)) (Real.sin (4 * t))‖ = 1 := by
    have hsq : ‖mkE (Real.cos (4 * t)) (Real.sin (4 * t))‖ ^ 2 = 1 := by
      rw [norm_mkE_sq]; linarith [Real.sin_sq_add_cos_sq (4 * t)]
    nlinarith [norm_nonneg (mkE (Real.cos (4 * t)) (Real.sin (4 * t)))]
  have h2 : ‖mkE (2 * Real.cos (2 * t)) (-2 * Real.sin (2 * t))‖ = 2 := by
    have hsq : ‖mkE (2 * Real.cos (2 * t)) (-2 * Real.sin (2 * t))‖ ^ 2 = 4 := by
      rw [norm_mkE_sq]; linarith [Real.sin_sq_add_cos_sq (2 * t)]
    nlinarith [norm_nonneg (mkE (2 * Real.cos (2 * t)) (-2 * Real.sin (2 * t)))]
  have hsum : mVec t = mkE (Real.cos (4 * t)) (Real.sin (4 * t)) +
      mkE (2 * Real.cos (2 * t)) (-2 * Real.sin (2 * t)) := by
    unfold mVec mx my; rw [mkE_add]; congr 1; ring
  rw [hsum]
  calc ‖mkE (Real.cos (4 * t)) (Real.sin (4 * t)) +
          mkE (2 * Real.cos (2 * t)) (-2 * Real.sin (2 * t))‖
      ≤ ‖mkE (Real.cos (4 * t)) (Real.sin (4 * t))‖ +
          ‖mkE (2 * Real.cos (2 * t)) (-2 * Real.sin (2 * t))‖ := norm_add_le _ _
    _ = 3 := by linarith

/-! ### Explicit tangent angle `α` and strict convexity of `γ` -/

private noncomputable def tanAng (t : ℝ) : ℝ :=
  t + Real.pi / 2 + Real.arctan (8 * Real.sin (3 * t) / 100)

private lemma hasDerivAt_tanAng (t : ℝ) :
    HasDerivAt tanAng
      (1 + (24 * Real.cos (3 * t) / 100) / (1 + (8 * Real.sin (3 * t) / 100) ^ 2)) t := by
  unfold tanAng
  have h1 : HasDerivAt (fun s => s + Real.pi / 2) 1 t := (hasDerivAt_id t).add_const _
  have harg : HasDerivAt (fun s => 8 * Real.sin (3 * s) / 100) (24 * Real.cos (3 * t) / 100) t := by
    have hs : HasDerivAt (fun s => Real.sin (3 * s)) (Real.cos (3 * t) * (3 * 1)) t :=
      ((hasDerivAt_id t).const_mul 3).sin
    exact ((hs.const_mul 8).div_const 100).congr_deriv (by ring)
  exact (h1.add harg.arctan).congr_deriv (by ring)

private lemma tanAng_strictMono : StrictMono tanAng := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_tanAng t).deriv]
  have hden : 1 ≤ 1 + (8 * Real.sin (3 * t) / 100) ^ 2 := by linarith [sq_nonneg (8 * Real.sin (3 * t) / 100)]
  have hcos : -1 ≤ Real.cos (3 * t) := Real.neg_one_le_cos _
  have hfrac : -(24 / 100 : ℝ) ≤ (24 * Real.cos (3 * t) / 100) / (1 + (8 * Real.sin (3 * t) / 100) ^ 2) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + (8 * Real.sin (3 * t) / 100) ^ 2)]
    nlinarith
  linarith

private lemma continuous_tanAng : Continuous tanAng :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tanAng t).continuousAt

private lemma tanAng_add_two_pi (t : ℝ) : tanAng (t + 2 * Real.pi) = tanAng t + 2 * Real.pi := by
  unfold tanAng
  have hs : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
    rw [show 3 * (t + 2 * Real.pi) = ((3 * t + 2 * Real.pi) + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [hs]; ring

private lemma cos_sin_tanAng (t : ℝ) :
    Real.cos (tanAng t) = dgx t / ‖dγ t‖ ∧ Real.sin (tanAng t) = dgy t / ‖dγ t‖ := by
  set u := 8 * Real.sin (3 * t) / 100
  set θ := Real.arctan u
  have hcosθ : Real.cos θ = 1 / Real.sqrt (1 + u ^ 2) := Real.cos_arctan u
  have hsinθ : Real.sin θ = u / Real.sqrt (1 + u ^ 2) := Real.sin_arctan u
  have hnorm : ‖dγ t‖ = 100 * Real.sqrt (1 + u ^ 2) := by
    have hsq : ‖dγ t‖ ^ 2 = (100 * Real.sqrt (1 + u ^ 2)) ^ 2 := by
      rw [norm_dγ_sq]
      conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [u]; ring
    nlinarith [norm_nonneg (dγ t), Real.sqrt_nonneg (1 + u ^ 2)]
  have hpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have htan_eq : tanAng t = (t + θ) + Real.pi / 2 := by unfold tanAng; ring
  constructor
  · rw [htan_eq, Real.cos_add_pi_div_two, Real.sin_add, hcosθ, hsinθ, hnorm, dgx_eq_polar]
    dsimp only [u]; field_simp; ring
  · rw [htan_eq, Real.sin_add_pi_div_two, Real.cos_add, hcosθ, hsinθ, hnorm, dgy_eq_polar]
    dsimp only [u]; field_simp

private lemma inner_dγ_outN (t s : ℝ) :
    ⟪dγ t, outN s⟫ = ‖dγ t‖ * ‖dγ s‖ * Real.sin (tanAng s - tanAng t) := by
  conv_lhs => unfold dγ outN
  rw [inner_mkE]
  have ht := cos_sin_tanAng t
  have hs := cos_sin_tanAng s
  have hnt : ‖dγ t‖ ≠ 0 := (norm_dγ_pos t).ne'
  have hns : ‖dγ s‖ ≠ 0 := (norm_dγ_pos s).ne'
  have hgx_t : dgx t = ‖dγ t‖ * Real.cos (tanAng t) := by rw [ht.1]; field_simp
  have hgy_t : dgy t = ‖dγ t‖ * Real.sin (tanAng t) := by rw [ht.2]; field_simp
  have hgx_s : dgx s = ‖dγ s‖ * Real.cos (tanAng s) := by rw [hs.1]; field_simp
  have hgy_s : dgy s = ‖dγ s‖ * Real.sin (tanAng s) := by rw [hs.2]; field_simp
  rw [hgx_t, hgy_t, hgx_s, hgy_s, Real.sin_sub]
  ring

private lemma inner_γ_sub_outN_lt_of_Ioo {s t : ℝ} (ht : t ∈ Set.Ioo s (s + 2 * Real.pi)) :
    ⟪γ t - γ s, outN s⟫ < 0 := by
  let ψ : ℝ → ℝ := fun u => ⟪γ u - γ s, outN s⟫
  have hderiv : ∀ u, HasDerivAt ψ ⟪dγ u, outN s⟫ u := by
    intro u
    have h1 : HasDerivAt (fun v => γ v - γ s) (dγ u) u := (hasDerivAt_γ u).sub_const _
    have hL : HasFDerivAt (innerSL ℝ (outN s)) (innerSL ℝ (outN s)) (γ u - γ s) :=
      ContinuousLinearMap.hasFDerivAt _
    have hc := hL.comp_hasDerivAt u h1
    have hfun : (fun v => ⟪γ v - γ s, outN s⟫) = (innerSL ℝ (outN s)) ∘ (fun v => γ v - γ s) := by
      funext v; simp [real_inner_comm]
    rw [show ψ = _ from hfun]
    simpa [real_inner_comm] using hc
  -- Find unique u* ∈ (s, s + 2π) with tanAng u* = tanAng s + π
  have hivt : tanAng s + Real.pi ∈ Set.Icc (tanAng s) (tanAng (s + 2 * Real.pi)) := by
    rw [tanAng_add_two_pi]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases intermediate_value_Icc (by linarith [Real.pi_pos] : s ≤ s + 2 * Real.pi)
      continuous_tanAng.continuousOn hivt with ⟨uStar, huStar_mem, huStar_eq⟩
  have huStar_gt : s < uStar := by
    by_contra hle; push Not at hle
    have : tanAng uStar ≤ tanAng s := tanAng_strictMono.monotone hle
    linarith [Real.pi_pos]
  have huStar_lt : uStar < s + 2 * Real.pi := by
    by_contra hge; push Not at hge
    have : tanAng (s + 2 * Real.pi) ≤ tanAng uStar := tanAng_strictMono.monotone hge
    rw [tanAng_add_two_pi] at this; linarith [Real.pi_pos]
  have hdec : StrictAntiOn ψ (Set.Icc s uStar) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc s uStar)
    · exact (continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt).continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u).deriv, inner_dγ_outN]
      have ha1 : tanAng s < tanAng u := tanAng_strictMono hu.1
      have ha2 : tanAng u < tanAng s + Real.pi := huStar_eq ▸ tanAng_strictMono hu.2
      have hsin : Real.sin (tanAng s - tanAng u) < 0 := by
        rw [show tanAng s - tanAng u = -(tanAng u - tanAng s) by ring, Real.sin_neg]
        have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < tanAng u - tanAng s) (by linarith)
        linarith
      have hp : 0 < ‖dγ u‖ * ‖dγ s‖ := mul_pos (norm_dγ_pos u) (norm_dγ_pos s)
      nlinarith
  have hinc : StrictMonoOn ψ (Set.Icc uStar (s + 2 * Real.pi)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc uStar (s + 2 * Real.pi))
    · exact (continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt).continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u).deriv, inner_dγ_outN]
      have ha1 : tanAng s + Real.pi < tanAng u := huStar_eq ▸ tanAng_strictMono hu.1
      have ha2 : tanAng u < tanAng s + 2 * Real.pi := by
        rw [← tanAng_add_two_pi]; exact tanAng_strictMono hu.2
      have hsin : 0 < Real.sin (tanAng s - tanAng u) := by
        have heq : tanAng s - tanAng u = (tanAng s + 2 * Real.pi - tanAng u) - 2 * Real.pi := by ring
        rw [heq, Real.sin_sub_two_pi]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact mul_pos (mul_pos (norm_dγ_pos u) (norm_dγ_pos s)) hsin
  have hψs : ψ s = 0 := by simp [ψ]
  have hψs2 : ψ (s + 2 * Real.pi) = 0 := by simp [ψ, γ_add_two_pi]
  rcases le_total t uStar with hle | hge
  · have := hdec ⟨le_rfl, huStar_gt.le⟩ ⟨ht.1.le, hle⟩ ht.1
    linarith
  · have := hinc ⟨hge, ht.2.le⟩ ⟨huStar_lt.le, le_rfl⟩ ht.2
    linarith

private lemma inner_γ_sub_outN_le (s t : ℝ) : ⟪γ t - γ s, outN s⟫ ≤ 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(t - s) / (2 * Real.pi)⌋
  let t' : ℝ := t - k * (2 * Real.pi)
  have ht'_eq : γ t' = γ t := by
    have : t = t' + k * (2 * Real.pi) := by dsimp only [t']; ring
    conv_rhs => rw [this]
    exact (γ_add_int_two_pi t' k).symm
  have ht'_ge : s ≤ t' := by
    have h := Int.floor_le ((t - s) / (2 * Real.pi))
    have h1 := (le_div_iff₀ h2pi).mp h
    dsimp only [t', k]; linarith
  have ht'_lt : t' < s + 2 * Real.pi := by
    have h := Int.lt_floor_add_one ((t - s) / (2 * Real.pi))
    have h1 := (div_lt_iff₀ h2pi).mp h
    dsimp only [t', k]; linarith
  rw [← ht'_eq]
  rcases eq_or_lt_of_le ht'_ge with heq | hlt
  · rw [← heq]; simp
  · exact (inner_γ_sub_outN_lt_of_Ioo ⟨hlt, ht'_lt⟩).le

/-! ### Section 2: The convex Zindler body `K`, compactness, interior, polar angle `β_q`, and `frontier K = range γ` -/

private def K : Set E := {p : E | ∀ t : ℝ, ⟪p - γ t, outN t⟫ ≤ 0}

private lemma γ_mem_K (t : ℝ) : γ t ∈ K := fun s => inner_γ_sub_outN_le s t

private lemma K_convex : Convex ℝ K := by
  intro x hx y hy a b ha hb hab t
  have hlin : (a • x + b • y) - γ t = a • (x - γ t) + b • (y - γ t) := by
    rw [smul_sub, smul_sub, ← add_sub_assoc]
    have h1 : a • γ t + b • γ t = γ t := by rw [← add_smul, hab, one_smul]
    calc a • x + b • y - γ t = a • x + b • y - (a • γ t + b • γ t) := by rw [h1]
      _ = a • x - a • γ t + b • y - b • γ t := by abel
  rw [hlin, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 := hx t
  have h2 := hy t
  nlinarith

private lemma K_isClosed : IsClosed K := by
  have hK : K = ⋂ t : ℝ, {p : E | ⟪p - γ t, outN t⟫ ≤ 0} := by
    ext p; simp [K]
  rw [hK]
  refine isClosed_iInter fun t => isClosed_le ?_ continuous_const
  exact (continuous_id.sub continuous_const).inner continuous_const

private lemma γ_zero : γ 0 = mkE 103 0 := by
  unfold γ gx gy mx my; simp; congr 1; norm_num

private lemma γ_pi : γ Real.pi = mkE (-97) 0 := by
  unfold γ gx gy mx my
  have hc4 : Real.cos (4 * Real.pi) = 1 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_two_pi]
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_two_pi]
  rw [hc4, hs4, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi, Real.sin_pi]
  congr 1 <;> norm_num

private lemma γ_pi_div_two : γ (Real.pi / 2) = mkE (-1) 100 := by
  unfold γ gx gy mx my
  rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
    show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  congr 1 <;> norm_num

private lemma γ_three_pi_div_two : γ (3 * Real.pi / 2) = mkE (-1) (-100) := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  unfold γ
  rw [h, gx_add_pi, gy_add_pi]
  unfold mx my
  rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
    show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  congr 1 <;> norm_num

private lemma outN_zero : outN 0 = mkE 100 0 := by
  unfold outN dgx dgy; simp

private lemma outN_pi : outN Real.pi = mkE (-100) 0 := by
  unfold outN dgx dgy
  have hc4 : Real.cos (4 * Real.pi) = 1 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_two_pi]
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_two_pi]
  rw [hc4, hs4, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi, Real.sin_pi]
  congr 1 <;> norm_num

private lemma outN_pi_div_two : outN (Real.pi / 2) = mkE 8 100 := by
  unfold outN dgx dgy
  rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
    show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  congr 1 <;> norm_num

private lemma outN_three_pi_div_two : outN (3 * Real.pi / 2) = mkE 8 (-100) := by
  unfold outN dgx dgy
  have h1 : 4 * (3 * Real.pi / 2) = 3 * (2 * Real.pi) := by ring
  have h2 : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
  have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [show 4 * (3 * Real.pi / 2) = ((0 + 2 * Real.pi) + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi,
    Real.cos_zero, Real.sin_zero,
    h2, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi,
    h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  congr 1 <;> norm_num

private lemma K_subset_closedBall : K ⊆ Metric.closedBall (0 : E) 200 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 := hp 0; rw [γ_zero, outN_zero, ← mkE_eta p, mkE_sub, inner_mkE] at h0
  have hpi := hp Real.pi; rw [γ_pi, outN_pi, ← mkE_eta p, mkE_sub, inner_mkE] at hpi
  have h2 := hp (Real.pi / 2); rw [γ_pi_div_two, outN_pi_div_two, ← mkE_eta p, mkE_sub, inner_mkE] at h2
  have h3 := hp (3 * Real.pi / 2)
  rw [γ_three_pi_div_two, outN_three_pi_div_two, ← mkE_eta p, mkE_sub, inner_mkE] at h3
  have hx1 : p 0 ≤ 103 := by linarith
  have hx2 : -97 ≤ p 0 := by linarith
  have hy1 : p 1 ≤ 120 := by linarith
  have hy2 : -120 ≤ p 1 := by linarith
  have hsq : ‖p‖ ^ 2 ≤ 200 ^ 2 := by
    rw [norm_sq_eq]; nlinarith
  nlinarith [norm_nonneg p]

private lemma K_isCompact : IsCompact K :=
  Metric.isCompact_of_isClosed_isBounded K_isClosed
    (Metric.isBounded_closedBall.subset K_subset_closedBall)

/-- For any basepoint `q` with `‖q‖ ≤ 10`, `det(γ t - q, dγ t) = ⟪γ t - q, outN t⟫ ≥ 8000`. -/
private lemma inner_γ_sub_outN_ge {q : E} (hq : ‖q‖ ≤ 10) (t : ℝ) :
    8000 ≤ ⟪γ t - q, outN t⟫ := by
  have hsplit : γ t - q = mkE (100 * Real.cos t) (100 * Real.sin t) + (mVec t - q) := by
    rw [← γ_sub_mVec t]; abel
  rw [hsplit, inner_add_left]
  have hmain : ⟪mkE (100 * Real.cos t) (100 * Real.sin t), outN t⟫ = 10000 := by
    unfold outN
    rw [inner_mkE, dgx_eq_polar, dgy_eq_polar]
    have hc := Real.sin_sq_add_cos_sq t
    nlinarith
  have hrem : |⟪mVec t - q, outN t⟫| ≤ 1400 := by
    calc |⟪mVec t - q, outN t⟫|
        ≤ ‖mVec t - q‖ * ‖outN t‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖mVec t‖ + ‖q‖) * ‖outN t‖ := by
          apply mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (3 + 10) * 101 := by
          rw [norm_outN_eq]
          exact mul_le_mul (add_le_add (norm_mVec_le t) hq) (norm_dγ_bounds t).2
            (norm_nonneg _) (by norm_num)
      _ ≤ 1400 := by norm_num
  have := (abs_le.mp hrem).1
  linarith

private lemma ball_subset_K : Metric.ball (0 : E) 50 ⊆ K := by
  intro p hp t
  rw [Metric.mem_ball, dist_zero_right] at hp
  have h0 : 8000 ≤ ⟪γ t - 0, outN t⟫ := inner_γ_sub_outN_ge (by simp) t
  rw [sub_zero] at h0
  have hp_bd : ⟪p, outN t⟫ ≤ 50 * 101 := by
    calc ⟪p, outN t⟫ ≤ |⟪p, outN t⟫| := le_abs_self _
      _ ≤ ‖p‖ * ‖outN t‖ := abs_real_inner_le_norm _ _
      _ ≤ 50 * 101 := by
          rw [norm_outN_eq]
          exact mul_le_mul hp.le (norm_dγ_bounds t).2 (norm_nonneg _) (by norm_num)
  rw [inner_sub_left]; linarith

private lemma K_interior_nonempty : (interior K).Nonempty :=
  ⟨0, interior_mono ball_subset_K (by rw [Metric.isOpen_ball.interior_eq]; simp)⟩

/-- Key non-central-symmetry proof using only `t ∈ {0, π, π/2, 3π/2}`! -/
private lemma K_not_centrallySymmetric : ¬ OMA.S_mo_473352.IsCentrallySymmetric K := by
  rintro ⟨c, hc⟩
  have h0_mem : (2 : ℝ) • c - γ 0 ∈ K := hc (γ 0) (γ_mem_K 0)
  have hpi_mem : (2 : ℝ) • c - γ Real.pi ∈ K := hc (γ Real.pi) (γ_mem_K Real.pi)
  have h1 := h0_mem Real.pi
  rw [γ_zero, γ_pi, outN_pi, ← mkE_eta c, mkE_smul, mkE_sub, mkE_sub, inner_mkE] at h1
  have h2 := hpi_mem 0
  rw [γ_pi, γ_zero, outN_zero, ← mkE_eta c, mkE_smul, mkE_sub, mkE_sub, inner_mkE] at h2
  have hc0 : c 0 = 3 := by linarith
  rcases le_total 0 (c 1) with hc1 | hc1
  · have hm := hc (γ (3 * Real.pi / 2)) (γ_mem_K (3 * Real.pi / 2)) (Real.pi / 2)
    rw [γ_three_pi_div_two, γ_pi_div_two, outN_pi_div_two, ← mkE_eta c, hc0,
      mkE_smul, mkE_sub, mkE_sub, inner_mkE] at hm
    linarith
  · have hm := hc (γ (Real.pi / 2)) (γ_mem_K (Real.pi / 2)) (3 * Real.pi / 2)
    rw [γ_pi_div_two, γ_three_pi_div_two, outN_three_pi_div_two, ← mkE_eta c, hc0,
      mkE_smul, mkE_sub, mkE_sub, inner_mkE] at hm
    linarith

/-- Interior points along rays from any `q` with `‖q‖ ≤ 10`. -/
private lemma ray_mem_interior_K {q : E} (hq : ‖q‖ ≤ 10) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    q + r • (γ t - q) ∈ interior K := by
  set p := q + r • (γ t - q)
  set δ := (1 - r) * 8000 / 102
  have hδ : 0 < δ := by positivity
  have hsub : Metric.ball p δ ⊆ K := by
    intro y hy s
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hlin : p - γ s = r • (γ t - γ s) + (1 - r) • (q - γ s) := by
      dsimp only [p]; module
    have hp_le : ⟪p - γ s, outN s⟫ ≤ -(1 - r) * 8000 := by
      rw [hlin, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      have h1 : ⟪γ t - γ s, outN s⟫ ≤ 0 := inner_γ_sub_outN_le s t
      have h2 : 8000 ≤ ⟪γ s - q, outN s⟫ := inner_γ_sub_outN_ge hq s
      have h2' : ⟪q - γ s, outN s⟫ ≤ -8000 := by
        rw [show q - γ s = -(γ s - q) by abel, inner_neg_left]; linarith
      nlinarith
    have hy_diff : ⟪y - p, outN s⟫ ≤ δ * 101 := by
      calc ⟪y - p, outN s⟫ ≤ |⟪y - p, outN s⟫| := le_abs_self _
        _ ≤ ‖y - p‖ * ‖outN s‖ := abs_real_inner_le_norm _ _
        _ ≤ δ * 101 := by
            rw [norm_outN_eq]
            exact mul_le_mul hy.le (norm_dγ_bounds s).2 (norm_nonneg _) hδ.le
    have hsum : y - γ s = (y - p) + (p - γ s) := by abel
    rw [hsum, inner_add_left]
    dsimp only [δ] at hy_diff
    linarith
  exact interior_mono hsub (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hδ)

private lemma γ_mem_frontier_K (t : ℝ) : γ t ∈ frontier K := by
  rw [K_isClosed.frontier_eq]
  refine ⟨γ_mem_K t, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨ε, hε, hball⟩
  let y : E := γ t + (ε / (2 * ‖outN t‖)) • outN t
  have hnorm_pos : 0 < ‖outN t‖ := by rw [norm_outN_eq]; exact norm_dγ_pos t
  have hy_ball : y ∈ Metric.ball (γ t) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : y - γ t = (ε / (2 * ‖outN t‖)) • outN t := by dsimp only [y]; abel
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε / (2 * ‖outN t‖) * ‖outN t‖ = ε / 2 := by field_simp
    linarith
  have hyK := hball hy_ball t
  have : y - γ t = (ε / (2 * ‖outN t‖)) • outN t := by dsimp only [y]; abel
  rw [this, inner_smul_left, real_inner_self_eq_norm_sq] at hyK
  simp only [conj_trivial] at hyK
  have hpos : 0 < ε / (2 * ‖outN t‖) * ‖outN t‖ ^ 2 := by positivity
  linarith

/-! ### Polar angle `β_q` of `γ t - q` around any `q` with `‖q‖ ≤ 10` -/

private noncomputable def rhoR (q : E) (t : ℝ) : ℝ :=
  ⟪γ t - q, mkE (Real.cos t) (Real.sin t)⟫

private noncomputable def rhoT (q : E) (t : ℝ) : ℝ :=
  ⟪γ t - q, mkE (-Real.sin t) (Real.cos t)⟫

private noncomputable def polAng (q : E) (t : ℝ) : ℝ :=
  t + Real.arctan (rhoT q t / rhoR q t)

private lemma rhoR_ge {q : E} (hq : ‖q‖ ≤ 10) (t : ℝ) : 87 ≤ rhoR q t := by
  unfold rhoR
  have hsplit : γ t - q = mkE (100 * Real.cos t) (100 * Real.sin t) + (mVec t - q) := by
    rw [← γ_sub_mVec t]; abel
  rw [hsplit, inner_add_left]
  have h1 : ⟪mkE (100 * Real.cos t) (100 * Real.sin t), mkE (Real.cos t) (Real.sin t)⟫ = 100 := by
    rw [inner_mkE]; linarith [Real.sin_sq_add_cos_sq t]
  have h2 : |⟪mVec t - q, mkE (Real.cos t) (Real.sin t)⟫| ≤ 13 := by
    have hu : ‖mkE (Real.cos t) (Real.sin t)‖ = 1 := by
      have hsq : ‖mkE (Real.cos t) (Real.sin t)‖ ^ 2 = 1 := by
        rw [norm_mkE_sq]; linarith [Real.sin_sq_add_cos_sq t]
      nlinarith [norm_nonneg (mkE (Real.cos t) (Real.sin t))]
    calc |⟪mVec t - q, mkE (Real.cos t) (Real.sin t)⟫|
        ≤ ‖mVec t - q‖ * ‖mkE (Real.cos t) (Real.sin t)‖ := abs_real_inner_le_norm _ _
      _ = ‖mVec t - q‖ := by rw [hu, mul_one]
      _ ≤ ‖mVec t‖ + ‖q‖ := norm_sub_le _ _
      _ ≤ 13 := by linarith [norm_mVec_le t]
  have := (abs_le.mp h2).1
  linarith

private lemma norm_γ_sub_sq (q : E) (t : ℝ) :
    ‖γ t - q‖ ^ 2 = rhoR q t ^ 2 + rhoT q t ^ 2 := by
  unfold rhoR rhoT
  rw [norm_sq_eq, inner_eq, inner_eq, mkE_zero, mkE_one, mkE_zero, mkE_one]
  have hc := Real.sin_sq_add_cos_sq t
  nlinarith

private lemma norm_γ_sub_pos {q : E} (hq : ‖q‖ ≤ 10) (t : ℝ) : 0 < ‖γ t - q‖ := by
  have h1 := rhoR_ge hq t
  have h2 := norm_γ_sub_sq q t
  nlinarith [norm_nonneg (γ t - q), sq_nonneg (rhoT q t)]

private lemma cos_sin_polAng {q : E} (hq : ‖q‖ ≤ 10) (t : ℝ) :
    Real.cos (polAng q t) = (γ t - q) 0 / ‖γ t - q‖ ∧
    Real.sin (polAng q t) = (γ t - q) 1 / ‖γ t - q‖ := by
  have hr_pos : 0 < rhoR q t := by linarith [rhoR_ge hq t]
  set u := rhoT q t / rhoR q t
  set θ := Real.arctan u
  have hcosθ : Real.cos θ = 1 / Real.sqrt (1 + u ^ 2) := Real.cos_arctan u
  have hsinθ : Real.sin θ = u / Real.sqrt (1 + u ^ 2) := Real.sin_arctan u
  have hnorm : ‖γ t - q‖ = rhoR q t * Real.sqrt (1 + u ^ 2) := by
    have hsq : ‖γ t - q‖ ^ 2 = (rhoR q t * Real.sqrt (1 + u ^ 2)) ^ 2 := by
      rw [norm_γ_sub_sq]
      conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [u]; field_simp
    nlinarith [norm_nonneg (γ t - q), mul_nonneg hr_pos.le (Real.sqrt_nonneg (1 + u ^ 2))]
  have hx : (γ t - q) 0 = rhoR q t * Real.cos t - rhoT q t * Real.sin t := by
    unfold rhoR rhoT; rw [inner_eq, inner_eq, mkE_zero, mkE_one, mkE_zero, mkE_one]
    have h1 : ((γ t - q) 0 * Real.cos t + (γ t - q) 1 * Real.sin t) * Real.cos t -
        ((γ t - q) 0 * -Real.sin t + (γ t - q) 1 * Real.cos t) * Real.sin t =
        (γ t - q) 0 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h1, Real.sin_sq_add_cos_sq, mul_one]
  have hy : (γ t - q) 1 = rhoR q t * Real.sin t + rhoT q t * Real.cos t := by
    unfold rhoR rhoT; rw [inner_eq, inner_eq, mkE_zero, mkE_one, mkE_zero, mkE_one]
    have h1 : ((γ t - q) 0 * Real.cos t + (γ t - q) 1 * Real.sin t) * Real.sin t +
        ((γ t - q) 0 * -Real.sin t + (γ t - q) 1 * Real.cos t) * Real.cos t =
        (γ t - q) 1 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h1, Real.sin_sq_add_cos_sq, mul_one]
  have hspos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  unfold polAng
  constructor
  · rw [Real.cos_add, hcosθ, hsinθ, hnorm, hx]
    dsimp only [u]; field_simp
  · rw [Real.sin_add, hcosθ, hsinθ, hnorm, hy]
    dsimp only [u]; field_simp

private lemma hasDerivAt_rhoR (q : E) (t : ℝ) :
    HasDerivAt (rhoR q) (⟪dγ t, mkE (Real.cos t) (Real.sin t)⟫ + rhoT q t) t := by
  have hfn : rhoR q = fun s => (gx s - q 0) * Real.cos s + (gy s - q 1) * Real.sin s := by
    funext s; unfold rhoR γ; rw [inner_eq]; simp
  rw [hfn]
  have hx : HasDerivAt (fun s => gx s - q 0) (dgx t) t := (hasDerivAt_gx t).sub_const _
  have hy : HasDerivAt (fun s => gy s - q 1) (dgy t) t := (hasDerivAt_gy t).sub_const _
  have h := (hx.mul (Real.hasDerivAt_cos t)).add (hy.mul (Real.hasDerivAt_sin t))
  refine h.congr_deriv ?_
  unfold rhoT dγ γ
  rw [inner_eq, inner_eq]; simp; ring

private lemma hasDerivAt_rhoT (q : E) (t : ℝ) :
    HasDerivAt (rhoT q) (⟪dγ t, mkE (-Real.sin t) (Real.cos t)⟫ - rhoR q t) t := by
  have hfn : rhoT q = fun s => (gx s - q 0) * (-Real.sin s) + (gy s - q 1) * Real.cos s := by
    funext s; unfold rhoT γ; rw [inner_eq]; simp
  rw [hfn]
  have hx : HasDerivAt (fun s => gx s - q 0) (dgx t) t := (hasDerivAt_gx t).sub_const _
  have hy : HasDerivAt (fun s => gy s - q 1) (dgy t) t := (hasDerivAt_gy t).sub_const _
  have h := (hx.mul (Real.hasDerivAt_sin t).neg).add (hy.mul (Real.hasDerivAt_cos t))
  refine h.congr_deriv ?_
  unfold rhoR dγ γ
  rw [inner_eq, inner_eq]; simp; ring

private lemma hasDerivAt_polAng {q : E} (hq : ‖q‖ ≤ 10) (t : ℝ) :
    HasDerivAt (polAng q) (⟪γ t - q, outN t⟫ / ‖γ t - q‖ ^ 2) t := by
  unfold polAng
  have hr_ne : rhoR q t ≠ 0 := by linarith [rhoR_ge hq t]
  have hdiv := (hasDerivAt_rhoT q t).div (hasDerivAt_rhoR q t) hr_ne
  have htot := (hasDerivAt_id t).add hdiv.arctan
  refine htot.congr_deriv ?_
  have hnum : rhoR q t * ⟪dγ t, mkE (-Real.sin t) (Real.cos t)⟫ -
      rhoT q t * ⟪dγ t, mkE (Real.cos t) (Real.sin t)⟫ = ⟪γ t - q, outN t⟫ := by
    unfold rhoR rhoT outN dγ γ
    rw [inner_eq, inner_eq, inner_eq, inner_eq, inner_eq]
    simp only [PiLp.sub_apply, mkE_zero, mkE_one]
    have hf : ((gx t - q 0) * Real.cos t + (gy t - q 1) * Real.sin t) *
          (dgx t * -Real.sin t + dgy t * Real.cos t) -
        ((gx t - q 0) * -Real.sin t + (gy t - q 1) * Real.cos t) *
          (dgx t * Real.cos t + dgy t * Real.sin t) =
        ((gx t - q 0) * dgy t + (gy t - q 1) * -dgx t) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [hf, Real.sin_sq_add_cos_sq, mul_one]
  have hden : ‖γ t - q‖ ^ 2 = rhoR q t ^ 2 + rhoT q t ^ 2 := norm_γ_sub_sq q t
  have hden_ne : rhoR q t ^ 2 + rhoT q t ^ 2 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [hden, ← hnum]
  field_simp
  ring

private lemma polAng_strictMono {q : E} (hq : ‖q‖ ≤ 10) : StrictMono (polAng q) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_polAng hq t).deriv]
  exact div_pos (by linarith [inner_γ_sub_outN_ge hq t]) (sq_pos_of_pos (norm_γ_sub_pos hq t))

private lemma continuous_polAng {q : E} (hq : ‖q‖ ≤ 10) : Continuous (polAng q) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_polAng hq t).continuousAt

private lemma polAng_add_two_pi (q : E) (t : ℝ) :
    polAng q (t + 2 * Real.pi) = polAng q t + 2 * Real.pi := by
  unfold polAng rhoR rhoT
  rw [γ_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
  ring

private lemma polAng_mVec_self (t₀ : ℝ) : polAng (mVec t₀) t₀ = t₀ := by
  unfold polAng rhoT
  rw [γ_sub_mVec, inner_mkE]
  have h0 : 100 * Real.cos t₀ * -Real.sin t₀ + 100 * Real.sin t₀ * Real.cos t₀ = 0 := by ring
  rw [h0, zero_div, Real.arctan_zero, add_zero]

private lemma polAng_mVec_add_pi (t₀ : ℝ) : polAng (mVec t₀) (t₀ + Real.pi) = t₀ + Real.pi := by
  unfold polAng rhoT
  rw [γ_add_pi_sub_mVec, Real.cos_add_pi, Real.sin_add_pi, inner_mkE]
  have h0 : -100 * Real.cos t₀ * -(-Real.sin t₀) + -100 * Real.sin t₀ * -Real.cos t₀ = 0 := by ring
  rw [h0, zero_div, Real.arctan_zero, add_zero]

/-- Every nonzero vector `p - q` (with `‖q‖ ≤ 10`) lies on a unique ray `γ t - q` for `t ∈ [t₀, t₀ + 2π)`. -/
private lemma exists_unique_ray {q : E} (hq : ‖q‖ ≤ 10) (t₀ : ℝ) {p : E} (hp : p ≠ q) :
    ∃! t : ℝ, t ∈ Set.Ico t₀ (t₀ + 2 * Real.pi) ∧
      ∃ r : ℝ, 0 < r ∧ p = q + r • (γ t - q) := by
  have hnorm_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  set ux := (p - q) 0 / ‖p - q‖
  set uy := (p - q) 1 / ‖p - q‖
  have hu_sq : ux ^ 2 + uy ^ 2 = 1 := by
    dsimp only [ux, uy]
    have h := norm_sq_eq (p - q)
    have hne : ‖p - q‖ ≠ 0 := hnorm_pos.ne'
    field_simp
    linarith
  -- Find an angle θ₀ with cos θ₀ = ux, sin θ₀ = uy, shifted into [polAng q t₀, polAng q t₀ + 2π)
  obtain ⟨θ₀, hcos0, hsin0⟩ : ∃ θ₀ : ℝ, Real.cos θ₀ = ux ∧ Real.sin θ₀ = uy := by
    have h1 : ux ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg uy], by nlinarith [sq_nonneg uy]⟩
    by_cases hy : 0 ≤ uy
    · refine ⟨Real.arccos ux, Real.cos_arccos h1.1 h1.2, ?_⟩
      rw [Real.sin_arccos]
      have hsq : (Real.sqrt (1 - ux ^ 2)) ^ 2 = uy ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith)]; linarith
      nlinarith [Real.sqrt_nonneg (1 - ux ^ 2)]
    · refine ⟨-Real.arccos ux, by rw [Real.cos_neg, Real.cos_arccos h1.1 h1.2], ?_⟩
      rw [Real.sin_neg, Real.sin_arccos]
      have hsq : (Real.sqrt (1 - ux ^ 2)) ^ 2 = uy ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith)]; linarith
      nlinarith [Real.sqrt_nonneg (1 - ux ^ 2)]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ₀ - polAng q t₀) / (2 * Real.pi)⌋
  let θ : ℝ := θ₀ - k * (2 * Real.pi)
  have hθ_ge : polAng q t₀ ≤ θ := by
    have h := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ₀ - polAng q t₀) / (2 * Real.pi)))
    dsimp only [θ, k]; linarith
  have hθ_lt : θ < polAng q t₀ + 2 * Real.pi := by
    have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ₀ - polAng q t₀) / (2 * Real.pi)))
    dsimp only [θ, k]; linarith
  have hcos_θ : Real.cos θ = ux := by
    have : θ₀ = θ + k * (2 * Real.pi) := by dsimp only [θ]; ring
    rw [← hcos0, this, Real.cos_add_int_mul_two_pi]
  have hsin_θ : Real.sin θ = uy := by
    have : θ₀ = θ + k * (2 * Real.pi) := by dsimp only [θ]; ring
    rw [← hsin0, this, Real.sin_add_int_mul_two_pi]
  have hmem_Icc : θ ∈ Set.Icc (polAng q t₀) (polAng q (t₀ + 2 * Real.pi)) := by
    rw [polAng_add_two_pi]; exact ⟨hθ_ge, hθ_lt.le⟩
  rcases intermediate_value_Icc (by linarith [Real.pi_pos] : t₀ ≤ t₀ + 2 * Real.pi)
      (continuous_polAng hq).continuousOn hmem_Icc with ⟨t, ht_Icc, ht_eq⟩
  have ht_lt : t < t₀ + 2 * Real.pi := by
    rcases eq_or_lt_of_le ht_Icc.2 with rfl | hlt
    · rw [polAng_add_two_pi] at ht_eq; linarith
    · exact hlt
  refine ⟨t, ⟨⟨ht_Icc.1, ht_lt⟩, ‖p - q‖ / ‖γ t - q‖, div_pos hnorm_pos (norm_γ_sub_pos hq t), ?_⟩, ?_⟩
  · have hcs := cos_sin_polAng hq t
    have hnt : ‖γ t - q‖ ≠ 0 := (norm_γ_sub_pos hq t).ne'
    have hnp : ‖p - q‖ ≠ 0 := hnorm_pos.ne'
    ext i
    fin_cases i
    · have h0 : (γ t - q) 0 / ‖γ t - q‖ = (p - q) 0 / ‖p - q‖ := by
        rw [← hcs.1, ht_eq, hcos_θ]
      change p 0 = q 0 + ‖p - q‖ / ‖γ t - q‖ * (γ t - q) 0
      have hsub0 : (p - q) 0 = p 0 - q 0 := by simp [PiLp.sub_apply]
      have hmul : ‖p - q‖ / ‖γ t - q‖ * (γ t - q) 0 = (p - q) 0 := by
        calc ‖p - q‖ / ‖γ t - q‖ * (γ t - q) 0 = ‖p - q‖ * ((γ t - q) 0 / ‖γ t - q‖) := by ring
          _ = ‖p - q‖ * ((p - q) 0 / ‖p - q‖) := by rw [h0]
          _ = (p - q) 0 := by field_simp
      linarith
    · have h1 : (γ t - q) 1 / ‖γ t - q‖ = (p - q) 1 / ‖p - q‖ := by
        rw [← hcs.2, ht_eq, hsin_θ]
      change p 1 = q 1 + ‖p - q‖ / ‖γ t - q‖ * (γ t - q) 1
      have hsub1 : (p - q) 1 = p 1 - q 1 := by simp [PiLp.sub_apply]
      have hmul : ‖p - q‖ / ‖γ t - q‖ * (γ t - q) 1 = (p - q) 1 := by
        calc ‖p - q‖ / ‖γ t - q‖ * (γ t - q) 1 = ‖p - q‖ * ((γ t - q) 1 / ‖γ t - q‖) := by ring
          _ = ‖p - q‖ * ((p - q) 1 / ‖p - q‖) := by rw [h1]
          _ = (p - q) 1 := by field_simp
      linarith
  · rintro t' ⟨ht'_Ico, r', hr'_pos, hp'⟩
    have hnorm_p : ‖p - q‖ = r' * ‖γ t' - q‖ := by
      have : p - q = r' • (γ t' - q) := by rw [hp']; abel
      rw [this, norm_smul, Real.norm_of_nonneg hr'_pos.le]
    have hcs' := cos_sin_polAng hq t'
    have hcos' : Real.cos (polAng q t') = Real.cos (polAng q t) := by
      rw [hcs'.1, ht_eq, hcos_θ]
      dsimp only [ux]
      have : (p - q) 0 = r' * (γ t' - q) 0 := by
        have h : p - q = r' • (γ t' - q) := by rw [hp']; abel
        exact congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
      rw [this, hnorm_p]
      have hr'_ne : r' ≠ 0 := hr'_pos.ne'
      field_simp
    have hsin' : Real.sin (polAng q t') = Real.sin (polAng q t) := by
      rw [hcs'.2, ht_eq, hsin_θ]
      dsimp only [uy]
      have : (p - q) 1 = r' * (γ t' - q) 1 := by
        have h : p - q = r' • (γ t' - q) := by rw [hp']; abel
        exact congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 1
      rw [this, hnorm_p]
      have hr'_ne : r' ≠ 0 := hr'_pos.ne'
      field_simp
    have hdiff_lt : |polAng q t' - polAng q t| < 2 * Real.pi := by
      have h1 : polAng q t₀ ≤ polAng q t' := (polAng_strictMono hq).monotone ht'_Ico.1
      have h2 : polAng q t' < polAng q t₀ + 2 * Real.pi := by
        rw [← polAng_add_two_pi]; exact polAng_strictMono hq ht'_Ico.2
      have h3 : polAng q t₀ ≤ polAng q t := (polAng_strictMono hq).monotone ht_Icc.1
      have h4 : polAng q t < polAng q t₀ + 2 * Real.pi := by
        rw [← polAng_add_two_pi]; exact polAng_strictMono hq ht_lt
      rw [abs_lt]; constructor <;> linarith
    have hcos_diff : Real.cos (polAng q t' - polAng q t) = 1 := by
      rw [Real.cos_sub, hcos', hsin', ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
    have hang_eq : polAng q t' = polAng q t := by
      by_contra hne
      have hpos : 0 < |polAng q t' - polAng q t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlt : Real.cos |polAng q t' - polAng q t| < 1 := by
        rcases le_total |polAng q t' - polAng q t| Real.pi with hle | hge
        · have : Real.cos |polAng q t' - polAng q t| < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
          simpa using this
        · have : Real.cos (2 * Real.pi - |polAng q t' - polAng q t|) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
          rw [Real.cos_two_pi_sub, Real.cos_zero] at this
          exact this
      rw [Real.cos_abs, hcos_diff] at hlt
      exact lt_irrefl _ hlt
    exact (polAng_strictMono hq).injective hang_eq

private lemma mem_K_of_ray_iff {q : E} (hq : ‖q‖ ≤ 10) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    q + r • (γ t - q) ∈ K ↔ r ≤ 1 := by
  constructor
  · intro hmem
    by_contra hgt; push Not at hgt
    have htest := hmem t
    have hsub : q + r • (γ t - q) - γ t = (r - 1) • (γ t - q) := by module
    rw [hsub, inner_smul_left] at htest
    simp only [conj_trivial] at htest
    have hge := inner_γ_sub_outN_ge hq t
    nlinarith
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simpa using γ_mem_K t
    · exact interior_subset (ray_mem_interior_K hq hr.le hlt t)

private lemma frontier_K_eq_range : frontier K = Set.range γ := by
  ext p
  constructor
  · intro hp
    have hpK : p ∈ K := K_isClosed.frontier_eq ▸ hp |>.1
    have hp_not_int : p ∉ interior K := K_isClosed.frontier_eq ▸ hp |>.2
    have hp_ne : p ≠ 0 := by
      intro h0; subst h0
      exact hp_not_int (interior_mono ball_subset_K (by rw [Metric.isOpen_ball.interior_eq]; simp))
    rcases (exists_unique_ray (q := 0) (by simp) 0 hp_ne).exists with ⟨t, _, r, hr_pos, hr_eq⟩
    have hr_le : r ≤ 1 := (mem_K_of_ray_iff (q := 0) (by simp) hr_pos t).mp (hr_eq ▸ hpK)
    rcases eq_or_lt_of_le hr_le with rfl | hlt
    · exact ⟨t, by simpa using hr_eq.symm⟩
    · exfalso; exact hp_not_int (hr_eq ▸ ray_mem_interior_K (q := 0) (by simp) hr_pos.le hlt t)
  · rintro ⟨t, rfl⟩
    exact γ_mem_frontier_K t

/-! ### Section 3: Exact half-plane geometry and frontier decomposition for `n₀ = e_θ(t₀)` -/

private noncomputable def bisNorm (t₀ : ℝ) : E := mkE (-Real.sin t₀) (Real.cos t₀)

private lemma bisNorm_ne_zero (t₀ : ℝ) : bisNorm t₀ ≠ 0 := by
  intro h
  have hsq : ‖bisNorm t₀‖ ^ 2 = 1 := by
    unfold bisNorm; rw [norm_mkE_sq]; linarith [Real.sin_sq_add_cos_sq t₀]
  rw [h] at hsq; norm_num at hsq

private lemma inner_sub_γ_eq_sub_mVec (t₀ : ℝ) (y : E) :
    ⟪y - γ t₀, bisNorm t₀⟫ = ⟪y - mVec t₀, bisNorm t₀⟫ := by
  have h : y - γ t₀ = (y - mVec t₀) - (γ t₀ - mVec t₀) := by abel
  rw [h, inner_sub_left, γ_sub_mVec, bisNorm, inner_mkE]
  have h0 : 100 * Real.cos t₀ * -Real.sin t₀ + 100 * Real.sin t₀ * Real.cos t₀ = 0 := by ring
  linarith

private lemma inner_γ_sub_mVec_bisNorm (t₀ t : ℝ) :
    ⟪γ t - mVec t₀, bisNorm t₀⟫ =
      ‖γ t - mVec t₀‖ * Real.sin (polAng (mVec t₀) t - t₀) := by
  have hq : ‖mVec t₀‖ ≤ 10 := le_trans (norm_mVec_le t₀) (by norm_num)
  have hcs := cos_sin_polAng hq t
  have hnt : ‖γ t - mVec t₀‖ ≠ 0 := (norm_γ_sub_pos hq t).ne'
  have h0 : (γ t - mVec t₀) 0 = ‖γ t - mVec t₀‖ * Real.cos (polAng (mVec t₀) t) := by
    rw [hcs.1]; field_simp
  have h1 : (γ t - mVec t₀) 1 = ‖γ t - mVec t₀‖ * Real.sin (polAng (mVec t₀) t) := by
    rw [hcs.2]; field_simp
  unfold bisNorm
  rw [inner_eq, mkE_zero, mkE_one, h0, h1, Real.sin_sub]
  ring

private lemma inner_γ_pos_of_Ioo {t₀ t : ℝ} (ht : t ∈ Set.Ioo t₀ (t₀ + Real.pi)) :
    0 < ⟪γ t - γ t₀, bisNorm t₀⟫ := by
  have hq : ‖mVec t₀‖ ≤ 10 := le_trans (norm_mVec_le t₀) (by norm_num)
  rw [inner_sub_γ_eq_sub_mVec, inner_γ_sub_mVec_bisNorm]
  have h1 : t₀ < polAng (mVec t₀) t := by
    conv_lhs => rw [← polAng_mVec_self t₀]
    exact polAng_strictMono hq ht.1
  have h2 : polAng (mVec t₀) t < t₀ + Real.pi := by
    conv_rhs => rw [← polAng_mVec_add_pi t₀]
    exact polAng_strictMono hq ht.2
  exact mul_pos (norm_γ_sub_pos hq t) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private lemma inner_γ_neg_of_Ioo {t₀ t : ℝ} (ht : t ∈ Set.Ioo (t₀ + Real.pi) (t₀ + 2 * Real.pi)) :
    ⟪γ t - γ t₀, bisNorm t₀⟫ < 0 := by
  have hq : ‖mVec t₀‖ ≤ 10 := le_trans (norm_mVec_le t₀) (by norm_num)
  rw [inner_sub_γ_eq_sub_mVec, inner_γ_sub_mVec_bisNorm]
  have h1 : t₀ + Real.pi < polAng (mVec t₀) t := by
    conv_lhs => rw [← polAng_mVec_add_pi t₀]
    exact polAng_strictMono hq ht.1
  have h2 : polAng (mVec t₀) t < t₀ + 2 * Real.pi := by
    have : polAng (mVec t₀) (t₀ + 2 * Real.pi) = t₀ + 2 * Real.pi := by
      rw [polAng_add_two_pi, polAng_mVec_self]
    rw [← this]; exact polAng_strictMono hq ht.2
  have hsin : Real.sin (polAng (mVec t₀) t - t₀) < 0 := by
    rw [show polAng (mVec t₀) t - t₀ = (polAng (mVec t₀) t - t₀ - Real.pi) + Real.pi by ring,
      Real.sin_add_pi]
    linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < polAng (mVec t₀) t - t₀ - Real.pi)
      (by linarith)]
  have hpos := norm_γ_sub_pos hq t
  nlinarith

private lemma γ_injOn_Ico (t₀ : ℝ) : Set.InjOn γ (Set.Ico t₀ (t₀ + 2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hq : ‖mVec t₀‖ ≤ 10 := le_trans (norm_mVec_le t₀) (by norm_num)
  have hp_ne : γ t₁ ≠ mVec t₀ := by
    intro h; have := norm_γ_sub_pos hq t₁; rw [h, sub_self, norm_zero] at this; exact lt_irrefl _ this
  rcases exists_unique_ray hq t₀ hp_ne with ⟨t, _, huniq⟩
  have h1 : t₁ = t := huniq t₁ ⟨ht₁, 1, zero_lt_one, by simp⟩
  have h2 : t₂ = t := huniq t₂ ⟨ht₂, 1, zero_lt_one, by rw [← heq]; simp⟩
  exact h1.trans h2.symm

private lemma interior_halfPlane (x n : E) (hn : n ≠ 0) :
    interior (OMA.S_mo_473352.halfPlane x n) = {y : E | 0 < ⟪y - x, n⟫} := by
  ext y
  constructor
  · intro hy
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    rcases hy with ⟨ε, hε, hball⟩
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    let z := y - (ε / (2 * ‖n‖)) • n
    have hz : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z - y = (-(ε / (2 * ‖n‖))) • n := by dsimp only [z]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp
      linarith
    have hmem : 0 ≤ ⟪z - x, n⟫ := hball hz
    have hsub : z - x = (y - x) - (ε / (2 * ‖n‖)) • n := by dsimp only [z]; abel
    rw [hsub, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at hmem
    simp only [conj_trivial] at hmem
    have hpos : 0 < ε / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
    show 0 < ⟪y - x, n⟫
    linarith
  · intro hy
    have hopen : IsOpen {z : E | 0 < ⟪z - x, n⟫} :=
      isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
    exact interior_mono (fun z (hz : 0 < ⟪z - x, n⟫) => hz.le) (hopen.interior_eq ▸ hy)

private lemma frontier_K_inter_halfPlane_pos (t₀ : ℝ) :
    frontier (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (bisNorm t₀)) =
      (γ '' Set.Ioo t₀ (t₀ + Real.pi)) ∪ (K ∩ {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0}) := by
  have hH_cl : IsClosed (OMA.S_mo_473352.halfPlane (γ t₀) (bisNorm t₀)) :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  rw [(K_isClosed.inter hH_cl).frontier_eq, interior_inter,
    interior_halfPlane (γ t₀) (bisNorm t₀) (bisNorm_ne_zero t₀)]
  ext y
  constructor
  · rintro ⟨⟨hyK, hyH⟩, hnot⟩
    have hyH' : 0 ≤ ⟪y - γ t₀, bisNorm t₀⟫ := hyH
    rcases eq_or_lt_of_le hyH' with heq | hpos
    · exact Or.inr ⟨hyK, heq.symm⟩
    · left
      have hy_not_int : y ∉ interior K := fun hi => hnot ⟨hi, hpos⟩
      have hy_fr : y ∈ frontier K := K_isClosed.frontier_eq.symm ▸ ⟨hyK, hy_not_int⟩
      rw [frontier_K_eq_range] at hy_fr
      rcases hy_fr with ⟨s, rfl⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := ⌊(s - t₀) / (2 * Real.pi)⌋
      let t : ℝ := s - k * (2 * Real.pi)
      have ht_eq : γ t = γ s := by
        have : s = t + k * (2 * Real.pi) := by dsimp only [t]; ring
        conv_rhs => rw [this]
        exact (γ_add_int_two_pi t k).symm
      have ht_ge : t₀ ≤ t := by
        have h := (le_div_iff₀ h2pi).mp (Int.floor_le ((s - t₀) / (2 * Real.pi)))
        dsimp only [t, k]; linarith
      have ht_lt : t < t₀ + 2 * Real.pi := by
        have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s - t₀) / (2 * Real.pi)))
        dsimp only [t, k]; linarith
      rw [← ht_eq] at hpos ⊢
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · rcases eq_or_lt_of_le ht_ge with hteq | hgt
        · rw [← hteq] at hpos; simp at hpos
        · exact hgt
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with hteq | hgt
        · rw [← hteq, inner_sub_γ_eq_sub_mVec, inner_γ_sub_mVec_bisNorm, polAng_mVec_add_pi] at hpos
          simp [Real.sin_pi] at hpos
        · exact not_lt_of_gt hpos (inner_γ_neg_of_Ioo ⟨hgt, ht_lt⟩)
  · rintro (⟨t, ht, rfl⟩ | ⟨hyK, hy0⟩)
    · have hpos := inner_γ_pos_of_Ioo ht
      refine ⟨⟨γ_mem_K t, hpos.le⟩, fun h => ?_⟩
      exact (K_isClosed.frontier_eq ▸ γ_mem_frontier_K t).2 h.1
    · have hy0' : ⟪y - γ t₀, bisNorm t₀⟫ = 0 := hy0
      refine ⟨⟨hyK, hy0'.ge⟩, fun h => ?_⟩
      have : 0 < ⟪y - γ t₀, bisNorm t₀⟫ := h.2
      linarith

private lemma frontier_K_inter_halfPlane_neg (t₀ : ℝ) :
    frontier (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (-bisNorm t₀)) =
      (γ '' Set.Ioo (t₀ + Real.pi) (t₀ + 2 * Real.pi)) ∪ (K ∩ {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0}) := by
  have hH_cl : IsClosed (OMA.S_mo_473352.halfPlane (γ t₀) (-bisNorm t₀)) :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  rw [(K_isClosed.inter hH_cl).frontier_eq, interior_inter,
    interior_halfPlane (γ t₀) (-bisNorm t₀) (neg_ne_zero.mpr (bisNorm_ne_zero t₀))]
  ext y
  constructor
  · rintro ⟨⟨hyK, hyH⟩, hnot⟩
    have hyH' : ⟪y - γ t₀, bisNorm t₀⟫ ≤ 0 := by
      have : 0 ≤ ⟪y - γ t₀, -bisNorm t₀⟫ := hyH
      rw [inner_neg_right] at this; linarith
    rcases eq_or_lt_of_le hyH' with heq | hneg
    · exact Or.inr ⟨hyK, heq⟩
    · left
      have hpos_neg : 0 < ⟪y - γ t₀, -bisNorm t₀⟫ := by rw [inner_neg_right]; linarith
      have hy_not_int : y ∉ interior K := fun hi => hnot ⟨hi, hpos_neg⟩
      have hy_fr : y ∈ frontier K := K_isClosed.frontier_eq.symm ▸ ⟨hyK, hy_not_int⟩
      rw [frontier_K_eq_range] at hy_fr
      rcases hy_fr with ⟨s, rfl⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := ⌊(s - t₀) / (2 * Real.pi)⌋
      let t : ℝ := s - k * (2 * Real.pi)
      have ht_eq : γ t = γ s := by
        have : s = t + k * (2 * Real.pi) := by dsimp only [t]; ring
        conv_rhs => rw [this]
        exact (γ_add_int_two_pi t k).symm
      have ht_ge : t₀ ≤ t := by
        have h := (le_div_iff₀ h2pi).mp (Int.floor_le ((s - t₀) / (2 * Real.pi)))
        dsimp only [t, k]; linarith
      have ht_lt : t < t₀ + 2 * Real.pi := by
        have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s - t₀) / (2 * Real.pi)))
        dsimp only [t, k]; linarith
      rw [← ht_eq] at hneg ⊢
      refine ⟨t, ⟨?_, ht_lt⟩, rfl⟩
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with hteq | hlt
      · rw [hteq, inner_sub_γ_eq_sub_mVec, inner_γ_sub_mVec_bisNorm, polAng_mVec_add_pi] at hneg
        simp [Real.sin_pi] at hneg
      · rcases eq_or_lt_of_le ht_ge with hteq | hgt
        · rw [← hteq] at hneg; simp at hneg
        · exact not_lt_of_gt hneg (inner_γ_pos_of_Ioo ⟨hgt, hlt⟩)
  · rintro (⟨t, ht, rfl⟩ | ⟨hyK, hy0⟩)
    · have hneg := inner_γ_neg_of_Ioo ht
      refine ⟨⟨γ_mem_K t, by show 0 ≤ ⟪γ t - γ t₀, -bisNorm t₀⟫; rw [inner_neg_right]; linarith⟩,
        fun h => ?_⟩
      exact (K_isClosed.frontier_eq ▸ γ_mem_frontier_K t).2 h.1
    · have hy0' : ⟪y - γ t₀, bisNorm t₀⟫ = 0 := hy0
      refine ⟨⟨hyK, by show 0 ≤ ⟪y - γ t₀, -bisNorm t₀⟫; rw [inner_neg_right]; linarith⟩,
        fun h => ?_⟩
      have : 0 < ⟪y - γ t₀, -bisNorm t₀⟫ := h.2
      rw [inner_neg_right] at this; linarith

/-! ### Section 4: Exact 1D Hausdorff perimeter equality via Lipschitz clamping and projections -/

private lemma measurableSet_γ_image_Ioo (a b : ℝ) : MeasurableSet (γ '' Set.Ioo a b) := by
  have hEq : Set.Ioo a b = ⋃ n : ℕ, Set.Icc (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨ha, hb⟩
      have hpos : 0 < min (x - a) (b - x) := lt_min (by linarith) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / min (x - a) (b - x))
      refine ⟨n, ?_, ?_⟩
      · have h1 : 1 / ((n : ℝ) + 1) < min (x - a) (b - x) := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hpos).mp hn
          nlinarith
        linarith [min_le_left (x - a) (b - x)]
      · have h1 : 1 / ((n : ℝ) + 1) < min (x - a) (b - x) := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hpos).mp hn
          nlinarith
        linarith [min_le_right (x - a) (b - x)]
    · rintro ⟨n, h1, h2⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  rw [hEq, Set.image_iUnion]
  exact MeasurableSet.iUnion fun n => (isCompact_Icc.image continuous_γ).isClosed.measurableSet

private lemma norm_γ_sub_le_of_bound {a b M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ s ∈ Set.uIcc a b, ‖dγ s‖ ≤ M) :
    ‖γ b - γ a‖ ≤ M * |b - a| := by
  have hftc : ∫ s in a..b, dγ s = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_γ s)
      (continuous_dγ.intervalIntegrable a b)
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
    hbd s (Set.uIoc_subset_uIcc hs)

private lemma hausdorffMeasure_γ_Ioo_eq {a b : ℝ} (hab : a < b) (hspan : b - a ≤ Real.pi) :
    μH[1] (γ '' Set.Ioo a b) = ENNReal.ofReal (∫ t in a..b, ‖dγ t‖) := by
  set L : ℝ := ∫ t in a..b, ‖dγ t‖
  have hcont_norm : Continuous (fun t => ‖dγ t‖) := continuous_dγ.norm
  have hL_nonneg : 0 ≤ L :=
    intervalIntegral.integral_nonneg hab.le fun t _ => norm_nonneg _
  have hba_ne : b - a ≠ 0 := by linarith
  have hupper : μH[1] (γ '' Set.Ioo a b) ≤ ENNReal.ofReal L := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    set ε : ℝ := (δ : ℝ) / (2 * (b - a))
    have hε : 0 < ε := div_pos (NNReal.coe_pos.mpr hδ) (by linarith)
    have huc : UniformContinuousOn dγ (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous continuous_dγ.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rcases huc ε hε with ⟨η, hη, hη_spec⟩
    obtain ⟨N, hN1, hN_gt⟩ : ∃ N : ℕ, 1 ≤ N ∧ (b - a) / η < (N : ℝ) := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
      exact ⟨max 1 n, le_max_left _ _, lt_of_lt_of_le hn (by exact_mod_cast le_max_right 1 n)⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_lt : (b - a) / (N : ℝ) < η := by
      rw [div_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ hη).mp hN_gt
      linarith
    let pt : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (N : ℝ))
    have hpt0 : pt 0 = a := by simp [pt]
    have hptN : pt N = b := by dsimp only [pt]; field_simp; ring
    have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = (b - a) / (N : ℝ) := by
      intro k; dsimp only [pt]; push_cast; ring
    have hpt_le : ∀ k : ℕ, pt k ≤ pt (k + 1) := by
      intro k; linarith [hpt_step k, show (0 : ℝ) < (b - a) / (N : ℝ) by positivity]
    have hcov : Set.Ioo a b ⊆ ⋃ k ∈ Finset.range N, Set.Ico (pt k) (pt (k + 1)) := by
      intro x hx
      rw [Set.mem_iUnion₂]
      let k : ℕ := Nat.floor ((x - a) / ((b - a) / (N : ℝ)))
      have hdiv_nn : 0 ≤ (x - a) / ((b - a) / (N : ℝ)) := div_nonneg (by linarith [hx.1]) (by positivity)
      have hdiv_lt : (x - a) / ((b - a) / (N : ℝ)) < (N : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have : (N : ℝ) * ((b - a) / (N : ℝ)) = b - a := by field_simp
        linarith [hx.2]
      have hk_lt : k < N := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
      refine ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
      · have hfl := Nat.floor_le hdiv_nn
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (b - a) / (N : ℝ))).mp hfl
        dsimp only [pt, k]; linarith
      · have hfl := Nat.lt_floor_add_one ((x - a) / ((b - a) / (N : ℝ)))
        have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (b - a) / (N : ℝ))).mp hfl
        dsimp only [pt, k]; push_cast; linarith
    have hper : ∀ k ∈ Finset.range N,
        μH[1] (γ '' Set.Ico (pt k) (pt (k + 1))) ≤
          ENNReal.ofReal ((∫ u in pt k..pt (k + 1), ‖dγ u‖) + 2 * ε * (pt (k + 1) - pt k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hptk_in : pt k ∈ Set.Icc a b := by
        constructor
        · dsimp only [pt]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (by positivity : (0 : ℝ) ≤ (b - a) / (N : ℝ))]
        · dsimp only [pt]
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.le
          have hmul : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hkN (by positivity)
          have hN : (N : ℝ) * ((b - a) / (N : ℝ)) = b - a := by field_simp
          linarith
      have hsub_Icc : Set.Icc (pt k) (pt (k + 1)) ⊆ Set.Icc a b := by
        intro s hs
        constructor
        · linarith [hs.1, hptk_in.1]
        · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
          have h1 : pt (k + 1) ≤ b := by
            dsimp only [pt]
            have hmul : ((k + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hk1 (by positivity)
            have hN : (N : ℝ) * ((b - a) / (N : ℝ)) = b - a := by field_simp
            linarith
          linarith [hs.2]
      have hdγ_near : ∀ s ∈ Set.Icc (pt k) (pt (k + 1)), ‖dγ s - dγ (pt k)‖ ≤ ε := by
        intro s hs
        have hdist : dist s (pt k) < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2, hpt_step k]
        exact (hη_spec s (hsub_Icc hs) (pt k) hptk_in hdist).le
      let clamp : ℝ → ℝ := fun s => max (pt k) (min (pt (k + 1)) s)
      have hclamp_mem : ∀ s, clamp s ∈ Set.Icc (pt k) (pt (k + 1)) := by
        intro s
        exact ⟨le_max_left _ _, max_le (hpt_le k) (min_le_left _ _)⟩
      have hclamp_lip : ∀ u v : ℝ, |clamp u - clamp v| ≤ |u - v| := by
        intro u v
        have h1 : |max (pt k) (min (pt (k + 1)) u) - max (pt k) (min (pt (k + 1)) v)| ≤
            |min (pt (k + 1)) u - min (pt (k + 1)) v| := by
          rw [max_comm (pt k), max_comm (pt k)]
          exact abs_max_sub_max_le_abs _ _ _
        have h2 : |min (pt (k + 1)) u - min (pt (k + 1)) v| ≤ |u - v| := by
          rcases le_total (pt (k + 1)) u with h1' | h1' <;>
            rcases le_total (pt (k + 1)) v with h2' | h2' <;>
            simp only [min_eq_left, min_eq_right, h1', h2'] <;>
            rw [abs_le] <;>
            constructor <;>
            linarith [le_abs_self (u - v), neg_le_abs (u - v)]
        exact le_trans h1 h2
      let M : NNReal := ⟨‖dγ (pt k)‖ + ε, by positivity⟩
      have hlip : LipschitzWith M (γ ∘ clamp) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro u v
        rw [dist_eq_norm, Function.comp_apply, Function.comp_apply]
        have hbd : ∀ s ∈ Set.uIcc (clamp v) (clamp u), ‖dγ s‖ ≤ (M : ℝ) := by
          intro s hs
          have hs_in : s ∈ Set.Icc (pt k) (pt (k + 1)) := by
            have h1 := hclamp_mem v
            have h2 := hclamp_mem u
            rw [Set.mem_uIcc] at hs
            rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨le_trans h1.1 h1', le_trans h2' h2.2⟩
            · exact ⟨le_trans h2.1 h1', le_trans h2' h1.2⟩
          have htri2 := norm_add_le (dγ s - dγ (pt k)) (dγ (pt k))
          have heq : (dγ s - dγ (pt k)) + dγ (pt k) = dγ s := by abel
          rw [heq] at htri2
          have := hdγ_near s hs_in
          change ‖dγ s‖ ≤ ‖dγ (pt k)‖ + ε
          linarith
        calc ‖γ (clamp u) - γ (clamp v)‖
            ≤ (M : ℝ) * |clamp u - clamp v| := norm_γ_sub_le_of_bound M.coe_nonneg hbd
          _ ≤ (M : ℝ) * |u - v| := mul_le_mul_of_nonneg_left (hclamp_lip u v) M.coe_nonneg
          _ = (M : ℝ) * dist u v := by rw [Real.dist_eq]
      have himg : γ '' Set.Ico (pt k) (pt (k + 1)) = (γ ∘ clamp) '' Set.Ico (pt k) (pt (k + 1)) := by
        ext y; simp only [Set.mem_image, Function.comp_apply]
        constructor <;> rintro ⟨s, hs, rfl⟩
        · refine ⟨s, hs, ?_⟩
          have hc : clamp s = s := by
            dsimp only [clamp]; rw [min_eq_right hs.2.le, max_eq_right hs.1]
          rw [hc]
        · refine ⟨s, hs, ?_⟩
          have hc : clamp s = s := by
            dsimp only [clamp]; rw [min_eq_right hs.2.le, max_eq_right hs.1]
          rw [hc]
      rw [himg]
      have hle_lip := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one (Set.Ico (pt k) (pt (k + 1)))
      rw [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Ico] at hle_lip
      have hcoe : (M : ENNReal) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      rw [hcoe, ← ENNReal.ofReal_mul M.coe_nonneg] at hle_lip
      refine le_trans hle_lip (ENNReal.ofReal_le_ofReal ?_)
      have hint_ge : (‖dγ (pt k)‖ - ε) * (pt (k + 1) - pt k) ≤ ∫ u in pt k..pt (k + 1), ‖dγ u‖ := by
        have hconst : (‖dγ (pt k)‖ - ε) * (pt (k + 1) - pt k) =
            ∫ _u in pt k..pt (k + 1), (‖dγ (pt k)‖ - ε) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        refine intervalIntegral.integral_mono_on (hpt_le k) intervalIntegrable_const
          (hcont_norm.intervalIntegrable _ _) fun u hu => ?_
        have h1 : ‖dγ (pt k)‖ ≤ ‖dγ u‖ + ‖dγ u - dγ (pt k)‖ := by
          have : dγ (pt k) = dγ u - (dγ u - dγ (pt k)) := by abel
          calc ‖dγ (pt k)‖ = ‖dγ u - (dγ u - dγ (pt k))‖ := by rw [← this]
            _ ≤ ‖dγ u‖ + ‖dγ u - dγ (pt k)‖ := norm_sub_le _ _
        linarith [hdγ_near u hu]
      change (‖dγ (pt k)‖ + ε) * (pt (k + 1) - pt k) ≤ _
      linarith
    have hsum_int : ∑ k ∈ Finset.range N, ((∫ u in pt k..pt (k + 1), ‖dγ u‖) + 2 * ε * (pt (k + 1) - pt k)) =
        L + (δ : ℝ) := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ k ∈ Finset.range N, ∫ u in pt k..pt (k + 1), ‖dγ u‖ = L := by
        rw [intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ => hcont_norm.intervalIntegrable _ _), hpt0, hptN]
      have h2 : ∑ k ∈ Finset.range N, 2 * ε * (pt (k + 1) - pt k) = (δ : ℝ) := by
        have hstep : ∀ k ∈ Finset.range N, 2 * ε * (pt (k + 1) - pt k) = (δ : ℝ) / (N : ℝ) := by
          intro k _
          rw [hpt_step k]; dsimp only [ε]; field_simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      linarith
    calc μH[1] (γ '' Set.Ioo a b)
        ≤ μH[1] (⋃ k ∈ Finset.range N, γ '' Set.Ico (pt k) (pt (k + 1))) := by
          apply measure_mono
          calc γ '' Set.Ioo a b ⊆ γ '' (⋃ k ∈ Finset.range N, Set.Ico (pt k) (pt (k + 1))) :=
                Set.image_mono hcov
            _ = ⋃ k ∈ Finset.range N, γ '' Set.Ico (pt k) (pt (k + 1)) := by
                simp [Set.image_iUnion]
      _ ≤ ∑ k ∈ Finset.range N, μH[1] (γ '' Set.Ico (pt k) (pt (k + 1))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range N,
            ENNReal.ofReal ((∫ u in pt k..pt (k + 1), ‖dγ u‖) + 2 * ε * (pt (k + 1) - pt k)) :=
          Finset.sum_le_sum hper
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N,
            ((∫ u in pt k..pt (k + 1), ‖dγ u‖) + 2 * ε * (pt (k + 1) - pt k))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          have h1 : 0 ≤ ∫ u in pt k..pt (k + 1), ‖dγ u‖ :=
            intervalIntegral.integral_nonneg (hpt_le k) fun _ _ => norm_nonneg _
          have h2 : 0 ≤ 2 * ε * (pt (k + 1) - pt k) := mul_nonneg (by positivity) (by linarith [hpt_le k])
          linarith
      _ = ENNReal.ofReal (L + (δ : ℝ)) := by rw [hsum_int]
      _ = ENNReal.ofReal L + (δ : ENNReal) := by
          rw [ENNReal.ofReal_add hL_nonneg δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hlower : ENNReal.ofReal L ≤ μH[1] (γ '' Set.Ioo a b) := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    set ε : ℝ := min 1 ((δ : ℝ) / (2 * (b - a)))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos (NNReal.coe_pos.mpr hδ) (by linarith))
    have huc : UniformContinuousOn dγ (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous continuous_dγ.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rcases huc ε hε with ⟨η, hη, hη_spec⟩
    obtain ⟨N, hN1, hN_gt⟩ : ∃ N : ℕ, 1 ≤ N ∧ (b - a) / η < (N : ℝ) := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
      exact ⟨max 1 n, le_max_left _ _, lt_of_lt_of_le hn (by exact_mod_cast le_max_right 1 n)⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_lt : (b - a) / (N : ℝ) < η := by
      rw [div_lt_iff₀ hN_pos]
      have := (div_lt_iff₀ hη).mp hN_gt
      linarith
    let pt : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (N : ℝ))
    have hpt0 : pt 0 = a := by simp [pt]
    have hptN : pt N = b := by dsimp only [pt]; field_simp; ring
    have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = (b - a) / (N : ℝ) := by
      intro k; dsimp only [pt]; push_cast; ring
    have hpt_lt : ∀ k : ℕ, pt k < pt (k + 1) := by
      intro k; linarith [hpt_step k, show (0 : ℝ) < (b - a) / (N : ℝ) by positivity]
    have hpt_mono : StrictMono pt := strictMono_nat_of_lt_succ hpt_lt
    have hper : ∀ k ∈ Finset.range N,
        ENNReal.ofReal ((∫ u in pt k..pt (k + 1), ‖dγ u‖) - 2 * ε * (pt (k + 1) - pt k)) ≤
          μH[1] (γ '' Set.Ioo (pt k) (pt (k + 1))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hptk_in : pt k ∈ Set.Icc a b := by
        constructor
        · dsimp only [pt]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (by positivity : (0 : ℝ) ≤ (b - a) / (N : ℝ))]
        · exact hptN ▸ (hpt_mono.monotone hk.le)
      have hsub_Icc : Set.Icc (pt k) (pt (k + 1)) ⊆ Set.Icc a b := by
        intro s hs
        exact ⟨le_trans hptk_in.1 hs.1, le_trans hs.2 (hptN ▸ hpt_mono.monotone (by omega))⟩
      have hdγ_near : ∀ s ∈ Set.Icc (pt k) (pt (k + 1)), ‖dγ s - dγ (pt k)‖ ≤ ε := by
        intro s hs
        have hdist : dist s (pt k) < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2, hpt_step k]
        exact (hη_spec s (hsub_Icc hs) (pt k) hptk_in hdist).le
      let w : E := (‖dγ (pt k)‖⁻¹) • dγ (pt k)
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_dγ_pos _)),
          inv_mul_cancel₀ (norm_dγ_pos _).ne']
      let proj : E → ℝ := fun p => ⟪p, w⟫
      have hproj_lip : LipschitzWith 1 proj := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro p q
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        dsimp only [proj]
        rw [← inner_sub_left]
        calc |⟪p - q, w⟫| ≤ ‖p - q‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ = ‖p - q‖ := by rw [hw_norm, mul_one]
      let g : ℝ → ℝ := fun s => proj (γ s)
      have hg_deriv : ∀ s, HasDerivAt g ⟪dγ s, w⟫ s := by
        intro s
        have hL : HasFDerivAt (innerSL ℝ w) (innerSL ℝ w) (γ s) := ContinuousLinearMap.hasFDerivAt _
        have hc := hL.comp_hasDerivAt s (hasDerivAt_γ s)
        have hfun : g = (innerSL ℝ w) ∘ γ := by funext u; simp [g, proj, real_inner_comm]
        rw [hfun]
        simpa [real_inner_comm] using hc
      have hg_cont : Continuous g :=
        continuous_iff_continuousAt.mpr fun s => (hg_deriv s).continuousAt
      have hg_diff : (∫ u in pt k..pt (k + 1), ‖dγ u‖) - 2 * ε * (pt (k + 1) - pt k) ≤
          g (pt (k + 1)) - g (pt k) := by
        have hcont_inn : Continuous (fun s => ⟪dγ s, w⟫) := continuous_dγ.inner continuous_const
        have hftc : ∫ s in pt k..pt (k + 1), ⟪dγ s, w⟫ = g (pt (k + 1)) - g (pt k) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg_deriv s)
            (hcont_inn.intervalIntegrable _ _)
        rw [← hftc]
        have hconst : 2 * ε * (pt (k + 1) - pt k) = ∫ _u in pt k..pt (k + 1), (2 * ε) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hconst, ← intervalIntegral.integral_sub (hcont_norm.intervalIntegrable _ _) intervalIntegrable_const]
        refine intervalIntegral.integral_mono_on (hpt_lt k).le
          ((hcont_norm.intervalIntegrable _ _).sub intervalIntegrable_const)
          (hcont_inn.intervalIntegrable _ _) fun s hs => ?_
        have h1 : ⟪dγ (pt k), w⟫ = ‖dγ (pt k)‖ := by
          dsimp only [w]
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          have hne : ‖dγ (pt k)‖ ≠ 0 := (norm_dγ_pos _).ne'
          field_simp
        have h2 : |⟪dγ s - dγ (pt k), w⟫| ≤ ε := by
          calc |⟪dγ s - dγ (pt k), w⟫| ≤ ‖dγ s - dγ (pt k)‖ * ‖w‖ := abs_real_inner_le_norm _ _
            _ = ‖dγ s - dγ (pt k)‖ := by rw [hw_norm, mul_one]
            _ ≤ ε := hdγ_near s hs
        have h3 : ‖dγ s‖ ≤ ‖dγ (pt k)‖ + ε := by
          have : dγ s = (dγ s - dγ (pt k)) + dγ (pt k) := by abel
          calc ‖dγ s‖ = ‖(dγ s - dγ (pt k)) + dγ (pt k)‖ := by rw [← this]
            _ ≤ ‖dγ s - dγ (pt k)‖ + ‖dγ (pt k)‖ := norm_add_le _ _
            _ ≤ ε + ‖dγ (pt k)‖ := by linarith [hdγ_near s hs]
            _ = ‖dγ (pt k)‖ + ε := by ring
        have hsplit : ⟪dγ s, w⟫ = ⟪dγ (pt k), w⟫ + ⟪dγ s - dγ (pt k), w⟫ := by
          rw [← inner_add_left]; congr 1; abel
        linarith [(abs_le.mp h2).1]
      have hivt : Set.Ioo (g (pt k)) (g (pt (k + 1))) ⊆ proj '' (γ '' Set.Ioo (pt k) (pt (k + 1))) := by
        rw [← Set.image_comp]
        exact intermediate_value_Ioo (hpt_lt k).le hg_cont.continuousOn
      have hlip_le := hproj_lip.hausdorffMeasure_image_le (d := 1) zero_le_one (γ '' Set.Ioo (pt k) (pt (k + 1)))
      simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul, MeasureTheory.hausdorffMeasure_real] at hlip_le
      calc ENNReal.ofReal ((∫ u in pt k..pt (k + 1), ‖dγ u‖) - 2 * ε * (pt (k + 1) - pt k))
          ≤ ENNReal.ofReal (g (pt (k + 1)) - g (pt k)) := ENNReal.ofReal_le_ofReal hg_diff
        _ = volume (Set.Ioo (g (pt k)) (g (pt (k + 1)))) := Real.volume_Ioo.symm
        _ ≤ volume (proj '' (γ '' Set.Ioo (pt k) (pt (k + 1)))) := measure_mono hivt
        _ ≤ μH[1] (γ '' Set.Ioo (pt k) (pt (k + 1))) := hlip_le
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun k => γ '' Set.Ioo (pt k) (pt (k + 1))) := by
      intro k₁ hk₁ k₂ hk₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      have hsub1 : t₁ ∈ Set.Ico a (a + 2 * Real.pi) := by
        have hk1 : k₁ < N := Finset.mem_range.mp hk₁
        have hle_b : pt (k₁ + 1) ≤ b := hptN ▸ hpt_mono.monotone (by omega)
        exact ⟨le_trans (hpt0 ▸ hpt_mono.monotone (Nat.zero_le k₁)) ht₁.1.le,
          by linarith [ht₁.2, hle_b, Real.pi_pos]⟩
      have hsub2 : t₂ ∈ Set.Ico a (a + 2 * Real.pi) := by
        have hk2 : k₂ < N := Finset.mem_range.mp hk₂
        have hle_b : pt (k₂ + 1) ≤ b := hptN ▸ hpt_mono.monotone (by omega)
        exact ⟨le_trans (hpt0 ▸ hpt_mono.monotone (Nat.zero_le k₂)) ht₂.1.le,
          by linarith [ht₂.2, hle_b, Real.pi_pos]⟩
      have ht_eq : t₁ = t₂ := γ_injOn_Ico a hsub1 hsub2 heq.symm
      subst ht_eq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : pt (k₁ + 1) ≤ pt k₂ := hpt_mono.monotone (by omega)
        linarith [ht₁.2, ht₂.1]
      · have : pt (k₂ + 1) ≤ pt k₁ := hpt_mono.monotone (by omega)
        linarith [ht₂.2, ht₁.1]
    have hsub_tot : (⋃ k ∈ Finset.range N, γ '' Set.Ioo (pt k) (pt (k + 1))) ⊆ γ '' Set.Ioo a b := by
      rintro y hy
      rw [Set.mem_iUnion₂] at hy
      rcases hy with ⟨k, hk, t, ht, rfl⟩
      rw [Finset.mem_range] at hk
      exact ⟨t, ⟨lt_of_le_of_lt (hpt0 ▸ hpt_mono.monotone (Nat.zero_le k)) ht.1,
        lt_of_lt_of_le ht.2 (hptN ▸ hpt_mono.monotone (by omega))⟩, rfl⟩
    have hterm_nn : ∀ k ∈ Finset.range N,
        0 ≤ (∫ u in pt k..pt (k + 1), ‖dγ u‖) - 2 * ε * (pt (k + 1) - pt k) := by
      intro k _
      have h1 : 100 * (pt (k + 1) - pt k) ≤ ∫ u in pt k..pt (k + 1), ‖dγ u‖ := by
        have hc : 100 * (pt (k + 1) - pt k) = ∫ _u in pt k..pt (k + 1), (100 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hc]
        exact intervalIntegral.integral_mono_on (hpt_lt k).le intervalIntegrable_const
          (hcont_norm.intervalIntegrable _ _) fun u _ => (norm_dγ_bounds u).1
      have hε1 : ε ≤ 1 := min_le_left _ _
      nlinarith [hpt_lt k]
    have hsum_eq : ∑ k ∈ Finset.range N, ((∫ u in pt k..pt (k + 1), ‖dγ u‖) - 2 * ε * (pt (k + 1) - pt k)) =
        L - 2 * ε * (b - a) := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ k ∈ Finset.range N, ∫ u in pt k..pt (k + 1), ‖dγ u‖ = L := by
        rw [intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ => hcont_norm.intervalIntegrable _ _), hpt0, hptN]
      have h2 : ∑ k ∈ Finset.range N, 2 * ε * (pt (k + 1) - pt k) = 2 * ε * (b - a) := by
        have hstep : ∀ k ∈ Finset.range N, 2 * ε * (pt (k + 1) - pt k) = 2 * ε * (b - a) / (N : ℝ) := by
          intro k _; rw [hpt_step k]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      linarith
    have h2ε_le : 2 * ε * (b - a) ≤ (δ : ℝ) := by
      have h1 : ε ≤ (δ : ℝ) / (2 * (b - a)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (b - a))).mp h1
      linarith
    have hsum_le_μ : ENNReal.ofReal (L - 2 * ε * (b - a)) ≤ μH[1] (γ '' Set.Ioo a b) := by
      calc ENNReal.ofReal (L - 2 * ε * (b - a))
          = ENNReal.ofReal (∑ k ∈ Finset.range N,
              ((∫ u in pt k..pt (k + 1), ‖dγ u‖) - 2 * ε * (pt (k + 1) - pt k))) := by rw [hsum_eq]
        _ = ∑ k ∈ Finset.range N,
              ENNReal.ofReal ((∫ u in pt k..pt (k + 1), ‖dγ u‖) - 2 * ε * (pt (k + 1) - pt k)) :=
            ENNReal.ofReal_sum_of_nonneg hterm_nn
        _ ≤ ∑ k ∈ Finset.range N, μH[1] (γ '' Set.Ioo (pt k) (pt (k + 1))) := Finset.sum_le_sum hper
        _ = μH[1] (⋃ k ∈ Finset.range N, γ '' Set.Ioo (pt k) (pt (k + 1))) :=
            (measure_biUnion_finset hdisj fun k _ => measurableSet_γ_image_Ioo _ _).symm
        _ ≤ μH[1] (γ '' Set.Ioo a b) := measure_mono hsub_tot
    calc ENNReal.ofReal L
        ≤ ENNReal.ofReal ((L - 2 * ε * (b - a)) + (δ : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (L - 2 * ε * (b - a)) + ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (L - 2 * ε * (b - a)) + (δ : ENNReal) := by rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ μH[1] (γ '' Set.Ioo a b) + (δ : ENNReal) := add_le_add hsum_le_μ le_rfl
  exact le_antisymm hupper hlower

private lemma perimeter_bisected (t₀ : ℝ) :
    μH[1] (frontier (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (bisNorm t₀))) =
      μH[1] (frontier (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (-bisNorm t₀))) := by
  rw [frontier_K_inter_halfPlane_pos, frontier_K_inter_halfPlane_neg]
  set S : Set E := K ∩ {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0}
  have hS_meas : MeasurableSet S := by
    apply K_isClosed.measurableSet.inter
    exact (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hdisj1 : Disjoint (γ '' Set.Ioo t₀ (t₀ + Real.pi)) S := by
    rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ ⟨_, hy0⟩
    have h1 := inner_γ_pos_of_Ioo ht
    have h2 : ⟪γ t - γ t₀, bisNorm t₀⟫ = 0 := hy0
    linarith
  have hdisj2 : Disjoint (γ '' Set.Ioo (t₀ + Real.pi) (t₀ + 2 * Real.pi)) S := by
    rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ ⟨_, hy0⟩
    have h1 := inner_γ_neg_of_Ioo ht
    have h2 : ⟪γ t - γ t₀, bisNorm t₀⟫ = 0 := hy0
    linarith
  rw [measure_union hdisj1 hS_meas, measure_union hdisj2 hS_meas]
  congr 1
  rw [hausdorffMeasure_γ_Ioo_eq (by linarith [Real.pi_pos]) (by linarith),
    hausdorffMeasure_γ_Ioo_eq (by linarith [Real.pi_pos]) (by linarith)]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right (f := fun t => ‖dγ t‖) (a := t₀) (b := t₀ + Real.pi) Real.pi
  have hhi : t₀ + Real.pi + Real.pi = t₀ + 2 * Real.pi := by ring
  rw [hhi] at hshift
  rw [← hshift]
  exact intervalIntegral.integral_congr fun t _ => (norm_dγ_add_pi t).symm

/-! ### Section 5: Exact 2D Jacobian volume equality and `OMA.disproof` -/

private noncomputable def coordEquiv : E ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ => ℝ))

private lemma coordEquiv_mp : MeasurePreserving coordEquiv volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma coordEquiv_symm_apply (p : ℝ × ℝ) : coordEquiv.symm p = mkE p.1 p.2 := by
  ext i; fin_cases i <;> simp [coordEquiv, mkE]

private lemma volume_box_eq (x₀ y₀ r : ℝ) (hr : 0 ≤ r) :
    volume {p : E | p 0 ∈ Set.Icc (x₀ - r) (x₀ + r) ∧ p 1 ∈ Set.Icc (y₀ - r) (y₀ + r)} =
      ENNReal.ofReal ((2 * r) * (2 * r)) := by
  have hpre : {p : E | p 0 ∈ Set.Icc (x₀ - r) (x₀ + r) ∧ p 1 ∈ Set.Icc (y₀ - r) (y₀ + r)} =
      coordEquiv ⁻¹' (Set.Icc (x₀ - r) (x₀ + r) ×ˢ Set.Icc (y₀ - r) (y₀ + r)) := by
    ext p; simp [coordEquiv]; tauto
  rw [hpre, coordEquiv_mp.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma volume_γ_range_zero : volume (Set.range γ) = 0 := by
  have hrange : Set.range γ = γ '' Set.Icc 0 (2 * Real.pi) := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := ⌊s / (2 * Real.pi)⌋
      let t : ℝ := s - k * (2 * Real.pi)
      refine ⟨t, ⟨?_, ?_⟩, ?_⟩
      · have h := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
        dsimp only [t, k]; linarith
      · have h := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
        dsimp only [t, k]; linarith
      · have : s = t + k * (2 * Real.pi) := by dsimp only [t]; ring
        conv_rhs => rw [this]
        exact (γ_add_int_two_pi t k).symm
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  rw [hrange]
  apply le_antisymm _ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  rw [zero_add]
  set C : ℝ := 4 * (101 * (2 * Real.pi)) ^ 2
  obtain ⟨N, hN1, hN_gt⟩ : ∃ N : ℕ, 1 ≤ N ∧ C / (δ : ℝ) < (N : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (C / (δ : ℝ))
    exact ⟨max 1 n, le_max_left _ _, lt_of_lt_of_le hn (by exact_mod_cast le_max_right 1 n)⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let pt : ℕ → ℝ := fun k => (k : ℝ) * (2 * Real.pi / (N : ℝ))
  let r : ℝ := 101 * (2 * Real.pi / (N : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  have hcov : γ '' Set.Icc 0 (2 * Real.pi) ⊆
      ⋃ k ∈ Finset.range N,
        {p : E | p 0 ∈ Set.Icc (γ (pt k) 0 - r) (γ (pt k) 0 + r) ∧
                 p 1 ∈ Set.Icc (γ (pt k) 1 - r) (γ (pt k) 1 + r)} := by
    rintro y ⟨t, ht, rfl⟩
    rw [Set.mem_iUnion₂]
    by_cases htop : t = 2 * Real.pi
    · subst htop
      refine ⟨N - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hdist : ‖γ (2 * Real.pi) - γ (pt (N - 1))‖ ≤ r := by
        have hbd := norm_γ_sub_le_of_bound (a := pt (N - 1)) (b := 2 * Real.pi) (M := 101)
          (by norm_num) (fun s _ => (norm_dγ_bounds s).2)
        have heq : 2 * Real.pi - pt (N - 1) = 2 * Real.pi / (N : ℝ) := by
          dsimp only [pt]
          have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub hN1, Nat.cast_one]
          rw [this]; field_simp; ring
        rw [heq, abs_of_pos (by positivity)] at hbd
        exact hbd
      have h0 : |γ (2 * Real.pi) 0 - γ (pt (N - 1)) 0| ≤ r := by
        have hsq : (γ (2 * Real.pi) 0 - γ (pt (N - 1)) 0) ^ 2 ≤ ‖γ (2 * Real.pi) - γ (pt (N - 1))‖ ^ 2 := by
          rw [norm_sq_eq]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (γ (2 * Real.pi) 1 - γ (pt (N - 1)) 1)]
        have h1 : |γ (2 * Real.pi) 0 - γ (pt (N - 1)) 0| ≤ ‖γ (2 * Real.pi) - γ (pt (N - 1))‖ := by
          nlinarith [abs_nonneg (γ (2 * Real.pi) 0 - γ (pt (N - 1)) 0), norm_nonneg (γ (2 * Real.pi) - γ (pt (N - 1))),
            sq_abs (γ (2 * Real.pi) 0 - γ (pt (N - 1)) 0)]
        linarith
      have h1 : |γ (2 * Real.pi) 1 - γ (pt (N - 1)) 1| ≤ r := by
        have hsq : (γ (2 * Real.pi) 1 - γ (pt (N - 1)) 1) ^ 2 ≤ ‖γ (2 * Real.pi) - γ (pt (N - 1))‖ ^ 2 := by
          rw [norm_sq_eq]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (γ (2 * Real.pi) 0 - γ (pt (N - 1)) 0)]
        have h1' : |γ (2 * Real.pi) 1 - γ (pt (N - 1)) 1| ≤ ‖γ (2 * Real.pi) - γ (pt (N - 1))‖ := by
          nlinarith [abs_nonneg (γ (2 * Real.pi) 1 - γ (pt (N - 1)) 1), norm_nonneg (γ (2 * Real.pi) - γ (pt (N - 1))),
            sq_abs (γ (2 * Real.pi) 1 - γ (pt (N - 1)) 1)]
        linarith
      exact ⟨⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩,
             ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩⟩
    · have ht_lt : t < 2 * Real.pi := lt_of_le_of_ne ht.2 htop
      let k : ℕ := Nat.floor (t / (2 * Real.pi / (N : ℝ)))
      have hdiv_nn : 0 ≤ t / (2 * Real.pi / (N : ℝ)) := div_nonneg ht.1 (by positivity)
      have hdiv_lt : t / (2 * Real.pi / (N : ℝ)) < (N : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have : (N : ℝ) * (2 * Real.pi / (N : ℝ)) = 2 * Real.pi := by field_simp
        linarith
      have hk_lt : k < N := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
      refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
      have htk_le : pt k ≤ t := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi / (N : ℝ))).mp (Nat.floor_le hdiv_nn)
        dsimp only [pt, k]; linarith
      have ht_le_next : t - pt k ≤ 2 * Real.pi / (N : ℝ) := by
        have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi / (N : ℝ))).mp
          (Nat.lt_floor_add_one (t / (2 * Real.pi / (N : ℝ))))
        dsimp only [pt, k]; linarith
      have hdist : ‖γ t - γ (pt k)‖ ≤ r := by
        have hbd := norm_γ_sub_le_of_bound (a := pt k) (b := t) (M := 101)
          (by norm_num) (fun s _ => (norm_dγ_bounds s).2)
        rw [abs_of_nonneg (by linarith)] at hbd
        dsimp only [r]; linarith
      have h0 : |γ t 0 - γ (pt k) 0| ≤ r := by
        have hsq : (γ t 0 - γ (pt k) 0) ^ 2 ≤ ‖γ t - γ (pt k)‖ ^ 2 := by
          rw [norm_sq_eq]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (γ t 1 - γ (pt k) 1)]
        have h1 : |γ t 0 - γ (pt k) 0| ≤ ‖γ t - γ (pt k)‖ := by
          nlinarith [abs_nonneg (γ t 0 - γ (pt k) 0), norm_nonneg (γ t - γ (pt k)), sq_abs (γ t 0 - γ (pt k) 0)]
        linarith
      have h1 : |γ t 1 - γ (pt k) 1| ≤ r := by
        have hsq : (γ t 1 - γ (pt k) 1) ^ 2 ≤ ‖γ t - γ (pt k)‖ ^ 2 := by
          rw [norm_sq_eq]; simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (γ t 0 - γ (pt k) 0)]
        have h1' : |γ t 1 - γ (pt k) 1| ≤ ‖γ t - γ (pt k)‖ := by
          nlinarith [abs_nonneg (γ t 1 - γ (pt k) 1), norm_nonneg (γ t - γ (pt k)), sq_abs (γ t 1 - γ (pt k) 1)]
        linarith
      exact ⟨⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩,
             ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩⟩
  calc volume (γ '' Set.Icc 0 (2 * Real.pi))
      ≤ volume (⋃ k ∈ Finset.range N,
          {p : E | p 0 ∈ Set.Icc (γ (pt k) 0 - r) (γ (pt k) 0 + r) ∧
                   p 1 ∈ Set.Icc (γ (pt k) 1 - r) (γ (pt k) 1 + r)}) := measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range N,
          volume {p : E | p 0 ∈ Set.Icc (γ (pt k) 0 - r) (γ (pt k) 0 + r) ∧
                          p 1 ∈ Set.Icc (γ (pt k) 1 - r) (γ (pt k) 1 + r)} :=
        measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.range N, ENNReal.ofReal ((2 * r) * (2 * r)) := by
        apply Finset.sum_congr rfl; intro k _; exact volume_box_eq _ _ r hr_nn
    _ = (N : ENNReal) * ENNReal.ofReal ((2 * r) * (2 * r)) := by simp
    _ = ENNReal.ofReal ((N : ℝ) * ((2 * r) * (2 * r))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ = ENNReal.ofReal (C / (N : ℝ)) := by
        congr 1; dsimp only [C, r]; field_simp; ring
    _ ≤ ENNReal.ofReal (δ : ℝ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hN_pos]
        have := (div_lt_iff₀ (NNReal.coe_pos.mpr hδ)).mp hN_gt
        linarith
    _ = (δ : ENNReal) := ENNReal.ofReal_coe_nnreal

private lemma volume_line_zero (t₀ : ℝ) :
    volume {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0} = 0 := by
  let W : Submodule ℝ E := LinearMap.ker (innerSL ℝ (bisNorm t₀)).toLinearMap
  have hW_ne : W ≠ ⊤ := by
    intro htop
    have hmem : bisNorm t₀ ∈ W := htop ▸ Submodule.mem_top
    have h0 : ⟪bisNorm t₀, bisNorm t₀⟫ = 0 := hmem
    rw [real_inner_self_eq_norm_sq] at h0
    have hpos : 0 < ‖bisNorm t₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (bisNorm_ne_zero t₀))
    linarith
  have hW_zero : volume (W : Set E) = 0 := Measure.addHaar_submodule volume W hW_ne
  have hpre : {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0} = (fun y => y + (-γ t₀)) ⁻¹' (W : Set E) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, W, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm]
    rw [show y + -γ t₀ = y - γ t₀ by abel]
  rw [hpre, MeasureTheory.measure_preimage_add_right, hW_zero]

/-- Ray map `Φ t₀ (r, t) = mVec t₀ + r • (γ t - mVec t₀)` for 2D Jacobian change of variables. -/
private noncomputable def rayMap (t₀ : ℝ) (q : E) : E :=
  mVec t₀ + (q 0) • (γ (q 1) - mVec t₀)

private noncomputable def rayFDeriv (t₀ : ℝ) (q : E) : E →L[ℝ] E :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (γ (q 1) - mVec t₀) +
  (q 0) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (dγ (q 1)))

private lemma hasFDerivAt_rayMap (t₀ : ℝ) (q : E) :
    HasFDerivAt (rayMap t₀) (rayFDeriv t₀ q) q := by
  let e0 : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e1 : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt e0 e0 q := e0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : E => γ (e1 x) - mVec t₀)
      (e1.smulRight (dγ (q 1))) q := by
    have hγ := (hasDerivAt_γ (q 1)).hasFDerivAt.comp q e1.hasFDerivAt
    have hsub := hγ.sub (hasFDerivAt_const (mVec t₀) q)
    refine hsub.congr_fderiv ?_
    ext v; simp [e1, ContinuousLinearMap.smulRight_apply]
  have hsmul := h0.smul h1
  have hadd := (hasFDerivAt_const (mVec t₀) q).add hsmul
  refine hadd.congr_fderiv ?_
  ext v
  simp [rayFDeriv, e0, e1, ContinuousLinearMap.smulRight_apply]
  abel

private lemma det_rayFDeriv (t₀ : ℝ) (q : E) :
    (rayFDeriv t₀ q).det = q 0 * ⟪γ (q 1) - mVec t₀, outN (q 1)⟫ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : (rayFDeriv t₀ q).det = (LinearMap.toMatrix b b (rayFDeriv t₀ q).toLinearMap).det :=
    (LinearMap.det_toMatrix b (rayFDeriv t₀ q).toLinearMap).symm
  rw [hdet, Matrix.det_fin_two]
  have hb0 : b 0 = mkE 1 0 := by ext i; fin_cases i <;> simp [b, mkE]
  have hb1 : b 1 = mkE 0 1 := by ext i; fin_cases i <;> simp [b, mkE]
  have hM : ∀ i j : Fin 2, (LinearMap.toMatrix b b (rayFDeriv t₀ q).toLinearMap) i j =
      (rayFDeriv t₀ q (b j)) i := by
    intro i j
    simp [LinearMap.toMatrix_apply, b]
  rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0, hb0, hb1]
  have hv0 : rayFDeriv t₀ q (mkE 1 0) = γ (q 1) - mVec t₀ := by
    simp [rayFDeriv, EuclideanSpace.proj, mkE]
  have hv1 : rayFDeriv t₀ q (mkE 0 1) = (q 0) • dγ (q 1) := by
    simp [rayFDeriv, EuclideanSpace.proj, mkE]
  rw [hv0, hv1]
  simp only [PiLp.smul_apply, smul_eq_mul]
  unfold outN dγ
  rw [inner_eq]
  simp only [mkE_zero, mkE_one]
  ring

private lemma volume_rayMap_image (t₀ a b : ℝ) (hab : a < b) (_hspan : b - a ≤ Real.pi)
    (hsub_Ico : Set.Ioo a b ⊆ Set.Ico t₀ (t₀ + 2 * Real.pi)) :
    volume (rayMap t₀ '' {q : E | q 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ q 1 ∈ Set.Ioo a b}) =
      ENNReal.ofReal ((1 / 2) * ∫ t in a..b, ⟪γ t - mVec t₀, outN t⟫) := by
  set S : Set E := {q : E | q 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ q 1 ∈ Set.Ioo a b}
  have hq_bd : ‖mVec t₀‖ ≤ 10 := le_trans (norm_mVec_le t₀) (by norm_num)
  have hS_pre : S = coordEquiv ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo a b) := by
    ext q; simp [S, coordEquiv]
  have hS_meas : MeasurableSet S := by
    rw [hS_pre]; exact (measurableSet_Ioo.prod measurableSet_Ioo).preimage coordEquiv.measurable
  have hinj : Set.InjOn (rayMap t₀) S := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hp_ne : rayMap t₀ q₁ ≠ mVec t₀ := by
      intro h0
      have h1 : (q₁ 0) • (γ (q₁ 1) - mVec t₀) = 0 := by
        have : rayMap t₀ q₁ - mVec t₀ = (q₁ 0) • (γ (q₁ 1) - mVec t₀) := by unfold rayMap; abel
        rw [← this, h0, sub_self]
      rcases smul_eq_zero.mp h1 with hr0 | hv0
      · linarith [hq₁.1.1]
      · have := norm_γ_sub_pos hq_bd (q₁ 1); rw [hv0, norm_zero] at this; exact lt_irrefl _ this
    rcases exists_unique_ray hq_bd t₀ hp_ne with ⟨t, _, huniq⟩
    have ht1 : q₁ 1 = t := huniq (q₁ 1) ⟨hsub_Ico hq₁.2, q₁ 0, hq₁.1.1, rfl⟩
    have ht2 : q₂ 1 = t := huniq (q₂ 1) ⟨hsub_Ico hq₂.2, q₂ 0, hq₂.1.1, heq⟩
    have h1eq : q₁ 1 = q₂ 1 := ht1.trans ht2.symm
    have h0eq : q₁ 0 = q₂ 0 := by
      unfold rayMap at heq
      rw [h1eq] at heq
      have hsm : (q₁ 0 - q₂ 0) • (γ (q₂ 1) - mVec t₀) = 0 := by
        rw [sub_smul]
        have := congr_arg (fun v => v - mVec t₀) heq
        simp only [add_sub_cancel_left] at this
        rw [this, sub_self]
      rcases smul_eq_zero.mp hsm with hsub0 | hv0
      · linarith
      · exfalso; have := norm_γ_sub_pos hq_bd (q₂ 1); rw [hv0, norm_zero] at this; exact lt_irrefl _ this
    ext i; fin_cases i <;> [exact h0eq; exact h1eq]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) hS_meas (fun q _ => (hasFDerivAt_rayMap t₀ q).hasFDerivWithinAt) hinj (fun _ => 1)
  simp only [mul_one, MeasureTheory.setLIntegral_one] at hjac
  rw [hjac]
  -- Pull back to ℝ × ℝ via coordEquiv.symm
  have hpull : (∫⁻ q in S, ENNReal.ofReal |(rayFDeriv t₀ q).det| ∂volume) =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo a b,
        ENNReal.ofReal |p.1 * ⟪γ p.2 - mVec t₀, outN p.2⟫| ∂(volume.prod volume) := by
    have hmp := coordEquiv_mp.symm
    have h1 := hmp.setLIntegral_comp_preimage_emb coordEquiv.symm.measurableEmbedding
      (fun q => ENNReal.ofReal |(rayFDeriv t₀ q).det|) S
    have hpre2 : coordEquiv.symm ⁻¹' S = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo a b := by
      rw [hS_pre]; ext p; simp
    rw [hpre2] at h1
    rw [← h1, Measure.volume_eq_prod]
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => ?_
    rw [coordEquiv_symm_apply, det_rayFDeriv, mkE_zero, mkE_one]
  rw [hpull]
  have hf_cont : Continuous (fun t => ⟪γ t - mVec t₀, outN t⟫) :=
    (continuous_γ.sub continuous_const).inner (by
      unfold outN
      have h1 : Continuous dgy := by unfold dgy; fun_prop
      have h2 : Continuous (fun s => -dgx s) := by unfold dgx; fun_prop
      have hpi : Continuous (fun s => (![dgy s, -dgx s] : Fin 2 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> [exact h1; exact h2]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi)
  have hmeas_int : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |p.1 * ⟪γ p.2 - mVec t₀, outN p.2⟫|) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_fst.mul (hf_cont.comp continuous_snd)).abs.measurable)
  rw [MeasureTheory.setLIntegral_prod _ hmeas_int.aemeasurable]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ t in Set.Ioo a b, ENNReal.ofReal |r * ⟪γ t - mVec t₀, outN t⟫| ∂volume) =
        ENNReal.ofReal r * ENNReal.ofReal (∫ t in a..b, ⟪γ t - mVec t₀, outN t⟫) := by
    intro r hr
    have hcongr : ∀ t ∈ Set.Ioo a b,
        ENNReal.ofReal |r * ⟪γ t - mVec t₀, outN t⟫| =
          ENNReal.ofReal r * ENNReal.ofReal ⟪γ t - mVec t₀, outN t⟫ := by
      intro t _
      have hpos : 0 ≤ ⟪γ t - mVec t₀, outN t⟫ := by linarith [inner_γ_sub_outN_ge hq_bd t]
      rw [abs_of_nonneg (mul_nonneg hr.1.le hpos), ENNReal.ofReal_mul hr.1.le]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_const_mul _ (show Measurable (fun t => ENNReal.ofReal ⟪γ t - mVec t₀, outN t⟫) from
        ENNReal.measurable_ofReal.comp hf_cont.measurable)]
    congr 1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (ae_of_all _ fun t => show (0 : ℝ) ≤ ⟪γ t - mVec t₀, outN t⟫ by linarith [inner_γ_sub_outN_ge hq_bd t]),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_mul_const _ (show Measurable (fun r : ℝ => ENNReal.ofReal r) from
      ENNReal.measurable_ofReal)]
  have hr_int : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂volume) = ENNReal.ofReal (1 / 2) := by
    have hid_int : IntegrableOn (fun r : ℝ => r) (Set.Ioo (0 : ℝ) 1) volume :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hid_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => show (0 : ℝ) ≤ r from hr.1.le),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hftc : ∫ r in (0 : ℝ)..1, r = (1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
        (continuous_id.intervalIntegrable 0 1)
    rw [hftc]; congr 1; norm_num
  rw [hr_int, ← ENNReal.ofReal_mul (by norm_num)]

private lemma interior_K_inter_pos_eq_rayMap (t₀ : ℝ) :
    interior K ∩ {y : E | 0 < ⟪y - γ t₀, bisNorm t₀⟫} =
      rayMap t₀ '' {q : E | q 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ q 1 ∈ Set.Ioo t₀ (t₀ + Real.pi)} := by
  have hq_bd : ‖mVec t₀‖ ≤ 10 := le_trans (norm_mVec_le t₀) (by norm_num)
  ext y
  constructor
  · rintro ⟨hy_int, hy_pos⟩
    have hy_pos' : 0 < ⟪y - γ t₀, bisNorm t₀⟫ := hy_pos
    have hy_ne : y ≠ mVec t₀ := by
      intro h; subst h; rw [inner_sub_γ_eq_sub_mVec, sub_self, inner_zero_left] at hy_pos'
      exact lt_irrefl _ hy_pos'
    rcases (exists_unique_ray hq_bd t₀ hy_ne).exists with ⟨t, ht_Ico, r, hr_pos, hy_eq⟩
    have hr_lt : r < 1 := by
      have hr_le : r ≤ 1 := (mem_K_of_ray_iff hq_bd hr_pos t).mp (hy_eq ▸ interior_subset hy_int)
      rcases eq_or_lt_of_le hr_le with rfl | hlt
      · exfalso
        have hy_γ : y = γ t := by simpa using hy_eq
        exact (K_isClosed.frontier_eq ▸ γ_mem_frontier_K t).2 (hy_γ ▸ hy_int)
      · exact hlt
    have hinner_t : 0 < ⟪γ t - γ t₀, bisNorm t₀⟫ := by
      rw [inner_sub_γ_eq_sub_mVec] at hy_pos' ⊢
      have : y - mVec t₀ = r • (γ t - mVec t₀) := by rw [hy_eq]; abel
      rw [this, inner_smul_left] at hy_pos'
      simp only [conj_trivial] at hy_pos'
      exact (mul_pos_iff_of_pos_left hr_pos).mp hy_pos'
    have ht_Ioo : t ∈ Set.Ioo t₀ (t₀ + Real.pi) := by
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le ht_Ico.1 with rfl | hgt
        · simp at hinner_t
        · exact hgt
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [inner_sub_γ_eq_sub_mVec, inner_γ_sub_mVec_bisNorm, polAng_mVec_add_pi] at hinner_t
          simp [Real.sin_pi] at hinner_t
        · exact not_lt_of_gt hinner_t (inner_γ_neg_of_Ioo ⟨hgt, ht_Ico.2⟩)
    exact ⟨mkE r t, ⟨by simpa using ⟨hr_pos, hr_lt⟩, by simpa using ht_Ioo⟩,
      by unfold rayMap; rw [mkE_zero, mkE_one, ← hy_eq]⟩
  · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
    refine ⟨ray_mem_interior_K hq_bd hq0.1.le hq0.2 (q 1), ?_⟩
    rw [Set.mem_ofPred_eq, inner_sub_γ_eq_sub_mVec]
    have : rayMap t₀ q - mVec t₀ = (q 0) • (γ (q 1) - mVec t₀) := by unfold rayMap; abel
    rw [this, inner_smul_left]
    simp only [conj_trivial]
    have hpos := inner_γ_pos_of_Ioo hq1
    rw [inner_sub_γ_eq_sub_mVec] at hpos
    exact mul_pos hq0.1 hpos

private lemma interior_K_inter_neg_eq_rayMap (t₀ : ℝ) :
    interior K ∩ {y : E | 0 < ⟪y - γ t₀, -bisNorm t₀⟫} =
      rayMap t₀ '' {q : E | q 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ q 1 ∈ Set.Ioo (t₀ + Real.pi) (t₀ + 2 * Real.pi)} := by
  have hq_bd : ‖mVec t₀‖ ≤ 10 := le_trans (norm_mVec_le t₀) (by norm_num)
  ext y
  constructor
  · rintro ⟨hy_int, hy_pos⟩
    have hy_neg : ⟪y - γ t₀, bisNorm t₀⟫ < 0 := by
      have : 0 < ⟪y - γ t₀, -bisNorm t₀⟫ := hy_pos
      rw [inner_neg_right] at this; linarith
    have hy_ne : y ≠ mVec t₀ := by
      intro h; subst h; rw [inner_sub_γ_eq_sub_mVec, sub_self, inner_zero_left] at hy_neg
      exact lt_irrefl _ hy_neg
    rcases (exists_unique_ray hq_bd t₀ hy_ne).exists with ⟨t, ht_Ico, r, hr_pos, hy_eq⟩
    have hr_lt : r < 1 := by
      have hr_le : r ≤ 1 := (mem_K_of_ray_iff hq_bd hr_pos t).mp (hy_eq ▸ interior_subset hy_int)
      rcases eq_or_lt_of_le hr_le with rfl | hlt
      · exfalso
        have hy_γ : y = γ t := by simpa using hy_eq
        exact (K_isClosed.frontier_eq ▸ γ_mem_frontier_K t).2 (hy_γ ▸ hy_int)
      · exact hlt
    have hinner_t : ⟪γ t - γ t₀, bisNorm t₀⟫ < 0 := by
      rw [inner_sub_γ_eq_sub_mVec] at hy_neg ⊢
      have : y - mVec t₀ = r • (γ t - mVec t₀) := by rw [hy_eq]; abel
      rw [this, inner_smul_left] at hy_neg
      simp only [conj_trivial] at hy_neg
      nlinarith
    have ht_Ioo : t ∈ Set.Ioo (t₀ + Real.pi) (t₀ + 2 * Real.pi) := by
      refine ⟨?_, ht_Ico.2⟩
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [inner_sub_γ_eq_sub_mVec, inner_γ_sub_mVec_bisNorm, polAng_mVec_add_pi] at hinner_t
        simp [Real.sin_pi] at hinner_t
      · rcases eq_or_lt_of_le ht_Ico.1 with rfl | hgt
        · simp at hinner_t
        · exact not_lt_of_gt hinner_t (inner_γ_pos_of_Ioo ⟨hgt, hlt⟩)
    exact ⟨mkE r t, ⟨by simpa using ⟨hr_pos, hr_lt⟩, by simpa using ht_Ioo⟩,
      by unfold rayMap; rw [mkE_zero, mkE_one, ← hy_eq]⟩
  · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
    refine ⟨ray_mem_interior_K hq_bd hq0.1.le hq0.2 (q 1), ?_⟩
    rw [Set.mem_ofPred_eq, inner_neg_right, inner_sub_γ_eq_sub_mVec]
    have : rayMap t₀ q - mVec t₀ = (q 0) • (γ (q 1) - mVec t₀) := by unfold rayMap; abel
    rw [this, inner_smul_left]
    simp only [conj_trivial]
    have hneg := inner_γ_neg_of_Ioo hq1
    rw [inner_sub_γ_eq_sub_mVec] at hneg
    nlinarith [hq0.1]

/-- Exact antiderivative showing the two half-area integrals coincide identically. -/
private lemma area_integrals_equal (t₀ : ℝ) :
    (∫ t in t₀..(t₀ + Real.pi), ⟪γ t - mVec t₀, outN t⟫) =
      ∫ t in (t₀ + Real.pi)..(t₀ + 2 * Real.pi), ⟪γ t - mVec t₀, outN t⟫ := by
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun t => ⟪γ t - mVec t₀, outN t⟫) (a := t₀) (b := t₀ + Real.pi) Real.pi
  have hhi : t₀ + Real.pi + Real.pi = t₀ + 2 * Real.pi := by ring
  rw [hhi] at hshift
  rw [← hshift]
  -- Show ∫ (f(t) - f(t+π)) dt = 0 via explicit antiderivative 200 * G(t)
  let G : ℝ → ℝ := fun t => Real.sin (3 * t) + (-mx t₀ * Real.sin t + my t₀ * Real.cos t)
  have hG_diff : ∀ t : ℝ,
      HasDerivAt (fun s => 200 * G s)
        (⟪γ t - mVec t₀, outN t⟫ - ⟪γ (t + Real.pi) - mVec t₀, outN (t + Real.pi)⟫) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.sin (3 * s)) (Real.cos (3 * t) * (3 * 1)) t :=
      ((hasDerivAt_id t).const_mul 3).sin
    have h2 : HasDerivAt (fun s => -mx t₀ * Real.sin s + my t₀ * Real.cos s)
        (-mx t₀ * Real.cos t + my t₀ * -Real.sin t) t :=
      ((Real.hasDerivAt_sin t).const_mul (-mx t₀)).add ((Real.hasDerivAt_cos t).const_mul (my t₀))
    have hG := (h1.add h2).const_mul 200
    refine hG.congr_deriv ?_
    -- Exact algebraic verification of ⟪γ t - m₀, outN t⟫ - ⟪γ(t+π) - m₀, outN(t+π)⟫
    have hdgx_pi : dgx (t + Real.pi) = -4 * Real.sin (4 * t) - 4 * Real.sin (2 * t) + 100 * Real.sin t := by
      unfold dgx
      rw [show 4 * (t + Real.pi) = (4 * t + 2 * Real.pi) + 2 * Real.pi by ring,
        show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_pi]
      ring
    have hdgy_pi : dgy (t + Real.pi) = 4 * Real.cos (4 * t) - 4 * Real.cos (2 * t) - 100 * Real.cos t := by
      unfold dgy
      rw [show 4 * (t + Real.pi) = (4 * t + 2 * Real.pi) + 2 * Real.pi by ring,
        show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_pi]
      ring
    unfold γ mVec outN
    rw [gx_add_pi, gy_add_pi, mkE_sub, mkE_sub, inner_mkE, inner_mkE, hdgx_pi, hdgy_pi]
    unfold gx gy mx my dgx dgy
    have hcos4 : Real.cos (4 * t) = Real.cos (3 * t + t) := by congr 1; ring
    have hcos2 : Real.cos (2 * t) = Real.cos (3 * t - t) := by congr 1; ring
    have hsin4 : Real.sin (4 * t) = Real.sin (3 * t + t) := by congr 1; ring
    have hsin2 : Real.sin (2 * t) = Real.sin (3 * t - t) := by congr 1; ring
    rw [hcos4, hcos2, hsin4, hsin2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    have hc := Real.sin_sq_add_cos_sq t
    -- Factor out (sin^2 t + cos^2 t) = 1
    have hident :
        (Real.cos (3 * t) * Real.cos t - Real.sin (3 * t) * Real.sin t +
              2 * (Real.cos (3 * t) * Real.cos t + Real.sin (3 * t) * Real.sin t) +
              100 * Real.cos t - (Real.cos (4 * t₀) + 2 * Real.cos (2 * t₀))) *
            (4 * (Real.cos (3 * t) * Real.cos t - Real.sin (3 * t) * Real.sin t) -
                4 * (Real.cos (3 * t) * Real.cos t + Real.sin (3 * t) * Real.sin t) + 100 * Real.cos t) +
          (Real.sin (3 * t) * Real.cos t + Real.cos (3 * t) * Real.sin t -
              2 * (Real.sin (3 * t) * Real.cos t - Real.cos (3 * t) * Real.sin t) +
              100 * Real.sin t - (Real.sin (4 * t₀) - 2 * Real.sin (2 * t₀))) *
            -(-4 * (Real.sin (3 * t) * Real.cos t + Real.cos (3 * t) * Real.sin t) -
                4 * (Real.sin (3 * t) * Real.cos t - Real.cos (3 * t) * Real.sin t) - 100 * Real.sin t) -
        ((Real.cos (3 * t) * Real.cos t - Real.sin (3 * t) * Real.sin t +
              2 * (Real.cos (3 * t) * Real.cos t + Real.sin (3 * t) * Real.sin t) -
              100 * Real.cos t - (Real.cos (4 * t₀) + 2 * Real.cos (2 * t₀))) *
            (4 * (Real.cos (3 * t) * Real.cos t - Real.sin (3 * t) * Real.sin t) -
                4 * (Real.cos (3 * t) * Real.cos t + Real.sin (3 * t) * Real.sin t) - 100 * Real.cos t) +
          (Real.sin (3 * t) * Real.cos t + Real.cos (3 * t) * Real.sin t -
              2 * (Real.sin (3 * t) * Real.cos t - Real.cos (3 * t) * Real.sin t) -
              100 * Real.sin t - (Real.sin (4 * t₀) - 2 * Real.sin (2 * t₀))) *
            -(-4 * (Real.sin (3 * t) * Real.cos t + Real.cos (3 * t) * Real.sin t) -
                4 * (Real.sin (3 * t) * Real.cos t - Real.cos (3 * t) * Real.sin t) + 100 * Real.sin t)) =
        600 * Real.cos (3 * t) * (Real.sin t ^ 2 + Real.cos t ^ 2) -
          200 * (Real.cos (4 * t₀) + 2 * Real.cos (2 * t₀)) * Real.cos t -
          200 * (Real.sin (4 * t₀) - 2 * Real.sin (2 * t₀)) * Real.sin t := by ring
    rw [hident, hc]; ring
  have hG0 : G t₀ = 0 := by
    dsimp only [G]; unfold mx my
    have hcos4 : Real.cos (4 * t₀) = Real.cos (3 * t₀ + t₀) := by congr 1; ring
    have hcos2 : Real.cos (2 * t₀) = Real.cos (3 * t₀ - t₀) := by congr 1; ring
    have hsin4 : Real.sin (4 * t₀) = Real.sin (3 * t₀ + t₀) := by congr 1; ring
    have hsin2 : Real.sin (2 * t₀) = Real.sin (3 * t₀ - t₀) := by congr 1; ring
    rw [hcos4, hcos2, hsin4, hsin2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    have hc := Real.sin_sq_add_cos_sq t₀
    have h1 : Real.sin (3 * t₀) +
        (-(Real.cos (3 * t₀) * Real.cos t₀ - Real.sin (3 * t₀) * Real.sin t₀ +
              2 * (Real.cos (3 * t₀) * Real.cos t₀ + Real.sin (3 * t₀) * Real.sin t₀)) * Real.sin t₀ +
          (Real.sin (3 * t₀) * Real.cos t₀ + Real.cos (3 * t₀) * Real.sin t₀ -
              2 * (Real.sin (3 * t₀) * Real.cos t₀ - Real.cos (3 * t₀) * Real.sin t₀)) * Real.cos t₀) =
        Real.sin (3 * t₀) * (1 - (Real.sin t₀ ^ 2 + Real.cos t₀ ^ 2)) := by ring
    rw [h1, hc]; ring
  have hGpi : G (t₀ + Real.pi) = 0 := by
    have hneg : G (t₀ + Real.pi) = -G t₀ := by
      dsimp only [G]
      rw [show 3 * (t₀ + Real.pi) = (3 * t₀ + Real.pi) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_add_pi, Real.cos_add_pi]
      ring
    rw [hneg, hG0, neg_zero]
  have hf_cont : Continuous (fun t => ⟪γ t - mVec t₀, outN t⟫) :=
    (continuous_γ.sub continuous_const).inner (by
      unfold outN
      have h1 : Continuous dgy := by unfold dgy; fun_prop
      have h2 : Continuous (fun s => -dgx s) := by unfold dgx; fun_prop
      have hpi : Continuous (fun s => (![dgy s, -dgx s] : Fin 2 → ℝ)) :=
        continuous_pi fun i => by fin_cases i <;> [exact h1; exact h2]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi)
  have hf_cont2 : Continuous (fun t => ⟪γ (t + Real.pi) - mVec t₀, outN (t + Real.pi)⟫) :=
    hf_cont.comp (continuous_id.add continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hG_diff t) ((hf_cont.sub hf_cont2).intervalIntegrable t₀ (t₀ + Real.pi))
  rw [hGpi, hG0, mul_zero, sub_self, intervalIntegral.integral_sub
    (hf_cont.intervalIntegrable t₀ (t₀ + Real.pi))
    (hf_cont2.intervalIntegrable t₀ (t₀ + Real.pi))] at hftc
  linarith

private lemma volume_bisected (t₀ : ℝ) :
    volume (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (bisNorm t₀)) =
      volume (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (-bisNorm t₀)) := by
  have hfr_zero : ∀ s : Set E, IsClosed s →
      volume (frontier s) = 0 → volume s = volume (interior s) := by
    intro s hs h0
    have hunion : s = interior s ∪ frontier s := by
      rw [hs.frontier_eq]; exact (Set.union_sdiff_cancel interior_subset).symm
    have hdisj : Disjoint (interior s) (frontier s) := by
      rw [hs.frontier_eq]; exact disjoint_sdiff_self_right
    conv_lhs => rw [hunion]
    rw [measure_union hdisj isClosed_frontier.measurableSet, h0, add_zero]
  have hH1_cl : IsClosed (OMA.S_mo_473352.halfPlane (γ t₀) (bisNorm t₀)) :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hH2_cl : IsClosed (OMA.S_mo_473352.halfPlane (γ t₀) (-bisNorm t₀)) :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hfr1_zero : volume (frontier (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (bisNorm t₀))) = 0 := by
    rw [frontier_K_inter_halfPlane_pos]
    apply le_antisymm _ zero_le
    calc volume ((γ '' Set.Ioo t₀ (t₀ + Real.pi)) ∪ (K ∩ {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0}))
        ≤ volume (Set.range γ ∪ {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0}) :=
          measure_mono (Set.union_subset_union (Set.image_subset_range _ _) Set.inter_subset_right)
      _ ≤ volume (Set.range γ) + volume {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0} := measure_union_le _ _
      _ = 0 := by rw [volume_γ_range_zero, volume_line_zero, add_zero]
  have hfr2_zero : volume (frontier (K ∩ OMA.S_mo_473352.halfPlane (γ t₀) (-bisNorm t₀))) = 0 := by
    rw [frontier_K_inter_halfPlane_neg]
    apply le_antisymm _ zero_le
    calc volume ((γ '' Set.Ioo (t₀ + Real.pi) (t₀ + 2 * Real.pi)) ∪ (K ∩ {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0}))
        ≤ volume (Set.range γ ∪ {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0}) :=
          measure_mono (Set.union_subset_union (Set.image_subset_range _ _) Set.inter_subset_right)
      _ ≤ volume (Set.range γ) + volume {y : E | ⟪y - γ t₀, bisNorm t₀⟫ = 0} := measure_union_le _ _
      _ = 0 := by rw [volume_γ_range_zero, volume_line_zero, add_zero]
  rw [hfr_zero _ (K_isClosed.inter hH1_cl) hfr1_zero,
    hfr_zero _ (K_isClosed.inter hH2_cl) hfr2_zero,
    interior_inter, interior_inter,
    interior_halfPlane (γ t₀) (bisNorm t₀) (bisNorm_ne_zero t₀),
    interior_halfPlane (γ t₀) (-bisNorm t₀) (neg_ne_zero.mpr (bisNorm_ne_zero t₀)),
    interior_K_inter_pos_eq_rayMap, interior_K_inter_neg_eq_rayMap,
    volume_rayMap_image t₀ t₀ (t₀ + Real.pi) (by linarith [Real.pi_pos]) (by linarith)
      (fun t ht => ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩),
    volume_rayMap_image t₀ (t₀ + Real.pi) (t₀ + 2 * Real.pi) (by linarith [Real.pi_pos]) (by linarith)
      (fun t ht => ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩),
    area_integrals_equal t₀]

private lemma K_every_boundary_has_fair_bisector :
    ∀ x ∈ frontier K, ∃ n : E, OMA.S_mo_473352.IsFairBisector K x n := by
  intro x hx
  rw [frontier_K_eq_range] at hx
  rcases hx with ⟨t₀, rfl⟩
  exact ⟨bisNorm t₀, bisNorm_ne_zero t₀, volume_bisected t₀, perimeter_bisected t₀⟩

theorem disproof : ¬ (∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x ∈ frontier K, ∃ n : E, OMA.S_mo_473352.IsFairBisector K x n) →
    OMA.S_mo_473352.IsCentrallySymmetric K) := by
  intro h
  exact K_not_centrallySymmetric
    (h K K_isCompact K_convex K_interior_nonempty K_every_boundary_has_fair_bisector)

end MO473352Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473352.main) :=
  MO473352Disproof.disproof
