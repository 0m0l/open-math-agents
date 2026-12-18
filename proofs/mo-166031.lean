import OMAStatements.S_mo_166031

open OMA.S_mo_166031
open Set Metric Filter
open scoped ContDiff Manifold RealInnerProductSpace Classical Topology Nat

namespace OMA.P_mo_166031

/-! ### Part 1: Curvature calculation on the round 2-sphere -/

lemma part1_curvature :
    ∃ p a b : Ambient 2,
      p ∈ Metric.sphere (0 : Ambient 2) 1 ∧
      inner ℝ p a = 0 ∧ inner ℝ p b = 0 ∧
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ inner ℝ a b = 0 ∧
      inner ℝ (roundCurvatureAt p a b b) a = 1 := by
  let p : Ambient 2 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let a : Ambient 2 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let b : Ambient 2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hp_norm : ‖p‖ = 1 := by simp [p]
  have ha_norm : ‖a‖ = 1 := by simp [a]
  have hb_norm : ‖b‖ = 1 := by simp [b]
  have hpa : inner ℝ p a = 0 := by
    simp [p, a, EuclideanSpace.inner_single_left]
  have hpb : inner ℝ p b = 0 := by
    simp [p, b, EuclideanSpace.inner_single_left]
  have hab : inner ℝ a b = 0 := by
    simp [a, b, EuclideanSpace.inner_single_left]
  have hap : inner ℝ a p = 0 := by rw [real_inner_comm]; exact hpa
  have hbp : inner ℝ b p = 0 := by rw [real_inner_comm]; exact hpb
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp_norm]; norm_num
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha_norm]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb_norm]; norm_num
  have htpa : tangentProjection p a = a := by simp [tangentProjection, hpa]
  have htpb : tangentProjection p b = b := by simp [tangentProjection, hpb]
  have hcurve_a : ∀ t : ℝ, roundCurve p a t = Real.cos t • p + Real.sin t • a := by
    intro t; simp [roundCurve, ha_norm]
  have hcurve_b : ∀ t : ℝ, roundCurve p b t = Real.cos t • p + Real.sin t • b := by
    intro t; simp [roundCurve, hb_norm]
  have hterm1 : roundCovariantDerivative p (tangentProjection p a) (covariantProjectField b b) = 0 := by
    rw [htpa, roundCovariantDerivative]
    have hfun : (fun t ↦ covariantProjectField b b (roundCurve p a t)) = fun _ ↦ (0 : Ambient 2) := by
      funext t
      rw [hcurve_a t, covariantProjectField]
      have hinner : inner ℝ (Real.cos t • p + Real.sin t • a) b = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hpb, hab]
        simp
      simp [hinner]
    rw [hfun, deriv_const]
    simp [tangentProjection]
  have hterm2 : roundCovariantDerivative p (tangentProjection p b) (covariantProjectField a b) = -a := by
    rw [htpb, roundCovariantDerivative]
    have hfun : (fun t ↦ covariantProjectField a b (roundCurve p b t)) = fun t ↦ (-Real.sin t) • a := by
      funext t
      rw [hcurve_b t, covariantProjectField, tangentProjection]
      have h1 : inner ℝ (Real.cos t • p + Real.sin t • b) b = Real.sin t := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hpb, hbb]
        simp
      have h2 : inner ℝ (Real.cos t • p + Real.sin t • b) a = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hpa, hba]
        simp
      simp [h1, h2]
    rw [hfun]
    have hderiv : HasDerivAt (fun t : ℝ ↦ (-Real.sin t) • a) ((-Real.cos 0) • a) 0 := by
      simpa using ((Real.hasDerivAt_sin 0).neg).smul_const a
    rw [hderiv.deriv]
    simp [tangentProjection, hpa]
  have hbrack : roundProjectFieldBracket p a b = 0 := by
    rw [roundProjectFieldBracket, htpa, htpb]
    have hf1 : (fun t ↦ tangentProjection (roundCurve p a t) b) = fun _ ↦ b := by
      funext t
      rw [hcurve_a t, tangentProjection]
      have h1 : inner ℝ (Real.cos t • p + Real.sin t • a) b = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hpb, hab]
        simp
      simp [h1]
    have hf2 : (fun t ↦ tangentProjection (roundCurve p b t) a) = fun _ ↦ a := by
      funext t
      rw [hcurve_b t, tangentProjection]
      have h1 : inner ℝ (Real.cos t • p + Real.sin t • b) a = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hpa, hba]
        simp
      simp [h1]
    rw [hf1, hf2, deriv_const, deriv_const, sub_self]
  have hterm3 : roundCovariantDerivative p (roundProjectFieldBracket p a b)
      (fun q ↦ tangentProjection q b) = 0 := by
    rw [hbrack, roundCovariantDerivative]
    have hcurve0 : ∀ t : ℝ, roundCurve p 0 t = p := by
      intro t; simp [roundCurve]
    simp_rw [hcurve0]
    rw [deriv_const]
    simp [tangentProjection]
  refine ⟨p, a, b, by rw [mem_sphere_zero_iff_norm]; exact hp_norm, hpa, hpb, ha_norm, hb_norm, hab, ?_⟩
  rw [roundCurvatureAt, hterm1, hterm2, hterm3]
  simp [haa, ha_norm]

/-! ### Part 2b: Tangent space identification -/

lemma tangent_equiv (d : ℕ) (p : UnitSphere (Ambient d)) :
    ∃ e : TangentSpace (𝓡 d) p ≃L[ℝ] RoundTangent p,
      ∀ w, (e w : Ambient d) =
        mvfderiv (𝓡 d) (Subtype.val : UnitSphere (Ambient d) → Ambient d) p w := by
  have : Fact (Module.finrank ℝ (Ambient d) = d + 1) := ⟨by simp [Ambient]⟩
  let L : TangentSpace (𝓡 d) p →L[ℝ] Ambient d :=
    mvfderiv (𝓡 d) (Subtype.val : UnitSphere (Ambient d) → Ambient d) p
  have hrange : L.range = RoundTangent p := range_mvfderiv_subtypeVal p
  have hinj : Function.Injective L := injective_mvfderiv_subtypeVal_sphere p
  have hmem : ∀ w, L w ∈ RoundTangent p := fun w ↦ by
    rw [← hrange]
    exact LinearMap.mem_range_self L.toLinearMap w
  let fLin : TangentSpace (𝓡 d) p →ₗ[ℝ] RoundTangent p :=
    L.toLinearMap.codRestrict (RoundTangent p) hmem
  have hbij : Function.Bijective fLin := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ hw
      apply hinj
      exact congrArg Subtype.val hw
    · intro y
      have hy : (y : Ambient d) ∈ L.range := by rw [hrange]; exact y.2
      rcases hy with ⟨w, hw⟩
      exact ⟨w, Subtype.ext hw⟩
  let eLin : TangentSpace (𝓡 d) p ≃ₗ[ℝ] RoundTangent p := LinearEquiv.ofBijective fLin hbij
  let e : TangentSpace (𝓡 d) p ≃L[ℝ] RoundTangent p :=
    { eLin with
      continuous_toFun := L.continuous.subtype_mk hmem
      continuous_invFun := eLin.symm.toLinearMap.continuous_of_finiteDimensional }
  refine ⟨e, fun w ↦ ?_⟩
  rfl

/-! ### Part 2c (i): Exponential map and geodesic characterization -/

lemma roundCurve_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p v : E} (hp : ‖p‖ = 1) (hpv : inner ℝ p v = 0) (t : ℝ) :
    ‖roundCurve p v t‖ = 1 := by
  by_cases hv : v = 0
  · subst hv; simp [roundCurve, hp]
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hsq : ‖roundCurve p v t‖ ^ 2 = 1 := by
      rw [roundCurve, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hpv]
      simp only [conj_trivial, mul_zero, hp, mul_one, sq_abs]
      have hdiv : (Real.sin (t * ‖v‖) / ‖v‖) ^ 2 * ‖v‖ ^ 2 = Real.sin (t * ‖v‖) ^ 2 := by
        field_simp [hvn]
      rw [mul_pow, sq_abs, hdiv, add_zero, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (roundCurve p v t)]

noncomputable def expAmb {d : ℕ} (p : UnitSphere (Ambient d)) (v : RoundTangent p) : Ambient d :=
  roundCurve (p : Ambient d) (v : Ambient d) 1

noncomputable def expSphere {d : ℕ} (p : UnitSphere (Ambient d)) (v : RoundTangent p) :
    UnitSphere (Ambient d) :=
  ⟨expAmb p v, by
    rw [mem_sphere_zero_iff_norm]
    have hp : ‖(p : Ambient d)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hpv : inner ℝ (p : Ambient d) (v : Ambient d) = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2
      rwa [real_inner_comm] at h
    exact roundCurve_norm_eq_one hp hpv 1⟩

lemma isRoundGeodesic_roundCurve {d : ℕ} (p : UnitSphere (Ambient d)) (v : RoundTangent p) :
    let c : ℝ → Ambient d := roundCurve (p : Ambient d) (v : Ambient d)
    let u : ℝ → Ambient d := fun t ↦
      (-(‖(v : Ambient d)‖ * Real.sin (t * ‖(v : Ambient d)‖))) • (p : Ambient d) +
      Real.cos (t * ‖(v : Ambient d)‖) • (v : Ambient d)
    IsRoundGeodesic c u ∧ c 0 = (p : Ambient d) ∧ u 0 = (v : Ambient d) ∧
      (∀ t, HasDerivAt u (-(‖(v : Ambient d)‖ ^ 2) • c t) t) ∧
      c 1 = (expSphere p v : Ambient d) := by
  intro c u
  have hp : ‖(p : Ambient d)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hpv : inner ℝ (p : Ambient d) (v : Ambient d) = 0 := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2
    rwa [real_inner_comm] at h
  have hnorm : ∀ t, ‖c t‖ = 1 := roundCurve_norm_eq_one hp hpv
  have hc_deriv : ∀ t, HasDerivAt c (u t) t := by
    intro t
    by_cases hv : (v : Ambient d) = 0
    · have hc0 : c = fun _ ↦ (p : Ambient d) := by
        funext s; simp [c, roundCurve, hv]
      have hu0 : u t = 0 := by simp [u, hv]
      rw [hc0, hu0]
      exact hasDerivAt_const t (p : Ambient d)
    · have hvn : ‖(v : Ambient d)‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖(v : Ambient d)‖) ‖(v : Ambient d)‖ t := by
        simpa using (hasDerivAt_id t).mul_const ‖(v : Ambient d)‖
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖(v : Ambient d)‖))
          (-Real.sin (t * ‖(v : Ambient d)‖) * ‖(v : Ambient d)‖) t := hlin.cos
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖(v : Ambient d)‖) / ‖(v : Ambient d)‖)
          (Real.cos (t * ‖(v : Ambient d)‖)) t := by
        have hdiv := hlin.sin.div_const ‖(v : Ambient d)‖
        rwa [mul_div_cancel_right₀ _ hvn] at hdiv
      have hsum := (h1.smul_const (p : Ambient d)).add (h2.smul_const (v : Ambient d))
      have hval : (-Real.sin (t * ‖(v : Ambient d)‖) * ‖(v : Ambient d)‖) • (p : Ambient d) +
          Real.cos (t * ‖(v : Ambient d)‖) • (v : Ambient d) = u t := by
        simp only [u]
        congr 2
        ring
      rw [hval] at hsum
      exact hsum
  have hu_deriv : ∀ t, HasDerivAt u (-(‖(v : Ambient d)‖ ^ 2) • c t) t := by
    intro t
    by_cases hv : (v : Ambient d) = 0
    · have hu0 : u = fun _ ↦ (0 : Ambient d) := by
        funext s; simp [u, hv]
      rw [hu0]
      simpa [hv] using hasDerivAt_const t (0 : Ambient d)
    · have hvn : ‖(v : Ambient d)‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖(v : Ambient d)‖) ‖(v : Ambient d)‖ t := by
        simpa using (hasDerivAt_id t).mul_const ‖(v : Ambient d)‖
      have h1 : HasDerivAt (fun s : ℝ ↦ -(‖(v : Ambient d)‖ * Real.sin (s * ‖(v : Ambient d)‖)))
          (-(‖(v : Ambient d)‖ * (Real.cos (t * ‖(v : Ambient d)‖) * ‖(v : Ambient d)‖))) t :=
        (hlin.sin.const_mul ‖(v : Ambient d)‖).neg
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖(v : Ambient d)‖))
          (-Real.sin (t * ‖(v : Ambient d)‖) * ‖(v : Ambient d)‖) t := hlin.cos
      have hsum := (h1.smul_const (p : Ambient d)).add (h2.smul_const (v : Ambient d))
      have hval : (-(‖(v : Ambient d)‖ * (Real.cos (t * ‖(v : Ambient d)‖) * ‖(v : Ambient d)‖))) • (p : Ambient d) +
          (-Real.sin (t * ‖(v : Ambient d)‖) * ‖(v : Ambient d)‖) • (v : Ambient d) =
          -(‖(v : Ambient d)‖ ^ 2) • c t := by
        simp only [c, roundCurve, smul_add, smul_smul]
        congr 1
        · congr 1; ring
        · congr 1; field_simp [hvn]
      rw [hval] at hsum
      exact hsum
  have hproj : ∀ t, tangentProjection (c t) (deriv u t) = 0 := by
    intro t
    rw [(hu_deriv t).deriv, tangentProjection, inner_smul_right, real_inner_self_eq_norm_sq, hnorm t]
    simp
  refine ⟨⟨hnorm, hc_deriv, fun t ↦ (hu_deriv t).deriv ▸ hu_deriv t, hproj⟩, ?_, ?_, hu_deriv, rfl⟩
  · simp [c, roundCurve]
  · simp [u]

lemma isRoundGeodesic_unique {d : ℕ} (p : UnitSphere (Ambient d)) (v : RoundTangent p)
    {c u c' u' : ℝ → Ambient d}
    (hc : IsRoundGeodesic c u) (hc0 : c 0 = (p : Ambient d)) (hu0 : u 0 = (v : Ambient d))
    (hu_eq : ∀ t, HasDerivAt u (-(‖(v : Ambient d)‖ ^ 2) • c t) t)
    (hc' : IsRoundGeodesic c' u') (hc'0 : c' 0 = (p : Ambient d)) (hu'0 : u' 0 = (v : Ambient d)) :
    c' = c := by
  rcases hc with ⟨hnorm, hcd, hud, _⟩
  rcases hc' with ⟨hnorm', hcd', hud', hproj'⟩
  have hinner_cu : ∀ t, inner ℝ (c' t) (u' t) = 0 := by
    intro t
    have h1 : HasDerivAt (fun s ↦ inner ℝ (c' s) (c' s))
        (inner ℝ (c' t) (u' t) + inner ℝ (u' t) (c' t)) t :=
      (hcd' t).inner ℝ (hcd' t)
    have hconst : (fun s ↦ inner ℝ (c' s) (c' s)) = fun _ ↦ (1 : ℝ) := by
      funext s; rw [real_inner_self_eq_norm_sq, hnorm' s]; norm_num
    rw [hconst] at h1
    have h0 := h1.unique (hasDerivAt_const t (1 : ℝ))
    have hcomm : inner ℝ (u' t) (c' t) = inner ℝ (c' t) (u' t) := real_inner_comm _ _
    linarith
  have hderiv_u' : ∀ t, deriv u' t = (-(‖u' t‖ ^ 2)) • c' t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ inner ℝ (c' s) (u' s))
        (inner ℝ (c' t) (deriv u' t) + inner ℝ (u' t) (u' t)) t :=
      (hcd' t).inner ℝ (hud' t)
    have hconst : (fun s ↦ inner ℝ (c' s) (u' s)) = fun _ ↦ (0 : ℝ) := funext hinner_cu
    rw [hconst] at h1
    have h0 := h1.unique (hasDerivAt_const t (0 : ℝ))
    rw [real_inner_self_eq_norm_sq] at h0
    have htp := hproj' t
    rw [tangentProjection, sub_eq_zero] at htp
    rw [htp]
    congr 1
    linarith
  have hspeed : ∀ t, ‖u' t‖ ^ 2 = ‖(v : Ambient d)‖ ^ 2 := by
    have hderiv0 : ∀ t, HasDerivAt (fun s ↦ inner ℝ (u' s) (u' s)) 0 t := by
      intro t
      have h1 : HasDerivAt (fun s ↦ inner ℝ (u' s) (u' s))
          (inner ℝ (u' t) (deriv u' t) + inner ℝ (deriv u' t) (u' t)) t :=
        (hud' t).inner ℝ (hud' t)
      convert h1 using 1
      rw [hderiv_u' t, inner_smul_right, inner_smul_left, ← real_inner_comm (u' t) (c' t), hinner_cu t]
      simp
    intro t
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv0 s).differentiableAt) (fun s ↦ (hderiv0 s).deriv) t 0
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu'0] at hconst
    exact hconst
  have hu'_eq : ∀ t, HasDerivAt u' (-(‖(v : Ambient d)‖ ^ 2) • c' t) t := by
    intro t
    have h := hud' t
    rwa [hderiv_u' t, hspeed t] at h
  by_cases hv : (v : Ambient d) = 0
  · have hu'0_all : ∀ t, u' t = 0 := by
      intro t
      have h := hspeed t
      rw [hv, norm_zero, zero_pow two_ne_zero] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hu0_all : ∀ t, u t = 0 := by
      have h1 : ∀ t, HasDerivAt u 0 t := fun t ↦ by
        simpa [hv] using hu_eq t
      intro t
      have hconst := is_const_of_deriv_eq_zero
        (fun s ↦ (h1 s).differentiableAt) (fun s ↦ (h1 s).deriv) t 0
      rw [hconst, hu0, hv]
    funext t
    have hdiff : ∀ s, HasDerivAt (fun r ↦ c' r - c r) 0 s := fun s ↦ by
      have h := (hcd' s).sub (hcd s)
      rw [hu'0_all s, hu0_all s, sub_self] at h
      exact h
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hdiff s).differentiableAt) (fun s ↦ (hdiff s).deriv) t 0
    have h0 : c' 0 - c 0 = 0 := by rw [hc'0, hc0, sub_self]
    rw [h0] at hconst
    exact sub_eq_zero.mp hconst
  · let r : ℝ := ‖(v : Ambient d)‖
    have hr : 0 < r := norm_pos_iff.mpr hv
    let E : ℝ → ℝ := fun t ↦
      r ^ 2 * inner ℝ (c' t - c t) (c' t - c t) + inner ℝ (u' t - u t) (u' t - u t)
    have hE_deriv : ∀ t, HasDerivAt E 0 t := by
      intro t
      have h1 : HasDerivAt (fun s ↦ inner ℝ (c' s - c s) (c' s - c s))
          (inner ℝ (c' t - c t) (u' t - u t) + inner ℝ (u' t - u t) (c' t - c t)) t :=
        ((hcd' t).sub (hcd t)).inner ℝ ((hcd' t).sub (hcd t))
      have h2 : HasDerivAt (fun s ↦ inner ℝ (u' s - u s) (u' s - u s))
          (inner ℝ (u' t - u t) (-(r ^ 2) • c' t - -(r ^ 2) • c t) +
            inner ℝ (-(r ^ 2) • c' t - -(r ^ 2) • c t) (u' t - u t)) t :=
        ((hu'_eq t).sub (hu_eq t)).inner ℝ ((hu'_eq t).sub (hu_eq t))
      have hsum := (h1.const_mul (r ^ 2)).add h2
      have hval : r ^ 2 * (inner ℝ (c' t - c t) (u' t - u t) + inner ℝ (u' t - u t) (c' t - c t)) +
          (inner ℝ (u' t - u t) (-(r ^ 2) • c' t - -(r ^ 2) • c t) +
            inner ℝ (-(r ^ 2) • c' t - -(r ^ 2) • c t) (u' t - u t)) = 0 := by
        rw [← smul_sub, inner_smul_right, inner_smul_left, real_inner_comm (u' t - u t) (c' t - c t)]
        simp only [conj_trivial]
        ring
      rw [hval] at hsum
      exact hsum
    funext t
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hE_deriv s).differentiableAt) (fun s ↦ (hE_deriv s).deriv) t 0
    have hE0 : E 0 = 0 := by simp [E, hc'0, hc0, hu'0, hu0]
    rw [hE0] at hconst
    have h1 : 0 ≤ r ^ 2 * ‖c' t - c t‖ ^ 2 := by positivity
    have h2 : 0 ≤ ‖u' t - u t‖ ^ 2 := by positivity
    have hEt : E t = r ^ 2 * ‖c' t - c t‖ ^ 2 + ‖u' t - u t‖ ^ 2 := by
      simp [E, real_inner_self_eq_norm_sq]
    rw [hEt] at hconst
    have hsq : r ^ 2 * ‖c' t - c t‖ ^ 2 = 0 := by linarith
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr)
    have hnorm0 : ‖c' t - c t‖ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hr2)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-! ### Part 2c (ii): Smoothness and uniform derivative bounds for the exponential map -/

noncomputable def cosEvenSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n)! : ℝ))

noncomputable def sincEvenSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1)! : ℝ))

lemma cosEvenSeries_radius : cosEvenSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (r : ℝ))
  rw [cosEvenSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, norm_neg,
    norm_one, one_pow, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), one_div,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_left (pow_nonneg r.2 n) (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
  exact_mod_cast Nat.factorial_le (show n ≤ 2 * n by omega)

lemma sincEvenSeries_radius : sincEvenSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (r : ℝ))
  rw [sincEvenSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, norm_neg,
    norm_one, one_pow, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), one_div,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_left (pow_nonneg r.2 n) (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
  exact_mod_cast Nat.factorial_le (show n ≤ 2 * n + 1 by omega)

lemma contDiff_cosEvenSeries_sum : ContDiff ℝ ∞ cosEvenSeries.sum := by
  have h : ContDiffOn ℝ ∞ cosEvenSeries.sum (Metric.eball 0 cosEvenSeries.radius) :=
    (cosEvenSeries.hasFPowerSeriesOnBall (by rw [cosEvenSeries_radius]; exact ENNReal.zero_lt_top)).analyticOnNhd.contDiffOn
      Metric.isOpen_eball.uniqueDiffOn
  rw [cosEvenSeries_radius, Metric.eball_top, contDiffOn_univ] at h
  exact h

lemma contDiff_sincEvenSeries_sum : ContDiff ℝ ∞ sincEvenSeries.sum := by
  have h : ContDiffOn ℝ ∞ sincEvenSeries.sum (Metric.eball 0 sincEvenSeries.radius) :=
    (sincEvenSeries.hasFPowerSeriesOnBall (by rw [sincEvenSeries_radius]; exact ENNReal.zero_lt_top)).analyticOnNhd.contDiffOn
      Metric.isOpen_eball.uniqueDiffOn
  rw [sincEvenSeries_radius, Metric.eball_top, contDiffOn_univ] at h
  exact h

lemma cos_norm_eq_cosEvenSeries {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : Real.cos ‖x‖ = cosEvenSeries.sum (‖x‖ ^ 2) := by
  rw [Real.cos_eq_tsum, cosEvenSeries, FormalMultilinearSeries.sum]
  refine tsum_congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul, div_mul_eq_mul_div]

lemma sinc_norm_smul_eq_sincEvenSeries {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : (Real.sin ‖x‖ / ‖x‖) • x = sincEvenSeries.sum (‖x‖ ^ 2) • x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    congr 1
    rw [Real.sin_eq_tsum, ← tsum_div_const, sincEvenSeries, FormalMultilinearSeries.sum]
    refine tsum_congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← pow_mul, pow_succ]
    field_simp [hxn]

noncomputable def expCos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.cos ‖x‖

noncomputable def expSincVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.sin ‖x‖ / ‖x‖) • x

lemma contDiff_expCos (d : ℕ) : ContDiff ℝ ∞ (expCos d) := by
  have heq : expCos d = fun x ↦ cosEvenSeries.sum (‖x‖ ^ 2) := funext cos_norm_eq_cosEvenSeries
  rw [heq]
  exact contDiff_cosEvenSeries_sum.comp (contDiff_norm_sq ℝ)

lemma contDiff_expSincVec (d : ℕ) : ContDiff ℝ ∞ (expSincVec d) := by
  have heq : expSincVec d = fun x ↦ sincEvenSeries.sum (‖x‖ ^ 2) • x :=
    funext sinc_norm_smul_eq_sincEvenSeries
  rw [heq]
  exact (contDiff_sincEvenSeries_sum.comp (contDiff_norm_sq ℝ)).smul contDiff_id

lemma norm_iteratedFDeriv_cos_le_one (j : ℕ) (r : ℝ) :
    ‖iteratedFDeriv ℝ j Real.cos r‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_cos_le_one j r

lemma norm_iteratedFDeriv_sin_le_one (j : ℕ) (r : ℝ) :
    ‖iteratedFDeriv ℝ j Real.sin r‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_sin_le_one j r

lemma contDiffOn_norm_compl_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiffOn ℝ ∞ (norm : E → ℝ) ({0}ᶜ : Set E) := by
  intro x hx
  exact (contDiffAt_norm ℝ (Set.mem_compl_singleton_iff.mp hx)).contDiffWithinAt

lemma contDiffOn_normalize_compl_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiffOn ℝ ∞ (fun x : E ↦ ‖x‖⁻¹ • x) ({0}ᶜ : Set E) := by
  refine (ContDiffOn.inv contDiffOn_norm_compl_zero fun x hx ↦ ?_).smul contDiffOn_id
  exact norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hx)

lemma norm_iteratedFDerivWithin_smul_comp_right {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {s : Set E} (hs : IsOpen s) (hh : ContDiffOn ℝ ∞ h s)
    {t : ℝ} (ht : 0 < t) {u : E} (htu : t • u ∈ s)
    (hpre : (fun x : E ↦ t • x) ⁻¹' s = s) (m : ℕ) :
    ‖iteratedFDerivWithin ℝ m (fun x ↦ h (t • x)) s u‖ =
      t ^ m * ‖iteratedFDerivWithin ℝ m h s (t • u)‖ := by
  let S : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hS_pre : S ⁻¹' s = s := hpre
  have hS : (fun x ↦ h (t • x)) = h ∘ S := rfl
  have hS_eq : iteratedFDerivWithin ℝ m (h ∘ S) (S ⁻¹' s) u =
      (iteratedFDerivWithin ℝ m h s (S u)).compContinuousLinearMap (fun _ ↦ S) :=
    S.iteratedFDerivWithin_comp_right hh hs.uniqueDiffOn (hS_pre.symm ▸ hs.uniqueDiffOn)
      htu (by exact_mod_cast le_top)
  rw [hS_pre] at hS_eq
  rw [hS, hS_eq]
  have hcomp :
      (iteratedFDerivWithin ℝ m h s (S u)).compContinuousLinearMap (fun _ ↦ S) =
        (t ^ m) • iteratedFDerivWithin ℝ m h s (t • u) := by
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.smul_apply, S, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [hcomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.le m)]

lemma norm_iteratedFDeriv_norm_bounded_ge_one (d m : ℕ) (hm : 1 ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ‖x‖ →
      ‖iteratedFDerivWithin ℝ m (norm : EuclideanSpace ℝ (Fin d) → ℝ) ({0}ᶜ) x‖ ≤ M := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  have hcont : ContinuousOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDerivWithin ℝ m norm s u‖)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine ContinuousOn.norm ?_
    have h := (contDiffOn_norm_compl_zero (E := EuclideanSpace ℝ (Fin d))).continuousOn_iteratedFDerivWithin
      (m := m) (by exact_mod_cast le_top) hs.uniqueDiffOn
    refine h.mono fun u hu ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hu
    exact Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
  have hbdd : BddAbove ((fun u ↦ ‖iteratedFDerivWithin ℝ m norm s u‖) '' Metric.sphere 0 1) :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image_of_continuousOn hcont).bddAbove
  rcases hbdd with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  let t : ℝ := ‖x‖
  let u : EuclideanSpace ℝ (Fin d) := t⁻¹ • x
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ (ne_of_gt hxn)]
  have hu_s : u ∈ s := by
    rw [mem_sphere_zero_iff_norm] at hu_sphere
    exact Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
  have htu : t • u = x := by simp [t, u, smul_smul, mul_inv_cancel₀ (ne_of_gt hxn)]
  have hx_s : x ∈ s := Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (ne_of_gt hxn))
  have htu_s : t • u ∈ s := by rwa [htu]
  have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ t • y) ⁻¹' s = s := by
    ext y
    simp only [s, t, mem_preimage, mem_compl_iff, mem_singleton_iff, smul_eq_zero,
      ne_of_gt hxn, false_or]
  have hscale := norm_iteratedFDerivWithin_smul_comp_right hs
    (contDiffOn_norm_compl_zero (E := EuclideanSpace ℝ (Fin d))) hxn htu_s hpre m
  have hhom : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖t • y‖) = fun y ↦ t * ‖y‖ := by
    funext y; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hxn.le]
  rw [hhom, htu] at hscale
  have hsmul : iteratedFDerivWithin ℝ m (fun y : EuclideanSpace ℝ (Fin d) ↦ t * ‖y‖) s u =
      t • iteratedFDerivWithin ℝ m norm s u := by
    simpa [Pi.smul_def, smul_eq_mul] using
      iteratedFDerivWithin_const_smul_apply (i := m) (a := t)
        ((contDiffOn_norm_compl_zero (E := EuclideanSpace ℝ (Fin d)) u hu_s).of_le (by exact_mod_cast le_top))
        hs.uniqueDiffOn hu_s
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hxn.le] at hscale
  have ht_le : t ≤ t ^ m := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ m := pow_le_pow_right₀ hx hm
  have hle_u : ‖iteratedFDerivWithin ℝ m norm s x‖ ≤ ‖iteratedFDerivWithin ℝ m norm s u‖ := by
    nlinarith [norm_nonneg (iteratedFDerivWithin ℝ m norm s x)]
  exact hle_u.trans ((hM₀ ⟨u, hu_sphere, rfl⟩).trans (le_max_left _ _))

lemma norm_iteratedFDeriv_normalize_bounded_ge_one (d m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ‖x‖ →
      ‖iteratedFDerivWithin ℝ m (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖⁻¹ • y) ({0}ᶜ) x‖ ≤ K := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {0}ᶜ
  let psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ‖y‖⁻¹ • y
  have hs : IsOpen s := isOpen_compl_singleton
  have hcont : ContinuousOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDerivWithin ℝ m psi s u‖)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine ContinuousOn.norm ?_
    have h := (contDiffOn_normalize_compl_zero (E := EuclideanSpace ℝ (Fin d))).continuousOn_iteratedFDerivWithin
      (m := m) (by exact_mod_cast le_top) hs.uniqueDiffOn
    refine h.mono fun u hu ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hu
    exact Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
  have hbdd : BddAbove ((fun u ↦ ‖iteratedFDerivWithin ℝ m psi s u‖) '' Metric.sphere 0 1) :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image_of_continuousOn hcont).bddAbove
  rcases hbdd with ⟨K₀, hK₀⟩
  refine ⟨max K₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  let t : ℝ := ‖x‖
  let u : EuclideanSpace ℝ (Fin d) := t⁻¹ • x
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ (ne_of_gt hxn)]
  have htu : t • u = x := by simp [t, u, smul_smul, mul_inv_cancel₀ (ne_of_gt hxn)]
  have hx_s : x ∈ s := Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (ne_of_gt hxn))
  have htu_s : t • u ∈ s := by rwa [htu]
  have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ t • y) ⁻¹' s = s := by
    ext y
    simp only [s, t, mem_preimage, mem_compl_iff, mem_singleton_iff, smul_eq_zero,
      ne_of_gt hxn, false_or]
  have hscale := norm_iteratedFDerivWithin_smul_comp_right hs
    (contDiffOn_normalize_compl_zero (E := EuclideanSpace ℝ (Fin d))) hxn htu_s hpre m
  have hhom : (fun y : EuclideanSpace ℝ (Fin d) ↦ psi (t • y)) = psi := by
    funext y
    simp only [psi, t, norm_smul, Real.norm_eq_abs, abs_of_nonneg hxn.le, mul_inv, smul_smul]
    congr 1
    field_simp [ne_of_gt hxn]
  rw [hhom, htu] at hscale
  have ht_ge : 1 ≤ t ^ m := one_le_pow₀ hx
  have hle_u : ‖iteratedFDerivWithin ℝ m psi s x‖ ≤ ‖iteratedFDerivWithin ℝ m psi s u‖ := by
    nlinarith [norm_nonneg (iteratedFDerivWithin ℝ m psi s x)]
  exact hle_u.trans ((hK₀ ⟨u, hu_sphere, rfl⟩).trans (le_max_left _ _))

lemma norm_iteratedFDeriv_norm_uniform_bound (d n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ‖x‖ →
      ‖iteratedFDerivWithin ℝ i (norm : EuclideanSpace ℝ (Fin d) → ℝ) ({0}ᶜ) x‖ ≤ D ^ i := by
  induction n with
  | zero =>
    exact ⟨1, le_rfl, fun i hi1 hi0 ↦ by omega⟩
  | succ k ih =>
    rcases ih with ⟨D₀, hD₀, hbound₀⟩
    rcases norm_iteratedFDeriv_norm_bounded_ge_one d (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) with
      ⟨M, hM, hMbound⟩
    let D : ℝ := max D₀ (max M 1)
    have hD1 : 1 ≤ D := le_trans (le_max_right M 1) (le_max_right D₀ _)
    have hDD₀ : D₀ ≤ D := le_max_left _ _
    have hDM : M ≤ D := le_trans (le_max_left M 1) (le_max_right D₀ _)
    refine ⟨D, hD1, fun i hi1 hik x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hik with rfl | hlt
    · calc ‖iteratedFDerivWithin ℝ (k + 1) norm ({0}ᶜ) x‖
          ≤ M := hMbound x hx
        _ ≤ D := hDM
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ (k + 1) := pow_le_pow_right₀ hD1 hi1
    · calc ‖iteratedFDerivWithin ℝ i norm ({0}ᶜ) x‖
          ≤ D₀ ^ i := hbound₀ i hi1 (Nat.lt_succ_iff.mp hlt) x hx
        _ ≤ D ^ i := pow_le_pow_left₀ (by linarith) hDD₀ i

lemma norm_iteratedFDeriv_trig_norm_ge_one (d n : ℕ) (trig : ℝ → ℝ)
    (htrig : ContDiff ℝ ∞ trig) (htrig_bd : ∀ j r, ‖iteratedFDeriv ℝ j trig r‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ‖x‖ →
      ‖iteratedFDerivWithin ℝ n (trig ∘ norm) ({0}ᶜ) x‖ ≤ C := by
  rcases norm_iteratedFDeriv_norm_uniform_bound d n with ⟨D, hD1, hD⟩
  refine ⟨(n ! : ℝ) * 1 * D ^ n, by positivity, fun x hx ↦ ?_⟩
  have hx_s : x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
    Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
  exact norm_iteratedFDerivWithin_comp_le htrig.contDiffOn
    (contDiffOn_norm_compl_zero (E := EuclideanSpace ℝ (Fin d))) (mod_cast le_top)
    uniqueDiffOn_univ isOpen_compl_singleton.uniqueDiffOn (mapsTo_univ _ _) hx_s
    (fun j _ ↦ by rw [iteratedFDerivWithin_univ]; exact htrig_bd j ‖x‖)
    (fun i hi1 hin ↦ hD i hi1 hin x hx)

lemma norm_iteratedFDeriv_expCos_bounded (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ n (expCos d) x‖ ≤ C := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ n (expCos d) x‖) :=
    ((contDiff_expCos d).continuous_iteratedFDeriv (mod_cast le_top)).norm
  rcases ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image hcont).bddAbove with
    ⟨C₁, hC₁⟩
  rcases norm_iteratedFDeriv_trig_norm_ge_one d n Real.cos Real.contDiff_cos
    norm_iteratedFDeriv_cos_le_one with ⟨C₂, hC₂, hC₂bd⟩
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rwa [mem_closedBall_zero_iff]
    exact (hC₁ ⟨x, hmem, rfl⟩).trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
  · push_neg at hx
    have hx_s : x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
    have heq : iteratedFDeriv ℝ n (expCos d) x =
        iteratedFDerivWithin ℝ n (Real.cos ∘ norm) ({0}ᶜ) x := by
      rw [iteratedFDerivWithin_of_isOpen n isOpen_compl_singleton hx_s]
      rfl
    rw [heq]
    exact (hC₂bd x hx.le).trans ((le_max_right C₁ C₂).trans (le_max_left _ _))

lemma norm_iteratedFDeriv_expSincVec_bounded (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ n (expSincVec d) x‖ ≤ C := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ n (expSincVec d) x‖) :=
    ((contDiff_expSincVec d).continuous_iteratedFDeriv (mod_cast le_top)).norm
  rcases ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image hcont).bddAbove with
    ⟨C₁, hC₁⟩
  have hge1 : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ‖x‖ →
      ‖iteratedFDerivWithin ℝ n (fun y ↦ Real.sin ‖y‖ • (‖y‖⁻¹ • y)) ({0}ᶜ) x‖ ≤ C₂ := by
    choose Cs hCs0 hCs using fun i ↦
      norm_iteratedFDeriv_trig_norm_ge_one d i Real.sin Real.contDiff_sin
        norm_iteratedFDeriv_sin_le_one
    choose Ks hKs0 hKs using fun i ↦ norm_iteratedFDeriv_normalize_bounded_ge_one d i
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cs i * Ks (n - i),
      Finset.sum_nonneg fun i _ ↦ by have := hCs0 i; have := hKs0 (n - i); positivity,
      fun x hx ↦ ?_⟩
    have hx_s : x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
    have hsin_cd : ContDiffOn ℝ ∞ (Real.sin ∘ norm : EuclideanSpace ℝ (Fin d) → ℝ) ({0}ᶜ) :=
      Real.contDiff_sin.contDiffOn.comp (contDiffOn_norm_compl_zero (E := EuclideanSpace ℝ (Fin d)))
        (mapsTo_univ _ _)
    have hle := norm_iteratedFDerivWithin_smul_le (n := n) hsin_cd
      (contDiffOn_normalize_compl_zero (E := EuclideanSpace ℝ (Fin d)))
      isOpen_compl_singleton.uniqueDiffOn hx_s (by exact_mod_cast le_top)
    refine hle.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have h1 := hCs i x hx
    have h2 := hKs (n - i) x hx
    have h1_nn : 0 ≤ ‖iteratedFDerivWithin ℝ i (Real.sin ∘ norm) ({0}ᶜ) x‖ := norm_nonneg _
    have h2_nn : 0 ≤ ‖iteratedFDerivWithin ℝ (n - i) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖⁻¹ • y) ({0}ᶜ) x‖ := norm_nonneg _
    have hc_nn : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
    have hCs_nn : 0 ≤ Cs i := hCs0 i
    nlinarith [mul_le_mul h1 h2 h2_nn hCs_nn]
  rcases hge1 with ⟨C₂, hC₂, hC₂bd⟩
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rwa [mem_closedBall_zero_iff]
    exact (hC₁ ⟨x, hmem, rfl⟩).trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
  · push_neg at hx
    have hx_s : x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
    have hcongr : EqOn (expSincVec d) (fun y ↦ Real.sin ‖y‖ • (‖y‖⁻¹ • y)) ({0}ᶜ) := by
      intro y _
      simp only [expSincVec, div_eq_mul_inv, smul_smul]
    have heq : iteratedFDeriv ℝ n (expSincVec d) x =
        iteratedFDerivWithin ℝ n (fun y ↦ Real.sin ‖y‖ • (‖y‖⁻¹ • y)) ({0}ᶜ) x := by
      rw [← iteratedFDerivWithin_of_isOpen n isOpen_compl_singleton hx_s]
      exact iteratedFDerivWithin_congr hcongr hx_s n
    rw [heq]
    exact (hC₂bd x hx.le).trans ((le_max_right C₁ C₂).trans (le_max_left _ _))

lemma contDiff_expAmb {d : ℕ} (p : UnitSphere (Ambient d)) :
    ContDiff ℝ ∞ (expAmb p) := by
  haveI : Fact (Module.finrank ℝ (Ambient d) = d + 1) := ⟨by simp [Ambient]⟩
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] RoundTangent p :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d (ne_zero_of_mem_unit_sphere p)).repr.symm
  let L₁ : ℝ →L[ℝ] Ambient d := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (p : Ambient d)
  let L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] Ambient d :=
    (RoundTangent p).subtypeL.comp U.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : expAmb p ∘ U = fun x ↦ L₁ (expCos d x) + L₂ (expSincVec d x) := by
    funext x
    have hnorm : ‖(U x : Ambient d)‖ = ‖x‖ := by
      change ‖U x‖ = ‖x‖
      exact U.norm_map x
    have hL₂_apply : L₂ (expSincVec d x) = (Real.sin ‖x‖ / ‖x‖) • (U x : Ambient d) := by
      change (U ((Real.sin ‖x‖ / ‖x‖) • x) : Ambient d) = _
      rw [map_smul, Submodule.coe_smul]
    simp only [Function.comp_apply, expAmb, roundCurve, one_mul, hnorm, L₁, expCos,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, hL₂_apply]
  have hcd_comp : ContDiff ℝ ∞ (expAmb p ∘ U) := by
    rw [hcomp]
    exact (L₁.contDiff.comp (contDiff_expCos d)).add (L₂.contDiff.comp (contDiff_expSincVec d))
  have heq : expAmb p = (expAmb p ∘ U) ∘ U.symm := by
    funext v; simp
  rw [heq]
  exact hcd_comp.comp U.symm.contDiff

lemma norm_iteratedFDeriv_expAmb_uniform (d n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (p : UnitSphere (Ambient d)) (i : ℕ), 1 ≤ i → i ≤ n →
      ∀ v : RoundTangent p, ‖iteratedFDeriv ℝ i (expAmb p) v‖ ≤ D ^ i := by
  haveI : Fact (Module.finrank ℝ (Ambient d) = d + 1) := ⟨by simp [Ambient]⟩
  choose C₁ hC₁0 hC₁ using fun i ↦ norm_iteratedFDeriv_expCos_bounded d i
  choose C₂ hC₂0 hC₂ using fun i ↦ norm_iteratedFDeriv_expSincVec_bounded d i
  let D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), (C₁ i + C₂ i)
  have hD1 : 1 ≤ D := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1), (C₁ i + C₂ i) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (hC₁0 i) (hC₂0 i)
    linarith
  refine ⟨D, hD1, fun p i hi1 hin v ↦ ?_⟩
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] RoundTangent p :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d (ne_zero_of_mem_unit_sphere p)).repr.symm
  let L₁ : ℝ →L[ℝ] Ambient d := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (p : Ambient d)
  let L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] Ambient d :=
    (RoundTangent p).subtypeL.comp U.toContinuousLinearEquiv.toContinuousLinearMap
  have hL₁ : ‖L₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
    have hp : ‖(p : Ambient d)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    simp [L₁, norm_smul, hp]
  have hL₂ : ‖L₂‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖U x‖ ≤ 1 * ‖x‖
    rw [one_mul, U.norm_map]
  let x : EuclideanSpace ℝ (Fin d) := U.symm v
  have hvx : U x = v := U.apply_symm_apply v
  rw [← hvx, ← U.norm_iteratedFDeriv_comp_right (expAmb p) x i]
  have hcomp : expAmb p ∘ U = (L₁ ∘ expCos d) + (L₂ ∘ expSincVec d) := by
    funext y
    have hnorm : ‖(U y : Ambient d)‖ = ‖y‖ := by
      change ‖U y‖ = ‖y‖
      exact U.norm_map y
    have hL₂_apply : L₂ (expSincVec d y) = (Real.sin ‖y‖ / ‖y‖) • (U y : Ambient d) := by
      change (U ((Real.sin ‖y‖ / ‖y‖) • y) : Ambient d) = _
      rw [map_smul, Submodule.coe_smul]
    simp only [Function.comp_apply, Pi.add_apply, expAmb, roundCurve, one_mul, hnorm, L₁, expCos,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, hL₂_apply]
  have hi_le : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [hcomp, iteratedFDeriv_add_apply
    ((L₁.contDiff.comp (contDiff_expCos d)).contDiffAt.of_le hi_le)
    ((L₂.contDiff.comp (contDiff_expSincVec d)).contDiffAt.of_le hi_le)]
  have hb1 : ‖iteratedFDeriv ℝ i (L₁ ∘ expCos d) x‖ ≤ C₁ i := by
    have h := L₁.norm_iteratedFDeriv_comp_left (x := x) (contDiff_expCos d).contDiffAt hi_le
    calc ‖iteratedFDeriv ℝ i (L₁ ∘ expCos d) x‖
        ≤ ‖L₁‖ * ‖iteratedFDeriv ℝ i (expCos d) x‖ := h
      _ ≤ 1 * C₁ i := mul_le_mul hL₁ (hC₁ i x) (norm_nonneg _) zero_le_one
      _ = C₁ i := one_mul _
  have hb2 : ‖iteratedFDeriv ℝ i (L₂ ∘ expSincVec d) x‖ ≤ C₂ i := by
    have h := L₂.norm_iteratedFDeriv_comp_left (x := x) (contDiff_expSincVec d).contDiffAt hi_le
    calc ‖iteratedFDeriv ℝ i (L₂ ∘ expSincVec d) x‖
        ≤ ‖L₂‖ * ‖iteratedFDeriv ℝ i (expSincVec d) x‖ := h
      _ ≤ 1 * C₂ i := mul_le_mul hL₂ (hC₂ i x) (norm_nonneg _) zero_le_one
      _ = C₂ i := one_mul _
  have hle_sum : C₁ i + C₂ i ≤ ∑ j ∈ Finset.range (n + 1), (C₁ j + C₂ j) :=
    Finset.single_le_sum (fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
  calc ‖iteratedFDeriv ℝ i (L₁ ∘ expCos d) x + iteratedFDeriv ℝ i (L₂ ∘ expSincVec d) x‖
      ≤ ‖iteratedFDeriv ℝ i (L₁ ∘ expCos d) x‖ + ‖iteratedFDeriv ℝ i (L₂ ∘ expSincVec d) x‖ :=
        norm_add_le _ _
    _ ≤ C₁ i + C₂ i := add_le_add hb1 hb2
    _ ≤ D := by linarith
    _ = D ^ 1 := (pow_one D).symm
    _ ≤ D ^ i := pow_le_pow_right₀ hD1 hi1

/-! ### Part 2c (iii): Smoothness of `radialExtension` and final bound -/

lemma contDiffOn_radialExtension {d : ℕ} {f : UnitSphere (Ambient d) → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (radialExtension f) ({0}ᶜ : Set (Ambient d)) := by
  haveI : Fact (Module.finrank ℝ (Ambient d) = d + 1) := ⟨by simp [Ambient]⟩
  let U : TopologicalSpace.Opens (Ambient d) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hnorm_U : ContMDiff 𝓘(ℝ, Ambient d) 𝓘(ℝ, Ambient d) ∞
      (fun x : U ↦ ‖(x : Ambient d)‖⁻¹ • (x : Ambient d)) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Ambient d) 𝓘(ℝ, Ambient d) ∞
        (fun x : Ambient d ↦ ‖x‖⁻¹ • x) U :=
      (contDiffOn_normalize_compl_zero (E := Ambient d)).contMDiffOn
    exact h1.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2
  have hmem_sphere : ∀ x : U, ‖(x : Ambient d)‖⁻¹ • (x : Ambient d) ∈ Metric.sphere (0 : Ambient d) 1 := by
    intro x
    have hx : ‖(x : Ambient d)‖ ≠ 0 := norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp x.2)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hx]
  have hcod : ContMDiff 𝓘(ℝ, Ambient d) (𝓡 d) ∞
      (Set.codRestrict (fun x : U ↦ ‖(x : Ambient d)‖⁻¹ • (x : Ambient d))
        (Metric.sphere (0 : Ambient d) 1) hmem_sphere) :=
    hnorm_U.codRestrict_sphere hmem_sphere
  have hcomp : ContMDiff 𝓘(ℝ, Ambient d) 𝓘(ℝ, ℝ) ∞
      (f ∘ Set.codRestrict (fun x : U ↦ ‖(x : Ambient d)‖⁻¹ • (x : Ambient d))
        (Metric.sphere (0 : Ambient d) 1) hmem_sphere) :=
    hf.comp hcod
  have hrad_U : ContMDiff 𝓘(ℝ, Ambient d) 𝓘(ℝ, ℝ) ∞ (fun x : U ↦ radialExtension f (x : Ambient d)) := by
    refine hcomp.congr fun x ↦ ?_
    have hx : (x : Ambient d) ≠ 0 := Set.mem_compl_singleton_iff.mp x.2
    simp only [Function.comp_apply, radialExtension, dif_neg hx]
    rfl
  intro x hx
  have hmd : ContMDiffAt 𝓘(ℝ, Ambient d) 𝓘(ℝ, ℝ) ∞ (radialExtension f) x :=
    contMDiffAt_subtype_iff.mp (hrad_U ⟨x, hx⟩)
  exact (contMDiffAt_iff_contDiffAt.mp hmd).contDiffWithinAt

lemma norm_iteratedFDerivWithin_radialExtension_le {d : ℕ} {f : UnitSphere (Ambient d) → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) {k i : ℕ} (hik : i ≤ k)
    {x : Ambient d} (hx : x ∈ Metric.sphere (0 : Ambient d) 1) :
    ‖iteratedFDerivWithin ℝ i (radialExtension f) ({0}ᶜ) x‖ ≤ radialCNorm k f := by
  have hcd := contDiffOn_radialExtension hf
  have hcont : ContinuousOn
      (fun y : Ambient d ↦ ‖iteratedFDerivWithin ℝ i (radialExtension f) ({0}ᶜ) y‖)
      (Metric.sphere (0 : Ambient d) 1) := by
    refine (hcd.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top)
      isOpen_compl_singleton.uniqueDiffOn).norm.mono fun y hy ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hy
    exact Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
  have hbdd : BddAbove
      ((fun y : Ambient d ↦ ‖iteratedFDerivWithin ℝ i (radialExtension f) ({0}ᶜ) y‖) ''
        Metric.sphere 0 1) :=
    ((isCompact_sphere (0 : Ambient d) 1).image_of_continuousOn hcont).bddAbove
  have h1 : ‖iteratedFDerivWithin ℝ i (radialExtension f) ({0}ᶜ) x‖ ≤
      sSup ((fun y : Ambient d ↦ ‖iteratedFDerivWithin ℝ i (radialExtension f) ({0}ᶜ) y‖) ''
        Metric.sphere 0 1) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have h2 : sSup ((fun y : Ambient d ↦ ‖iteratedFDerivWithin ℝ i (radialExtension f) ({0}ᶜ) y‖) ''
        Metric.sphere 0 1) ≤ radialCNorm k f := by
    rw [radialCNorm]
    refine Finset.single_le_sum
      (f := fun j : ℕ ↦ sSup ((fun y : Ambient d ↦
        ‖iteratedFDerivWithin ℝ j (radialExtension f) ({0}ᶜ : Set (Ambient d)) y‖) ''
        Metric.sphere (0 : Ambient d) 1))
      (fun j _ ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
    refine Real.sSup_nonneg ?_
    rintro _ ⟨y, _, rfl⟩
    exact norm_nonneg _
  exact h1.trans h2

lemma exp_estimate (d k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : UnitSphere (Ambient d)) (f : UnitSphere (Ambient d) → ℝ),
      ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f → ∀ v : RoundTangent p,
        ‖iteratedFDeriv ℝ k (f ∘ expSphere p) v‖ ≤ A * radialCNorm k f := by
  rcases norm_iteratedFDeriv_expAmb_uniform d k with ⟨D, hD1, hD⟩
  refine ⟨(k ! : ℝ) * D ^ k, by positivity, fun p f hf v ↦ ?_⟩
  have hcomp_eq : f ∘ expSphere p = radialExtension f ∘ expAmb p := by
    funext w
    have hw : expAmb p w ∈ Metric.sphere (0 : Ambient d) 1 := (expSphere p w).2
    have hw0 : expAmb p w ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hw
      exact norm_ne_zero_iff.mp (by linarith)
    have hnorm : ‖expAmb p w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    simp only [Function.comp_apply, radialExtension, dif_neg hw0, hnorm, inv_one, one_smul]
    rfl
  rw [hcomp_eq]
  have hrange : Set.range (expAmb p) ⊆ ({0}ᶜ : Set (Ambient d)) := by
    rintro _ ⟨w, rfl⟩
    have hw : ‖expAmb p w‖ = 1 := mem_sphere_zero_iff_norm.mp (expSphere p w).2
    exact Set.mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
  have hbound := norm_iteratedFDeriv_comp_le' hrange isOpen_compl_singleton.uniqueDiffOn
    (contDiffOn_radialExtension hf) (contDiff_expAmb p) (mod_cast le_top) v
    (C := radialCNorm k f) (D := D)
    (fun i hik ↦ norm_iteratedFDerivWithin_radialExtension_le hf hik (expSphere p v).2)
    (fun i hi1 hik ↦ hD p i hi1 hik v)
  linarith

end OMA.P_mo_166031

theorem OMA.solution : type_of% @OMA.S_mo_166031.main := by
  refine ⟨OMA.P_mo_166031.part1_curvature, fun d ↦ ⟨isCompact_sphere 0 1,
    OMA.P_mo_166031.tangent_equiv d, OMA.P_mo_166031.expSphere, ?_, OMA.P_mo_166031.exp_estimate d⟩⟩
  intro p v
  rcases OMA.P_mo_166031.isRoundGeodesic_roundCurve p v with ⟨hgeo, hc0, hu0, hu_eq, hc1⟩
  refine ⟨_, _, hgeo, hc0, hu0, ?_, hc1⟩
  intro c' u' hgeo' hc'0 hu'0
  exact OMA.P_mo_166031.isRoundGeodesic_unique p v hgeo hc0 hu0 hu_eq hgeo' hc'0 hu'0
