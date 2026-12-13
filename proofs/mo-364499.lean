import OMAStatements.S_mo_364499
open OMA.S_mo_364499
open scoped ContDiff RealInnerProductSpace
 
lemma mo_open : IsOpen puncturedDomain := isClosed_singleton.isOpen_compl

lemma mo_mem (x : Domain) : x ∈ puncturedDomain ↔ x ≠ 0 := Iff.rfl

lemma mo_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Domain → F} {f' : Domain →L[ℝ] F} {x : Domain}
    (hx : x ∈ puncturedDomain) (hd : HasFDerivAt f f' x)
    (hz : ∀ y ∈ puncturedDomain, f y = 0) : f' = 0 := by
  have he : f =ᶠ[nhds x] (fun _ => (0 : F)) :=
    Filter.Eventually.mono (mo_open.mem_nhds hx) fun y hy => hz y hy
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const _ _)

lemma mo_norm {f : Domain → Domain →L[ℝ] Codomain}
    (hi : ∀ x ∈ puncturedDomain, Isometry (f x)) (x : Domain) : ‖f x x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa using (hi x hx).dist_eq x 0

lemma mo_inner {f : Domain →L[ℝ] Codomain} (hi : Isometry f) (u v : Domain) :
    ⟪f u, f v⟫ = ⟪u, v⟫ := by
  let L : Domain →ₗᵢ[ℝ] Codomain :=
    { f.toLinearMap with norm_map' := fun w => by simpa using hi.dist_eq w 0 }
  exact L.inner_map_map u v

lemma mo_fd {f : Domain → Domain →L[ℝ] Codomain}
    (hs : ContDiffOn ℝ ∞ f puncturedDomain)
    (hk : ∀ x ∈ puncturedDomain, ∀ i : Fin 4,
      (fderivWithin ℝ f puncturedDomain x (EuclideanSpace.single i 1)) x = 0)
    {x : Domain} (hx : x ∈ puncturedDomain) :
    HasFDerivAt (fun y => f y y) (f x) x := by
  have hd := ((hs.contDiffAt (mo_open.mem_nhds hx)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
  have hz : (fderiv ℝ f x).flip x = 0 := by
    have hl : ((fderiv ℝ f x).flip x).toLinearMap = (0 : Domain →L[ℝ] Codomain).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
      intro i
      change (fderiv ℝ f x ((EuclideanSpace.basisFun (Fin 4) ℝ) i)) x = 0
      rw [EuclideanSpace.basisFun_apply, ← fderivWithin_of_isOpen mo_open hx]
      exact hk x hx i
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hl v
  simpa [hz] using hd.clm_apply (hasFDerivAt_id x)

lemma mo_contract {g : Domain → Codomain} {f : Domain → Domain →L[ℝ] Codomain}
    (hd : ∀ x ∈ puncturedDomain, HasFDerivAt g (f x) x)
    (hi : ∀ x ∈ puncturedDomain, Isometry (f x))
    (hn : ∀ x, ‖g x‖ = ‖x‖) (x y : Domain) :
    ‖g y - g x‖ ≤ ‖y - x‖ := by
  by_cases hz : (0 : Domain) ∈ segment ℝ x y
  · have hh : dist x 0 + dist 0 y = dist x y := by
      exact dist_add_dist_of_mem_segment hz
    calc
      ‖g y - g x‖ ≤ ‖g y‖ + ‖g x‖ := norm_sub_le _ _
      _ = ‖y - x‖ := by simpa [dist_eq_norm, norm_sub_rev, hn, add_comm] using hh
  · have hsub : segment ℝ x y ⊆ puncturedDomain := fun z hz' h => hz (h ▸ hz')
    have hb : ∀ z ∈ segment ℝ x y, ‖f z‖ ≤ 1 := by
      intro z hz'
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simpa using ((hi z (hsub hz')).dist_eq v 0).le
    simpa using (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz' => (hd z (hsub hz')).hasFDerivWithinAt) hb
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

lemma mo_dot {g : Domain → Codomain}
    (hc : ∀ x y, ‖g y - g x‖ ≤ ‖y - x‖)
    (hn : ∀ x, ‖g x‖ = ‖x‖) (x y : Domain) :
    ⟪x, y⟫ ≤ ⟪g x, g y⟫ := by
  have hh := hc y x
  have hsq : ‖g x - g y‖ ^ 2 ≤ ‖x-y‖ ^ 2 := by gcongr
  rw [norm_sub_sq_real, norm_sub_sq_real, hn, hn] at hsq
  linarith

lemma mo_touch {g : Domain → Codomain} {f : Domain → Domain →L[ℝ] Codomain}
    (hd : ∀ x ∈ puncturedDomain, HasFDerivAt g (f x) x)
    (hi : ∀ x ∈ puncturedDomain, Isometry (f x))
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hb : ∀ x y, ⟪x, y⟫ ≤ ⟪g x, g y⟫)
    {x y : Domain} (hy : y ∈ puncturedDomain)
    (he : ⟪g x, g y⟫ = ⟪x, y⟫) : g x = f y x := by
  have hm : IsLocalMin (fun z => ⟪g x, g z⟫ - ⟪x, z⟫) y :=
    Filter.Eventually.of_forall fun z => by dsimp; rw [he]; linarith [hb x z]
  have h := ((hasFDerivAt_const (g x) y).inner ℝ (hd y hy)).sub
    ((hasFDerivAt_const x y).inner ℝ (hasFDerivAt_id y))
  have hz := DFunLike.congr_fun (hm.hasFDerivAt_eq_zero h) x
  simp [fderivInnerCLM] at hz
  have hf : ‖f y x‖ = ‖x‖ := by simpa using (hi y hy).dist_eq x 0
  have hsq : ‖g x - f y x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hn, hf]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (g x - f y x)]))

lemma mo_positive {g : Domain → Codomain} {f : Domain → Domain →L[ℝ] Codomain}
    (hd : ∀ x ∈ puncturedDomain, HasFDerivAt g (f x) x)
    (hi : ∀ x ∈ puncturedDomain, Isometry (f x))
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hb : ∀ x y, ⟪x, y⟫ ≤ ⟪g x, g y⟫)
    {x : Domain} (hx : g x + g (-x) ≠ 0) {y : Domain} (hy : y ∈ puncturedDomain) :
    0 < ⟪g x + g (-x), g y⟫ := by
  rw [inner_add_left]
  have h₁ := hb x y
  have h₂ := hb (-x) y
  rw [inner_neg_left] at h₂
  by_contra! h
  have h₃ := mo_touch hd hi hn hb hy (x := x) (by linarith)
  have h₄ := mo_touch hd hi hn hb hy (x := -x) (by rw [inner_neg_left]; linarith)
  apply hx
  rw [h₃, h₄, map_neg, add_neg_cancel]


lemma mo_symmetric {f : Domain → Domain →L[ℝ] Codomain}
    (hs : ContDiffOn ℝ ∞ f puncturedDomain)
    (hd : ∀ x ∈ puncturedDomain, HasFDerivAt (fun y => f y y) (f x) x)
    {x : Domain} (hx : x ∈ puncturedDomain) (u v : Domain) :
    fderiv ℝ f x u v = fderiv ℝ f x v u := by
  let g : Domain → Codomain := fun y => f y y
  have hg : ContDiffOn ℝ ∞ g puncturedDomain := hs.clm_apply contDiff_id.contDiffOn
  have he : fderiv ℝ g =ᶠ[nhds x] f :=
    Filter.Eventually.mono (mo_open.mem_nhds hx) fun y hy => (hd y hy).fderiv
  have h := (hg.contDiffAt (mo_open.mem_nhds hx)).isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top) : ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)))
  have he' := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) he
  exact he' ▸ h u v

lemma mo_normal {f : Domain → Domain →L[ℝ] Codomain}
    (hs : ContDiffOn ℝ ∞ f puncturedDomain)
    (hi : ∀ x ∈ puncturedDomain, Isometry (f x))
    (hS : ∀ x ∈ puncturedDomain, ∀ u v, fderiv ℝ f x u v = fderiv ℝ f x v u)
    {x : Domain} (hx : x ∈ puncturedDomain) (u v w : Domain) :
    ⟪fderiv ℝ f x u v, f x w⟫ = 0 := by
  have hf := ((hs.contDiffAt (mo_open.mem_nhds hx)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
  have H (a b c : Domain) :
      ⟪fderiv ℝ f x a b, f x c⟫ + ⟪f x b, fderiv ℝ f x a c⟫ = 0 := by
    have hh := ((hf.clm_apply (hasFDerivAt_const b x)).inner ℝ
      (hf.clm_apply (hasFDerivAt_const c x))).sub (hasFDerivAt_const ⟪b,c⟫ x)
    have hz := mo_zero hx hh fun y hy => sub_eq_zero.mpr (mo_inner (hi y hy) b c)
    rw [add_comm]
    simpa [fderivInnerCLM] using DFunLike.congr_fun hz a
  have h1 := H u v w
  have h2 := H v w u
  have h3 := H w u v
  rw [hS x hx v u, real_inner_comm _ (f x w)] at h2
  rw [hS x hx w v, hS x hx w u, real_inner_comm _ (f x u)] at h3
  rw [real_inner_comm _ (f x v)] at h1
  linarith

set_option maxHeartbeats 1000000 in
lemma mo_gauss {f : Domain → Domain →L[ℝ] Codomain}
    (hs : ContDiffOn ℝ ∞ f puncturedDomain)
    (hN : ∀ x ∈ puncturedDomain, ∀ u v w, ⟪fderiv ℝ f x u v, f x w⟫ = 0)
    (hS : ∀ x ∈ puncturedDomain, ∀ u v, fderiv ℝ f x u v = fderiv ℝ f x v u)
    {x : Domain} (hx : x ∈ puncturedDomain) (u v : Domain) :
    ⟪fderiv ℝ f x u u, fderiv ℝ f x v v⟫ = ‖fderiv ℝ f x u v‖ ^ 2 := by
  have hcs := hs.contDiffAt (mo_open.mem_nhds hx)
  have hf := (hcs.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
  have hdf := ((hcs.fderiv_right (m := 1) (by change (2 : ℕ∞ω) ≤ ∞; simpa using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top) : ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)))).differentiableAt one_ne_zero).hasFDerivAt
  have H (a b c d : Domain) :
      ⟪fderiv ℝ (fderiv ℝ f) x a b c, f x d⟫ +
        ⟪fderiv ℝ f x b c, fderiv ℝ f x a d⟫ = 0 := by
    have hh := (((hdf.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)).inner ℝ (hf.clm_apply (hasFDerivAt_const d x)))
    have hz := mo_zero hx hh fun y hy => hN y hy b c d
    rw [add_comm]
    simpa [fderivInnerCLM] using DFunLike.congr_fun hz a
  have h1 := H v u u v
  have h2 := H u v u v
  have hsym := hcs.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top) : ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))) v u
  rw [hsym] at h1
  rw [hS x hx v u, real_inner_self_eq_norm_sq] at h2
  linarith


lemma mo_ker (L : Domain →ₗ[ℝ] (ℝ × ℝ)) : ∃ v, v ≠ 0 ∧ L v = 0 := by
  have hh := L.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le L.range
  have h4 : Module.finrank ℝ Domain = 4 := by simp [Domain]
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  rw [h4] at hh
  rw [h2] at hr
  have hn : L.ker ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hh
    omega
  obtain ⟨v, hv, hn⟩ := (Submodule.ne_bot_iff L.ker).mp hn
  exact ⟨v, hn, hv⟩

set_option maxHeartbeats 1000000 in
lemma mo_null {f : Domain → Domain →L[ℝ] Codomain}
    (hs : ContDiffOn ℝ ∞ f puncturedDomain)
    (hi : ∀ x ∈ puncturedDomain, Isometry (f x))
    (hN : ∀ x ∈ puncturedDomain, ∀ u v w, ⟪fderiv ℝ f x u v, f x w⟫ = 0)
    (hS : ∀ x ∈ puncturedDomain, ∀ u v, fderiv ℝ f x u v = fderiv ℝ f x v u)
    {x : Domain} (hx : x ∈ puncturedDomain) :
    ∃ v : Domain, v ≠ 0 ∧ ⟪x,v⟫ = 0 ∧ fderiv ℝ f x v v = 0 := by
  classical
  let B := fderiv ℝ f x
  let N := (f x).toLinearMap.rangeᗮ
  have hBN (u v : Domain) : B u v ∈ N := by
    rw [Submodule.mem_orthogonal]
    rintro z ⟨w, rfl⟩
    exact (real_inner_comm _ _).trans (hN x hx u v w)
  have hdim := Submodule.finrank_add_finrank_orthogonal (f x).toLinearMap.range
  rw [LinearMap.finrank_range_of_inj (hi x hx).injective] at hdim
  have h4 : Module.finrank ℝ Domain = 4 := by simp [Domain]
  have h5 : Module.finrank ℝ Codomain = 5 := by simp [Codomain]
  rw [h4, h5] at hdim
  have hdim' : Module.finrank ℝ N = 1 := by change 4 + Module.finrank ℝ N = 5 at hdim; omega
  let I := (innerSL ℝ x).toLinearMap
  by_cases he : ∃ u : Domain, B u u ≠ 0
  · obtain ⟨u, hu⟩ := he
    have H (z : Codomain) (hz : z ∈ N) (hh : ⟪B u u,z⟫ = 0) : z = 0 := by
      have hle : ℝ ∙ B u u ≤ N := by rw [Submodule.span_le]; simpa using hBN u u
      have heq : ℝ ∙ B u u = N := by
        apply Submodule.eq_of_le_of_finrank_le hle
        rw [hdim', finrank_span_singleton hu]
      have hmem : z ∈ ℝ ∙ B u u := heq ▸ hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hmem
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
      have hp : 0 < ‖B u u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) _
      rcases mul_eq_zero.mp hh with hr | hr
      · simp [hr]
      · linarith
    let J := (innerSL ℝ (B u u)).toLinearMap.comp ((B u).toLinearMap)
    obtain ⟨v, hv, hv'⟩ := mo_ker (I.prod J)
    have hv₁ : ⟪x,v⟫ = 0 := congrArg Prod.fst hv'
    have hv₂ : ⟪B u u,B u v⟫ = 0 := congrArg Prod.snd hv'
    have hv₃ := H (B u v) (hBN u v) hv₂
    have hg := mo_gauss hs hN hS hx u v
    change ⟪B u u,B v v⟫ = ‖B u v‖ ^ 2 at hg
    rw [hv₃, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hg
    exact ⟨v, hv, hv₁, H (B v v) (hBN v v) hg⟩
  · push Not at he
    obtain ⟨v, hv, hv'⟩ := mo_ker (I.prod 0)
    exact ⟨v, hv, congrArg Prod.fst hv', he v⟩

lemma mo_second {p q : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMin p 0) (hd : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt p (q t) t)
    (hq : HasDerivAt q a 0) : 0 ≤ a := by
  by_contra! ha
  have hd0 : HasDerivAt p (q 0) 0 := Filter.Eventually.self_of_nhds (p := fun t => HasDerivAt p (q t) t) hd
  have hq0 : q 0 = 0 := hm.hasDerivAt_eq_zero hd0
  have hh := hq.tendsto_slope.eventually (gt_mem_nhds ha)
  have hneg : ∀ᶠ t in nhds (0 : ℝ), 0 < t → q t < 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with t ht ht0
    have ht' := ht (by simpa using ne_of_gt ht0)
    change slope q 0 t < 0 at ht'
    rw [slope_def_field, hq0, sub_zero, sub_zero] at ht'
    rcases div_neg_iff.mp ht' with h | h <;> linarith [h.1, h.2]
  have hm' : ∀ᶠ t in nhds (0 : ℝ), p 0 ≤ p t := hm
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hd.and (hneg.and hm'))
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hball (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ t) : z ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz₀]
    dsimp [t] at hz₁
    linarith
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope p ht
    (fun z hz => (hb (hball z hz.1 hz.2)).1.continuousAt.continuousWithinAt)
    (fun z hz => (hb (hball z hz.1.le hz.2.le)).1.differentiableAt.differentiableWithinAt)
  have hz' := hb (hball z hz.1.le hz.2.le)
  rw [hz'.1.deriv, sub_zero] at he
  have hh' := hz'.2.1 hz.1
  have hp := (hb (hball t ht.le le_rfl)).2.2
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hp) ht.le)) (he ▸ hh')


lemma mo_radial {g : Domain → Codomain} (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hb : ∀ x y, ⟪x,y⟫ ≤ ⟪g x,g y⟫)
    (x : Domain) {t : ℝ} (ht : 0 ≤ t) : g (t • x) = t • g x := by
  have hh := hb x (t • x)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
  have hs : ‖g (t • x) - t • g x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, hn, hn, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      real_inner_smul_right, real_inner_comm (g x) (g (t • x))]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hh)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (g (t • x) - t • g x)]))

set_option maxHeartbeats 1500000 in
lemma mo_no_positive {g : Domain → Codomain} {f : Domain → Domain →L[ℝ] Codomain}
    (hd : ∀ x ∈ puncturedDomain, HasFDerivAt g (f x) x)
    (hs : ContDiffOn ℝ ∞ f puncturedDomain)
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hb : ∀ x y, ⟪x,y⟫ ≤ ⟪g x,g y⟫)
    (hnull : ∀ x ∈ puncturedDomain, ∃ v : Domain, v ≠ 0 ∧ ⟪x,v⟫ = 0 ∧ fderiv ℝ f x v v = 0)
    (w : Codomain) (hp : ∀ y ∈ puncturedDomain, 0 < ⟪w,g y⟫) : False := by
  let L : Codomain →L[ℝ] ℝ := innerSL ℝ w
  let h : Domain → ℝ := fun y => L (g y)
  let S := Metric.sphere (0 : Domain) 1
  have hsub : S ⊆ puncturedDomain := by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hz
    exact (mo_mem z).mpr (by intro he; simp [he] at hz')
  have hne : S.Nonempty := by
    refine ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0, ?_⟩
    simpa [S, Metric.mem_sphere] using (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one 0
  have hc : ContinuousOn h S :=
    L.continuous.comp_continuousOn (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
  obtain ⟨x, hx, hm⟩ := (isCompact_sphere (0 : Domain) 1).exists_isMinOn hne hc
  have hxn : ‖x‖ = 1 := by simpa [S, Metric.mem_sphere] using hx
  let c := h x
  have hc₀ : 0 < c := hp x (hsub hx)
  have hlower (y : Domain) : c * ‖y‖ ≤ h y := by
    by_cases hy : y = 0
    · have hgz : g 0 = 0 := norm_eq_zero.mp (by rw [hn, norm_zero])
      simp [hy, h, hgz]
    · have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let z := ‖y‖⁻¹ • y
      have hz : z ∈ S := by
        simp [S, Metric.mem_sphere, z, norm_smul, Real.norm_eq_abs, abs_of_pos hy₀, hy₀.ne']
      have hyz : ‖y‖ • z = y := by simp [z, smul_smul, hy₀.ne']
      have hh : h y = ‖y‖ * h z := by
        change L (g y) = ‖y‖ * L (g z)
        nth_rw 1 [← hyz]
        rw [mo_radial hn hb z (norm_nonneg y)]
        simp
      have hmin : c ≤ h z := hm hz
      rw [hh, mul_comm c]
      gcongr
  obtain ⟨v, hv, huv, hB⟩ := hnull x (hsub hx)
  let A : ℝ → Domain := fun t => x + t • v
  let a : ℝ → ℝ := fun t => h (A t)
  let b : ℝ → ℝ := fun t => L (f (A t) v)
  let p : ℝ → ℝ := fun t => a t ^ 2 - c ^ 2 * (1 + t ^ 2 * ‖v‖ ^ 2)
  let q : ℝ → ℝ := fun t => 2 * a t * b t - c ^ 2 * (2 * t * ‖v‖ ^ 2)
  have hA (t : ℝ) : HasDerivAt A v t := by
    simpa [A] using ((hasDerivAt_id t).smul_const v).const_add x
  have hA0 : A 0 = x := by simp [A]
  have hev : ∀ᶠ t in nhds (0 : ℝ), A t ∈ puncturedDomain := by
    apply (hA 0).continuousAt
    rw [hA0]
    exact mo_open.mem_nhds (hsub hx)
  have ha (t : ℝ) (ht : A t ∈ puncturedDomain) : HasDerivAt a (b t) t :=
    (L.hasFDerivAt.comp_hasDerivAt t ((hd _ ht).comp_hasDerivAt t (hA t)))
  have hb' : HasDerivAt b 0 0 := by
    have hf := ((hs.contDiffAt (mo_open.mem_nhds (hsub hx))).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
    have hf' : HasFDerivAt f (fderiv ℝ f x) (A 0) := hA0 ▸ hf
    have hh := L.hasFDerivAt.comp_hasDerivAt 0
      ((hf'.clm_apply (hasFDerivAt_const v (A 0))).comp_hasDerivAt 0 (hA 0))
    have hval : L ((f x ∘SL (0 : Domain →L[ℝ] Domain) +
        (fderiv ℝ f x).flip v) v) = 0 := by simp [hB]
    change HasDerivAt b ((L ∘SL (f (A 0) ∘SL (0 : Domain →L[ℝ] Domain) +
      (fderiv ℝ f x).flip v)) v) 0 at hh
    rw [hA0] at hh
    exact hval ▸ hh
  have hpoly (t : ℝ) : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖v‖ ^ 2)
      (2 * t * ‖v‖ ^ 2) t := by
    have hh := (((hasDerivAt_id t).pow 2).mul_const (‖v‖ ^ 2)).const_add 1
    change HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖v‖ ^ 2)
      ((↑(2 : ℕ) * t ^ (2 - 1) * 1) * ‖v‖ ^ 2) t at hh
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one] using hh
  have hdq (t : ℝ) (ht : A t ∈ puncturedDomain) : HasDerivAt p (q t) t := by
    have hh := ((ha t ht).pow 2).sub ((hpoly t).const_mul (c ^ 2))
    change HasDerivAt p (↑(2 : ℕ) * a t ^ (2 - 1) * b t - c ^ 2 * (2 * t * ‖v‖ ^ 2)) t at hh
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat, q] using hh
  have hnorm (t : ℝ) : ‖A t‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    change ‖x + t • v‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_smul_right, huv, norm_smul, hxn, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hm' : IsLocalMin p 0 := Filter.Eventually.of_forall fun t => by
    have ht := hlower (A t)
    have ht0 : 0 ≤ c * ‖A t‖ := mul_nonneg hc₀.le (norm_nonneg _)
    have hsq : (c * ‖A t‖)^2 ≤ a t ^ 2 := by gcongr
    rw [mul_pow, hnorm] at hsq
    simpa [p, a, hA0, ← show h x = c from rfl] using sub_nonneg.mpr hsq
  have hz := hm'.hasDerivAt_eq_zero (hdq 0 (hA0 ▸ hsub hx))
  have hb0 : b 0 = 0 := by
    change 2 * a 0 * b 0 - c ^ 2 * (2 * 0 * ‖v‖ ^ 2) = 0 at hz
    have ha0 : a 0 = c := by simp [a, hA0, c]
    rw [ha0] at hz
    have hh : (2*c) * b 0 = 0 := by simpa using hz
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  have hq' : HasDerivAt q (-(c ^ 2 * (2 * ‖v‖ ^ 2))) 0 := by
    have hh := (((ha 0 (hA0 ▸ hsub hx)).const_mul 2).mul hb').sub
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (‖v‖ ^ 2)).const_mul (c ^ 2))
    change HasDerivAt q (2 * b 0 * b 0 + 2 * a 0 * 0 - c ^ 2 * (2 * 1 * ‖v‖ ^ 2)) 0 at hh
    simpa only [hb0, mul_zero, zero_add, zero_sub, mul_one] using hh
  have hfinal := mo_second hm' (hev.mono hdq) hq'
  have ht : 0 < c ^ 2 * (2 * ‖v‖ ^ 2) := mul_pos (pow_pos hc₀ _) (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hv) _))
  linarith

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364499.main) := by
  rintro ⟨f, ⟨x,hx,y,hy,hxy⟩, hs, hf⟩
  let g : Domain → Codomain := fun z => f z z
  have hi (z) (hz : z ∈ puncturedDomain) := (hf z hz).1
  have hd (z) (hz : z ∈ puncturedDomain) : HasFDerivAt g (f z) z :=
    mo_fd hs (fun z hz => (hf z hz).2) hz
  have hn : ∀ z, ‖g z‖ = ‖z‖ := mo_norm hi
  have hc := mo_contract hd hi hn
  have hb := mo_dot hc hn
  have hS (z) (hz : z ∈ puncturedDomain) := mo_symmetric hs hd hz
  have hN (z) (hz : z ∈ puncturedDomain) := mo_normal hs hi hS hz
  have hodd (z : Domain) : g z + g (-z) = 0 := by
    by_contra hz
    exact mo_no_positive hd hs hn hb (fun z hz => mo_null hs hi hN hS hz)
      (g z + g (-z)) (fun v hv => mo_positive hd hi hn hb hz hv)
  have htouch (z v : Domain) (hv : v ∈ puncturedDomain) : g z = f v z := by
    apply mo_touch hd hi hn hb hv
    have h1 := hb z v
    have h2 := hb (-z) v
    have he : g (-z) = -g z := eq_neg_of_add_eq_zero_right (hodd z)
    rw [he, inner_neg_left, inner_neg_left] at h2
    linarith
  apply hxy
  exact ContinuousLinearMap.ext fun v => (htouch v x hx).symm.trans (htouch v y hy)
