import OMAStatements.S_mo_292986

open OMA.S_mo_292986
open scoped RealInnerProductSpace Topology

namespace OMA.P_mo_292986

lemma mem_roundSphere_iff {x : Ambient} : x ∈ roundSphere ↔ ‖x‖ = 1 := by
  simp [roundSphere]

lemma inner_self_of_mem_roundSphere {x : Ambient} (hx : x ∈ roundSphere) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_roundSphere_iff.mp hx, one_pow]

lemma mem_roundSphere_of_inner_self {x : Ambient} (hx : ⟪x, x⟫ = 1) : x ∈ roundSphere := by
  rw [mem_roundSphere_iff]
  have hsq : ‖x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hx]
  nlinarith [norm_nonneg x]

lemma inner_eq (a b : Ambient) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma sphereJ_0 (a b : Ambient) : sphereJ a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [sphereJ, crossProduct]

lemma sphereJ_1 (a b : Ambient) : sphereJ a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [sphereJ, crossProduct]

lemma sphereJ_2 (a b : Ambient) : sphereJ a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [sphereJ, crossProduct]

lemma sphereJ_self (a : Ambient) : sphereJ a a = 0 := by
  ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2] <;> ring

lemma inner_left_sphereJ (a b : Ambient) : ⟪a, sphereJ a b⟫ = 0 := by
  rw [inner_eq, sphereJ_0, sphereJ_1, sphereJ_2]; ring

lemma inner_right_sphereJ (a b : Ambient) : ⟪b, sphereJ a b⟫ = 0 := by
  rw [inner_eq, sphereJ_0, sphereJ_1, sphereJ_2]; ring

lemma sphereJ_sphereJ (a b : Ambient) :
    sphereJ a (sphereJ a b) = ⟪a, b⟫ • a - ⟪a, a⟫ • b := by
  rw [inner_eq, inner_eq]
  ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2] <;> ring

lemma sphereJ_left_sphereJ (a b c : Ambient) :
    sphereJ (sphereJ a b) c = ⟪a, c⟫ • b - ⟪b, c⟫ • a := by
  ext i; fin_cases i <;>
    simp [sphereJ_0, sphereJ_1, sphereJ_2, inner_eq] <;> ring

lemma inner_sphereJ_self (a b : Ambient) :
    ⟪sphereJ a b, sphereJ a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner_eq, sphereJ_0, sphereJ_1, sphereJ_2]; ring

lemma sphereJ_add_right (a b c : Ambient) :
    sphereJ a (b + c) = sphereJ a b + sphereJ a c := by
  ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2] <;> ring

lemma sphereJ_sub_right (a b c : Ambient) :
    sphereJ a (b - c) = sphereJ a b - sphereJ a c := by
  ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2] <;> ring

lemma sphereJ_smul_right (a : Ambient) (r : ℝ) (b : Ambient) :
    sphereJ a (r • b) = r • sphereJ a b := by
  ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2] <;> ring

lemma sphereJ_add_left (a b c : Ambient) :
    sphereJ (a + b) c = sphereJ a c + sphereJ b c := by
  ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2] <;> ring

lemma sphereJ_smul_left (r : ℝ) (a b : Ambient) :
    sphereJ (r • a) b = r • sphereJ a b := by
  ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2] <;> ring

lemma orthonormal_decomp {x u p : Ambient} (hx : ⟪x, x⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hxu : ⟪x, u⟫ = 0) (hpw : ⟪p, sphereJ x u⟫ = 0) :
    p = ⟪p, x⟫ • x + ⟪p, u⟫ • u := by
  set w := sphereJ x u
  have hww : ⟪w, w⟫ = 1 := by
    rw [inner_sphereJ_self, hx, hu, hxu]; ring
  have h1 : sphereJ w (sphereJ w p) = -p := by
    rw [sphereJ_sphereJ, real_inner_comm, hpw, hww]
    simp
  have h2 : sphereJ w p = ⟪x, p⟫ • u - ⟪u, p⟫ • x := sphereJ_left_sphereJ x u p
  have hwu : sphereJ w u = -x := by
    rw [sphereJ_left_sphereJ, hxu, hu]; simp
  have hwx : sphereJ w x = u := by
    rw [sphereJ_left_sphereJ, hx, real_inner_comm, hxu]; simp
  have h3 : sphereJ w (sphereJ w p) = -(⟪p, x⟫ • x + ⟪p, u⟫ • u) := by
    rw [h2, sphereJ_sub_right, sphereJ_smul_right, sphereJ_smul_right, hwu, hwx]
    rw [real_inner_comm x p, real_inner_comm u p]
    simp only [smul_neg, neg_add_rev, sub_eq_add_neg, add_comm]
  exact neg_inj.mp (h1.symm.trans h3)

noncomputable def sphereJCLM : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a =>
        LinearMap.toContinuousLinearMap
          { toFun := fun b => sphereJ a b
            map_add' := sphereJ_add_right a
            map_smul' := sphereJ_smul_right a }
      map_add' := fun a b => ContinuousLinearMap.ext fun c => sphereJ_add_left a b c
      map_smul' := fun r a => ContinuousLinearMap.ext fun c => sphereJ_smul_left r a c }

lemma sphereJCLM_apply (a b : Ambient) : sphereJCLM a b = sphereJ a b := rfl

lemma fderiv_eq_radial {X : Ambient → Ambient}
    (hX_an : AnalyticOnNhd ℝ X roundSphere)
    (hcov : (∀ x ∈ roundSphere, HasRoundCovariantDerivativeAt X x (X x) 0) ∨
      (∀ x ∈ roundSphere,
        HasRoundCovariantDerivativeAt (fun y => sphereJ y (X y)) x (X x) 0)) :
    ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x := by
  intro x hx
  rcases hcov with h1 | h2
  · obtain ⟨D, hD, hproj⟩ := h1 x hx
    rw [hD.fderiv]
    exact sub_eq_zero.mp hproj
  · obtain ⟨D, hD, hproj⟩ := h2 x hx
    have hXd : HasFDerivAt X (fderiv ℝ X x) x :=
      (hX_an x hx).differentiableAt.hasFDerivAt
    have hJD : HasFDerivAt (fun y => sphereJ y (X y))
        ((sphereJCLM x).comp (fderiv ℝ X x) + sphereJCLM.flip (X x)) x := by
      simpa [sphereJCLM_apply] using (sphereJCLM.hasFDerivAt (x := x)).clm_apply hXd
    have hDeq : D = (sphereJCLM x).comp (fderiv ℝ X x) + sphereJCLM.flip (X x) :=
      hD.unique hJD
    have hDv : D (X x) = sphereJ x (fderiv ℝ X x (X x)) := by
      rw [hDeq]
      simp [sphereJCLM_apply, sphereJ_self]
    have hJw : sphereJ x (fderiv ℝ X x (X x)) = 0 := by
      rw [hDv, inner_left_sphereJ, zero_smul, sub_zero] at hproj
      exact hproj
    have hJJ := sphereJ_sphereJ x (fderiv ℝ X x (X x))
    rw [hJw, show sphereJ x 0 = 0 by ext i; fin_cases i <;> simp [sphereJ_0, sphereJ_1, sphereJ_2],
      inner_self_of_mem_roundSphere hx, one_smul] at hJJ
    exact (sub_eq_zero.mp hJJ.symm).symm

lemma is_const_on_open_preconnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    {f : ℝ → E} (hf : ∀ t ∈ I, HasDerivAt f 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    f t = f t₀ :=
  hIo.is_const_of_deriv_eq_zero hIc
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv) ht ht₀

lemma geodesic_formula {X : Ambient → Ambient}
    (hX_an : AnalyticOnNhd ℝ X roundSphere)
    (hX_tan : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    (hcovX : ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x)
    {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    {α : ℝ → Ambient} (hαS : ∀ t ∈ I, α t ∈ roundSphere)
    (hαd : ∀ t ∈ I, HasDerivAt α (X (α t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hv₀ : X (α t₀) ≠ 0) :
    let x₀ := α t₀
    let c := ‖X x₀‖
    let u₀ := c⁻¹ • X x₀
    ∀ t ∈ I, α t = Real.cos (c * (t - t₀)) • x₀ + Real.sin (c * (t - t₀)) • u₀ := by
  intro x₀ c u₀
  have hc_pos : 0 < c := norm_pos_iff.mpr hv₀
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  set v : ℝ → Ambient := fun t => X (α t)
  have hvd : ∀ t ∈ I, HasDerivAt v (⟪α t, fderiv ℝ X (α t) (X (α t))⟫ • α t) t := by
    intro t ht
    have h1 := ((hX_an (α t) (hαS t ht)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hαd t ht)
    rwa [hcovX (α t) (hαS t ht)] at h1
  have hnorm_sq : ∀ t ∈ I, ⟪v t, v t⟫ = c ^ 2 := by
    have hconst : ∀ t ∈ I, ⟪v t, v t⟫ = ⟪v t₀, v t₀⟫ := fun t ht =>
      is_const_on_open_preconnected hIo hIc (fun s hs => by
        have hd := (hvd s hs).inner ℝ (hvd s hs)
        have h0 : ⟪v s, ⟪α s, fderiv ℝ X (α s) (X (α s))⟫ • α s⟫ +
            ⟪⟪α s, fderiv ℝ X (α s) (X (α s))⟫ • α s, v s⟫ = 0 := by
          have htan : ⟪α s, v s⟫ = 0 := hX_tan (α s) (hαS s hs)
          have htan' : ⟪v s, α s⟫ = 0 := by rw [real_inner_comm]; exact htan
          rw [real_inner_smul_right, real_inner_smul_left, htan, htan']
          ring
        rwa [h0] at hd) ht₀ ht
    intro t ht
    rw [hconst t ht, real_inner_self_eq_norm_sq]
  have hv_eq : ∀ t ∈ I, HasDerivAt v (-(c ^ 2) • α t) t := by
    intro t ht
    have hq0 : (fun s => ⟪α s, v s⟫) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      exact hX_tan (α s) (hαS s hs)
    have hqd0 : HasDerivAt (fun s => ⟪α s, v s⟫) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hq0
    have hqd1 : HasDerivAt (fun s => ⟪α s, v s⟫)
        (⟪α t, ⟪α t, fderiv ℝ X (α t) (X (α t))⟫ • α t⟫ + ⟪v t, v t⟫) t :=
      (hαd t ht).inner ℝ (hvd t ht)
    have ha : ⟪α t, fderiv ℝ X (α t) (X (α t))⟫ = -(c ^ 2) := by
      have heq := hqd1.unique hqd0
      rw [hnorm_sq t ht, real_inner_smul_right, inner_self_of_mem_roundSphere (hαS t ht), mul_one] at heq
      linarith
    simpa [ha] using hvd t ht
  set h : ℝ → Ambient := fun t =>
    Real.cos (c * (t - t₀)) • α t - (Real.sin (c * (t - t₀)) / c) • v t
  set k : ℝ → Ambient := fun t =>
    Real.sin (c * (t - t₀)) • α t + (Real.cos (c * (t - t₀)) / c) • v t
  have h_deriv : ∀ t ∈ I, HasDerivAt h 0 t := by
    intro t ht
    have hlin : HasDerivAt (fun s => c * (s - t₀)) c t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul c
    have hcos : HasDerivAt (fun s => Real.cos (c * (s - t₀))) (-Real.sin (c * (t - t₀)) * c) t :=
      hlin.cos
    have hsin : HasDerivAt (fun s => Real.sin (c * (s - t₀))) (Real.cos (c * (t - t₀)) * c) t :=
      hlin.sin
    have h1 := hcos.smul (hαd t ht)
    have h2 := (hsin.div_const c).smul (hv_eq t ht)
    have h3 : HasDerivAt h
        ((Real.cos (c * (t - t₀)) • X (α t) + (-Real.sin (c * (t - t₀)) * c) • α t) -
          ((Real.sin (c * (t - t₀)) / c) • -(c ^ 2) • α t +
            (Real.cos (c * (t - t₀)) * c / c) • v t)) t := h1.sub h2
    have hzero : (Real.cos (c * (t - t₀)) • X (α t) + (-Real.sin (c * (t - t₀)) * c) • α t) -
        ((Real.sin (c * (t - t₀)) / c) • -(c ^ 2) • α t +
          (Real.cos (c * (t - t₀)) * c / c) • v t) = 0 := by
      have hc1 : Real.cos (c * (t - t₀)) * c / c = Real.cos (c * (t - t₀)) :=
        mul_div_cancel_right₀ _ hc_ne
      have hc2 : Real.sin (c * (t - t₀)) / c * -(c ^ 2) = -(Real.sin (c * (t - t₀)) * c) := by
        field_simp [hc_ne]
      rw [hc1, smul_smul, hc2]
      ext i
      simp only [v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring
    rwa [hzero] at h3
  have k_deriv : ∀ t ∈ I, HasDerivAt k 0 t := by
    intro t ht
    have hlin : HasDerivAt (fun s => c * (s - t₀)) c t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul c
    have hcos : HasDerivAt (fun s => Real.cos (c * (s - t₀))) (-Real.sin (c * (t - t₀)) * c) t :=
      hlin.cos
    have hsin : HasDerivAt (fun s => Real.sin (c * (s - t₀))) (Real.cos (c * (t - t₀)) * c) t :=
      hlin.sin
    have h1 := hsin.smul (hαd t ht)
    have h2 := (hcos.div_const c).smul (hv_eq t ht)
    have h3 : HasDerivAt k
        ((Real.sin (c * (t - t₀)) • X (α t) + (Real.cos (c * (t - t₀)) * c) • α t) +
          ((Real.cos (c * (t - t₀)) / c) • -(c ^ 2) • α t +
            (-Real.sin (c * (t - t₀)) * c / c) • v t)) t := h1.add h2
    have hzero : (Real.sin (c * (t - t₀)) • X (α t) + (Real.cos (c * (t - t₀)) * c) • α t) +
        ((Real.cos (c * (t - t₀)) / c) • -(c ^ 2) • α t +
          (-Real.sin (c * (t - t₀)) * c / c) • v t) = 0 := by
      have hc1 : -Real.sin (c * (t - t₀)) * c / c = -Real.sin (c * (t - t₀)) := by
        field_simp [hc_ne]
      have hc2 : Real.cos (c * (t - t₀)) / c * -(c ^ 2) = -(Real.cos (c * (t - t₀)) * c) := by
        field_simp [hc_ne]
      rw [hc1, smul_smul, hc2]
      ext i
      simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring
    rwa [hzero] at h3
  intro t ht
  have hht : h t = x₀ := by
    rw [is_const_on_open_preconnected hIo hIc h_deriv ht₀ ht]
    simp [h, x₀]
  have hkt : k t = u₀ := by
    rw [is_const_on_open_preconnected hIo hIc k_deriv ht₀ ht]
    simp [k, u₀, v, x₀, div_eq_inv_mul]
  have hcomb : Real.cos (c * (t - t₀)) • h t + Real.sin (c * (t - t₀)) • k t = α t := by
    have hcs := Real.cos_sq_add_sin_sq (c * (t - t₀))
    ext i
    simp only [h, k, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      Real.cos (c * (t - t₀)) *
          (Real.cos (c * (t - t₀)) * α t i - Real.sin (c * (t - t₀)) / c * v t i) +
          Real.sin (c * (t - t₀)) *
            (Real.sin (c * (t - t₀)) * α t i + Real.cos (c * (t - t₀)) / c * v t i)
          = (Real.cos (c * (t - t₀)) ^ 2 + Real.sin (c * (t - t₀)) ^ 2) * α t i := by ring
      _ = α t i := by rw [hcs, one_mul]
  rw [← hht, ← hkt, hcomb]

lemma exists_local_sphere_integral_curve {X : Ambient → Ambient}
    (hX_an : AnalyticOnNhd ℝ X roundSphere)
    (hX_tan : ∀ x ∈ roundSphere, ⟪x, X x⟫ = 0)
    {y : Ambient} (hy : y ∈ roundSphere) :
    ∃ (α : ℝ → Ambient) (ε : ℝ), 0 < ε ∧ α 0 = y ∧
      (∀ t ∈ Set.Ioo (-ε) ε, α t ∈ roundSphere) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt α (X (α t)) t) := by
  let Xtan : Ambient → Ambient := fun x => X x - (⟪x, X x⟫ / ⟪x, x⟫) • x
  have hXcd : ContDiffAt ℝ 1 X y := (hX_an y hy).contDiffAt.of_le le_top
  have hcd_id : ContDiffAt ℝ 1 (fun x : Ambient => x) y := contDiffAt_id
  have hyy : ⟪y, y⟫ ≠ 0 := by rw [inner_self_of_mem_roundSphere hy]; norm_num
  have hXtan_cd : ContDiffAt ℝ 1 Xtan y :=
    hXcd.sub (((hcd_id.inner ℝ hXcd).div (hcd_id.inner ℝ hcd_id) hyy).smul hcd_id)
  obtain ⟨α, hα0, ε₁, hε₁, hαd⟩ :=
    hXtan_cd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hαd
  have hα_cont0 : ContinuousAt α 0 :=
    (hαd 0 ⟨neg_lt_zero.mpr hε₁, hε₁⟩).continuousAt
  have hy_ne : α 0 ≠ 0 := by
    rw [hα0]
    intro h0
    have := inner_self_of_mem_roundSphere hy
    simp [h0] at this
  have hne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), α t ≠ 0 :=
    hα_cont0.eventually_ne hy_ne
  rw [Metric.eventually_nhds_iff] at hne_ev
  obtain ⟨ε₂, hε₂, hne⟩ := hne_ev
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hIoo_sub1 : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₁) ε₁ := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
     lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hα_ne : ∀ t ∈ Set.Ioo (-ε) ε, α t ≠ 0 := by
    intro t ht
    apply hne
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hαS : ∀ t ∈ Set.Ioo (-ε) ε, α t ∈ roundSphere := by
    intro t ht
    apply mem_roundSphere_of_inner_self
    have hconst : ⟪α t, α t⟫ = ⟪α 0, α 0⟫ :=
      is_const_on_open_preconnected (f := fun s => ⟪α s, α s⟫) isOpen_Ioo isPreconnected_Ioo
        (fun s hs => by
        have hd := (hαd s (hIoo_sub1 hs)).inner ℝ (hαd s (hIoo_sub1 hs))
        have hss : ⟪α s, α s⟫ ≠ 0 := inner_self_ne_zero.mpr (hα_ne s hs)
        have hperp : ⟪α s, Xtan (α s)⟫ = 0 := by
          simp only [Xtan, inner_sub_right, real_inner_smul_right]
          field_simp [hss]
          ring
        have h0 : ⟪α s, Xtan (α s)⟫ + ⟪Xtan (α s), α s⟫ = 0 := by
          rw [hperp, real_inner_comm, hperp, add_zero]
        rwa [h0] at hd) ⟨neg_lt_zero.mpr hε, hε⟩ ht
    rw [hconst, hα0, inner_self_of_mem_roundSphere hy]
  refine ⟨α, ε, hε, hα0, hαS, fun t ht => ?_⟩
  have hXt : Xtan (α t) = X (α t) := by
    simp [Xtan, hX_tan (α t) (hαS t ht)]
  simpa [hXt] using hαd t (hIoo_sub1 ht)

lemma exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = a ∧ Real.sin φ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hsin_sq : Real.sin (Real.arccos a) ^ 2 = b ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
  · exact ⟨Real.arccos a, Real.cos_arccos ha1 ha2, hpos⟩
  · exact ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2],
      by rw [Real.sin_neg, hneg, neg_neg]⟩

end OMA.P_mo_292986

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292986.main) := by
  rintro ⟨X, ⟨hX_an, hX_tan⟩, ⟨γ, T, U, ⟨hT, hper, ⟨s₁, s₂, hne⟩, hγS, hγIC⟩, _⟩, hcov⟩
  have hcovX := OMA.P_mo_292986.fderiv_eq_radial hX_an hcov
  have hγ_mem : ∀ t : ℝ, γ t ∈ roundSphere := fun t => hγS ⟨t, rfl⟩
  have h_exists_nz : ∃ t₀ : ℝ, X (γ t₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hγIC t).differentiableAt)
      (fun t => by rw [(hγIC t).deriv]; exact hall t) s₁ s₂
    exact hne hconst
  obtain ⟨t₀, hv₀⟩ := h_exists_nz
  set x₀ := γ t₀
  set c₀ := ‖X x₀‖
  set u₀ := c₀⁻¹ • X x₀
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hv₀
  have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀_pos
  have hγ_eq : ∀ t : ℝ, γ t = Real.cos (c₀ * (t - t₀)) • x₀ + Real.sin (c₀ * (t - t₀)) • u₀ :=
    fun t => OMA.P_mo_292986.geodesic_formula hX_an hX_tan hcovX
      isOpen_univ isPreconnected_univ (fun s _ => hγ_mem s) (fun s _ => hγIC s)
      (Set.mem_univ t₀) hv₀ t (Set.mem_univ t)
  have hx₀x₀ : ⟪x₀, x₀⟫ = 1 := OMA.P_mo_292986.inner_self_of_mem_roundSphere (hγ_mem t₀)
  have hu₀u₀ : ⟪u₀, u₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc₀_pos,
      inv_mul_cancel₀ hc₀_ne, one_pow]
  have hx₀u₀ : ⟪x₀, u₀⟫ = 0 := by
    simp only [u₀, inner_smul_right, hX_tan x₀ (hγ_mem t₀), mul_zero]
  set w := sphereJ x₀ u₀
  have hww : ⟪w, w⟫ = 1 := by
    rw [OMA.P_mo_292986.inner_sphereJ_self, hx₀x₀, hu₀u₀, hx₀u₀]; ring
  have hx₀w : ⟪x₀, w⟫ = 0 := OMA.P_mo_292986.inner_left_sphereJ x₀ u₀
  have hu₀w : ⟪u₀, w⟫ = 0 := OMA.P_mo_292986.inner_right_sphereJ x₀ u₀
  have hX_cont : ContinuousAt X x₀ := (hX_an x₀ (hγ_mem t₀)).continuousAt
  have hpath_cont : Continuous (fun θ : ℝ => Real.cos θ • x₀ + Real.sin θ • w) :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hcomp_cont : ContinuousAt (fun θ : ℝ => X (Real.cos θ • x₀ + Real.sin θ • w)) 0 :=
    ContinuousAt.comp (by simpa using hX_cont) hpath_cont.continuousAt
  have hθ_ev : ∀ᶠ θ in 𝓝 (0 : ℝ), X (Real.cos θ • x₀ + Real.sin θ • w) ≠ 0 :=
    hcomp_cont.eventually_ne (by simpa using hv₀)
  rw [Metric.eventually_nhds_iff] at hθ_ev
  obtain ⟨r, hr, hθ_ne⟩ := hθ_ev
  set θ := min (r / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hr) zero_lt_one
  have hθ_lt_pi : θ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_gt_three])
  set y := Real.cos θ • x₀ + Real.sin θ • w
  have hXy_ne : X y ≠ 0 := by
    apply hθ_ne
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hyy : ⟪y, y⟫ = 1 := by
    have hwx₀ : ⟪w, x₀⟫ = 0 := by rw [real_inner_comm]; exact hx₀w
    simp only [y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hx₀x₀, hww, hx₀w, hwx₀]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hyS : y ∈ roundSphere := OMA.P_mo_292986.mem_roundSphere_of_inner_self hyy
  have hyw : ⟪y, w⟫ = Real.sin θ := by
    simp only [y, inner_add_left, real_inner_smul_left, hx₀w, hww]; ring
  have hyw_pos : 0 < ⟪y, w⟫ := by
    rw [hyw]; exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  obtain ⟨α, ε, hε, hα0, hαS, hαd⟩ :=
    OMA.P_mo_292986.exists_local_sphere_integral_curve hX_an hX_tan hyS
  set c_y := ‖X y‖
  set u_y := c_y⁻¹ • X y
  have hcy_pos : 0 < c_y := norm_pos_iff.mpr hXy_ne
  have hcy_ne : c_y ≠ 0 := ne_of_gt hcy_pos
  have huyuy : ⟪u_y, u_y⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hcy_pos,
      inv_mul_cancel₀ hcy_ne, one_pow]
  have hyuy : ⟪y, u_y⟫ = 0 := by
    simp only [u_y, inner_smul_right, hX_tan y hyS, mul_zero]
  set δ : ℝ → Ambient := fun t => Real.cos (c_y * t) • y + Real.sin (c_y * t) • u_y
  set δ' : ℝ → Ambient := fun t => (-Real.sin (c_y * t) * c_y) • y + (Real.cos (c_y * t) * c_y) • u_y
  have hα_eq_δ : ∀ t ∈ Set.Ioo (-ε) ε, α t = δ t := by
    intro t ht
    have hform := OMA.P_mo_292986.geodesic_formula hX_an hX_tan hcovX
      isOpen_Ioo isPreconnected_Ioo hαS hαd ⟨neg_lt_zero.mpr hε, hε⟩
      (by simpa [hα0] using hXy_ne) t ht
    simpa [hα0, c_y, u_y, δ] using hform
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (δ' t) t := by
    intro t
    have hlin : HasDerivAt (fun s => c_y * s) c_y t := by
      simpa using (hasDerivAt_id t).const_mul c_y
    have h1 := ((Real.hasDerivAt_cos (c_y * t)).comp t hlin).smul_const y
    have h2 := ((Real.hasDerivAt_sin (c_y * t)).comp t hlin).smul_const u_y
    exact h1.add h2
  have hδS : ∀ t : ℝ, δ t ∈ roundSphere := by
    intro t
    apply OMA.P_mo_292986.mem_roundSphere_of_inner_self
    have huyy : ⟪u_y, y⟫ = 0 := by rw [real_inner_comm]; exact hyuy
    simp only [δ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hyy, huyuy, hyuy, huyy]
    nlinarith [Real.cos_sq_add_sin_sq (c_y * t)]
  have hXδ_ev : (fun t => X (δ t)) =ᶠ[𝓝 (0 : ℝ)] δ' := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩] with t ht
    have hαeq : α =ᶠ[𝓝 t] δ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hα_eq_δ s hs
    have h1 : HasDerivAt δ (X (δ t)) t := by
      rw [← hα_eq_δ t ht]
      exact (hαd t ht).congr_of_eventuallyEq hαeq.symm
    exact h1.unique (hδ_deriv t)
  have hlin_an : AnalyticOnNhd ℝ (fun t : ℝ => c_y * t) Set.univ :=
    fun t _ => analyticAt_const.mul analyticAt_id
  have hcos_an : AnalyticOnNhd ℝ (fun t : ℝ => Real.cos (c_y * t)) Set.univ :=
    fun t _ => Real.analyticAt_cos.comp (hlin_an t (Set.mem_univ t))
  have hsin_an : AnalyticOnNhd ℝ (fun t : ℝ => Real.sin (c_y * t)) Set.univ :=
    fun t _ => Real.analyticAt_sin.comp (hlin_an t (Set.mem_univ t))
  have hδ_an : AnalyticOnNhd ℝ δ Set.univ :=
    fun t _ => ((hcos_an t (Set.mem_univ t)).smul analyticAt_const).add
      ((hsin_an t (Set.mem_univ t)).smul analyticAt_const)
  have hδ'_an : AnalyticOnNhd ℝ δ' Set.univ :=
    fun t _ => (((hsin_an t (Set.mem_univ t)).neg.mul analyticAt_const).smul analyticAt_const).add
      (((hcos_an t (Set.mem_univ t)).mul analyticAt_const).smul analyticAt_const)
  have hXδ_an : AnalyticOnNhd ℝ (fun t => X (δ t)) Set.univ :=
    fun t _ => (hX_an (δ t) (hδS t)).comp (hδ_an t (Set.mem_univ t))
  have hXδ_all : ∀ t : ℝ, X (δ t) = δ' t :=
    congrFun (hXδ_an.eq_of_eventuallyEq hδ'_an hXδ_ev)
  set f : ℝ → ℝ := fun t => ⟪δ t, w⟫
  have hf_cont : Continuous f :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const |>.add
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const)).inner
      continuous_const
  have hf0 : f 0 = ⟪y, w⟫ := by simp [f, δ]
  have hfpi : f (Real.pi / c_y) = -⟪y, w⟫ := by
    simp only [f, δ, mul_div_cancel₀ _ hcy_ne, Real.cos_pi, Real.sin_pi,
      neg_one_smul, zero_smul, add_zero, inner_neg_left]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (Real.pi / c_y)) (f 0) := by
    rw [hf0, hfpi]; exact ⟨by linarith, by linarith⟩
  obtain ⟨t₂, _, ht₂⟩ := intermediate_value_Icc' (div_nonneg Real.pi_pos.le hcy_pos.le)
    hf_cont.continuousOn h0_mem
  set p := δ t₂
  have hpS : p ∈ roundSphere := hδS t₂
  have hpw : ⟪p, w⟫ = 0 := ht₂
  have hp_decomp : p = ⟪p, x₀⟫ • x₀ + ⟪p, u₀⟫ • u₀ :=
    OMA.P_mo_292986.orthonormal_decomp hx₀x₀ hu₀u₀ hx₀u₀ hpw
  have hp_sq : ⟪p, x₀⟫ ^ 2 + ⟪p, u₀⟫ ^ 2 = 1 := by
    have hu₀x₀ : ⟪u₀, x₀⟫ = 0 := by rw [real_inner_comm]; exact hx₀u₀
    have hpp := OMA.P_mo_292986.inner_self_of_mem_roundSphere hpS
    conv_lhs at hpp => rw [hp_decomp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hx₀x₀, hu₀u₀, hx₀u₀, hu₀x₀] at hpp
    nlinarith
  obtain ⟨φ, hφ_cos, hφ_sin⟩ := OMA.P_mo_292986.exists_cos_sin_of_sq_add_sq_eq_one hp_sq
  set t₁ := t₀ + φ / c₀
  have hp_eq_γ : p = γ t₁ := by
    rw [hγ_eq t₁]
    have harg : c₀ * (t₁ - t₀) = φ := by
      simp only [t₁, add_sub_cancel_left]
      exact mul_div_cancel₀ φ hc₀_ne
    rw [harg, hφ_cos, hφ_sin, ← hp_decomp]
  have hγ_deriv : HasDerivAt γ
      ((-Real.sin (c₀ * (t₁ - t₀)) * c₀) • x₀ + (Real.cos (c₀ * (t₁ - t₀)) * c₀) • u₀) t₁ := by
    have hlin : HasDerivAt (fun s => c₀ * (s - t₀)) c₀ t₁ := by
      simpa using ((hasDerivAt_id t₁).sub_const t₀).const_mul c₀
    have h1 := ((Real.hasDerivAt_cos (c₀ * (t₁ - t₀))).comp t₁ hlin).smul_const x₀
    have h2 := ((Real.hasDerivAt_sin (c₀ * (t₁ - t₀))).comp t₁ hlin).smul_const u₀
    have h3 : HasDerivAt (fun s => Real.cos (c₀ * (s - t₀)) • x₀ + Real.sin (c₀ * (s - t₀)) • u₀)
        ((-Real.sin (c₀ * (t₁ - t₀)) * c₀) • x₀ + (Real.cos (c₀ * (t₁ - t₀)) * c₀) • u₀) t₁ :=
      h1.add h2
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_eq)
  have hXp_eq : X p = (-Real.sin (c₀ * (t₁ - t₀)) * c₀) • x₀ + (Real.cos (c₀ * (t₁ - t₀)) * c₀) • u₀ := by
    rw [hp_eq_γ]
    exact (hγIC t₁).unique hγ_deriv
  have hXpw : ⟪X p, w⟫ = 0 := by
    rw [hXp_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx₀w, hu₀w]; ring
  have hδ'w : ⟪δ' t₂, w⟫ = 0 := by
    rw [← hXδ_all t₂]; exact hXpw
  have hA : Real.cos (c_y * t₂) * ⟪y, w⟫ + Real.sin (c_y * t₂) * ⟪u_y, w⟫ = 0 := by
    simpa [p, δ, inner_add_left, real_inner_smul_left] using hpw
  have hB : -(Real.sin (c_y * t₂) * ⟪y, w⟫) + Real.cos (c_y * t₂) * ⟪u_y, w⟫ = 0 := by
    have hB' : (-Real.sin (c_y * t₂) * c_y) * ⟪y, w⟫ + (Real.cos (c_y * t₂) * c_y) * ⟪u_y, w⟫ = 0 := by
      simpa [δ', inner_add_left, real_inner_smul_left] using hδ'w
    have hB'' : c_y * (-(Real.sin (c_y * t₂) * ⟪y, w⟫) + Real.cos (c_y * t₂) * ⟪u_y, w⟫) = 0 := by
      linarith
    exact (mul_eq_zero.mp hB'').resolve_left hcy_ne
  have hsum : ⟪y, w⟫ ^ 2 + ⟪u_y, w⟫ ^ 2 = 0 := by
    have h1 : (Real.cos (c_y * t₂) ^ 2 + Real.sin (c_y * t₂) ^ 2) * (⟪y, w⟫ ^ 2 + ⟪u_y, w⟫ ^ 2) =
        (Real.cos (c_y * t₂) * ⟪y, w⟫ + Real.sin (c_y * t₂) * ⟪u_y, w⟫) ^ 2 +
        (-(Real.sin (c_y * t₂) * ⟪y, w⟫) + Real.cos (c_y * t₂) * ⟪u_y, w⟫) ^ 2 := by ring
    rw [Real.cos_sq_add_sin_sq, one_mul, hA, hB] at h1
    linarith
  nlinarith [sq_nonneg ⟪u_y, w⟫]
