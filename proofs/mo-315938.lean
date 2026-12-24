import OMAStatements.S_mo_315938

open OMA.S_mo_315938 Set Filter MeasureTheory
open scoped ContDiff Topology

namespace MA

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem hasDerivAt_line (x₀ h : Plane) (r : ℝ) :
    HasDerivAt (fun t : ℝ => x₀ + t • h) h r := by
  have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) r :=
    (hasDerivAt_id r).smul_const h
  rw [one_smul] at h1
  exact h1.const_add x₀

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem tendsto_line_zero (x₀ h : Plane) :
    Tendsto (fun t : ℝ => x₀ + t • h) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
  have hc : Continuous (fun t : ℝ => x₀ + t • h) := by fun_prop
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem second_deriv_nonpos_of_isLocalMax {γ : ℝ → ℝ} {d₂ : ℝ}
    (hmax : IsLocalMax γ 0)
    (hdiff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ r)
    (hd2 : HasDerivAt (deriv γ) d₂ 0) :
    d₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd0 : deriv γ 0 = 0 := hmax.deriv_eq_zero
  have hslope := hd2.tendsto_slope_zero_right
  have hev_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < deriv γ r := by
    have hmem : Ioi (0 : ℝ) ∈ 𝓝 d₂ := Ioi_mem_nhds hpos
    filter_upwards [hslope hmem, self_mem_nhdsWithin] with r hr hr0
    simp only [smul_eq_mul, zero_add, hd0, sub_zero, mem_Ioi] at hr hr0 ⊢
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hr0)).mp hr
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ₁, hδ₁, hpos_on⟩ := hev_pos
  rw [Metric.eventually_nhds_iff] at hdiff
  obtain ⟨δ₂, hδ₂, hdiff_on⟩ := hdiff
  have hmax_ev : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ≤ γ 0 := hmax
  rw [Metric.eventually_nhds_iff] at hmax_ev
  obtain ⟨δ₃, hδ₃, hle_on⟩ := hmax_ev
  set δ := min (min δ₁ δ₂) δ₃ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt₁ : δ < δ₁ := by
    have h1 : min (min δ₁ δ₂) δ₃ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ = min (min δ₁ δ₂) δ₃ / 2 := rfl
    linarith
  have hδ_lt₂ : δ < δ₂ := by
    have h1 : min (min δ₁ δ₂) δ₃ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : δ = min (min δ₁ δ₂) δ₃ / 2 := rfl
    linarith
  have hδ_lt₃ : δ < δ₃ := by
    have h1 : min (min δ₁ δ₂) δ₃ ≤ δ₃ := min_le_right _ _
    have h2 : δ = min (min δ₁ δ₂) δ₃ / 2 := rfl
    linarith
  have hcont : ContinuousOn γ (Icc 0 δ) := fun r hr =>
    (hdiff_on (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2])).continuousAt.continuousWithinAt
  have hdiffIoo : DifferentiableOn ℝ γ (Ioo 0 δ) := fun r hr =>
    (hdiff_on (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1.le]; linarith [hr.2])).differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope γ hδ_pos hcont hdiffIoo
  have hγδ : γ δ ≤ γ 0 := hle_on (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt₃)
  have hderiv_le : deriv γ c ≤ 0 := by
    rw [hce]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hderiv_pos : 0 < deriv γ c :=
    hpos_on (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2]) hc.1
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem plane_decomp (h : Plane) :
    h = h 0 • Pi.single 0 1 + h 1 • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem sndFDeriv_line {w : Plane → ℝ} {x₀ : Plane} (h : Plane)
    (hw : ContDiffAt ℝ ∞ w x₀) :
    (∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ => w (x₀ + t • h)) r) ∧
    (deriv (fun t : ℝ => w (x₀ + t • h)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => fderiv ℝ w (x₀ + t • h) h) ∧
    HasDerivAt (deriv (fun t : ℝ => w (x₀ + t • h)))
      (fderiv ℝ (fderiv ℝ w) x₀ h h) 0 := by
  have hw2 : ContDiffAt ℝ 2 w x₀ := hw.of_le (by decide)
  have hev_w : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 w y := hw2.eventually (by decide)
  have hev_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ w (x₀ + t • h) :=
    (tendsto_line_zero x₀ h).eventually (hev_w.mono fun y hy => hy.differentiableAt (by decide))
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r : ℝ => w (x₀ + r • h)) t :=
    hev_diff.mono fun t ht => (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x₀ h t)).differentiableAt
  have h2 : deriv (fun r : ℝ => w (x₀ + r • h)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => fderiv ℝ w (x₀ + t • h) h :=
    hev_diff.mono fun t ht => (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x₀ h t)).deriv
  have hfdiff : DifferentiableAt ℝ (fderiv ℝ w) x₀ :=
    (hw2.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
  have happ : HasFDerivAt (fun L : Plane →L[ℝ] ℝ => L h) (ContinuousLinearMap.apply ℝ ℝ h) (fderiv ℝ w x₀) :=
    (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt
  have hcomp_f : HasFDerivAt (fun y : Plane => fderiv ℝ w y h)
      ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ w) x₀)) x₀ :=
    happ.comp x₀ hfdiff.hasFDerivAt
  have hline0 : x₀ + (0 : ℝ) • h = x₀ := by simp
  have hcomp_f' : HasFDerivAt (fun y : Plane => fderiv ℝ w y h)
      ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ w) x₀)) (x₀ + (0 : ℝ) • h) := by
    rwa [hline0]
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ w (x₀ + t • h) h)
      (fderiv ℝ (fderiv ℝ w) x₀ h h) 0 := by
    have hcomp0 := hcomp_f'.comp_hasDerivAt 0 (hasDerivAt_line x₀ h 0)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hcomp0
    exact hcomp0
  exact ⟨h1, h2, hcomp.congr_of_eventuallyEq h2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem sndFDeriv_eq_quad {w : Plane → ℝ} {x₀ : Plane} (h : Plane)
    (hw : ContDiffAt ℝ ∞ w x₀) :
    fderiv ℝ (fderiv ℝ w) x₀ h h =
      h 0 ^ 2 * hessian w x₀ 0 0 +
      2 * h 0 * h 1 * hessian w x₀ 0 1 +
      h 1 ^ 2 * hessian w x₀ 1 1 := by
  have hw2 : ContDiffAt ℝ 2 w x₀ := hw.of_le (by decide)
  have hsym : hessian w x₀ 1 0 = hessian w x₀ 0 1 := by
    unfold hessian
    exact (hw2.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)
  conv_lhs => rw [plane_decomp h]
  simp only [map_add, map_smul, smul_eq_mul]
  change h 0 * (h 0 * hessian w x₀ 0 0 + h 1 * hessian w x₀ 1 0) +
    h 1 * (h 0 * hessian w x₀ 0 1 + h 1 * hessian w x₀ 1 1) = _
  rw [hsym]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem sndFDeriv_nonneg_of_convex {Ω : Set Plane} {a : Plane → ℝ} {x₀ : Plane}
    (ho : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hconv : ConvexOn ℝ Ω a) (ha : ContDiffOn ℝ ∞ a Ω)
    (h : Plane) :
    0 ≤ fderiv ℝ (fderiv ℝ a) x₀ h h := by
  have ha_at : ContDiffAt ℝ ∞ a x₀ := ha.contDiffAt (ho.mem_nhds hx₀)
  obtain ⟨hd_pos, _, hd2_pos⟩ := sndFDeriv_line h ha_at
  obtain ⟨hd_neg, _, hd2_neg⟩ := sndFDeriv_line (-h) ha_at
  let ψ : ℝ → ℝ := fun t => -(a (x₀ + t • h) + a (x₀ + t • (-h)) - 2 * a x₀)
  have hmax : IsLocalMax ψ 0 := by
    have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • h ∈ Ω :=
      (tendsto_line_zero x₀ h).eventually (ho.mem_nhds hx₀)
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • (-h) ∈ Ω :=
      (tendsto_line_zero x₀ (-h)).eventually (ho.mem_nhds hx₀)
    filter_upwards [hev1, hev2] with t ht1 ht2
    have hmid : (1 / 2 : ℝ) • (x₀ + t • h) + (1 / 2 : ℝ) • (x₀ + t • (-h)) = x₀ := by
      ext i; simp; ring
    have hc := hconv.2 ht1 ht2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid] at hc
    simp only [smul_eq_mul] at hc
    simp only [ψ, zero_smul, add_zero]
    linarith
  have hdiff_ψ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t := by
    filter_upwards [hd_pos, hd_neg] with t ht1 ht2
    exact ((ht1.add ht2).sub (differentiableAt_const _)).neg
  have hderiv_ψ : deriv ψ =ᶠ[𝓝 (0 : ℝ)]
      fun t => -(deriv (fun r => a (x₀ + r • h)) t + deriv (fun r => a (x₀ + r • (-h))) t) := by
    filter_upwards [hd_pos, hd_neg] with t ht1 ht2
    have hd : HasDerivAt ψ
        (-(deriv (fun r => a (x₀ + r • h)) t + deriv (fun r => a (x₀ + r • (-h))) t)) t := by
      have hsub := ((ht1.hasDerivAt.add ht2.hasDerivAt).sub (hasDerivAt_const t (2 * a x₀))).neg
      rw [sub_zero] at hsub
      exact hsub
    exact hd.deriv
  have hd2_ψ : HasDerivAt (deriv ψ)
      (-(fderiv ℝ (fderiv ℝ a) x₀ h h + fderiv ℝ (fderiv ℝ a) x₀ (-h) (-h))) 0 :=
    (hd2_pos.add hd2_neg).neg.congr_of_eventuallyEq hderiv_ψ
  have hle := second_deriv_nonpos_of_isLocalMax hmax hdiff_ψ hd2_ψ
  simp only [map_neg, neg_apply, neg_neg] at hle
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem det_strict_mono_2x2 {a00 a01 a11 p00 p01 p11 : ℝ}
    (ha_psd : ∀ u v : ℝ, 0 ≤ a00 * u ^ 2 + 2 * a01 * u * v + a11 * v ^ 2)
    (ha_det : 0 < a00 * a11 - a01 ^ 2)
    {ε : ℝ} (hε : 0 < ε)
    (hp_pd : ∀ u v : ℝ, 2 * ε * (u ^ 2 + v ^ 2) ≤ p00 * u ^ 2 + 2 * p01 * u * v + p11 * v ^ 2) :
    a00 * a11 - a01 ^ 2 < (a00 + p00) * (a11 + p11) - (a01 + p01) ^ 2 := by
  have ha00_nn : 0 ≤ a00 := by simpa using ha_psd 1 0
  have ha11_nn : 0 ≤ a11 := by simpa using ha_psd 0 1
  have ha00_pos : 0 < a00 := by
    by_contra h
    have h0 : a00 = 0 := by linarith
    rw [h0] at ha_det
    nlinarith
  have hp00_pos : 0 < p00 := by
    have h1 := hp_pd 1 0
    simp at h1
    linarith
  have hp_det : 0 < p00 * p11 - p01 ^ 2 := by
    have h2 := hp_pd p01 (-p00)
    have hsq : 0 < p01 ^ 2 + (-p00) ^ 2 := by
      rw [neg_sq]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp00_pos)
    have hpos : 0 < 2 * ε * (p01 ^ 2 + (-p00) ^ 2) := mul_pos (by linarith) hsq
    have h3 : p00 * (p00 * p11 - p01 ^ 2) =
        p00 * p01 ^ 2 + 2 * p01 * p01 * (-p00) + p11 * (-p00) ^ 2 := by ring
    nlinarith
  have hcross : 0 < a00 * p11 + a11 * p00 - 2 * a01 * p01 := by
    have hid : a00 * p00 * (a00 * p11 + a11 * p00 - 2 * a01 * p01) =
        (a00 * p01 - a01 * p00) ^ 2 + a00 ^ 2 * (p00 * p11 - p01 ^ 2) +
        p00 ^ 2 * (a00 * a11 - a01 ^ 2) := by ring
    have hrhs : 0 < (a00 * p01 - a01 * p00) ^ 2 + a00 ^ 2 * (p00 * p11 - p01 ^ 2) +
        p00 ^ 2 * (a00 * a11 - a01 ^ 2) :=
      add_pos_of_nonneg_of_pos
        (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hp_det.le))
        (mul_pos (sq_pos_of_pos hp00_pos) ha_det)
    exact (mul_pos_iff_of_pos_left (mul_pos ha00_pos hp00_pos)).mp (hid.symm ▸ hrhs)
  have hexp : (a00 + p00) * (a11 + p11) - (a01 + p01) ^ 2 =
      (a00 * a11 - a01 ^ 2) + (p00 * p11 - p01 ^ 2) +
      (a00 * p11 + a11 * p00 - 2 * a01 * p01) := by ring
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem comparison_le {Ω : Set Plane} {a b : Plane → ℝ} {K : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ha_cont : ContinuousOn a (closure Ω)) (hb_cont : ContinuousOn b (closure Ω))
    (ha_conv : ConvexOn ℝ Ω a)
    (ha_sm : ContDiffOn ℝ ∞ a Ω) (hb_sm : ContDiffOn ℝ ∞ b Ω)
    (hdet_eq : ∀ x ∈ Ω, (hessian a x).det = (hessian b x).det)
    (hdet_pos : ∀ x ∈ Ω, 0 < (hessian a x).det)
    (hbdy : ∀ y ∈ frontier Ω, a y - b y ≤ K) :
    ∀ x ∈ Ω, a x - b x ≤ K := by
  intro x hx
  have hcl_comp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hcl_ne : (closure Ω).Nonempty := ⟨x, subset_closure hx⟩
  have hq_cont : Continuous (fun z : Plane => z 0 ^ 2 + z 1 ^ 2) := by fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ closure Ω, z 0 ^ 2 + z 1 ^ 2 ≤ R := by
    obtain ⟨z₀, _, hz₀⟩ := hcl_comp.exists_isMaxOn hcl_ne hq_cont.continuousOn
    exact ⟨z₀ 0 ^ 2 + z₀ 1 ^ 2, fun z hz => hz₀ hz⟩
  have hR_nn : 0 ≤ R := le_trans (by positivity) (hR x (subset_closure hx))
  suffices hstep : ∀ ε : ℝ, 0 < ε → a x - b x ≤ K + ε * R by
    by_contra hlt
    push Not at hlt
    set δ := a x - b x - K
    have hδ : 0 < δ := by linarith
    have h := hstep (δ / (2 * (R + 1))) (by positivity)
    have hmul : δ / (2 * (R + 1)) * R ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  intro ε hε
  let g : Plane → ℝ := fun z => a z - b z + ε * (z 0 ^ 2 + z 1 ^ 2)
  have hg_cont : ContinuousOn g (closure Ω) :=
    (ha_cont.sub hb_cont).add (continuousOn_const.mul hq_cont.continuousOn)
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hcl_comp.exists_isMaxOn hcl_ne hg_cont
  have hx₀_not_in : x₀ ∉ Ω := by
    intro hx₀_in
    have ha_at : ContDiffAt ℝ ∞ a x₀ := ha_sm.contDiffAt (ho.mem_nhds hx₀_in)
    have hb_at : ContDiffAt ℝ ∞ b x₀ := hb_sm.contDiffAt (ho.mem_nhds hx₀_in)
    have ha2 : ContDiffAt ℝ 2 a x₀ := ha_at.of_le (by decide)
    have hb2 : ContDiffAt ℝ 2 b x₀ := hb_at.of_le (by decide)
    have hg_lmax : IsLocalMax g x₀ := by
      filter_upwards [ho.mem_nhds hx₀_in] with z hz
      exact hx₀_max (subset_closure hz)
    have hpd : ∀ u v : ℝ,
        2 * ε * (u ^ 2 + v ^ 2) ≤
          (hessian b x₀ 0 0 - hessian a x₀ 0 0) * u ^ 2 +
          2 * (hessian b x₀ 0 1 - hessian a x₀ 0 1) * u * v +
          (hessian b x₀ 1 1 - hessian a x₀ 1 1) * v ^ 2 := by
      intro u v
      let h : Plane := ![u, v]
      have hh0 : h 0 = u := rfl
      have hh1 : h 1 = v := rfl
      obtain ⟨hda, _, hd2a⟩ := sndFDeriv_line h ha_at
      obtain ⟨hdb, _, hd2b⟩ := sndFDeriv_line h hb_at
      let qL : ℝ → ℝ := fun r => ε * ((x₀ 0 + r * h 0) ^ 2 + (x₀ 1 + r * h 1) ^ 2)
      have hqL_d1 : ∀ r : ℝ, HasDerivAt qL
          (2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1)) r := by
        intro r
        have h0 : HasDerivAt (fun t : ℝ => (x₀ 0 + t * h 0) ^ 2)
            (2 * (x₀ 0 + r * h 0) * h 0) r := by
          have hl : HasDerivAt (fun t : ℝ => x₀ 0 + t * h 0) (1 * h 0) r :=
            ((hasDerivAt_id r).mul_const (h 0)).const_add (x₀ 0)
          have hp : HasDerivAt (fun t : ℝ => (x₀ 0 + t * h 0) ^ 2)
              (((2 : ℕ) : ℝ) * (x₀ 0 + r * h 0) ^ (2 - 1) * (1 * h 0)) r := hl.pow 2
          have heq : ((2 : ℕ) : ℝ) * (x₀ 0 + r * h 0) ^ (2 - 1) * (1 * h 0) =
              2 * (x₀ 0 + r * h 0) * h 0 := by norm_num
          rwa [heq] at hp
        have h1 : HasDerivAt (fun t : ℝ => (x₀ 1 + t * h 1) ^ 2)
            (2 * (x₀ 1 + r * h 1) * h 1) r := by
          have hl : HasDerivAt (fun t : ℝ => x₀ 1 + t * h 1) (1 * h 1) r :=
            ((hasDerivAt_id r).mul_const (h 1)).const_add (x₀ 1)
          have hp : HasDerivAt (fun t : ℝ => (x₀ 1 + t * h 1) ^ 2)
              (((2 : ℕ) : ℝ) * (x₀ 1 + r * h 1) ^ (2 - 1) * (1 * h 1)) r := hl.pow 2
          have heq : ((2 : ℕ) : ℝ) * (x₀ 1 + r * h 1) ^ (2 - 1) * (1 * h 1) =
              2 * (x₀ 1 + r * h 1) * h 1 := by norm_num
          rwa [heq] at hp
        have htot : HasDerivAt qL (ε * (2 * (x₀ 0 + r * h 0) * h 0 + 2 * (x₀ 1 + r * h 1) * h 1)) r :=
          (h0.add h1).const_mul ε
        have heq : ε * (2 * (x₀ 0 + r * h 0) * h 0 + 2 * (x₀ 1 + r * h 1) * h 1) =
            2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1) := by ring
        rwa [heq] at htot
      have hqL_d2 : HasDerivAt (deriv qL) (2 * ε * (h 0 ^ 2 + h 1 ^ 2)) 0 := by
        have hlin : HasDerivAt
            (fun r : ℝ => 2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1))
            (2 * ε * (h 0 ^ 2 + h 1 ^ 2)) 0 := by
          have ha0 : HasDerivAt (fun r : ℝ => (x₀ 0 + r * h 0) * h 0) (h 0 * h 0) 0 := by
            have hl : HasDerivAt (fun r : ℝ => x₀ 0 + r * h 0) (1 * h 0) 0 :=
              ((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_add (x₀ 0)
            simpa using hl.mul_const (h 0)
          have ha1 : HasDerivAt (fun r : ℝ => (x₀ 1 + r * h 1) * h 1) (h 1 * h 1) 0 := by
            have hl : HasDerivAt (fun r : ℝ => x₀ 1 + r * h 1) (1 * h 1) 0 :=
              ((hasDerivAt_id (0 : ℝ)).mul_const (h 1)).const_add (x₀ 1)
            simpa using hl.mul_const (h 1)
          have htot : HasDerivAt
              (fun r : ℝ => 2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1))
              (2 * ε * (h 0 * h 0 + h 1 * h 1)) 0 := (ha0.add ha1).const_mul (2 * ε)
          have heq : 2 * ε * (h 0 * h 0 + h 1 * h 1) = 2 * ε * (h 0 ^ 2 + h 1 ^ 2) := by ring
          rwa [heq] at htot
        exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (hqL_d1 r).deriv)
      have hgL_eq : (fun r : ℝ => g (x₀ + r • h)) =
          fun r => a (x₀ + r • h) - b (x₀ + r • h) + qL r := by
        ext r; simp [g, qL]
      have hgL_max : IsLocalMax (fun r : ℝ => g (x₀ + r • h)) 0 := by
        simpa [IsLocalMax, IsMaxFilter, zero_smul, add_zero] using
          (tendsto_line_zero x₀ h).eventually hg_lmax
      have hgL_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ => g (x₀ + t • h)) r := by
        rw [hgL_eq]
        filter_upwards [hda, hdb] with r hra hrb
        exact (hra.sub hrb).add (hqL_d1 r).differentiableAt
      have hgL_d1 : deriv (fun t : ℝ => g (x₀ + t • h)) =ᶠ[𝓝 (0 : ℝ)]
          fun r => deriv (fun t => a (x₀ + t • h)) r -
            deriv (fun t => b (x₀ + t • h)) r + deriv qL r := by
        rw [hgL_eq]
        filter_upwards [hda, hdb] with r hra hrb
        exact ((hra.hasDerivAt.sub hrb.hasDerivAt).add (hqL_d1 r).differentiableAt.hasDerivAt).deriv
      have hgL_d2 : HasDerivAt (deriv (fun t : ℝ => g (x₀ + t • h)))
          (fderiv ℝ (fderiv ℝ a) x₀ h h - fderiv ℝ (fderiv ℝ b) x₀ h h +
            2 * ε * (h 0 ^ 2 + h 1 ^ 2)) 0 :=
        ((hd2a.sub hd2b).add hqL_d2).congr_of_eventuallyEq hgL_d1
      have hle0 := second_deriv_nonpos_of_isLocalMax hgL_max hgL_diff hgL_d2
      rw [sndFDeriv_eq_quad h ha_at, sndFDeriv_eq_quad h hb_at, hh0, hh1] at hle0
      linarith
    have ha_psd : ∀ u v : ℝ,
        0 ≤ hessian a x₀ 0 0 * u ^ 2 + 2 * hessian a x₀ 0 1 * u * v + hessian a x₀ 1 1 * v ^ 2 := by
      intro u v
      let h : Plane := ![u, v]
      have hnn := sndFDeriv_nonneg_of_convex ho hx₀_in ha_conv ha_sm h
      rw [sndFDeriv_eq_quad h ha_at] at hnn
      have hh0 : h 0 = u := rfl
      have hh1 : h 1 = v := rfl
      rw [hh0, hh1] at hnn
      linarith
    have hasym : hessian a x₀ 1 0 = hessian a x₀ 0 1 := by
      unfold hessian
      exact (ha2.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)
    have hbsym : hessian b x₀ 1 0 = hessian b x₀ 0 1 := by
      unfold hessian
      exact (hb2.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)
    have hdetA : (hessian a x₀).det = hessian a x₀ 0 0 * hessian a x₀ 1 1 - hessian a x₀ 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, hasym]; ring
    have hdetB : (hessian b x₀).det = hessian b x₀ 0 0 * hessian b x₀ 1 1 - hessian b x₀ 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, hbsym]; ring
    have hstrict := det_strict_mono_2x2 ha_psd (by rw [← hdetA]; exact hdet_pos x₀ hx₀_in) hε hpd
    have hdet_eq0 := hdet_eq x₀ hx₀_in
    rw [hdetA, hdetB] at hdet_eq0
    have hrew : (hessian a x₀ 0 0 + (hessian b x₀ 0 0 - hessian a x₀ 0 0)) *
        (hessian a x₀ 1 1 + (hessian b x₀ 1 1 - hessian a x₀ 1 1)) -
        (hessian a x₀ 0 1 + (hessian b x₀ 0 1 - hessian a x₀ 0 1)) ^ 2 =
        hessian b x₀ 0 0 * hessian b x₀ 1 1 - hessian b x₀ 0 1 ^ 2 := by ring
    linarith
  have hx₀_fr : x₀ ∈ frontier Ω := by
    rw [frontier, ho.interior_eq]
    exact ⟨hx₀_cl, hx₀_not_in⟩
  have hgx : g x ≤ g x₀ := hx₀_max (subset_closure hx)
  have hq_nn : 0 ≤ ε * (x 0 ^ 2 + x 1 ^ 2) := by positivity
  have hbdy0 : a x₀ - b x₀ ≤ K := hbdy x₀ hx₀_fr
  have hq0 : ε * (x₀ 0 ^ 2 + x₀ 1 ^ 2) ≤ ε * R :=
    mul_le_mul_of_nonneg_left (hR x₀ hx₀_cl) hε.le
  dsimp [g] at hgx
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
theorem hessian_const_mul {Ω : Set Plane} {u : Plane → ℝ} {c : ℝ} {x : Plane}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hu : ContDiffOn ℝ ∞ u Ω) :
    hessian (fun y => c * u y) x = c • hessian u x := by
  have hev : (fun y => fderiv ℝ (fun z => c * u z) y) =ᶠ[𝓝 x] fun y => c • fderiv ℝ u y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have hu2y : ContDiffAt ℝ 2 u y := (hu.contDiffAt (ho.mem_nhds hy)).of_le (by decide)
    have hdiff : DifferentiableAt ℝ u y := hu2y.differentiableAt (by decide)
    exact fderiv_const_mul hdiff c
  have hu2 : ContDiffAt ℝ 2 u x := (hu.contDiffAt (ho.mem_nhds hx)).of_le (by decide)
  have hfdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu2.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
  have h2 : fderiv ℝ (fun y => fderiv ℝ (fun z => c * u z) y) x =
      c • fderiv ℝ (fun y => fderiv ℝ u y) x := by
    rw [hev.fderiv_eq]
    exact fderiv_const_smul hfdiff c
  ext i j
  simp only [hessian, h2, Matrix.smul_apply]
  rfl


/-- the gradient in coordinates -/
noncomputable def grad (w : Plane → ℝ) (x : Plane) : Plane := fun i => fderiv ℝ w x (Pi.single i 1)

noncomputable def T : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

theorem grad_hasFDerivAt {w : Plane → ℝ} {x : Plane} (hw : ContDiffAt ℝ ∞ w x) :
    HasFDerivAt (grad w) (T.comp (fderiv ℝ (fderiv ℝ w) x)) x := by
  have hw2 : ContDiffAt ℝ 2 w x := hw.of_le (by decide)
  have h : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw2.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
  exact T.hasFDerivAt.comp x h.hasFDerivAt

theorem det_grad (w : Plane → ℝ) (x : Plane) :
    (T.comp (fderiv ℝ (fderiv ℝ w) x)).det = (hessian w x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
  congr 1

theorem hessian_symm {w : Plane → ℝ} {x : Plane} (hw : ContDiffAt ℝ ∞ w x) :
    hessian w x 1 0 = hessian w x 0 1 := by
  have hw2 : ContDiffAt ℝ 2 w x := hw.of_le (by decide)
  unfold hessian
  exact (hw2.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)

theorem hessian_sub {u v : Plane → ℝ} {x : Plane} (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) : hessian (fun y => u y - v y) x = hessian u x - hessian v x := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by decide)
  have hv2 : ContDiffAt ℝ 2 v x := hv.of_le (by decide)
  have hev : (fun y => fderiv ℝ (fun z => u z - v z) y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u y - fderiv ℝ v y := by
    filter_upwards [hu2.eventually (by decide), hv2.eventually (by decide)] with y h1 h2
    exact fderiv_fun_sub (h1.differentiableAt (by decide)) (h2.differentiableAt (by decide))
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu2.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
  have h2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv2.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
  have h3 : fderiv ℝ (fun y => fderiv ℝ (fun z => u z - v z) y) x =
      fderiv ℝ (fun y => fderiv ℝ u y) x - fderiv ℝ (fun y => fderiv ℝ v y) x := by
    rw [hev.fderiv_eq]
    exact fderiv_fun_sub h1 h2
  ext i j
  simp only [hessian, h3, Matrix.sub_apply]
  rfl

theorem det_psd {a b c : ℝ} (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ a * c - b ^ 2 := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  refine ⟨ha, hc, ?_⟩
  by_contra hn
  push Not at hn
  rcases ha.eq_or_lt with h0 | h0
  · have := h (-(c + 1)) b
    rw [← h0] at this hn
    have hb : 0 < b ^ 2 := by nlinarith
    nlinarith [mul_nonneg hc hb.le]
  · have := h (-b) a
    nlinarith

/-- superadditivity of the determinant on positive semidefinite `2 × 2` matrices -/
theorem det_superadd {a b c p q r : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2)
    (h' : ∀ x y : ℝ, 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2) :
    (a * c - b ^ 2) + (p * r - q ^ 2) ≤ (a + p) * (c + r) - (b + q) ^ 2 := by
  obtain ⟨ha, hc, hd⟩ := det_psd h
  obtain ⟨hp, hr, hd'⟩ := det_psd h'
  have key : 2 * (b * q) ≤ a * r + c * p := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    have h1 : b ^ 2 * q ^ 2 ≤ (a * c) * (p * r) :=
      mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (a * r - c * p)]
  nlinarith

/-- Alexandrov-Bakelman estimate: one-sided form. -/
theorem abp_one {Ω : Set Plane} {u v : Plane → ℝ} {R : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : 0 < R)
    (hRΩ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ i, |x i - y i| ≤ R)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω))
    (hv : ConvexOn ℝ Ω v)
    (hus : ContDiffOn ℝ ∞ u Ω) (hvs : ContDiffOn ℝ ∞ v Ω)
    (hbd : EqOn u v (frontier Ω)) {x₀ : Plane} (hx₀ : x₀ ∈ Ω) (hM : 0 < v x₀ - u x₀) :
    ENNReal.ofReal (((v x₀ - u x₀) / R) ^ 2) ≤
      ∫⁻ x in Ω, ENNReal.ofReal |(hessian u x).det - (hessian v x).det| := by
  set M := v x₀ - u x₀ with hMdef
  let w : Plane → ℝ := fun y => u y - v y
  have hws : ContDiffOn ℝ ∞ w Ω := hus.sub hvs
  have hwat : ∀ x ∈ Ω, ContDiffAt ℝ ∞ w x := fun x hx => hws.contDiffAt (ho.mem_nhds hx)
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  let S : Set Plane := {z | z ∈ Ω ∧ ∀ h : Plane, 0 ≤ fderiv ℝ (fderiv ℝ w) z h h}
  have hS : MeasurableSet S := by
    have hc : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ w) z) Ω :=
      ((hws.fderiv_of_isOpen ho (m := ∞) (by decide)).continuousOn_fderiv_of_isOpen ho (by decide))
    have hcl' : IsClosed {B : Plane →L[ℝ] Plane →L[ℝ] ℝ | ∀ h : Plane, 0 ≤ B h h} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun h => isClosed_le continuous_const (by fun_prop)
    obtain ⟨C, hC, hCe⟩ := (continuousOn_iff_isClosed.mp hc) _ hcl'
    have : S = C ∩ Ω := by
      rw [← hCe]; ext z; simp [S, and_comm]
    rw [this]
    exact hC.measurableSet.inter ho.measurableSet
  have hsub : Metric.ball (0 : Plane) (M / (2 * R)) ⊆ grad w '' S := by
    intro p hp
    have hp' : ∀ i, |p i| < M / (2 * R) := by
      intro i
      have := (norm_le_pi_norm p i).trans_lt (mem_ball_zero_iff.mp hp)
      simpa using this
    let L : Plane →L[ℝ] ℝ := p 0 • ContinuousLinearMap.proj 0 + p 1 • ContinuousLinearMap.proj 1
    have hL : ∀ y, L y = p 0 * y 0 + p 1 * y 1 := fun y => by simp [L]
    have hgc : ContinuousOn (fun y => w y - L y) (closure Ω) :=
      (huc.sub hvc).sub L.continuous.continuousOn
    obtain ⟨z, hz, hzm⟩ := hcl.exists_isMinOn ⟨x₀, subset_closure hx₀⟩ hgc
    have hz0 : w z - L z ≤ w x₀ - L x₀ := hzm (subset_closure hx₀)
    have hzΩ : z ∈ Ω := by
      by_contra hn
      have hzf : z ∈ frontier Ω := by rw [frontier, ho.interior_eq]; exact ⟨hz, hn⟩
      have h1 : w z = 0 := by simp [w, hbd hzf]
      have h2 : w x₀ = -M := by simp [w, hMdef]
      have h3 := hRΩ z hz x₀ (subset_closure hx₀)
      rw [h1, h2, hL, hL] at hz0
      have h4 : ∀ i, p i * (z i - x₀ i) < M / 2 + 0 ∨ p i * (z i - x₀ i) ≤ |p i| * R := fun i =>
        Or.inr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h3 i) (abs_nonneg _)))
      have h5 : ∀ i, p i * (z i - x₀ i) < M / 2 := by
        intro i
        have e1 : p i * (z i - x₀ i) ≤ |p i| * R :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h3 i) (abs_nonneg _))
        have e2 : |p i| * R < M / (2 * R) * R := mul_lt_mul_of_pos_right (hp' i) hR
        have e3 : M / (2 * R) * R = M / 2 := by field_simp
        linarith
      have h6 := h5 0
      have h7 := h5 1
      nlinarith
    have hzat := hwat z hzΩ
    have hlm : IsLocalMin (fun y => w y - L y) z := by
      filter_upwards [ho.mem_nhds hzΩ] with y hy
      exact hzm (subset_closure hy)
    have hdw : DifferentiableAt ℝ w z := hzat.differentiableAt (by simp)
    have hgr : fderiv ℝ w z = L := by
      have h1 := hlm.fderiv_eq_zero
      rw [fderiv_fun_sub hdw L.differentiableAt, L.fderiv] at h1
      exact sub_eq_zero.mp h1
    refine ⟨z, ⟨hzΩ, fun h => ?_⟩, ?_⟩
    · obtain ⟨e1, e2, e3⟩ := sndFDeriv_line h hzat
      let ψ : ℝ → ℝ := fun t => -(w (z + t • h)) + L (z + t • h)
      have hLd : ∀ t, HasDerivAt (fun t : ℝ => L (z + t • h)) (L h) t := fun t =>
        L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z h t)
      have hm : IsLocalMax ψ 0 := by
        have h0 : z + (0 : ℝ) • h = z := by simp
        filter_upwards [(tendsto_line_zero z h).eventually hlm] with t ht
        simp only [ψ, h0]
        linarith
      have hdψ : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t := by
        filter_upwards [e1] with t ht
        exact ht.neg.add (hLd t).differentiableAt
      have hdψ' : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun t => -(deriv (fun r => w (z + r • h)) t) + L h := by
        filter_upwards [e1] with t ht
        exact (ht.hasDerivAt.neg.add (hLd t)).deriv
      have h2 := second_deriv_nonpos_of_isLocalMax hm hdψ
        ((e3.neg.add_const (L h)).congr_of_eventuallyEq hdψ')
      linarith
    · ext i
      simp only [grad, hgr, hL]
      fin_cases i <;> simp
  have hvol : volume (Metric.ball (0 : Plane) (M / (2 * R))) = ENNReal.ofReal ((M / R) ^ 2) := by
    rw [Real.volume_pi_ball _ (by positivity)]
    congr 1
    simp only [Fintype.card_fin]
    congr 1
    field_simp
  calc ENNReal.ofReal ((M / R) ^ 2) = volume (Metric.ball (0 : Plane) (M / (2 * R))) := hvol.symm
    _ ≤ volume (grad w '' S) := measure_mono hsub
    _ ≤ ∫⁻ x in S, ENNReal.ofReal |(T.comp (fderiv ℝ (fderiv ℝ w) x)).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv volume hS
          fun x hx => (grad_hasFDerivAt (hwat x hx.1)).hasFDerivWithinAt
    _ ≤ ∫⁻ x in S, ENNReal.ofReal |(hessian u x).det - (hessian v x).det| := by
        refine setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal ?_
        have hua := hus.contDiffAt (ho.mem_nhds hx.1)
        have hva := hvs.contDiffAt (ho.mem_nhds hx.1)
        rw [det_grad]
        have hq : ∀ s t : ℝ, 0 ≤ hessian w x 0 0 * s ^ 2 + 2 * hessian w x 0 1 * s * t +
            hessian w x 1 1 * t ^ 2 := by
          intro s t
          have := hx.2 ![s, t]
          rw [sndFDeriv_eq_quad _ (hwat x hx.1)] at this
          simp at this
          linarith
        have hq' : ∀ s t : ℝ, 0 ≤ hessian v x 0 0 * s ^ 2 + 2 * hessian v x 0 1 * s * t +
            hessian v x 1 1 * t ^ 2 := by
          intro s t
          have := sndFDeriv_nonneg_of_convex ho hx.1 hv hvs ![s, t]
          rw [sndFDeriv_eq_quad _ hva] at this
          simp at this
          linarith
        have hs := det_superadd hq' hq
        have hw : hessian w x = hessian u x - hessian v x := hessian_sub hua hva
        have hdw := (det_psd hq).2.2
        have e1 : (hessian w x).det = hessian w x 0 0 * hessian w x 1 1 - hessian w x 0 1 ^ 2 := by
          rw [Matrix.det_fin_two, hessian_symm (hwat x hx.1)]; ring
        have e2 : (hessian u x).det = hessian u x 0 0 * hessian u x 1 1 - hessian u x 0 1 ^ 2 := by
          rw [Matrix.det_fin_two, hessian_symm hua]; ring
        have e3 : (hessian v x).det = hessian v x 0 0 * hessian v x 1 1 - hessian v x 0 1 ^ 2 := by
          rw [Matrix.det_fin_two, hessian_symm hva]; ring
        rw [abs_of_nonneg (by rw [e1]; exact hdw)]
        refine le_trans ?_ (le_abs_self _)
        rw [e1, e2, e3]
        have f0 : hessian u x 0 0 = hessian v x 0 0 + hessian w x 0 0 := by rw [hw]; simp
        have f1 : hessian u x 1 1 = hessian v x 1 1 + hessian w x 1 1 := by rw [hw]; simp
        have f2 : hessian u x 0 1 = hessian v x 0 1 + hessian w x 0 1 := by rw [hw]; simp
        rw [f0, f1, f2]
        linarith
    _ ≤ ∫⁻ x in Ω, ENNReal.ofReal |(hessian u x).det - (hessian v x).det| :=
        lintegral_mono_set fun x hx => hx.1


/-- Alexandrov-Bakelman estimate, two-sided. -/
theorem abp {Ω : Set Plane} {u v : Plane → ℝ} {R δ : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : 0 < R)
    (hRΩ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ i, |x i - y i| ≤ R)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω))
    (hu : ConvexOn ℝ Ω u) (hv : ConvexOn ℝ Ω v)
    (hus : ContDiffOn ℝ ∞ u Ω) (hvs : ContDiffOn ℝ ∞ v Ω)
    (hbd : EqOn u v (frontier Ω)) (hδ : 0 ≤ δ)
    (hint : ∫⁻ x in Ω, ENNReal.ofReal |(hessian u x).det - (hessian v x).det| ≤ ENNReal.ofReal δ)
    {x₀ : Plane} (hx₀ : x₀ ∈ Ω) : |u x₀ - v x₀| ≤ R * Real.sqrt δ := by
  have key : ∀ M : ℝ, 0 < M → ENNReal.ofReal ((M / R) ^ 2) ≤ ENNReal.ofReal δ →
      M ≤ R * Real.sqrt δ := by
    intro M hM h
    have h1 := (ENNReal.ofReal_le_ofReal_iff hδ).mp h
    have h2 : M / R ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le h1
    rw [div_le_iff₀ hR] at h2
    linarith
  rcases lt_trichotomy (u x₀ - v x₀) 0 with h | h | h
  · rw [abs_of_neg h, neg_sub]
    exact key _ (by linarith)
      ((abp_one ho hb hR hRΩ huc hvc hv hus hvs hbd hx₀ (by linarith)).trans hint)
  · rw [h, abs_zero]; positivity
  · rw [abs_of_pos h]
    refine key _ h ((abp_one ho hb hR hRΩ hvc huc hu hvs hus hbd.symm hx₀ h).trans ?_)
    simpa only [abs_sub_comm] using hint

/-- admissible densities: smooth, positive, of finite mass -/
def Adm (Ω : Set Plane) (f : Plane → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f Ω ∧ (∀ x ∈ Ω, 0 < f x) ∧ ∫⁻ x in Ω, ENNReal.ofReal (f x) < ⊤

/-- the mass distance of two densities -/
noncomputable def gap (Ω : Set Plane) (f g : Plane → ℝ) : ENNReal :=
  ∫⁻ x in Ω, ENNReal.ofReal |f x - g x|

/-- the classical existence theorem for densities of finite mass, with interior regularity -/
def Existence (Ω : Set Plane) (φ : Plane → ℝ) : Prop :=
  ∀ f, Adm Ω f → ∃ u, solves Ω f φ u 1

/-- `v` is a family of solutions for the density `f` -/
def Family (Ω : Set Plane) (f φ : Plane → ℝ) (v : ℝ → Plane → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → solves Ω f φ (v t) t

/-- third difference in the parameter at `x₀` larger than `K h ^ 3` somewhere in `[1, 2]` -/
def Rough (x₀ : Plane) (K : ℝ) (v : ℝ → Plane → ℝ) : Prop :=
  ∃ t h : ℝ, 1 ≤ t ∧ 0 < h ∧ t + 3 * h ≤ 2 ∧
    K * h ^ 3 < |v (t + 3 * h) x₀ - 3 * v (t + 2 * h) x₀ + 3 * v (t + h) x₀ - v t x₀|

/-- one step: a small change of mass off a compact set makes the third difference large -/
def Flip (Ω : Set Plane) (φ : Plane → ℝ) (x₀ : Plane) : Prop :=
  ∀ f, Adm Ω f → ∀ C : Set Plane, IsCompact C → C ⊆ Ω → ∀ η : ℝ, 0 < η → ∀ K : ℝ,
    ∃ g, Adm Ω g ∧ EqOn g f C ∧ gap Ω g f ≤ ENNReal.ofReal η ∧
      ∀ v, Family Ω g φ v → Rough x₀ K v

theorem family_exists {Ω : Set Plane} {φ f : Plane → ℝ} (hE : Existence Ω φ) (hf : Adm Ω f) :
    ∃ v, Family Ω f φ v := by
  have h : ∀ t : ℝ, ∃ u, 0 < t → solves Ω f φ u t := by
    intro t
    by_cases ht : 0 < t
    · have ha : Adm Ω (fun x => t * f x) := by
        refine ⟨contDiffOn_const.mul hf.1, fun x hx => mul_pos ht (hf.2.1 x hx), ?_⟩
        simp_rw [ENNReal.ofReal_mul ht.le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2
      obtain ⟨u, h1, h2, h3, h4, h5⟩ := hE _ ha
      exact ⟨u, fun _ => ⟨h1, h2, h3, h4, fun x hx => by rw [h5 x hx, one_mul]⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose v hv using h
  exact ⟨v, hv⟩

/-- stability of solutions in the mass distance -/
theorem stab {Ω : Set Plane} {φ f g u v : Plane → ℝ} {R δ t : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hR : 0 < R)
    (hRΩ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ i, |x i - y i| ≤ R)
    (ht : 0 < t) (hu : solves Ω f φ u t) (hv : solves Ω g φ v t) (hδ : 0 ≤ δ)
    (hg : gap Ω f g ≤ ENNReal.ofReal δ) {x₀ : Plane} (hx₀ : x₀ ∈ Ω) :
    |u x₀ - v x₀| ≤ R * Real.sqrt (t * δ) := by
  refine abp ho hb hR hRΩ hu.1 hv.1 hu.2.1 hv.2.1 hu.2.2.1 hv.2.2.1
    (fun x hx => (hu.2.2.2.1 hx).trans (hv.2.2.2.1 hx).symm) (by positivity) ?_ hx₀
  calc ∫⁻ x in Ω, ENNReal.ofReal |(hessian u x).det - (hessian v x).det|
      = ∫⁻ x in Ω, ENNReal.ofReal t * ENNReal.ofReal |f x - g x| := by
        refine setLIntegral_congr_fun ho.measurableSet fun x hx => ?_
        rw [hu.2.2.2.2 x hx, hv.2.2.2.2 x hx, ← mul_sub, abs_mul, abs_of_pos ht,
          ENNReal.ofReal_mul ht.le]
    _ = ENNReal.ofReal t * gap Ω f g := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (t * δ) := (ENNReal.ofReal_mul ht.le).symm

/-- uniqueness is automatic, so the premise of the statement is only existence -/
theorem premise {Ω : Set Plane} {φ f : Plane → ℝ} {v : ℝ → Plane → ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hRΩ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ i, |x i - y i| ≤ R) (hv : Family Ω f φ v) :
    ∀ t : ℝ, 0 < t → solves Ω f φ (v t) t ∧
      ∀ w : Plane → ℝ, solves Ω f φ w t → EqOn w (v t) (closure Ω) := by
  refine fun t ht => ⟨hv t ht, fun w hw x hx => ?_⟩
  by_cases hxΩ : x ∈ Ω
  · have h := stab (δ := 0) ho hb hR hRΩ ht hw (hv t ht) le_rfl (by simp [gap]) hxΩ
    simp only [mul_zero, Real.sqrt_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  · have hf : x ∈ frontier Ω := by rw [frontier, ho.interior_eq]; exact ⟨hx, hxΩ⟩
    exact (hw.2.2.2.1 hf).trans ((hv t ht).2.2.2.1 hf).symm

/-- roughness survives small changes of mass -/
theorem rough_open {Ω : Set Plane} {φ f : Plane → ℝ} {v : ℝ → Plane → ℝ} {K : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hRΩ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ i, |x i - y i| ≤ R) (hv : Family Ω f φ v)
    {x₀ : Plane} (hx₀ : x₀ ∈ Ω) (h : Rough x₀ K v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, gap Ω g f ≤ ENNReal.ofReal δ → ∀ w, Family Ω g φ w → Rough x₀ K w := by
  obtain ⟨t, h, ht, hh, hth, hK⟩ := h
  set A := |v (t + 3 * h) x₀ - 3 * v (t + 2 * h) x₀ + 3 * v (t + h) x₀ - v t x₀| with hA
  let e := (A - K * h ^ 3) / 16
  have he : 0 < e := by simp only [e]; linarith
  refine ⟨(e / R) ^ 2 / 2, by positivity, fun g hg w hw => ⟨t, h, ht, hh, hth, ?_⟩⟩
  have hs : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → |w s x₀ - v s x₀| ≤ e := by
    intro s h1 h2
    refine (stab ho hb hR hRΩ (by linarith) (hw s (by linarith)) (hv s (by linarith))
      (by positivity) hg hx₀).trans ?_
    have : Real.sqrt (s * ((e / R) ^ 2 / 2)) ≤ e / R := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (e / R)]
    calc R * Real.sqrt (s * ((e / R) ^ 2 / 2)) ≤ R * (e / R) := by gcongr
      _ = e := by field_simp
  have h0 := abs_le.mp (hs t ht (by linarith))
  have h1 := abs_le.mp (hs (t + h) (by linarith) (by linarith))
  have h2 := abs_le.mp (hs (t + 2 * h) (by linarith) (by linarith))
  have h3 := abs_le.mp (hs (t + 3 * h) (by linarith) (by linarith))
  have hd : A - |w (t + 3 * h) x₀ - 3 * w (t + 2 * h) x₀ + 3 * w (t + h) x₀ - w t x₀| ≤ 8 * e := by
    refine (abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have : 16 * e = A - K * h ^ 3 := by simp only [e]; ring
  linarith

/-- a smooth function has third differences of order `h ^ 3` -/
theorem third_diff {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0)) :
    ∃ K : ℝ, ∀ t h : ℝ, 1 ≤ t → 0 < h → t + 3 * h ≤ 2 →
      |F (t + 3 * h) - 3 * F (t + 2 * h) + 3 * F (t + h) - F t| ≤ K * h ^ 3 := by
  have h1 : ContDiffOn ℝ ∞ (deriv F) (Ioi 0) := hF.deriv_of_isOpen isOpen_Ioi (by decide)
  have h2 : ContDiffOn ℝ ∞ (deriv (deriv F)) (Ioi 0) := h1.deriv_of_isOpen isOpen_Ioi (by decide)
  have h3 : ContDiffOn ℝ ∞ (deriv (deriv (deriv F))) (Ioi 0) :=
    h2.deriv_of_isOpen isOpen_Ioi (by decide)
  have dd : ∀ {G : ℝ → ℝ}, ContDiffOn ℝ ∞ G (Ioi 0) → ∀ x : ℝ, 0 < x → HasDerivAt G (deriv G x) x :=
    fun hG x hx => ((hG.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h3.continuousOn.mono (fun x (hx : x ∈ Icc (1 : ℝ) 2) => (by linarith [hx.1] : (0 : ℝ) < x)))
  refine ⟨K, fun t h ht hh hth => ?_⟩
  have sh : ∀ {G : ℝ → ℝ}, ContDiffOn ℝ ∞ G (Ioi 0) → ∀ c : ℝ, 0 ≤ c → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun s => G (s + c)) (deriv G (x + c)) x := fun hG c hc x hx =>
    (dd hG (x + c) (by linarith)).comp_add_const x c
  have mv : ∀ (G G' : ℝ → ℝ) (a : ℝ), 0 < a → (∀ x : ℝ, 0 < x → HasDerivAt G (G' x) x) →
      ∃ c, a < c ∧ c < a + h ∧ G (a + h) - G a = h * G' c := by
    intro G G' a ha hG
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope G G' (by linarith : a < a + h)
      (fun x hx => (hG x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hG x (by linarith [hx.1]))
    refine ⟨c, hc.1, hc.2, ?_⟩
    rw [e, add_sub_cancel_left, mul_div_cancel₀ _ hh.ne']
  obtain ⟨a, ha1, ha2, ea⟩ := mv (fun s => F (s + 2 * h) - 2 * F (s + h) + F (s + 0))
    (fun s => deriv F (s + 2 * h) - 2 * deriv F (s + h) + deriv F (s + 0)) t (by linarith)
    (fun x hx => ((sh hF _ (by linarith) x hx).sub ((sh hF _ hh.le x hx).const_mul 2)).add
      (sh hF 0 le_rfl x hx))
  obtain ⟨b, hb1, hb2, eb⟩ := mv (fun s => deriv F (s + h) - deriv F (s + 0))
    (fun s => deriv (deriv F) (s + h) - deriv (deriv F) (s + 0)) a (by linarith)
    (fun x hx => (sh h1 _ hh.le x hx).sub (sh h1 0 le_rfl x hx))
  obtain ⟨c, hc1, hc2, ec⟩ := mv (deriv (deriv F)) (deriv (deriv (deriv F))) b (by linarith)
    (fun x hx => dd h2 x hx)
  simp only [add_zero] at ea eb
  have e1 : t + h + 2 * h = t + 3 * h := by ring
  have e2 : t + h + h = t + 2 * h := by ring
  have e3 : a + h + h = a + 2 * h := by ring
  rw [e1, e2] at ea
  rw [e3] at eb
  have hfin : F (t + 3 * h) - 3 * F (t + 2 * h) + 3 * F (t + h) - F t =
      h ^ 3 * deriv (deriv (deriv F)) c := by
    have : F (t + 3 * h) - 3 * F (t + 2 * h) + 3 * F (t + h) - F t =
      h * (h * (h * deriv (deriv (deriv F)) c)) := by
      rw [← ec, ← eb]; linarith
    rw [this]; ring
  rw [hfin, abs_mul, abs_of_pos (by positivity), mul_comm]
  have := hK c ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs] at this
  gcongr


/-! ### Density one: perturbing the boundary data -/

/-- `m`-th forward difference with step `h` -/
def diff (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, F => F
  | m + 1, F => diff h m (fun s => F (s + h) - F s)

theorem iter_deriv_smooth {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (m : ℕ) :
    ContDiffOn ℝ ∞ (deriv^[m] F) (Ioi 0) := by
  induction m with
  | zero => exact hF
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv_of_isOpen isOpen_Ioi (by decide)

theorem smooth_hasDeriv {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt G (deriv G x) x :=
  ((hG.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem iter_deriv_shift {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0)) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∀ s : ℝ, 0 < s → deriv^[m] (fun s => F (s + h) - F s) s =
      deriv^[m] F (s + h) - deriv^[m] F s := by
  induction m with
  | zero => exact fun s _ => rfl
  | succ m ih =>
    intro s hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have he : deriv^[m] (fun s => F (s + h) - F s) =ᶠ[𝓝 s]
        fun s => deriv^[m] F (s + h) - deriv^[m] F s := by
      filter_upwards [Ioi_mem_nhds hs] with x hx using ih x hx
    rw [he.deriv_eq]
    exact (((smooth_hasDeriv (iter_deriv_smooth hF m) (by linarith : 0 < s + h)).comp_add_const s h).sub
      (smooth_hasDeriv (iter_deriv_smooth hF m) hs)).deriv

theorem diff_eq {h : ℝ} (hh : 0 < h) (m : ℕ) : ∀ (F : ℝ → ℝ), ContDiffOn ℝ ∞ F (Ioi 0) →
    ∀ t : ℝ, 0 < t → ∃ c : ℝ, t ≤ c ∧ c ≤ t + m * h ∧ diff h m F t = h ^ m * deriv^[m] F c := by
  induction m with
  | zero => exact fun F _ t _ => ⟨t, le_rfl, by simp, by simp [diff]⟩
  | succ m ih =>
    intro F hF t ht
    have hsh : ContDiffOn ℝ ∞ (fun s => F (s + h)) (Ioi 0) :=
      hF.comp (contDiffOn_id.add contDiffOn_const) fun x (hx : 0 < x) => by
        simp only [mem_Ioi]; linarith
    obtain ⟨c, h1, h2, h3⟩ := ih _ (hsh.sub hF) t ht
    have hc : 0 < c := by linarith
    obtain ⟨d, hd, e⟩ := exists_hasDerivAt_eq_slope (deriv^[m] F) (deriv^[m + 1] F)
      (by linarith : c < c + h)
      (fun x hx => (smooth_hasDeriv (iter_deriv_smooth hF m)
        (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [Function.iterate_succ_apply']
        exact smooth_hasDeriv (iter_deriv_smooth hF m) (by linarith [hx.1]))
    refine ⟨d, by linarith [hd.1], ?_, ?_⟩
    · push_cast; linarith [hd.2]
    · rw [add_sub_cancel_left] at e
      simp only [diff]
      rw [h3, iter_deriv_shift hF hh m c hc, e]
      field_simp
      ring

/-- a smooth function has `m`-th differences of order `h ^ m` -/
theorem diff_bound {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (m : ℕ) :
    ∃ K : ℝ, ∀ t h : ℝ, 1 ≤ t → 0 < h → t + m * h ≤ 2 → |diff h m F t| ≤ K * h ^ m := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((iter_deriv_smooth hF m).continuousOn.mono
      (fun x (hx : x ∈ Icc (1 : ℝ) 2) => (by linarith [hx.1] : (0 : ℝ) < x)))
  refine ⟨K, fun t h ht hh hth => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := diff_eq hh m F hF t (by linarith)
  have := hK c ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs] at this
  rw [h3, abs_mul, abs_of_pos (by positivity), mul_comm]
  gcongr

theorem diff_close {h e : ℝ} (hh : 0 < h) (m : ℕ) : ∀ (F G : ℝ → ℝ) (t : ℝ),
    (∀ s, t ≤ s → s ≤ t + m * h → |F s - G s| ≤ e) → |diff h m F t - diff h m G t| ≤ 2 ^ m * e := by
  induction m generalizing e with
  | zero => intro F G t H; simpa [diff] using H t le_rfl (by simp)
  | succ m ih =>
    intro F G t H
    have := ih (e := 2 * e) (fun s => F (s + h) - F s) (fun s => G (s + h) - G s) t (by
      intro s h1 h2
      have a1 := abs_le.mp (H s h1 (by push_cast; linarith))
      have a2 := abs_le.mp (H (s + h) (by linarith) (by push_cast; linarith))
      exact abs_le.mpr ⟨by linarith [a1.1, a1.2, a2.1, a2.2], by linarith [a1.1, a1.2, a2.1, a2.2]⟩)
    simp only [diff]
    refine this.trans (le_of_eq ?_)
    ring

/-- maximum principle in the boundary data, for equal densities -/
theorem bd_stab {Ω : Set Plane} {φ ψ u v : Plane → ℝ} {t e : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ht : 0 < t)
    (hu : solves Ω (fun _ => 1) φ u t) (hv : solves Ω (fun _ => 1) ψ v t)
    (he : ∀ x ∈ frontier Ω, |φ x - ψ x| ≤ e) {x₀ : Plane} (hx₀ : x₀ ∈ Ω) :
    |u x₀ - v x₀| ≤ e := by
  have hd : ∀ x ∈ Ω, (hessian u x).det = (hessian v x).det := fun x hx => by
    rw [hu.2.2.2.2 x hx, hv.2.2.2.2 x hx]
  have hp : ∀ x ∈ Ω, 0 < (hessian u x).det := fun x hx => by
    rw [hu.2.2.2.2 x hx]; linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := comparison_le (K := e) ho hb hv.1 hu.1 hv.2.1 hv.2.2.1 hu.2.2.1
      (fun x hx => (hd x hx).symm) (fun x hx => by rw [← hd x hx]; exact hp x hx)
      (fun y hy => by rw [hv.2.2.2.1 hy, hu.2.2.2.1 hy]; linarith [(abs_le.mp (he y hy)).1]) x₀ hx₀
    linarith
  · exact comparison_le ho hb hu.1 hv.1 hu.2.1 hu.2.2.1 hv.2.2.1 hd hp
      (fun y hy => by rw [hv.2.2.2.1 hy, hu.2.2.2.1 hy]; exact (abs_le.mp (he y hy)).2) x₀ hx₀

/-- an `m`-th difference in the parameter at `x₀` larger than `K h ^ m` inside `[1, 2]` -/
def RoughAt (x₀ : Plane) (m : ℕ) (K : ℝ) (v : ℝ → Plane → ℝ) : Prop :=
  ∃ t h : ℝ, 1 ≤ t ∧ 0 < h ∧ t + m * h ≤ 2 ∧ K * h ^ m < |diff h m (fun s => v s x₀) t|

/-- Gliding hump in the boundary data for density one. `D` is a class of traces for which the
problem is solvable at every parameter; it is closed under uniform limits, and arbitrarily small
changes inside `D` make a fixed difference quotient of order `m` as large as we like. -/
theorem disproof_bd {Ω : Set Plane} {x₀ : Plane} (m : ℕ) (D : Set (Plane → ℝ))
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω) (hx₀ : x₀ ∈ Ω)
    (hne : D.Nonempty) (hcont : ∀ φ ∈ D, ContinuousOn φ (frontier Ω))
    (hcl : ∀ (φ : ℕ → Plane → ℝ) (ψ : Plane → ℝ), (∀ n, φ n ∈ D) →
      TendstoUniformlyOn φ ψ atTop (frontier Ω) → ψ ∈ D)
    (hE : ∀ φ ∈ D, ∀ t : ℝ, 0 < t → ∃ u, solves Ω (fun _ => 1) φ u t)
    (hL : ∀ φ ∈ D, ∀ η : ℝ, 0 < η → ∀ K : ℝ, ∃ ψ ∈ D, (∀ x ∈ frontier Ω, |ψ x - φ x| ≤ η) ∧
      ∀ v, Family Ω (fun _ => 1) ψ v → RoughAt x₀ m K v) :
    ¬ (type_of% @OMA.S_mo_315938.main) := by
  intro hmain
  have fam : ∀ φ ∈ D, ∃ v, Family Ω (fun _ => 1) φ v := by
    intro φ hφ
    have h : ∀ t : ℝ, ∃ u, 0 < t → solves Ω (fun _ => 1) φ u t := fun t => by
      by_cases ht : 0 < t
      · obtain ⟨u, hu⟩ := hE φ hφ t ht; exact ⟨u, fun _ => hu⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose v hv using h
    exact ⟨v, hv⟩
  have openR : ∀ φ ∈ D, ∀ K v, Family Ω (fun _ => 1) φ v → RoughAt x₀ m K v →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ψ, (∀ x ∈ frontier Ω, |ψ x - φ x| ≤ δ) →
        ∀ w, Family Ω (fun _ => 1) ψ w → RoughAt x₀ m K w := by
    rintro φ - K v hv ⟨t, h, ht, hh, hth, hK⟩
    refine ⟨(|diff h m (fun s => v s x₀) t| - K * h ^ m) / 2 ^ (m + 1),
      div_pos (by linarith) (by positivity), fun ψ hψ w hw => ⟨t, h, ht, hh, hth, ?_⟩⟩
    have h1 := diff_close hh m (fun s => w s x₀) (fun s => v s x₀) t
      (fun s h1 _ => bd_stab ho hb (by linarith) (hw s (by linarith)) (hv s (by linarith)) hψ hx₀)
    have h2 := abs_sub_abs_le_abs_sub (diff h m (fun s => v s x₀) t) (diff h m (fun s => w s x₀) t)
    rw [abs_sub_comm] at h1
    have h3 : 2 ^ m * ((|diff h m (fun s => v s x₀) t| - K * h ^ m) / 2 ^ (m + 1)) =
        (|diff h m (fun s => v s x₀) t| - K * h ^ m) / 2 := by
      rw [pow_succ]; field_simp
    linarith
  let St := {p : (Plane → ℝ) × ℝ // p.1 ∈ D ∧ 0 < p.2}
  have step : ∀ (n : ℕ) (s : St), ∃ s' : St,
      (∀ x ∈ frontier Ω, |s'.1.1 x - s.1.1 x| ≤ s.1.2 / 2) ∧ s'.1.2 ≤ s.1.2 / 2 ∧
      ∀ ψ, (∀ x ∈ frontier Ω, |ψ x - s'.1.1 x| ≤ s'.1.2) →
        ∀ w, Family Ω (fun _ => 1) ψ w → RoughAt x₀ m n w := by
    rintro n ⟨⟨φ, θ⟩, hφ, hθ⟩
    obtain ⟨ψ, hψ, hψφ, hr⟩ := hL φ hφ (θ / 2) (half_pos hθ) n
    obtain ⟨v, hv⟩ := fam ψ hψ
    obtain ⟨δ, hδ, hδ'⟩ := openR ψ hψ n v hv (hr v hv)
    exact ⟨⟨(ψ, min δ (θ / 2)), hψ, lt_min hδ (half_pos hθ)⟩, hψφ, min_le_right _ _,
      fun χ hχ => hδ' χ fun x hx => (hχ x hx).trans (min_le_left _ _)⟩
  choose nx h1 h2 h3 using step
  obtain ⟨φ₀, hφ₀⟩ := hne
  let s : ℕ → St := fun n => Nat.rec ⟨(φ₀, 1), hφ₀, one_pos⟩ (fun k p => nx k p) n
  let f : ℕ → Plane → ℝ := fun n => (s n).1.1
  let θ : ℕ → ℝ := fun n => (s n).1.2
  have hf : ∀ n, f n ∈ D := fun n => (s n).2.1
  have hθ : ∀ n, 0 < θ n := fun n => (s n).2.2
  have e1 : ∀ n, ∀ x ∈ frontier Ω, |f (n + 1) x - f n x| ≤ θ n / 2 := fun n => h1 n (s n)
  have e2 : ∀ n, θ (n + 1) ≤ θ n / 2 := fun n => h2 n (s n)
  have e3 : ∀ n ψ, (∀ x ∈ frontier Ω, |ψ x - f (n + 1) x| ≤ θ (n + 1)) →
      ∀ w, Family Ω (fun _ => 1) ψ w → RoughAt x₀ m n w := fun n => h3 n (s n)
  have hstep : ∀ n k, ∀ x ∈ frontier Ω, |f (n + k) x - f n x| ≤ θ n - θ (n + k) := by
    intro n k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      have a := ih x hx
      have b := e1 (n + k) x hx
      have c := e2 (n + k)
      have : f (n + (k + 1)) x - f n x =
          (f (n + k + 1) x - f (n + k) x) + (f (n + k) x - f n x) := by rw [← add_assoc]; ring
      rw [this, ← add_assoc]
      exact (abs_add_le _ _).trans (by linarith)
  have hθ0 : Tendsto θ atTop (𝓝 0) := by
    have hb : ∀ n, θ n ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => exact le_of_eq (by simp [θ, s])
      | succ n ih => rw [pow_succ]; linarith [e2 n]
    exact squeeze_zero (fun n => (hθ n).le) hb
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlim : ∀ x ∈ frontier Ω, ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := (hθ0.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq]
    linarith [hstep N k x hx, hθ (N + k)]
  choose! F hF using hlim
  have hFn : ∀ n, ∀ x ∈ frontier Ω, |F x - f n x| ≤ θ n := by
    intro n x hx
    have hsh : Tendsto (fun k => f (n + k) x) atTop (𝓝 (F x)) :=
      (hF x hx).comp (tendsto_add_atTop_nat n |>.congr fun k => by rw [add_comm])
    exact le_of_tendsto ((hsh.sub_const _).abs)
      (Eventually.of_forall fun k => (hstep n k x hx).trans (by linarith [hθ (n + k)]))
  have hFD : F ∈ D := by
    refine hcl f F hf (Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_)
    filter_upwards [hθ0.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [Real.dist_eq]
    exact (hFn n x hx).trans_lt hn
  obtain ⟨v, hv⟩ := fam F hFD
  obtain ⟨R, hR, hRΩ⟩ : ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ i, |x i - y i| ≤ R := by
    refine ⟨Metric.diam (closure Ω) + 1, by positivity, fun x hx y hy i => ?_⟩
    have h1 := Metric.dist_le_diam_of_mem hb.closure hx hy
    have h2 := dist_le_pi_dist x y i
    rw [Real.dist_eq] at h2
    linarith
  have hsm := hmain Ω (fun _ => 1) F v ho ⟨x₀, hx₀⟩ hb hc contDiffOn_const (fun _ _ => one_pos)
    (hcont F hFD) (premise ho hb hR hRΩ hv)
  have hline : ContDiffOn ℝ ∞ (fun t : ℝ => v t x₀) (Ioi 0) :=
    hsm.comp (f := fun t : ℝ => (t, x₀)) (contDiffOn_id.prodMk contDiffOn_const)
      fun t ht => ⟨ht, hx₀⟩
  obtain ⟨K, hK⟩ := diff_bound hline m
  obtain ⟨n, hn⟩ := exists_nat_ge K
  obtain ⟨t, h, ht, hh, hth, hlt⟩ := e3 n F (hFn (n + 1)) v hv
  have h5 := hK t h ht hh hth
  have h6 : K * h ^ m ≤ n * h ^ m := by gcongr
  linarith


/-! ### The logarithmic system for piecewise linear data on a triangle -/

section Config

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `u log u - u`, continuous on the line with value `0` at `0` -/
noncomputable def ent (u : ℝ) : ℝ := u * Real.log u - u

theorem ent_ge {u : ℝ} (hu : 0 ≤ u) : -1 ≤ ent u := by
  unfold ent
  rcases hu.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at h1
    have h2 : u * u⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    nlinarith

theorem ent_convex : ConvexOn ℝ (Ici (0 : ℝ)) ent :=
  Real.convexOn_mul_log.sub (concaveOn_id (convex_Ici 0))

theorem ent_cont : Continuous ent := Real.continuous_mul_log.sub continuous_id

theorem ent_deriv {u : ℝ} (hu : 0 < u) : HasDerivAt ent (Real.log u) u := by
  have h := (Real.hasDerivAt_mul_log hu.ne').fun_sub (hasDerivAt_id' u)
  rw [add_sub_cancel_right] at h
  exact h

theorem sum_le_one {σ : Type} [Fintype σ] {g : σ → ℝ} (hg : ∀ i, g i ≤ 0) (i₀ : σ) :
    ∑ i, g i ≤ g i₀ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)]
  linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ.erase i₀) => hg i]

/-- the convex functional whose critical points solve the logarithmic system -/
noncomputable def energy (k : ℝ) (α : ι → ℝ) (β : κ → ℝ) (s : ι → ℝ) (t : κ → ℝ)
    (p : (ι → ℝ) × (κ → ℝ)) : ℝ :=
  k * ∑ i, ∑ j, α i * β j * ent (p.2 j - p.1 i) + ∑ i, α i * s i * p.1 i - ∑ j, β j * t j * p.2 j

/-- For every `k > 0` the logarithmic system has a solution: this is the Dirichlet problem for
`det D²u = (π k)²` on a triangle with piecewise linear convex data on two sides. -/
theorem config_exists [Nonempty ι] [Nonempty κ] {k : ℝ} (hk : 0 < k) {α : ι → ℝ} {β : κ → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hα1 : ∑ i, α i = 1) (hβ1 : ∑ j, β j = 1)
    (s : ι → ℝ) (t : κ → ℝ) :
    ∃ (x : ι → ℝ) (y : κ → ℝ) (a b : ℝ), (∀ i j, x i < y j) ∧
      (∀ i, s i = k * ∑ j, β j * Real.log (y j - x i) + a) ∧
      (∀ j, t j = k * ∑ i, α i * Real.log (y j - x i) + b) := by
  classical
  let S : Set ((ι → ℝ) × (κ → ℝ)) :=
    {p | (∀ i j, p.1 i ≤ p.2 j) ∧ ∑ i, α i * p.1 i = 0 ∧ ∑ j, β j * p.2 j = 1}
  have hSne : ((fun _ => 0, fun _ => 1) : (ι → ℝ) × (κ → ℝ)) ∈ S :=
    ⟨fun _ _ => zero_le_one, by simp, by simp [hβ1]⟩
  have hScl : IsClosed S := by
    have h1 : IsClosed {p : (ι → ℝ) × (κ → ℝ) | ∀ i j, p.1 i ≤ p.2 j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))
  have hbound : ∀ p ∈ S, (∀ i, p.1 i ∈ Icc (-(1 / α i)) 1) ∧ ∀ j, p.2 j ∈ Icc 0 (1 / β j) := by
    rintro p ⟨h1, h2, h3⟩
    have hx1 : ∀ i, p.1 i ≤ 1 := by
      intro i
      calc p.1 i = ∑ j, β j * p.1 i := by rw [← Finset.sum_mul, hβ1, one_mul]
        _ ≤ ∑ j, β j * p.2 j := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h1 i j) (hβ j).le
        _ = 1 := h3
    have hy0 : ∀ j, 0 ≤ p.2 j := by
      intro j
      calc 0 = ∑ i, α i * p.1 i := h2.symm
        _ ≤ ∑ i, α i * p.2 j := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (h1 i j) (hα i).le
        _ = p.2 j := by rw [← Finset.sum_mul, hα1, one_mul]
    refine ⟨fun i => ⟨?_, hx1 i⟩, fun j => ⟨hy0 j, ?_⟩⟩
    · have h4 : ∑ l ∈ Finset.univ.erase i, α l * p.1 l ≤ ∑ l ∈ Finset.univ.erase i, α l :=
        Finset.sum_le_sum fun l _ => by nlinarith [hα l, hx1 l]
      have h5 := Finset.add_sum_erase Finset.univ (fun l => α l * p.1 l) (Finset.mem_univ i)
      have h6 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      have h7 : -1 ≤ α i * p.1 i := by linarith [hα i]
      rw [neg_le, le_div_iff₀ (hα i)]
      linarith
    · have h4 : β j * p.2 j ≤ ∑ l, β l * p.2 l :=
        Finset.single_le_sum (f := fun l => β l * p.2 l)
          (fun l _ => mul_nonneg (hβ l).le (hy0 l)) (Finset.mem_univ j)
      rw [le_div_iff₀ (hβ j)]; linarith
  have hScomp : IsCompact S := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_univ_pi fun i => isCompact_Icc (a := -(1 / α i)) (b := (1 : ℝ))).prod
        (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := 1 / β j))) hScl ?_
    exact fun p hp => ⟨fun i _ => (hbound p hp).1 i, fun j _ => (hbound p hp).2 j⟩
  have hJ : Continuous (energy k α β s t) := by
    unfold energy
    have : ∀ (i : ι) (j : κ), Continuous fun p : (ι → ℝ) × (κ → ℝ) => ent (p.2 j - p.1 i) :=
      fun i j => ent_cont.comp (by fun_prop)
    fun_prop
  obtain ⟨p, hp, hmin⟩ := hScomp.exists_isMinOn ⟨_, hSne⟩ hJ.continuousOn
  -- all gaps are positive
  have hgap : ∀ i j, p.1 i < p.2 j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, j₀, h0⟩ := hcon
    have h00 : p.2 j₀ - p.1 i₀ = 0 := by linarith [hp.1 i₀ j₀]
    let L : ℝ := ∑ i, α i * s i * p.1 i - ∑ j, β j * t j * p.2 j
    let L' : ℝ := - ∑ j, β j * t j
    let w := k * (α i₀ * β j₀)
    have hw : 0 < w := by have := hα i₀; have := hβ j₀; positivity
    let ε := Real.exp (-(|L' - L| / w))
    have hε : 0 < ε := Real.exp_pos _
    have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    let q : (ι → ℝ) × (κ → ℝ) := (fun i => (1 - ε) * p.1 i, fun j => (1 - ε) * p.2 j + ε)
    have hq : q ∈ S := by
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left (hp.1 i j) (by linarith : 0 ≤ 1 - ε)
        simp only [q]; linarith
      · have : ∑ i, α i * q.1 i = (1 - ε) * ∑ i, α i * p.1 i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [q]; ring
        rw [this, hp.2.1, mul_zero]
      · have : ∑ j, β j * q.2 j = (1 - ε) * ∑ j, β j * p.2 j + ε * ∑ j, β j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [q]; ring
        rw [this, hp.2.2, hβ1]; ring
    have hle : energy k α β s t p ≤ energy k α β s t q := hmin hq
    have hterm : ∀ i j, ent (q.2 j - q.1 i) ≤ ent (p.2 j - p.1 i) := by
      intro i j
      have hg : 0 ≤ p.2 j - p.1 i := by linarith [hp.1 i j]
      have h1 := ent_convex.2 (x := p.2 j - p.1 i) (y := 1) hg (zero_le_one' ℝ)
        (by linarith : 0 ≤ 1 - ε) hε.le (by ring)
      have h2 : (1 - ε) • (p.2 j - p.1 i) + ε • (1 : ℝ) = q.2 j - q.1 i := by
        simp only [q, smul_eq_mul]; ring
      have h3 : ent 1 = -1 := by simp [ent]
      rw [h2, h3] at h1
      simp only [smul_eq_mul] at h1
      nlinarith [ent_ge hg]
    have hsum : ∑ i, ∑ j, α i * β j * ent (q.2 j - q.1 i) ≤
        ∑ i, ∑ j, α i * β j * ent (p.2 j - p.1 i) + α i₀ * β j₀ * (ε * Real.log ε - ε) := by
      rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      have hnp : ∀ i j, α i * β j * ent (q.2 j - q.1 i) - α i * β j * ent (p.2 j - p.1 i) ≤ 0 :=
        fun i j => by
          have := mul_le_mul_of_nonneg_left (hterm i j) (mul_pos (hα i) (hβ j)).le
          linarith
      have hz : α i₀ * β j₀ * ent (q.2 j₀ - q.1 i₀) - α i₀ * β j₀ * ent (p.2 j₀ - p.1 i₀) =
          α i₀ * β j₀ * (ε * Real.log ε - ε) := by
        have e1 : q.2 j₀ - q.1 i₀ = ε := by
          have : q.2 j₀ - q.1 i₀ = (1 - ε) * (p.2 j₀ - p.1 i₀) + ε := by simp only [q]; ring
          rw [this, h00]; ring
        rw [e1, h00]; simp [ent]
      calc ∑ i, ∑ j, (α i * β j * ent (q.2 j - q.1 i) - α i * β j * ent (p.2 j - p.1 i))
          ≤ ∑ j, (α i₀ * β j * ent (q.2 j - q.1 i₀) - α i₀ * β j * ent (p.2 j - p.1 i₀)) :=
            sum_le_one (fun i => Finset.sum_nonpos fun j _ => hnp i j) i₀
        _ ≤ α i₀ * β j₀ * ent (q.2 j₀ - q.1 i₀) - α i₀ * β j₀ * ent (p.2 j₀ - p.1 i₀) :=
            sum_le_one (fun j => hnp i₀ j) j₀
        _ = _ := hz
    have hlin : ∑ i, α i * s i * q.1 i - ∑ j, β j * t j * q.2 j = (1 - ε) * L + ε * L' := by
      have a1 : ∑ i, α i * s i * q.1 i = (1 - ε) * ∑ i, α i * s i * p.1 i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [q]; ring
      have a2 : ∑ j, β j * t j * q.2 j =
          (1 - ε) * ∑ j, β j * t j * p.2 j + ε * ∑ j, β j * t j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [q]; ring
      rw [a1, a2]; simp only [L, L']; ring
    have hlog : Real.log ε = -(|L' - L| / w) := Real.log_exp _
    have hm := mul_le_mul_of_nonneg_left hsum hk.le
    have hfin : w * (ε * Real.log ε - ε) + ε * (L' - L) < 0 := by
      rw [hlog]
      have e1 : w * (ε * -(|L' - L| / w) - ε) = -(ε * |L' - L|) - w * ε := by field_simp
      rw [e1]
      nlinarith [le_abs_self (L' - L), mul_pos hw hε]
    unfold energy at hle
    simp only [w] at hfin
    simp only [L] at hlin hfin
    nlinarith
  -- first variation
  have hvar : ∀ (ξ : ι → ℝ) (υ : κ → ℝ), ∑ i, α i * ξ i = 0 → ∑ j, β j * υ j = 0 →
      k * ∑ i, ∑ j, α i * β j * (Real.log (p.2 j - p.1 i) * (υ j - ξ i)) +
        ∑ i, α i * s i * ξ i - ∑ j, β j * t j * υ j = 0 := by
    intro ξ υ hξ hυ
    let c : ℝ → (ι → ℝ) × (κ → ℝ) := fun δ => (fun i => p.1 i + δ * ξ i, fun j => p.2 j + δ * υ j)
    have hd : HasDerivAt (fun δ => energy k α β s t (c δ))
        (k * ∑ i, ∑ j, α i * β j * (Real.log (p.2 j - p.1 i) * (υ j - ξ i)) +
        ∑ i, α i * s i * ξ i - ∑ j, β j * t j * υ j) 0 := by
      unfold energy
      refine ((HasDerivAt.const_mul k (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        HasDerivAt.const_mul _ ?_)).add (HasDerivAt.fun_sum fun i _ => ?_)).sub
        (HasDerivAt.fun_sum fun j _ => ?_)
      · have h1 : HasDerivAt (fun δ : ℝ => (c δ).2 j - (c δ).1 i) (υ j - ξ i) 0 := by
          have a := ((hasDerivAt_id (0 : ℝ)).mul_const (υ j)).const_add (p.2 j)
          have b := ((hasDerivAt_id (0 : ℝ)).mul_const (ξ i)).const_add (p.1 i)
          simpa using a.fun_sub b
        have h2 : HasDerivAt ent (Real.log (p.2 j - p.1 i)) ((c 0).2 j - (c 0).1 i) := by
          simpa [c] using ent_deriv (sub_pos.mpr (hgap i j))
        exact h2.comp (0 : ℝ) h1
      · have b := ((hasDerivAt_id (0 : ℝ)).mul_const (ξ i)).const_add (p.1 i)
        simpa using b.const_mul (α i * s i)
      · have b := ((hasDerivAt_id (0 : ℝ)).mul_const (υ j)).const_add (p.2 j)
        simpa using b.const_mul (β j * t j)
    refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i j, (c δ).1 i ≤ (c δ).2 j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      have hc1 : ContinuousAt (fun δ : ℝ => (c δ).2 j - (c δ).1 i) 0 := by
        simp only [c]; fun_prop
      have h0 : 0 < (c 0).2 j - (c 0).1 i := by simpa [c] using hgap i j
      filter_upwards [hc1.eventually (lt_mem_nhds h0)] with δ hδ
      linarith
    filter_upwards [hev] with δ hδ
    have hmem : c δ ∈ S := by
      refine ⟨hδ, ?_, ?_⟩
      · have : ∑ i, α i * (c δ).1 i = ∑ i, α i * p.1 i + δ * ∑ i, α i * ξ i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring
        rw [this, hp.2.1, hξ]; ring
      · have : ∑ j, β j * (c δ).2 j = ∑ j, β j * p.2 j + δ * ∑ j, β j * υ j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring
        rw [this, hp.2.2, hυ]; ring
    have h0 : c 0 = p := by simp [c]
    show energy k α β s t (c 0) ≤ energy k α β s t (c δ)
    rw [h0]
    exact hmin hmem
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  refine ⟨p.1, p.2, s i₀ - k * ∑ j, β j * Real.log (p.2 j - p.1 i₀),
    t j₀ - k * ∑ i, α i * Real.log (p.2 j₀ - p.1 i), hgap, fun i => ?_, fun j => ?_⟩
  · have h := hvar (Pi.single i (1 / α i) - Pi.single i₀ (1 / α i₀)) 0 (by
      simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, (hα i).ne', (hα i₀).ne']) (by simp)
    have e1 : ∑ l, ∑ j, α l * β j * (Real.log (p.2 j - p.1 l) *
        ((0 : κ → ℝ) j - (Pi.single i (1 / α i) - Pi.single i₀ (1 / α i₀) : ι → ℝ) l)) =
        -(∑ j, β j * Real.log (p.2 j - p.1 i)) + ∑ j, β j * Real.log (p.2 j - p.1 i₀) := by
      have : ∀ l, ∑ j, α l * β j * (Real.log (p.2 j - p.1 l) *
          ((0 : κ → ℝ) j - (Pi.single i (1 / α i) - Pi.single i₀ (1 / α i₀) : ι → ℝ) l)) =
          -(α l * (Pi.single i (1 / α i) - Pi.single i₀ (1 / α i₀) : ι → ℝ) l) *
            ∑ j, β j * Real.log (p.2 j - p.1 l) := fun l => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Pi.zero_apply]; ring
      simp_rw [this]
      simp only [Pi.sub_apply, mul_sub, neg_sub, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
        mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [mul_one_div_cancel (hα i).ne', mul_one_div_cancel (hα i₀).ne']
      ring
    have e2 : ∑ l, α l * s l * (Pi.single i (1 / α i) - Pi.single i₀ (1 / α i₀) : ι → ℝ) l =
        s i - s i₀ := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := (hα i).ne'; have := (hα i₀).ne'
      field_simp
    rw [e1, e2] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h
    linarith
  · have h := hvar 0 (Pi.single j (1 / β j) - Pi.single j₀ (1 / β j₀)) (by simp) (by
      simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, (hβ j).ne', (hβ j₀).ne'])
    rw [Finset.sum_comm] at h
    have e1 : ∑ l, ∑ i, α i * β l * (Real.log (p.2 l - p.1 i) *
        ((Pi.single j (1 / β j) - Pi.single j₀ (1 / β j₀) : κ → ℝ) l - (0 : ι → ℝ) i)) =
        ∑ i, α i * Real.log (p.2 j - p.1 i) - ∑ i, α i * Real.log (p.2 j₀ - p.1 i) := by
      have : ∀ l, ∑ i, α i * β l * (Real.log (p.2 l - p.1 i) *
          ((Pi.single j (1 / β j) - Pi.single j₀ (1 / β j₀) : κ → ℝ) l - (0 : ι → ℝ) i)) =
          (β l * (Pi.single j (1 / β j) - Pi.single j₀ (1 / β j₀) : κ → ℝ) l) *
            ∑ i, α i * Real.log (p.2 l - p.1 i) := fun l => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Pi.zero_apply]; ring
      simp_rw [this]
      simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
        mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [mul_one_div_cancel (hβ j).ne', mul_one_div_cancel (hβ j₀).ne']
      ring
    have e2 : ∑ l, β l * t l * (Pi.single j (1 / β j) - Pi.single j₀ (1 / β j₀) : κ → ℝ) l =
        t j - t j₀ := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := (hβ j).ne'; have := (hβ j₀).ne'
      field_simp
    rw [e1, e2] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
    linarith

end Config


/-! ### Interface: configurations on the half plane and traces on the triangle -/

noncomputable def Wf {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) : ℂ :=
  (1 / Real.pi : ℝ) * ∑ i, (α i : ℂ) * Complex.log (z - (x i : ℂ))

def Tri : Set Plane := {X | 0 < X 0 ∧ 0 < X 1 ∧ X 0 + X 1 < 1}

noncomputable def Xm {n m : ℕ} (α x : Fin n → ℝ) (β y : Fin m → ℝ) (z : ℂ) : Plane :=
  ![(Wf α x z).im, 1 - (Wf β y z).im]

noncomputable def Pm {n m : ℕ} (r a b : ℝ) (α x : Fin n → ℝ) (β y : Fin m → ℝ) (z : ℂ) : Plane :=
  ![r * (Wf β y z).re + a, r * (Wf α x z).re + b]

/-- masses and slopes on the two legs -/
structure Dat {n m : ℕ} (α s : Fin (n + 1) → ℝ) (β t : Fin (m + 1) → ℝ) : Prop where
  α_pos : ∀ i, 0 < α i
  β_pos : ∀ j, 0 < β j
  α_sum : ∑ i, α i = 1
  β_sum : ∑ j, β j = 1
  s_mono : StrictMono s
  t_mono : StrictMono t

/-- positions solving the logarithmic system -/
structure Cfg {n m : ℕ} (r : ℝ) (α s x : Fin (n + 1) → ℝ) (β t y : Fin (m + 1) → ℝ) (a b : ℝ) :
    Prop where
  gap : ∀ i j, x i < y j
  hs : ∀ i, s i = r / Real.pi * ∑ j, β j * Real.log (y j - x i) + a
  ht : ∀ j, t j = r / Real.pi * ∑ i, α i * Real.log (y j - x i) + b

/-- piecewise linear function on `[0,1]` vanishing at `0` with slope `s l` on the `l`-th piece -/
noncomputable def pl {n : ℕ} (α s : Fin n → ℝ) (q : ℝ) : ℝ :=
  ∑ l, s l * min (max (q - ∑ i with i < l, α i) 0) (α l)

noncomputable def trc {n m : ℕ} (c : ℝ) (α s : Fin n → ℝ) (β t : Fin m → ℝ) : Plane → ℝ :=
  fun X => if X 0 + X 1 = 1 then c + X 0 * pl α s 1 + X 1 * pl β t 1
    else c + pl α s (X 0) + pl β t (X 1)

/-- split a piece of mass `d` off the piece next to the corner -/
noncomputable def cut {n : ℕ} (α : Fin (n + 1) → ℝ) (d : ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons d fun i => if i = 0 then α 0 - d else α i


/-! ### T1: a configuration gives a solution on the triangle -/

section T1

theorem t1_slit (x : ℝ) {z : ℂ} (hz : 0 < z.im) : z - (x : ℂ) ∈ Complex.slitPlane := by
  right; simpa using hz.ne'

noncomputable def t1_dW {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) : ℂ :=
  (1 / Real.pi : ℝ) * ∑ i, (α i : ℂ) * (z - (x i : ℂ))⁻¹

theorem t1_hasDeriv {n : ℕ} (α x : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (Wf α x) (t1_dW α x z) z := by
  unfold t1_dW
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_)
  have := ((hasDerivAt_id z).sub_const (x i : ℂ)).clog (t1_slit (x i) hz)
  simpa using this

theorem t1_im {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) :
    (Wf α x z).im = 1 / Real.pi * ∑ i, α i * Complex.arg (z - (x i : ℂ)) := by
  simp only [Wf, Complex.im_ofReal_mul, Complex.im_sum, Complex.log_im]

theorem t1_re {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) :
    (Wf α x z).re = 1 / Real.pi * ∑ i, α i * Real.log ‖z - (x i : ℂ)‖ := by
  simp only [Wf, Complex.re_ofReal_mul, Complex.re_sum, Complex.log_re]

theorem t1_arg (x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Complex.arg (z - (x : ℂ)) = Real.pi / 2 - Real.arctan ((z.re - x) / z.im) := by
  set u := (z.re - x) / z.im with hu
  have h1 : 0 < Real.sqrt (1 + u ^ 2) := by positivity
  have h2 : z - (x : ℂ) = ((z.im * Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) *
      (Complex.cos ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ) +
        Complex.sin ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    apply Complex.ext
    · simp [-Complex.ofReal_mul, -Complex.ofReal_div]
      rw [mul_assoc, mul_div_cancel₀ _ h1.ne', hu]; field_simp
    · simp [-Complex.ofReal_mul, -Complex.ofReal_div]
      field_simp
  rw [h2, Complex.arg_mul_cos_add_sin_mul_I (mul_pos hz h1)]
  constructor <;> linarith [Real.arctan_lt_pi_div_two u, Real.neg_pi_div_two_lt_arctan u,
    Real.pi_pos]

theorem t1_pair {x y : ℝ} (hxy : x < y) {z : ℂ} (hz : 0 < z.im) :
    0 < ((z - (x : ℂ))⁻¹ * (starRingEnd ℂ) (z - (y : ℂ))⁻¹).im := by
  have h1 : 0 < Complex.normSq (z - (x : ℂ)) :=
    Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (t1_slit x hz))
  have h2 : 0 < Complex.normSq (z - (y : ℂ)) :=
    Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (t1_slit y hz))
  have h : ((z - (x : ℂ))⁻¹ * (starRingEnd ℂ) (z - (y : ℂ))⁻¹).im =
      z.im * (y - x) / (Complex.normSq (z - (x : ℂ)) * Complex.normSq (z - (y : ℂ))) := by
    simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  rw [h]
  exact div_pos (mul_pos hz (by linarith)) (mul_pos h1 h2)

theorem t1_J {n m : ℕ} {α x : Fin (n + 1) → ℝ} {β y : Fin (m + 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hg : ∀ i j, x i < y j) {z : ℂ} (hz : 0 < z.im) :
    0 < (t1_dW α x z * (starRingEnd ℂ) (t1_dW β y z)).im := by
  have h : (t1_dW α x z * (starRingEnd ℂ) (t1_dW β y z)) =
      ((1 / Real.pi * (1 / Real.pi) : ℝ) : ℂ) * ∑ i, ∑ j, ((α i * β j : ℝ) : ℂ) *
        ((z - (x i : ℂ))⁻¹ * (starRingEnd ℂ) (z - (y j : ℂ))⁻¹) := by
    simp only [t1_dW, map_mul, map_sum, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, Complex.im_ofReal_mul]
  refine mul_pos (by positivity) ?_
  rw [Complex.im_sum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [Complex.im_sum]
  refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  rw [Complex.im_ofReal_mul]
  exact mul_pos (mul_pos (hα i) (hβ j)) (t1_pair (hg i j) hz)

/-- derivative of `Xm` for derivatives `A`, `B` of the two holomorphic functions -/
noncomputable def t1_DX (A B : ℂ) : ℂ →L[ℝ] Plane :=
  ContinuousLinearMap.pi ![Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ A),
    -(Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ B))]

theorem t1_DX_zero (A B h : ℂ) : t1_DX A B h 0 = (A * h).im := by simp [t1_DX]
theorem t1_DX_one (A B h : ℂ) : t1_DX A B h 1 = -(B * h).im := by simp [t1_DX]

theorem t1_real {W : ℂ → ℂ} {A z : ℂ} (h : HasDerivAt W A z) :
    HasFDerivAt W (ContinuousLinearMap.mul ℝ ℂ A) z := by
  have := h.hasFDerivAt.restrictScalars ℝ
  refine this.congr_fderiv ?_
  ext
  all_goals simp [mul_comm]

theorem t1_Xm_deriv {n m : ℕ} (α x : Fin n → ℝ) (β y : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (Xm α x β y) (t1_DX (t1_dW α x z) (t1_dW β y z)) z := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (Complex.imCLM.hasFDerivAt.comp z (t1_real (t1_hasDeriv α x hz))).congr_fderiv ?_
    ext
    all_goals simp [t1_DX]
  · refine ((Complex.imCLM.hasFDerivAt.comp z (t1_real (t1_hasDeriv β y hz))).const_sub 1).congr_fderiv ?_
    ext
    all_goals simp [t1_DX]

theorem t1_smooth {n : ℕ} (α x : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (Wf α x) z := by
  have h : ContDiffAt ℂ ∞ (Wf α x) z := by
    unfold Wf
    refine contDiffAt_const.mul (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_)
    exact ContDiffAt.comp z (Complex.contDiffAt_log (t1_slit (x i) hz))
      (contDiffAt_id.sub contDiffAt_const)
  exact h.restrict_scalars ℝ

theorem t1_Xm_smooth {n m : ℕ} (α x : Fin n → ℝ) (β y : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (Xm α x β y) z := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact Complex.imCLM.contDiff.contDiffAt.comp z (t1_smooth α x hz)
  · exact contDiffAt_const.sub (Complex.imCLM.contDiff.contDiffAt.comp z (t1_smooth β y hz))

theorem t1_quad (A B h : ℂ) : (B * h).re * (A * h).im - (A * h).re * (B * h).im =
    Complex.normSq h * (A * (starRingEnd ℂ) B).im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem t1_DX_inj {A B : ℂ} (h : 0 < (A * (starRingEnd ℂ) B).im) :
    Function.Injective (t1_DX A B) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  rw [t1_DX_zero] at h0
  rw [t1_DX_one] at h1
  simp only [Pi.zero_apply, neg_eq_zero] at h0 h1
  have := t1_quad A B v
  rw [h0, h1] at this
  simp only [mul_zero, sub_zero, zero_eq_mul, h.ne', or_false] at this
  exact Complex.normSq_eq_zero.mp this

noncomputable def t1_E {A B : ℂ} (h : 0 < (A * (starRingEnd ℂ) B).im) : ℂ ≃L[ℝ] Plane :=
  (LinearEquiv.ofInjectiveOfFinrankEq (t1_DX A B).toLinearMap (t1_DX_inj h)
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv

theorem t1_E_coe {A B : ℂ} (h : 0 < (A * (starRingEnd ℂ) B).im) :
    (t1_E h : ℂ →L[ℝ] Plane) = t1_DX A B := by
  ext v; rfl

theorem t1_X0 {n m : ℕ} (α x : Fin n → ℝ) (β y : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) :
    Xm α x β y z 0 =
      1 / Real.pi * ∑ i, α i * (Real.pi / 2 - Real.arctan ((z.re - x i) / z.im)) := by
  simp only [Xm, Matrix.cons_val_zero, t1_im, t1_arg _ hz]

theorem t1_X1 {n m : ℕ} (α x : Fin n → ℝ) {β : Fin m → ℝ} (y : Fin m → ℝ) (hβ : ∑ j, β j = 1)
    {z : ℂ} (hz : 0 < z.im) : Xm α x β y z 1 =
      1 / Real.pi * ∑ j, β j * (Real.pi / 2 - Real.arctan ((y j - z.re) / z.im)) := by
  simp only [Xm, Matrix.cons_val_one, Matrix.cons_val_fin_one, t1_im, t1_arg _ hz]
  have h1 : ∀ j, β j * (Real.pi / 2 - Real.arctan ((y j - z.re) / z.im)) =
      β j * Real.pi - β j * (Real.pi / 2 - Real.arctan ((z.re - y j) / z.im)) := fun j => by
    rw [show (y j - z.re) / z.im = -((z.re - y j) / z.im) by ring, Real.arctan_neg]; ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hβ, one_mul, mul_sub,
    one_div_mul_cancel Real.pi_ne_zero]

theorem t1_X2 {n m : ℕ} {α x : Fin n → ℝ} {β y : Fin m → ℝ} (hα : ∑ i, α i = 1)
    (hβ : ∑ j, β j = 1) {z : ℂ} (hz : 0 < z.im) :
    1 - Xm α x β y z 0 - Xm α x β y z 1 = 1 / Real.pi * ∑ i, ∑ j, α i * β j *
      (Real.arctan ((z.re - x i) / z.im) - Real.arctan ((z.re - y j) / z.im)) := by
  have h1 : ∑ i, ∑ j, α i * β j *
      (Real.arctan ((z.re - x i) / z.im) - Real.arctan ((z.re - y j) / z.im)) =
      ∑ i, α i * Real.arctan ((z.re - x i) / z.im) -
        ∑ j, β j * Real.arctan ((z.re - y j) / z.im) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hβ, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hα, one_mul]
  rw [h1, t1_X0 α x β y hz]
  simp only [Xm, Matrix.cons_val_one, Matrix.cons_val_fin_one, t1_im, t1_arg _ hz]
  simp_rw [mul_sub (α _), mul_sub (β _), Finset.sum_sub_distrib, ← Finset.sum_mul, hα, hβ]
  field_simp
  ring

theorem t1_atan_lip {u v : ℝ} (h : v ≤ u) : Real.arctan u - Real.arctan v ≤ u - v := by
  have hm : Monotone fun s : ℝ => s - Real.arctan s := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun s => ?_
    rw [((hasDerivAt_id' s).fun_sub (Real.hasDerivAt_arctan s)).deriv, sub_nonneg]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg s])
  have := hm h
  simp only at this
  linarith

theorem t1_atan_le {u : ℝ} (hu : 0 < u) : Real.pi / 2 - Real.arctan u ≤ u⁻¹ := by
  rw [← Real.arctan_inv_of_pos hu]
  simpa using t1_atan_lip (inv_pos.mpr hu).le

theorem t1_mem {n m : ℕ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ} (hd : Dat α s β t)
    (hg : ∀ i j, x i < y j) {z : ℂ} (hz : 0 < z.im) : Xm α x β y z ∈ Tri := by
  have hlt := Real.arctan_lt_pi_div_two
  refine ⟨?_, ?_, ?_⟩
  · rw [t1_X0 α x β y hz]
    exact mul_pos (by positivity) (Finset.sum_pos
      (fun i _ => mul_pos (hd.α_pos i) (by linarith [hlt ((z.re - x i) / z.im)])) Finset.univ_nonempty)
  · rw [t1_X1 α x y hd.β_sum hz]
    exact mul_pos (by positivity) (Finset.sum_pos
      (fun j _ => mul_pos (hd.β_pos j) (by linarith [hlt ((y j - z.re) / z.im)])) Finset.univ_nonempty)
  · have h : 0 < 1 - Xm α x β y z 0 - Xm α x β y z 1 := by
      rw [t1_X2 hd.α_sum hd.β_sum hz]
      refine mul_pos (by positivity) (Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ =>
        mul_pos (mul_pos (hd.α_pos i) (hd.β_pos j)) (sub_pos.mpr (Real.arctan_strictMono ?_)))
        Finset.univ_nonempty) Finset.univ_nonempty)
      exact div_lt_div_of_pos_right (by linarith [hg i j]) hz
    linarith

theorem t1_small0 {n m : ℕ} {α x : Fin n → ℝ} (β y : Fin m → ℝ) (hα : ∀ i, 0 < α i)
    (hα1 : ∑ i, α i = 1) {z : ℂ} (hz : 0 < z.im) {g : ℝ} (hg : 0 < g) (h : ∀ i, g ≤ z.re - x i) :
    Xm α x β y z 0 ≤ 1 / Real.pi * (z.im / g) := by
  rw [t1_X0 α x β y hz]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i, α i * (Real.pi / 2 - Real.arctan ((z.re - x i) / z.im)) ≤ ∑ i, α i * (z.im / g) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hα i).le
        refine (t1_atan_le (div_pos (by linarith [h i]) hz)).trans ?_
        rw [inv_div]
        exact div_le_div_of_nonneg_left hz.le hg (h i)
    _ = z.im / g := by rw [← Finset.sum_mul, hα1, one_mul]

theorem t1_small1 {n m : ℕ} (α x : Fin n → ℝ) {β y : Fin m → ℝ} (hβ : ∀ i, 0 < β i)
    (hβ1 : ∑ i, β i = 1) {z : ℂ} (hz : 0 < z.im) {g : ℝ} (hg : 0 < g) (h : ∀ i, g ≤ y i - z.re) :
    Xm α x β y z 1 ≤ 1 / Real.pi * (z.im / g) := by
  rw [t1_X1 α x y hβ1 hz]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i, β i * (Real.pi / 2 - Real.arctan ((y i - z.re) / z.im)) ≤ ∑ i, β i * (z.im / g) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hβ i).le
        refine (t1_atan_le (div_pos (by linarith [h i]) hz)).trans ?_
        rw [inv_div]
        exact div_le_div_of_nonneg_left hz.le hg (h i)
    _ = z.im / g := by rw [← Finset.sum_mul, hβ1, one_mul]

theorem t1_anti {n m : ℕ} {α x : Fin (n + 1) → ℝ} (β y : Fin (m + 1) → ℝ) (hα : ∀ i, 0 < α i)
    {η : ℝ} (hη : 0 < η) : StrictAnti fun w : ℝ => Xm α x β y ⟨w, η⟩ 0 := by
  intro w w' h
  simp only
  rw [t1_X0 α x β y (z := ⟨w, η⟩) hη, t1_X0 α x β y (z := ⟨w', η⟩) hη]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    mul_lt_mul_of_pos_left ?_ (hα i)) (by positivity)
  have : Real.arctan ((w - x i) / η) < Real.arctan ((w' - x i) / η) :=
    Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hη)
  simp only
  linarith

theorem t1_level {n m : ℕ} {α x : Fin (n + 1) → ℝ} (β y : Fin (m + 1) → ℝ)
    (hα1 : ∑ i, α i = 1) {η c : ℝ} (hη : 0 < η) (h0 : 0 < c) (h1 : c < 1) :
    ∃ w : ℝ, Xm α x β y ⟨w, η⟩ 0 = c := by
  have hf : (fun w : ℝ => Xm α x β y ⟨w, η⟩ 0) = fun w =>
      1 / Real.pi * ∑ i, α i * (Real.pi / 2 - Real.arctan ((w - x i) / η)) :=
    funext fun w => t1_X0 α x β y (z := ⟨w, η⟩) hη
  have hc : Continuous fun w : ℝ => Xm α x β y ⟨w, η⟩ 0 := by
    rw [hf]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_const.sub (Real.continuous_arctan.comp (by fun_prop))))
  have lim : ∀ (l : Filter ℝ) (a : ℝ), (∀ i, Tendsto (fun w => Real.arctan ((w - x i) / η)) l (𝓝 a)) →
      Tendsto (fun w : ℝ => Xm α x β y ⟨w, η⟩ 0) l (𝓝 (1 / Real.pi * (Real.pi / 2 - a))) := by
    intro l a h
    rw [hf]
    have := (tendsto_finsetSum Finset.univ fun i _ =>
      ((h i).const_sub (Real.pi / 2)).const_mul (α i)).const_mul (1 / Real.pi)
    rwa [← Finset.sum_mul, hα1, one_mul] at this
  have t1 := lim atTop (Real.pi / 2) fun i =>
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atTop_add_const_right atTop (-x i) tendsto_id).atTop_div_const hη)
  have t2 := lim atBot (-(Real.pi / 2)) fun i =>
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atBot_add_const_right atBot (-x i) tendsto_id).atBot_div_const hη)
  have e1 : 1 / Real.pi * (Real.pi / 2 - Real.pi / 2) = 0 := by ring
  have e2 : 1 / Real.pi * (Real.pi / 2 - -(Real.pi / 2)) = 1 := by field_simp; ring
  rw [e1] at t1
  rw [e2] at t2
  obtain ⟨a, ha⟩ := (t1.eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := (t2.eventually (lt_mem_nhds h1)).exists
  exact mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-- the level curve of the first coordinate as a graph -/
theorem t1_curve {n m : ℕ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ} (hd : Dat α s β t)
    {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∃ ρ : ℝ → ℝ, (∀ η, 0 < η → Xm α x β y ⟨ρ η, η⟩ 0 = c) ∧ ContinuousOn ρ (Ioi 0) := by
  have h : ∀ η : ℝ, ∃ w : ℝ, 0 < η → Xm α x β y ⟨w, η⟩ 0 = c := fun η => by
    by_cases hη : 0 < η
    · obtain ⟨w, hw⟩ := t1_level (x := x) β y hd.α_sum hη h0 h1; exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hη⟩
  choose ρ hρ using h
  refine ⟨ρ, hρ, fun η₀ (hη₀ : 0 < η₀) => ContinuousAt.continuousWithinAt ?_⟩
  have hv : ∀ a : ℝ, ContinuousAt (fun η : ℝ => Xm α x β y ⟨a, η⟩ 0) η₀ := by
    intro a
    have e : (fun η : ℝ => Xm α x β y ⟨a, η⟩ 0) =ᶠ[𝓝 η₀] fun η =>
        1 / Real.pi * ∑ i, α i * (Real.pi / 2 - Real.arctan ((a - x i) / η)) := by
      filter_upwards [Ioi_mem_nhds hη₀] with η hη
      exact t1_X0 α x β y (z := ⟨a, η⟩) hη
    refine ContinuousAt.congr ?_ e.symm
    refine continuousAt_const.mul (tendsto_finsetSum _ fun i _ => continuousAt_const.mul
      (continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
        (continuousAt_const.div continuousAt_id hη₀.ne'))))
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h2 : c < Xm α x β y ⟨a, η₀⟩ 0 := by
      rw [← hρ η₀ hη₀]; exact t1_anti β y hd.α_pos hη₀ ha
    filter_upwards [(hv a).eventually (lt_mem_nhds h2), Ioi_mem_nhds hη₀] with η h3 h4
    by_contra hcon
    have := (t1_anti (x := x) β y hd.α_pos h4).antitone (not_lt.mp hcon)
    rw [hρ η h4] at this
    linarith
  · have h2 : Xm α x β y ⟨a, η₀⟩ 0 < c := by
      rw [← hρ η₀ hη₀]; exact t1_anti β y hd.α_pos hη₀ ha
    filter_upwards [(hv a).eventually (gt_mem_nhds h2), Ioi_mem_nhds hη₀] with η h3 h4
    by_contra hcon
    have := (t1_anti (x := x) β y hd.α_pos h4).antitone (not_lt.mp hcon)
    rw [hρ η h4] at this
    linarith

theorem t1_curve_cont {n m : ℕ} {α x : Fin (n + 1) → ℝ} {β y : Fin (m + 1) → ℝ} {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Ioi 0)) :
    ContinuousOn (fun η : ℝ => Xm α x β y ⟨ρ η, η⟩ 1) (Ioi 0) := by
  intro η hη
  have h1 : ContinuousAt (Xm α x β y) ⟨ρ η, η⟩ := (t1_Xm_deriv α x β y (z := ⟨ρ η, η⟩) hη).continuousAt
  have h2 : ContinuousAt (fun η : ℝ => (⟨ρ η, η⟩ : ℂ)) η := by
    have h3 : ContinuousAt (fun η : ℝ => ((ρ η : ℂ) + (η : ℂ) * Complex.I)) η :=
      (Complex.continuous_ofReal.continuousAt.comp (hρ.continuousAt (Ioi_mem_nhds hη))).add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    refine h3.congr (Eventually.of_forall fun η => ?_)
    apply Complex.ext <;> simp
  exact ((continuous_apply 1).continuousAt.comp (h1.comp (f := fun η : ℝ => (⟨ρ η, η⟩ : ℂ)) h2)).continuousWithinAt

theorem t1_inj {n m : ℕ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ} (hd : Dat α s β t)
    (hg : ∀ i j, x i < y j) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (h : Xm α x β y z = Xm α x β y z') : z = z' := by
  wlog hle : z.im ≤ z'.im generalizing z z'
  · exact (this hz' hz h.symm (le_of_not_ge hle)).symm
  have hT := t1_mem hd hg hz
  have hc1 : Xm α x β y z 0 < 1 := by linarith [hT.2.1, hT.2.2]
  obtain ⟨ρ, hρ, hρc⟩ := t1_curve (x := x) (y := y) hd hT.1 hc1
  have e1 : ρ z.im = z.re := (t1_anti (x := x) β y hd.α_pos hz).injective (by
    rw [hρ _ hz])
  have e2 : ρ z'.im = z'.re := (t1_anti (x := x) β y hd.α_pos hz').injective (by
    rw [hρ _ hz', h])
  rcases hle.eq_or_lt with heq | hlt
  · apply Complex.ext _ heq
    rw [← e1, ← e2, heq]
  exfalso
  obtain ⟨η, hη, hex⟩ := exists_isLocalExtr_Ioo hlt
    ((t1_curve_cont (α := α) (x := x) (β := β) (y := y) hρc).mono fun q hq => lt_of_lt_of_le hz hq.1)
    (by
      have a1 : (⟨ρ z.im, z.im⟩ : ℂ) = z := Complex.ext e1 rfl
      have a2 : (⟨ρ z'.im, z'.im⟩ : ℂ) = z' := Complex.ext e2 rfl
      rw [a1, a2, h])
  have hη0 : 0 < η := hz.trans hη.1
  set p : ℂ := ⟨ρ η, η⟩ with hp
  have hpi : 0 < p.im := hη0
  have hext : IsLocalExtrOn (fun q => Xm α x β y q 1) {q | Xm α x β y q 0 = Xm α x β y p 0} p := by
    have key : ∀ᶠ q in 𝓝[{q | Xm α x β y q 0 = Xm α x β y p 0}] p, (⟨ρ q.im, q.im⟩ : ℂ) = q := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hpi))] with q hq hq0
      refine Complex.ext ?_ rfl
      refine (t1_anti (x := x) β y hd.α_pos hq0).injective ?_
      rw [hρ _ hq0]
      have : Xm α x β y q 0 = Xm α x β y p 0 := hq
      rw [show (⟨q.re, q.im⟩ : ℂ) = q from rfl, this, hp, hρ _ hη0]
    have him : Tendsto Complex.im (𝓝[{q | Xm α x β y q 0 = Xm α x β y p 0}] p) (𝓝 η) :=
      (Complex.continuous_im.tendsto p).mono_left nhdsWithin_le_nhds
    rcases hex with hmin | hmax
    · left
      filter_upwards [key, him.eventually hmin] with q h1 h2
      rw [h1] at h2; exact h2
    · right
      filter_upwards [key, him.eventually hmax] with q h1 h2
      rw [h1] at h2; exact h2
  have hstr := (t1_Xm_smooth α x β y hpi).hasStrictFDerivAt' (t1_Xm_deriv α x β y hpi) (by simp)
  have hs0 := hasStrictFDerivAt_pi'.mp hstr 0
  have hs1 := hasStrictFDerivAt_pi'.mp hstr 1
  obtain ⟨u, v, huv, he⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hs0 hs1
  obtain ⟨q, hq⟩ := (t1_E (t1_J hd.α_pos hd.β_pos hg hpi)).surjective ![u, v]
  have hq' : t1_DX (t1_dW α x p) (t1_dW β y p) q = ![u, v] := hq
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L q) he
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, hq', Matrix.cons_val_zero, Matrix.cons_val_one] at this
  apply huv
  have hu : u = 0 := by nlinarith [mul_self_nonneg u, mul_self_nonneg v]
  have hv : v = 0 := by nlinarith [mul_self_nonneg u, mul_self_nonneg v]
  simp [hu, hv]

theorem t1_surj {n m : ℕ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ} (hd : Dat α s β t)
    (hg : ∀ i j, x i < y j) {Y : Plane} (hY : Y ∈ Tri) :
    ∃ z : ℂ, 0 < z.im ∧ Xm α x β y z = Y := by
  obtain ⟨hY0, hY1, hY2⟩ := hY
  obtain ⟨ρ, hρ, hρc⟩ := t1_curve (x := x) (y := y) hd hY0 (by linarith)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  set g := (y j₀ - x i₀) / 2 with hgdef
  have hgp : 0 < g := by have := hg i₀ j₀; simp only [g]; linarith
  have hπ := Real.pi_pos
  have hπ1 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one hπ]; linarith [Real.pi_gt_three]
  -- near the axis the second coordinate is small
  let η₁ := g * min (Y 0) (Y 1) / 2
  have hmn : 0 < min (Y 0) (Y 1) := lt_min hY0 hY1
  have hη₁ : 0 < η₁ := by simp only [η₁]; positivity
  have hq1 : 1 / Real.pi * (η₁ / g) < min (Y 0) (Y 1) := by
    have : η₁ / g = min (Y 0) (Y 1) / 2 := by simp only [η₁]; field_simp
    rw [this]
    nlinarith
  have hF1 : Xm α x β y ⟨ρ η₁, η₁⟩ 1 < Y 1 := by
    by_cases hw : ρ η₁ ≤ x i₀ + g
    · refine (t1_small1 α x (z := ⟨ρ η₁, η₁⟩) hd.β_pos hd.β_sum hη₁ hgp fun j => ?_).trans_lt
        (hq1.trans_le (min_le_right _ _))
      have := hj₀ j (Finset.mem_univ j)
      simp only [g] at hw ⊢; linarith
    · exfalso
      have h1 := t1_small0 (x := x) β y (z := ⟨ρ η₁, η₁⟩) hd.α_pos hd.α_sum hη₁ hgp fun i => by
        have := hi₀ i (Finset.mem_univ i)
        simp only; linarith
      rw [hρ _ hη₁] at h1
      exact absurd (h1.trans_lt (hq1.trans_le (min_le_left _ _))) (lt_irrefl _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ i j, y j - x i ≤ D := by
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1)))
      (fun p => y p.2 - x p.1) Finset.univ_nonempty
    exact ⟨_, fun i j => hp (i, j) (Finset.mem_univ _)⟩
  have hDp : 0 < D := by linarith [hD i₀ j₀, hg i₀ j₀]
  let e := 1 - Y 0 - Y 1
  have he : 0 < e := by simp only [e]; linarith
  let η₂ := max η₁ (D / e)
  have hη₂ : 0 < η₂ := lt_max_of_lt_left hη₁
  have hF2 : Y 1 < Xm α x β y ⟨ρ η₂, η₂⟩ 1 := by
    have h1 := t1_X2 (x := x) (y := y) hd.α_sum hd.β_sum (z := ⟨ρ η₂, η₂⟩) hη₂
    have h2 : ∑ i, ∑ j, α i * β j * (Real.arctan ((ρ η₂ - x i) / η₂) -
        Real.arctan ((ρ η₂ - y j) / η₂)) ≤ D / η₂ := by
      calc _ ≤ ∑ i, ∑ j, α i * β j * (D / η₂) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ?_ (mul_pos (hd.α_pos i) (hd.β_pos j)).le
            refine (t1_atan_lip (div_le_div_of_nonneg_right (by linarith [hg i j]) hη₂.le)).trans ?_
            rw [← sub_div]
            exact div_le_div_of_nonneg_right (by linarith [hD i j]) hη₂.le
        _ = D / η₂ := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hd.β_sum, mul_one]
            rw [hd.α_sum, one_mul]
    have h3 : D / η₂ ≤ e := by
      rw [div_le_iff₀ hη₂]
      have : D / e ≤ η₂ := le_max_right _ _
      rw [div_le_iff₀ he] at this
      linarith
    have h4 : 1 / Real.pi * (D / η₂) < e := by
      have h5 : 0 < D / η₂ := div_pos hDp hη₂
      have h6 : 1 / Real.pi < 1 := by rw [div_lt_one hπ]; linarith [Real.pi_gt_three]
      nlinarith
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / Real.pi)
    rw [hρ _ hη₂] at h1
    simp only [e] at h4
    linarith
  have hle : η₁ ≤ η₂ := le_max_left _ _
  obtain ⟨η, hη, hF⟩ := intermediate_value_Icc hle
    ((t1_curve_cont (α := α) (x := x) (β := β) (y := y) hρc).mono
      fun q hq => lt_of_lt_of_le hη₁ hq.1) ⟨hF1.le, hF2.le⟩
  have hη0 : 0 < η := lt_of_lt_of_le hη₁ hη.1
  refine ⟨⟨ρ η, η⟩, hη0, ?_⟩
  ext i
  fin_cases i
  · exact hρ _ hη0
  · exact hF

theorem t1_dW_diff {n : ℕ} (α x : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (t1_dW α x) z := by
  unfold t1_dW
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ =>
    DifferentiableAt.const_mul (DifferentiableAt.inv (differentiableAt_id.sub_const _) ?_) _) _
  exact Complex.slitPlane_ne_zero (t1_slit (x i) hz)

theorem t1_prim {n m : ℕ} (α x : Fin n → ℝ) (β y : Fin m → ℝ) :
    ∃ Q : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt Q (Wf β y z * t1_dW α x z) z := by
  have hs : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have hso : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hg : ∀ z : ℂ, 0 < z.im →
      HasFDerivAt (fun z => ContinuousLinearMap.mul ℝ ℂ (Wf β y z * t1_dW α x z))
        ((ContinuousLinearMap.mul ℝ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ
          (deriv (fun z => Wf β y z * t1_dW α x z) z))) z := by
    intro z hz
    have h := ((t1_hasDeriv β y hz).differentiableAt.mul (t1_dW_diff α x hz)).hasDerivAt
    exact (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z (t1_real h)
  have hdiff : DifferentiableOn ℝ (fun z => ContinuousLinearMap.mul ℝ ℂ (Wf β y z * t1_dW α x z))
      {z : ℂ | 0 < z.im} := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  obtain ⟨Q, hQ⟩ := hs.exists_forall_hasFDerivAt_of_fderiv_symmetric hso hdiff (fun z hz h k => by
      rw [(hg z hz).fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
      ring)
  refine ⟨Q, fun z hz => ?_⟩
  refine hasFDerivAt_of_restrictScalars ℝ (hQ z hz) ?_
  ext
  all_goals simp [mul_comm]

/-- derivative of the potential -/
noncomputable def t1_dV (p : Plane) (L : ℂ →L[ℝ] Plane) : ℂ →L[ℝ] ℝ :=
  p 0 • (ContinuousLinearMap.proj 0).comp L + p 1 • (ContinuousLinearMap.proj 1).comp L

theorem t1_dV_apply (p : Plane) (L : ℂ →L[ℝ] Plane) (h : ℂ) :
    t1_dV p L h = p 0 * L h 0 + p 1 * L h 1 := by simp [t1_dV]

theorem t1_pot {n m : ℕ} (r a b κ : ℝ) (α x : Fin n → ℝ) (β y : Fin m → ℝ) :
    ∃ V : ℂ → ℝ, ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ V z ∧
      HasFDerivAt V (t1_dV (Pm r a b α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z))) z := by
  obtain ⟨Q, hQ⟩ := t1_prim α x β y
  have hso : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨fun z => r * ((Q z).im - (Wf α x z).re * (Wf β y z).im) + a * (Wf α x z).im -
    b * (Wf β y z).im + κ, fun z hz => ⟨?_, ?_⟩⟩
  · have hQs : ContDiffAt ℝ ∞ Q z := by
      have h : DifferentiableOn ℂ Q {z : ℂ | 0 < z.im} := fun z hz =>
        (hQ z hz).differentiableAt.differentiableWithinAt
      exact ((h.contDiffOn hso).contDiffAt (hso.mem_nhds hz)).restrict_scalars ℝ
    have him := Complex.imCLM.contDiff (n := ∞)
    have hre := Complex.reCLM.contDiff (n := ∞)
    have h1 := him.contDiffAt.comp z hQs
    have h2 := hre.contDiffAt.comp z (t1_smooth α x hz)
    have h3 := him.contDiffAt.comp z (t1_smooth β y hz)
    have h4 := him.contDiffAt.comp z (t1_smooth α x hz)
    exact (((contDiffAt_const.mul (h1.sub (h2.mul h3))).add (contDiffAt_const.mul h4)).sub
      (contDiffAt_const.mul h3)).add contDiffAt_const
  · have h1 := Complex.imCLM.hasFDerivAt.comp z (t1_real (hQ z hz))
    have h2 := Complex.reCLM.hasFDerivAt.comp z (t1_real (t1_hasDeriv α x hz))
    have h3 := Complex.imCLM.hasFDerivAt.comp z (t1_real (t1_hasDeriv β y hz))
    have h4 := Complex.imCLM.hasFDerivAt.comp z (t1_real (t1_hasDeriv α x hz))
    refine (((((h1.sub (h2.mul h3)).const_mul r).add (h4.const_mul a)).sub
      (h3.const_mul b)).add_const κ).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h => ?_
    rw [t1_dV_apply, t1_DX_zero, t1_DX_one]
    simp only [Pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_apply,
      sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
      Complex.reCLM_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, Function.comp_apply,
      Complex.mul_im, Complex.mul_re]
    ring

section Pull

variable {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
  {V : ℂ → ℝ} {U : Plane → ℝ}

theorem t1_U_smooth (hd : Dat α s β t) (hg : ∀ i j, x i < y j)
    (hV : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ V z)
    (hU : ∀ z : ℂ, 0 < z.im → U (Xm α x β y z) = V z) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ U (Xm α x β y z) := by
  have hJ := t1_J hd.α_pos hd.β_pos hg hz
  have hX := t1_Xm_smooth α x β y hz
  have hX' : HasFDerivAt (Xm α x β y) (t1_E hJ : ℂ →L[ℝ] Plane) z := by
    rw [t1_E_coe]; exact t1_Xm_deriv α x β y hz
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hl := hX.to_localInverse hX' hn
  have hl0 : hX.localInverse hX' hn (Xm α x β y z) = z := hX.localInverse_apply_image hX' hn
  have hr : ∀ᶠ Y in 𝓝 (Xm α x β y z), Xm α x β y (hX.localInverse hX' hn Y) = Y :=
    (hX.hasStrictFDerivAt' hX' hn).eventually_right_inverse
  have him : ∀ᶠ Y in 𝓝 (Xm α x β y z), 0 < (hX.localInverse hX' hn Y).im := by
    have : ContinuousAt (fun Y => (hX.localInverse hX' hn Y).im) (Xm α x β y z) :=
      Complex.continuous_im.continuousAt.comp hl.continuousAt
    exact this.eventually (lt_mem_nhds (by beta_reduce; rw [hl0]; exact hz))
  have hV' : ContDiffAt ℝ ∞ V (hX.localInverse hX' hn (Xm α x β y z)) := by rw [hl0]; exact hV z hz
  refine (hV'.comp _ hl).congr_of_eventuallyEq ?_
  filter_upwards [hr, him] with Y h1 h2
  rw [Function.comp_apply, ← hU _ h2, h1]

theorem t1_ev {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ q in 𝓝 z, 0 < q.im := Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)

theorem t1_DX_surj (hd : Dat α s β t) (hg : ∀ i j, x i < y j) {z : ℂ} (hz : 0 < z.im) (v : Plane) :
    ∃ h, t1_DX (t1_dW α x z) (t1_dW β y z) h = v :=
  (t1_E (t1_J hd.α_pos hd.β_pos hg hz)).surjective v

theorem t1_U_grad (hd : Dat α s β t) (hg : ∀ i j, x i < y j)
    (hV : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ V z ∧
      HasFDerivAt V (t1_dV (Pm r a b α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z))) z)
    (hU : ∀ z : ℂ, 0 < z.im → U (Xm α x β y z) = V z) {z : ℂ} (hz : 0 < z.im) (v : Plane) :
    fderiv ℝ U (Xm α x β y z) v = Pm r a b α x β y z 0 * v 0 + Pm r a b α x β y z 1 * v 1 := by
  have h1 := ((t1_U_smooth hd hg (fun z hz => (hV z hz).1) hU hz).differentiableAt
    (by simp)).hasFDerivAt.comp z (t1_Xm_deriv α x β y hz)
  have h2 : HasFDerivAt (U ∘ Xm α x β y) _ z := (hV z hz).2.congr_of_eventuallyEq
    ((t1_ev hz).mono fun q hq => hU q hq)
  obtain ⟨h, rfl⟩ := t1_DX_surj hd hg hz v
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L h) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, t1_dV_apply] at this
  exact this

theorem t1_D2 (hd : Dat α s β t) (hg : ∀ i j, x i < y j)
    (hV : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ V z ∧
      HasFDerivAt V (t1_dV (Pm r a b α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z))) z)
    (hU : ∀ z : ℂ, 0 < z.im → U (Xm α x β y z) = V z) {z : ℂ} (hz : 0 < z.im) (h : ℂ) (v : Plane) :
    fderiv ℝ (fderiv ℝ U) (Xm α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z) h) v =
      r * (t1_dW β y z * h).re * v 0 + r * (t1_dW α x z * h).re * v 1 := by
  have hs := t1_U_smooth hd hg (fun z hz => (hV z hz).1) hU hz
  have h1 : DifferentiableAt ℝ (fderiv ℝ U) (Xm α x β y z) :=
    (hs.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _ h1.hasFDerivAt).comp z
    (t1_Xm_deriv α x β y hz)
  have e : (fun q => fderiv ℝ U (Xm α x β y q) v) =ᶠ[𝓝 z] fun q =>
      (r * (Wf β y q).re + a) * v 0 + (r * (Wf α x q).re + b) * v 1 :=
    (t1_ev hz).mono fun q hq => by
      beta_reduce
      rw [t1_U_grad hd hg hV hU hq v]; simp [Pm]
  have h3 := Complex.reCLM.hasFDerivAt.comp z (t1_real (t1_hasDeriv α x hz))
  have h4 := Complex.reCLM.hasFDerivAt.comp z (t1_real (t1_hasDeriv β y hz))
  have h5 := ((((h4.const_mul r).add_const a).mul_const (v 0)).add
    (((h3.const_mul r).add_const b).mul_const (v 1))).congr_of_eventuallyEq e
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L h) (h2.unique h5)
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.apply_apply,
    Complex.reCLM_apply, ContinuousLinearMap.mul_apply', smul_eq_mul] at this
  rw [this]; ring

theorem t1_det (hd : Dat α s β t) (hg : ∀ i j, x i < y j)
    (hV : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ V z ∧
      HasFDerivAt V (t1_dV (Pm r a b α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z))) z)
    (hU : ∀ z : ℂ, 0 < z.im → U (Xm α x β y z) = V z) {z : ℂ} (hz : 0 < z.im) :
    (hessian U (Xm α x β y z)).det = r ^ 2 := by
  have hJ := t1_J hd.α_pos hd.β_pos hg hz
  set A := t1_dW α x z
  set B := t1_dW β y z
  have key : ∀ (h : ℂ) (j : Fin 2), (A * h).im * hessian U (Xm α x β y z) 0 j -
      (B * h).im * hessian U (Xm α x β y z) 1 j = r * (B * h).re * (Pi.single j 1 : Plane) 0 +
        r * (A * h).re * (Pi.single j 1 : Plane) 1 := by
    intro h j
    rw [← t1_D2 hd hg hV hU hz h (Pi.single j 1)]
    conv_rhs => rw [plane_decomp (t1_DX (t1_dW α x z) (t1_dW β y z) h)]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, t1_DX_zero, t1_DX_one]
    simp only [hessian]
    ring
  have e1 := key 1 0
  have e2 := key 1 1
  have e3 := key Complex.I 0
  have e4 := key Complex.I 1
  simp only [mul_one, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
    zero_add, zero_sub, add_zero, Pi.single_eq_same, Fin.isValue, ne_eq, one_ne_zero, zero_ne_one,
    not_false_eq_true, Pi.single_eq_of_ne] at e1 e2 e3 e4
  rw [Matrix.det_fin_two]
  have hJ' : 0 < A.im * B.re - A.re * B.im := by
    simpa [Complex.mul_im, sub_eq_add_neg, add_comm] using hJ
  set H00 := hessian U (Xm α x β y z) 0 0
  set H01 := hessian U (Xm α x β y z) 0 1
  set H10 := hessian U (Xm α x β y z) 1 0
  set H11 := hessian U (Xm α x β y z) 1 1
  have k : (A.im * H00 - B.im * H10) * (A.re * H01 - B.re * H11) -
      (A.im * H01 - B.im * H11) * (A.re * H00 - B.re * H10) =
      (r * B.re) * (r * -A.im) - (r * A.re) * (r * -B.im) := by rw [e1, e2, e3, e4]
  have : (A.im * B.re - A.re * B.im) * (H00 * H11 - H01 * H10 - r ^ 2) = 0 := by
    linear_combination -k
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hJ'.ne'
  · linarith

theorem t1_psd (hr : 0 < r) (hd : Dat α s β t) (hg : ∀ i j, x i < y j)
    (hV : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ V z ∧
      HasFDerivAt V (t1_dV (Pm r a b α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z))) z)
    (hU : ∀ z : ℂ, 0 < z.im → U (Xm α x β y z) = V z) {z : ℂ} (hz : 0 < z.im) (v : Plane) :
    0 ≤ fderiv ℝ (fderiv ℝ U) (Xm α x β y z) v v := by
  obtain ⟨h, rfl⟩ := t1_DX_surj hd hg hz v
  rw [t1_D2 hd hg hV hU hz, t1_DX_zero, t1_DX_one]
  have := t1_quad (t1_dW α x z) (t1_dW β y z) h
  have h2 : 0 ≤ r * (Complex.normSq h * (t1_dW α x z * (starRingEnd ℂ) (t1_dW β y z)).im) :=
    mul_nonneg hr.le (mul_nonneg (Complex.normSq_nonneg _) (t1_J hd.α_pos hd.β_pos hg hz).le)
  rw [← this] at h2
  linarith

theorem t1_tri_convex : Convex ℝ Tri := by
  rintro X ⟨h1, h2, h3⟩ Y ⟨h4, h5, h6⟩ p q hp hq hpq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rcases hp.eq_or_lt with h | h
    · subst h; nlinarith
    · nlinarith [mul_nonneg hq h4.le, mul_pos h h1]
  · rcases hp.eq_or_lt with h | h
    · subst h; nlinarith
    · nlinarith [mul_nonneg hq h5.le, mul_pos h h2]
  · rcases hp.eq_or_lt with h | h
    · subst h; nlinarith
    · nlinarith [mul_nonneg hq (sub_nonneg.mpr h6.le), mul_pos h (sub_pos.mpr h3)]

theorem t1_tri_open : IsOpen Tri :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem t1_subgrad (hr : 0 < r) (hd : Dat α s β t) (hg : ∀ i j, x i < y j)
    (hV : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ V z ∧
      HasFDerivAt V (t1_dV (Pm r a b α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z))) z)
    (hU : ∀ z : ℂ, 0 < z.im → U (Xm α x β y z) = V z) {z : ℂ} (hz : 0 < z.im) {Y : Plane}
    (hY : Y ∈ Tri) :
    U (Xm α x β y z) + ∑ i, Pm r a b α x β y z i * (Y i - Xm α x β y z i) ≤ U Y := by
  set X := Xm α x β y z with hX
  set d : Plane := Y - X with hdd
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, X + τ • d ∈ Tri := by
    intro τ hτ
    have := t1_tri_convex (t1_mem hd hg hz) hY (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    convert this using 1
    simp only [hdd, hX]; module
  have hsm : ∀ τ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ U (X + τ • d) := by
    intro τ hτ
    obtain ⟨q, hq, e⟩ := t1_surj hd hg (hseg τ hτ)
    rw [← e]; exact t1_U_smooth hd hg (fun z hz => (hV z hz).1) hU hq
  have hl : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => X + τ • d) d τ := fun τ => hasDerivAt_line X d τ
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => U (X + τ • d))
      (fderiv ℝ U (X + τ • d) d) τ := fun τ hτ =>
    ((hsm τ hτ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ (hl τ)
  have h2 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => fderiv ℝ U (X + τ • d) d)
      (fderiv ℝ (fderiv ℝ U) (X + τ • d) d d) τ := fun τ hτ => by
    have h3 : DifferentiableAt ℝ (fderiv ℝ U) (X + τ • d) :=
      ((hsm τ hτ).fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
    exact ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp _ h3.hasFDerivAt).comp_hasDerivAt τ (hl τ)
  have m1 : MonotoneOn (fun τ : ℝ => fderiv ℝ U (X + τ • d) d) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun τ hτ => (h2 τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (h2 τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) ?_
    intro τ hτ
    rw [(h2 τ (interior_subset hτ)).deriv]
    obtain ⟨q, hq, e⟩ := t1_surj hd hg (hseg τ (interior_subset hτ))
    rw [← e]; exact t1_psd hr hd hg hV hU hq d
  have m2 : MonotoneOn (fun τ : ℝ => U (X + τ • d) - τ * fderiv ℝ U X d) (Icc 0 1) := by
    have h3 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => U (X + τ • d) - τ * fderiv ℝ U X d)
        (fderiv ℝ U (X + τ • d) d - 1 * fderiv ℝ U X d) τ := fun τ hτ =>
      (h1 τ hτ).fun_sub ((hasDerivAt_id' τ).mul_const _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun τ hτ => (h3 τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (h3 τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) ?_
    intro τ hτ
    have hτ' := interior_subset hτ
    rw [(h3 τ hτ').deriv]
    have := m1 (left_mem_Icc.mpr zero_le_one) hτ' hτ'.1
    simp only [zero_smul, add_zero] at this
    linarith
  have hfin := m2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul] at hfin
  have hY' : X + d = Y := by simp [hdd]
  rw [hY', hX, t1_U_grad hd hg hV hU hz d] at hfin
  simp only [Fin.sum_univ_two]
  simp only [hdd, Pi.sub_apply] at hfin
  linarith

end Pull

section Abs

def t1_CT : Set Plane := {X | 0 ≤ X 0 ∧ 0 ≤ X 1 ∧ X 0 + X 1 ≤ 1}

def t1_dot (p v : Plane) : ℝ := p 0 * v 0 + p 1 * v 1

variable {ι : Type} {X P : ι → Plane} {V : ι → ℝ}

def t1_L (X P : ι → Plane) (V : ι → ℝ) (z : ι) (Y : Plane) : ℝ := V z + t1_dot (P z) (Y - X z)

noncomputable def t1_F (X P : ι → Plane) (V : ι → ℝ) (Y : Plane) : ℝ := ⨆ z, t1_L X P V z Y

def t1_Bd (X P : ι → Plane) (K p : Plane) : Prop :=
  ∃ l : Filter ι, l.NeBot ∧ Tendsto X l (𝓝 K) ∧ Tendsto P l (𝓝 p)

theorem t1_L_cont (z : ι) : Continuous (t1_L X P V z) := by
  unfold t1_L t1_dot
  simp only [Pi.sub_apply]
  fun_prop

theorem t1_bary (z : ι) (Y : Plane) : t1_L X P V z Y = (1 - Y 0 - Y 1) * t1_L X P V z ![0, 0] +
    Y 0 * t1_L X P V z ![1, 0] + Y 1 * t1_L X P V z ![0, 1] := by
  simp only [t1_L, t1_dot, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem t1_A (H : ∀ z z', t1_L X P V z (X z') ≤ V z') {K p : Plane} (h : t1_Bd X P K p) (z z' : ι) :
    t1_L X P V z K + t1_dot p (X z' - K) ≤ V z' := by
  obtain ⟨l, hl, hX, hP⟩ := h
  have hX0 := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hX
  have hX1 := (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hX
  have hP0 := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hP
  have hP1 := (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hP
  have h1 := ((t1_L_cont (X := X) (P := P) (V := V) z).continuousAt.tendsto.comp hX).add
    ((hP0.mul (tendsto_const_nhds (x := X z' 0) |>.sub hX0)).add
      (hP1.mul (tendsto_const_nhds (x := X z' 1) |>.sub hX1)))
  refine le_of_tendsto h1 (Eventually.of_forall fun q => ?_)
  have h2 := H z q
  have h3 := H q z'
  simp only [t1_L, t1_dot, Pi.sub_apply, Function.comp_apply] at h2 h3 ⊢
  linarith

variable [Nonempty ι]

theorem t1_bdd (H : ∀ z z', t1_L X P V z (X z') ≤ V z') {p0 p1 p2 : Plane}
    (h0 : t1_Bd X P ![0, 0] p0) (h1 : t1_Bd X P ![1, 0] p1) (h2 : t1_Bd X P ![0, 1] p2)
    {Y : Plane} (hY : Y ∈ t1_CT) : BddAbove (range fun z => t1_L X P V z Y) := by
  obtain ⟨z'⟩ := ‹Nonempty ι›
  refine ⟨(1 - Y 0 - Y 1) * (V z' - t1_dot p0 (X z' - ![0, 0])) +
    Y 0 * (V z' - t1_dot p1 (X z' - ![1, 0])) + Y 1 * (V z' - t1_dot p2 (X z' - ![0, 1])), ?_⟩
  rintro _ ⟨z, rfl⟩
  beta_reduce
  rw [t1_bary]
  have a0 := t1_A H h0 z z'
  have a1 := t1_A H h1 z z'
  have a2 := t1_A H h2 z z'
  have b0 : 0 ≤ 1 - Y 0 - Y 1 := by linarith [hY.2.2]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) b0)
    (mul_le_mul_of_nonneg_left (by linarith) hY.1)) (mul_le_mul_of_nonneg_left (by linarith) hY.2.1)

theorem t1_F_X (H : ∀ z z', t1_L X P V z (X z') ≤ V z') (z : ι) : t1_F X P V (X z) = V z := by
  refine le_antisymm (ciSup_le fun q => H q z) ?_
  have : t1_L X P V z (X z) = V z := by simp [t1_L, t1_dot]
  rw [← this]
  refine le_ciSup (f := fun q => t1_L X P V q (X z)) ⟨V z, ?_⟩ z
  rintro _ ⟨q, rfl⟩
  exact H q z

theorem t1_F_conv (B : ∀ Y ∈ t1_CT, BddAbove (range fun z => t1_L X P V z Y)) {Y Z : Plane}
    (hY : Y ∈ t1_CT) (hZ : Z ∈ t1_CT) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    t1_F X P V (p • Y + q • Z) ≤ p * t1_F X P V Y + q * t1_F X P V Z := by
  refine ciSup_le fun z => ?_
  have e : t1_L X P V z (p • Y + q • Z) = p * t1_L X P V z Y + q * t1_L X P V z Z := by
    obtain rfl : q = 1 - p := by linarith
    simp only [t1_L, t1_dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (B Y hY) z) hp)
    (mul_le_mul_of_nonneg_left (le_ciSup (B Z hZ) z) hq)

theorem t1_supp (H : ∀ z z', t1_L X P V z (X z') ≤ V z')
    (B : ∀ Y ∈ t1_CT, BddAbove (range fun z => t1_L X P V z Y)) (hX : ∀ z, X z ∈ Tri)
    (hXs : ∀ Y ∈ Tri, ∃ z, X z = Y) {K p Y : Plane} (h : t1_Bd X P K p) (hY : Y ∈ t1_CT) :
    t1_F X P V K + t1_dot p (Y - K) ≤ t1_F X P V Y := by
  obtain ⟨z0⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨z0⟩
  have hz0 := hX z0
  have key : ∀ τ ∈ Ioc (0 : ℝ) 1, t1_F X P V K + t1_dot p (Y - K) + τ * t1_dot p (X z0 - Y) ≤
      (1 - τ) * t1_F X P V Y + τ * V z0 := by
    intro τ hτ
    have hmem : (1 - τ) • Y + τ • X z0 ∈ Tri := by
      have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · nlinarith [mul_nonneg h1 hY.1, mul_pos hτ.1 hz0.1]
      · nlinarith [mul_nonneg h1 hY.2.1, mul_pos hτ.1 hz0.2.1]
      · nlinarith [mul_nonneg h1 (sub_nonneg.mpr hY.2.2), mul_pos hτ.1 (sub_pos.mpr hz0.2.2)]
    have hz0' : X z0 ∈ t1_CT := ⟨hz0.1.le, hz0.2.1.le, hz0.2.2.le⟩
    have h2 := t1_F_conv B hY hz0' (sub_nonneg.mpr hτ.2) hτ.1.le (by ring)
    rw [t1_F_X H z0] at h2
    refine le_trans ?_ h2
    obtain ⟨q, hq⟩ := hXs _ hmem
    rw [← hq, t1_F_X H q]
    have h3 : t1_F X P V K ≤ V q - t1_dot p (X q - K) :=
      ciSup_le fun z => by linarith [t1_A H h z q]
    have h4 : t1_dot p (X q - K) = t1_dot p (Y - K) + τ * t1_dot p (X z0 - Y) := by
      rw [hq]
      simp only [t1_dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    linarith
  have c1 : Tendsto (fun τ : ℝ => t1_F X P V K + t1_dot p (Y - K) + τ * t1_dot p (X z0 - Y))
      (𝓝[>] 0) (𝓝 (t1_F X P V K + t1_dot p (Y - K) + 0 * t1_dot p (X z0 - Y))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun τ : ℝ => (1 - τ) * t1_F X P V Y + τ * V z0)
      (𝓝[>] 0) (𝓝 ((1 - 0) * t1_F X P V Y + 0 * V z0)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto c1 c2
    (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ using key τ hτ)
  simpa using this

theorem t1_F_cont (B : ∀ Y ∈ t1_CT, BddAbove (range fun z => t1_L X P V z Y)) :
    ContinuousOn (t1_F X P V) t1_CT := by
  intro Y0 hY0
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup ha
    have h1 : ∀ᶠ Y in 𝓝[t1_CT] Y0, a < t1_L X P V z Y :=
      ((t1_L_cont z).continuousAt.continuousWithinAt).eventually (lt_mem_nhds hz)
    filter_upwards [h1, self_mem_nhdsWithin] with Y h2 hY
    exact h2.trans_le (le_ciSup (B Y hY) z)
  · have v0 : (![0, 0] : Plane) ∈ t1_CT := by simp [t1_CT]
    have v1 : (![1, 0] : Plane) ∈ t1_CT := by simp [t1_CT]
    have v2 : (![0, 1] : Plane) ∈ t1_CT := by simp [t1_CT]
    set g : Plane → ℝ := fun Y => |(1 - Y0 0 - Y0 1) - (1 - Y 0 - Y 1)| / (1 - Y0 0 - Y0 1) +
      |Y0 0 - Y 0| / Y0 0 + |Y0 1 - Y 1| / Y0 1 with hg
    have hgc : Continuous g := by simp only [hg, div_eq_mul_inv]; fun_prop
    have hg0 : g Y0 = 0 := by simp [hg]
    set G : Plane → ℝ := fun Y => (1 - g Y) * t1_F X P V Y0 +
      (((1 - Y 0 - Y 1) - (1 - g Y) * (1 - Y0 0 - Y0 1)) * t1_F X P V ![0, 0] +
      (Y 0 - (1 - g Y) * Y0 0) * t1_F X P V ![1, 0] +
      (Y 1 - (1 - g Y) * Y0 1) * t1_F X P V ![0, 1]) with hG
    have hGc : Continuous G := by simp only [hG]; fun_prop
    have hG0 : G Y0 = t1_F X P V Y0 := by simp [hG, hg0]
    have e1 : ∀ᶠ Y in 𝓝[t1_CT] Y0, G Y < a :=
      hGc.continuousAt.continuousWithinAt.eventually (gt_mem_nhds (by rw [hG0]; exact ha))
    have e2 : ∀ᶠ Y in 𝓝[t1_CT] Y0, g Y < 1 :=
      hgc.continuousAt.continuousWithinAt.eventually (gt_mem_nhds (by rw [hg0]; exact one_pos))
    filter_upwards [e1, e2, self_mem_nhdsWithin] with Y h1 h2 hY
    refine lt_of_le_of_lt (ciSup_le fun z => ?_) h1
    have aux : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → ∀ l, |p - q| / p ≤ l → 0 ≤ q - (1 - l) * p := by
      intro p q hp hq l hl
      rcases hp.eq_or_lt with h | h
      · rw [← h]; simpa using hq
      · rw [div_le_iff₀ h] at hl
        nlinarith [le_abs_self (p - q)]
    have n0 : 0 ≤ 1 - Y0 0 - Y0 1 := by linarith [hY0.2.2]
    have m0 : 0 ≤ 1 - Y 0 - Y 1 := by linarith [hY.2.2]
    have d0 : 0 ≤ |(1 - Y0 0 - Y0 1) - (1 - Y 0 - Y 1)| / (1 - Y0 0 - Y0 1) :=
      div_nonneg (abs_nonneg _) n0
    have d1 : 0 ≤ |Y0 0 - Y 0| / Y0 0 := div_nonneg (abs_nonneg _) hY0.1
    have d2 : 0 ≤ |Y0 1 - Y 1| / Y0 1 := div_nonneg (abs_nonneg _) hY0.2.1
    have c0 := aux _ _ n0 m0 (g Y) (by simp only [hg]; linarith)
    have c1 := aux _ _ hY0.1 hY.1 (g Y) (by simp only [hg]; linarith)
    have c2 := aux _ _ hY0.2.1 hY.2.1 (g Y) (by simp only [hg]; linarith)
    have l0 := mul_le_mul_of_nonneg_left (le_ciSup (B _ v0) z) c0
    have l1 := mul_le_mul_of_nonneg_left (le_ciSup (B _ v1) z) c1
    have l2 := mul_le_mul_of_nonneg_left (le_ciSup (B _ v2) z) c2
    have l3 := mul_le_mul_of_nonneg_left (le_ciSup (B _ hY0) z) (sub_nonneg.mpr h2.le)
    have hb := t1_bary (X := X) (P := P) (V := V) z Y
    have hb0 := t1_bary (X := X) (P := P) (V := V) z Y0
    have : t1_L X P V z Y = (1 - g Y) * t1_L X P V z Y0 +
      (((1 - Y 0 - Y 1) - (1 - g Y) * (1 - Y0 0 - Y0 1)) * t1_L X P V z ![0, 0] +
      (Y 0 - (1 - g Y) * Y0 0) * t1_L X P V z ![1, 0] +
      (Y 1 - (1 - g Y) * Y0 1) * t1_L X P V z ![0, 1]) := by rw [hb, hb0]; ring
    rw [this]
    exact add_le_add l3 (add_le_add (add_le_add l0 l1) l2)

end Abs

theorem t1_ps_succ {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    ∑ l with l.val < i.val + 1, α l = ∑ l with l.val < i.val, α l + α i := by
  have : (Finset.univ.filter fun l : Fin n => l.val < i.val + 1) =
      insert i (Finset.univ.filter fun l : Fin n => l.val < i.val) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem t1_ps_mono {n : ℕ} {α : Fin n → ℝ} (h : ∀ i, 0 < α i) {k l : ℕ} (hkl : k ≤ l) :
    ∑ i with i.val < k, α i ≤ ∑ i with i.val < l, α i := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => (h i).le)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

theorem t1_pl_zero {n : ℕ} {α : Fin n → ℝ} (s : Fin n → ℝ) (h : ∀ i, 0 < α i) : pl α s 0 = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  have : 0 ≤ ∑ i with i < l, α i := Finset.sum_nonneg fun i _ => (h i).le
  rw [max_eq_right (by linarith), min_eq_left (h l).le, mul_zero]

theorem t1_leg {n : ℕ} {α s : Fin (n + 1) → ℝ} (h : ∀ i, 0 < α i) (h1 : ∑ i, α i = 1) (g : ℝ → ℝ)
    (hconv : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      g ((1 - τ) * p + τ * q) ≤ (1 - τ) * g p + τ * g q)
    (ha : ∀ i : Fin (n + 1), ∀ q ∈ Icc (0 : ℝ) 1,
      g (∑ l with l.val < i.val, α l) + s i * (q - ∑ l with l.val < i.val, α l) ≤ g q)
    (hb : ∀ i : Fin (n + 1), ∀ q ∈ Icc (0 : ℝ) 1,
      g (∑ l with l.val < i.val + 1, α l) + s i * (q - ∑ l with l.val < i.val + 1, α l) ≤ g q)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : g q = g 0 + pl α s q := by
  set S : ℕ → ℝ := fun k => ∑ l : Fin (n + 1) with l.val < k, α l with hS
  have S0 : S 0 = 0 := by simp [hS]
  have S1 : S (n + 1) = 1 := by
    rw [← h1]; simp only [hS]
    rw [Finset.filter_true_of_mem (fun l _ => l.isLt)]
  have Sm : ∀ {k l : ℕ}, k ≤ l → S k ≤ S l := fun hkl => t1_ps_mono h hkl
  have Smem : ∀ k ≤ n + 1, S k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by rw [← S0]; exact Sm (Nat.zero_le k), by rw [← S1]; exact Sm hk⟩
  have Ss : ∀ i : Fin (n + 1), S (i.val + 1) = S i.val + α i := fun i => t1_ps_succ α i
  have gs : ∀ i : Fin (n + 1), g (S (i.val + 1)) = g (S i.val) + s i * α i := by
    intro i
    have a1 := ha i _ (Smem (i.val + 1) i.isLt)
    have a2 := hb i _ (Smem i.val i.isLt.le)
    change g (S i.val) + s i * (S (i.val + 1) - S i.val) ≤ _ at a1
    change g (S (i.val + 1)) + s i * (S i.val - S (i.val + 1)) ≤ _ at a2
    rw [Ss i] at a1 a2 ⊢
    nlinarith
  have gk : ∀ k ≤ n + 1, g (S k) = g 0 + ∑ l : Fin (n + 1) with l.val < k, s l * α l := by
    intro k
    induction k with
    | zero => intro _; simp [S0]
    | succ k ih =>
      intro hk
      have e1 := gs ⟨k, hk⟩
      have e2 := t1_ps_succ (fun l => s l * α l) ⟨k, hk⟩
      simp only at e1 e2
      rw [e1, e2, ih (by omega)]; ring
  have hex : ∃ k, q ≤ S (k + 1) := ⟨n, by rw [S1]; exact hq.2⟩
  set k := Nat.find hex with hk
  have hk1 : q ≤ S (k + 1) := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex (by rw [S1]; exact hq.2)
  have hk2 : S k ≤ q := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, S0]; exact hq.1
    · have := Nat.find_min hex (m := k - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      exact (not_le.mp this).le
  set i : Fin (n + 1) := ⟨k, by omega⟩ with hi
  have hpl : pl α s q = ∑ l : Fin (n + 1) with l.val < k, s l * α l + s i * (q - S k) := by
    have : ∀ l : Fin (n + 1), s l * min (max (q - ∑ j with j < l, α j) 0) (α l) =
        (if l.val < k then s l * α l else 0) + (if l = i then s i * (q - S k) else 0) := by
      intro l
      have hSl : ∑ j with j < l, α j = S l.val := by simp only [hS, Fin.lt_def]
      rw [hSl]
      rcases lt_trichotomy l.val k with hl | hl | hl
      · have : S (l.val + 1) ≤ S k := Sm hl
        rw [Ss] at this
        rw [if_pos hl, if_neg (by rw [hi, Fin.ext_iff]; simp only; omega),
          max_eq_left (by linarith [h l]), min_eq_right (by linarith), add_zero]
      · have e : l = i := Fin.ext hl
        rw [e] at hl ⊢
        have e2 := Ss i
        rw [hl] at e2
        rw [if_neg (by omega), if_pos rfl, hl, max_eq_left (by linarith), min_eq_left (by linarith),
          zero_add]
      · have : S (k + 1) ≤ S l.val := Sm hl
        rw [if_neg (by omega), if_neg (by rw [hi, Fin.ext_iff]; simp only; omega),
          max_eq_right (by linarith), min_eq_left (h l).le]
        simp
    unfold pl
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_filter]
    simp
  rw [hpl]
  have e1 := gk k (by omega)
  have lo := ha i q hq
  change g (S k) + s i * (q - S k) ≤ g q at lo
  have e3 := Ss i
  have e4 := gs i
  change S (k + 1) = S k + α i at e3
  change g (S (k + 1)) = g (S k) + s i * α i at e4
  have hαi := h i
  have hτ : (q - S k) / α i ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hαi.le, by rw [div_le_one hαi]; linarith⟩
  have up := hconv _ (Smem k (by omega)) _ (Smem (k + 1) (by omega)) _ hτ
  have e5 : (q - S k) / α i * α i = q - S k := div_mul_cancel₀ _ hαi.ne'
  have e6 : (1 - (q - S k) / α i) * S k + (q - S k) / α i * S (k + 1) = q := by
    rw [e3]; linear_combination e5
  rw [e6, e4] at up
  have e7 : (1 - (q - S k) / α i) * g (S k) + (q - S k) / α i * (g (S k) + s i * α i) =
      g (S k) + s i * (q - S k) := by linear_combination s i * e5
  rw [e7] at up
  linarith

theorem t1_log_lim {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ => Complex.log ((c : ℂ) + ε * Complex.I)) (𝓝[>] 0) (𝓝 (Complex.log c)) := by
  have h1 : Tendsto (fun ε : ℝ => (c : ℂ) + ε * Complex.I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ε : ℝ => (c : ℂ) + ε * Complex.I := by fun_prop
      have h := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa using le_of_lt hε
  have h2 : ContinuousWithinAt Complex.log {z : ℂ | 0 ≤ z.im} (c : ℂ) := by
    rcases lt_or_gt_of_ne hc with h | h
    · exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero (by simpa using h) (by simp)
    · exact (continuousAt_clog (Complex.ofReal_mem_slitPlane.2 h)).continuousWithinAt
  exact h2.tendsto.comp h1

theorem t1_Wf_lim {n : ℕ} (α x : Fin n → ℝ) {w : ℝ} (hw : ∀ i, w ≠ x i) :
    Tendsto (fun ε : ℝ => Wf α x ((w : ℂ) + ε * Complex.I)) (𝓝[>] 0) (𝓝 (Wf α x w)) := by
  unfold Wf
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_)
  have := t1_log_lim (sub_ne_zero.mpr (hw i))
  rw [Complex.ofReal_sub] at this
  refine this.congr fun ε => ?_
  congr 1; ring

theorem t1_re_b {n : ℕ} (α x : Fin n → ℝ) (w : ℝ) :
    (Wf α x (w : ℂ)).re = 1 / Real.pi * ∑ i, α i * Real.log (w - x i) := by
  unfold Wf
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_sub, Complex.log_ofReal_re]

theorem t1_im_b {n : ℕ} (α x : Fin n → ℝ) (w : ℝ) :
    (Wf α x (w : ℂ)).im = ∑ i with w < x i, α i := by
  unfold Wf
  rw [Complex.im_ofReal_mul, Complex.im_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_ofReal_mul, ← Complex.ofReal_sub, Complex.log_im]
  split_ifs with h
  · rw [Complex.arg_ofReal_of_neg (by linarith)]
    field_simp
  · rw [Complex.arg_ofReal_of_nonneg (by linarith)]
    simp

theorem t1_near_r {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    ∀ᶠ w in 𝓝[>] c, ∀ i, (w < x i ↔ c < x i) ∧ w ≠ x i := by
  refine eventually_all.2 fun i => ?_
  rcases le_or_gt (x i) c with h | h
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : c < w := hw
    exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, (h.trans_lt hw').ne'⟩
  · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h)] with w hw
    exact ⟨⟨fun _ => h, fun _ => hw⟩, ne_of_lt hw⟩

theorem t1_near_l {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    ∀ᶠ w in 𝓝[<] c, ∀ i, (w < x i ↔ c ≤ x i) ∧ w ≠ x i := by
  refine eventually_all.2 fun i => ?_
  rcases lt_or_ge (x i) c with h | h
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with w hw
    have hw' : x i < w := hw
    exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, hw'.ne'⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w < c := hw
    exact ⟨⟨fun _ => h, fun _ => hw'.trans_le h⟩, (hw'.trans_le h).ne⟩

theorem t1_x_anti {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) : StrictAnti x := by
  intro i j hij
  by_contra h
  rw [not_lt] at h
  have h1 := hd.s_mono hij
  rw [hc.hs i, hc.hs j] at h1
  have h2 : ∑ l, β l * Real.log (y l - x j) ≤ ∑ l, β l * Real.log (y l - x i) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [hc.gap j l]) (by linarith)) (hd.β_pos l).le
  have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hr Real.pi_pos).le
  linarith

theorem t1_y_mono {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) : StrictMono y := by
  intro i j hij
  by_contra h
  rw [not_lt] at h
  have h1 := hd.t_mono hij
  rw [hc.ht i, hc.ht j] at h1
  have h2 : ∑ l, α l * Real.log (y j - x l) ≤ ∑ l, α l * Real.log (y i - x l) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [hc.gap l j]) (by linarith)) (hd.α_pos l).le
  have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hr Real.pi_pos).le
  linarith

theorem t1_loginf {l : Filter ℝ} (h : Tendsto (fun w : ℝ => w⁻¹) l (𝓝 0)) (h0 : ∀ᶠ w in l, w ≠ 0)
    (x : ℝ) : Tendsto (fun w => Real.log (w - x) - Real.log w) l (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ => 1 - x * w⁻¹) l (𝓝 1) := by
    simpa using (h.const_mul x).const_sub 1
  have h2 : Tendsto (fun w : ℝ => Real.log (1 - x * w⁻¹)) l (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at this
  refine h2.congr' ?_
  filter_upwards [h0, h1.eventually (lt_mem_nhds one_pos)] with w hw hw1
  have : w - x = w * (1 - x * w⁻¹) := by field_simp
  rw [this, Real.log_mul hw hw1.ne']; ring

theorem t1_Winf {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i = 1) (x : Fin n → ℝ) {l : Filter ℝ}
    (h : Tendsto (fun w : ℝ => w⁻¹) l (𝓝 0)) (h0 : ∀ᶠ w in l, w ≠ 0) :
    Tendsto (fun w : ℝ => (Wf α x (w : ℂ)).re - 1 / Real.pi * Real.log w) l (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ => 1 / Real.pi * ∑ i, α i * (Real.log (w - x i) - Real.log w)) l
      (𝓝 (1 / Real.pi * ∑ i, α i * 0)) :=
    Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => (t1_loginf h h0 (x i)).const_mul _)
  simp only [mul_zero, Finset.sum_const_zero] at h1
  refine h1.congr fun w => ?_
  rw [t1_re_b]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα]
  ring

section Tr

variable {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}

abbrev t1_H : Type := {z : ℂ // 0 < z.im}

noncomputable def t1_XX (α x : Fin (n + 1) → ℝ) (β y : Fin (m + 1) → ℝ) (z : t1_H) : Plane :=
  Xm α x β y z.1

noncomputable def t1_PP (r a b : ℝ) (α x : Fin (n + 1) → ℝ) (β y : Fin (m + 1) → ℝ) (z : t1_H) :
    Plane := Pm r a b α x β y z.1

instance t1_ne : Nonempty t1_H := ⟨⟨Complex.I, by simp⟩⟩

theorem t1_bd {w : ℝ} (hx : ∀ i, w ≠ x i) (hy : ∀ j, w ≠ y j) :
    t1_Bd (t1_XX α x β y) (t1_PP r a b α x β y) (Xm α x β y w) (Pm r a b α x β y w) := by
  let f : ℝ → t1_H := fun e => ⟨(w : ℂ) + (Real.exp e : ℝ) * Complex.I, by
    simpa [-Complex.ofReal_exp] using Real.exp_pos e⟩
  have h1 := (t1_Wf_lim α x hx).comp Real.tendsto_exp_atBot_nhdsGT
  have h2 := (t1_Wf_lim β y hy).comp Real.tendsto_exp_atBot_nhdsGT
  have r1 := (Complex.continuous_re.tendsto _).comp h1
  have i1 := (Complex.continuous_im.tendsto _).comp h1
  have r2 := (Complex.continuous_re.tendsto _).comp h2
  have i2 := (Complex.continuous_im.tendsto _).comp h2
  refine ⟨map f atBot, inferInstance, ?_, ?_⟩
  · rw [tendsto_map'_iff, tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact i1
    · exact i2.const_sub 1
  · rw [tendsto_map'_iff, tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact (r2.const_mul r).add_const a
    · exact (r1.const_mul r).add_const b

theorem t1_ax (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) (k : Fin (n + 1)) :
    (∀ᶠ w in 𝓝[>] x k, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y (w : ℂ) = ![∑ l with l.val < k.val, α l, 0]) ∧
    (∀ᶠ w in 𝓝[<] x k, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y (w : ℂ) = ![∑ l with l.val < k.val + 1, α l, 0]) ∧
    Tendsto (fun w : ℝ => Pm r a b α x β y (w : ℂ) 0) (𝓝 (x k)) (𝓝 (s k)) := by
  have ha := t1_x_anti hr hd hc
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [t1_near_r x (x k), t1_near_r y (x k)] with w h1 h2
    refine ⟨fun i => (h1 i).2, fun j => (h2 j).2, ?_⟩
    have e1 : (Finset.univ.filter fun i => w < x i) = Finset.univ.filter fun i => i.val < k.val :=
      Finset.filter_congr fun i _ => by rw [(h1 i).1, ha.lt_iff_gt, Fin.lt_def]
    have e2 : (Finset.univ.filter fun j => w < y j) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => (h2 j).1.2 (hc.gap k j)
    rw [Xm, t1_im_b, t1_im_b, e1, e2, hd.β_sum, sub_self]
  · filter_upwards [t1_near_l x (x k), t1_near_l y (x k)] with w h1 h2
    refine ⟨fun i => (h1 i).2, fun j => (h2 j).2, ?_⟩
    have e1 : (Finset.univ.filter fun i => w < x i) =
        Finset.univ.filter fun i => i.val < k.val + 1 :=
      Finset.filter_congr fun i _ => by
        rw [(h1 i).1, ha.le_iff_ge, Fin.le_def, Nat.lt_succ_iff]
    have e2 : (Finset.univ.filter fun j => w < y j) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => (h2 j).1.2 (hc.gap k j).le
    rw [Xm, t1_im_b, t1_im_b, e1, e2, hd.β_sum, sub_self]
  · have e : s k = r * (1 / Real.pi * ∑ j, β j * Real.log (x k - y j)) + a := by
      rw [hc.hs k]
      have : ∀ j, Real.log (y j - x k) = Real.log (x k - y j) := fun j => by
        rw [← Real.log_neg_eq_log, neg_sub]
      simp only [this]; ring
    rw [e]
    have e' : (fun w : ℝ => Pm r a b α x β y (w : ℂ) 0) =
        fun w : ℝ => r * (1 / Real.pi * ∑ j, β j * Real.log (w - y j)) + a := by
      funext w; simp only [Pm, Matrix.cons_val_zero, t1_re_b]
    rw [e']
    refine ((Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_)).const_mul
      r).add_const a
    exact (Real.continuousAt_log (sub_neg.mpr (hc.gap k j)).ne).tendsto.comp
      (tendsto_id.sub_const (y j))

theorem t1_ay (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) (k : Fin (m + 1)) :
    (∀ᶠ w in 𝓝[<] y k, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y (w : ℂ) = ![0, ∑ l with l.val < k.val, β l]) ∧
    (∀ᶠ w in 𝓝[>] y k, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y (w : ℂ) = ![0, ∑ l with l.val < k.val + 1, β l]) ∧
    Tendsto (fun w : ℝ => Pm r a b α x β y (w : ℂ) 1) (𝓝 (y k)) (𝓝 (t k)) := by
  have ha := t1_y_mono hr hd hc
  have hcomp : ∀ (p : Fin (m + 1) → Prop) [DecidablePred p],
      1 - ∑ j with p j, β j = ∑ j with ¬ p j, β j := fun p _ => by
    rw [← hd.β_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ p]; ring
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [t1_near_l x (y k), t1_near_l y (y k)] with w h1 h2
    refine ⟨fun i => (h1 i).2, fun j => (h2 j).2, ?_⟩
    have e1 : (Finset.univ.filter fun i => w < x i) = ∅ :=
      Finset.filter_false_of_mem fun i _ => by rw [(h1 i).1, not_le]; exact hc.gap i k
    have e2 : (Finset.univ.filter fun j => ¬ w < y j) = Finset.univ.filter fun j => j.val < k.val :=
      Finset.filter_congr fun j _ => by rw [(h2 j).1, ha.le_iff_le, not_le, Fin.lt_def]
    rw [Xm, t1_im_b, t1_im_b, e1, hcomp, e2, Finset.sum_empty]
  · filter_upwards [t1_near_r x (y k), t1_near_r y (y k)] with w h1 h2
    refine ⟨fun i => (h1 i).2, fun j => (h2 j).2, ?_⟩
    have e1 : (Finset.univ.filter fun i => w < x i) = ∅ :=
      Finset.filter_false_of_mem fun i _ => by rw [(h1 i).1, not_lt]; exact (hc.gap i k).le
    have e2 : (Finset.univ.filter fun j => ¬ w < y j) =
        Finset.univ.filter fun j => j.val < k.val + 1 :=
      Finset.filter_congr fun j _ => by
        rw [(h2 j).1, ha.lt_iff_lt, not_lt, Fin.le_def, Nat.lt_succ_iff]
    rw [Xm, t1_im_b, t1_im_b, e1, hcomp, e2, Finset.sum_empty]
  · have e : t k = r * (1 / Real.pi * ∑ i, α i * Real.log (y k - x i)) + b := by
      rw [hc.ht k]; ring
    rw [e]
    have e' : (fun w : ℝ => Pm r a b α x β y (w : ℂ) 1) =
        fun w : ℝ => r * (1 / Real.pi * ∑ i, α i * Real.log (w - x i)) + b := by
      funext w; simp only [Pm, Matrix.cons_val_one, Matrix.cons_val_fin_one, t1_re_b]
    rw [e']
    refine ((Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_)).const_mul
      r).add_const b
    exact (Real.continuousAt_log (sub_pos.mpr (hc.gap i k)).ne').tendsto.comp
      (tendsto_id.sub_const (x i))

theorem t1_hyp (hd : Dat α s β t) {l : Filter ℝ}
    (h : Tendsto (fun w : ℝ => w⁻¹) l (𝓝 0)) (h0 : ∀ᶠ w in l, w ≠ 0) :
    Tendsto (fun w : ℝ => Pm r a b α x β y (w : ℂ) 1 - Pm r a b α x β y (w : ℂ) 0) l
      (𝓝 (b - a)) := by
  have h1 := (((t1_Winf hd.α_sum x h h0).sub (t1_Winf hd.β_sum y h h0)).const_mul r).add_const (b - a)
  simp only [sub_zero, mul_zero, zero_add] at h1
  refine h1.congr fun w => ?_
  simp only [Pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

end Tr

section Last

variable {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}

theorem t1_tri_ct : Tri ⊆ t1_CT := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem t1_ct_closed : IsClosed t1_CT :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem t1_bdd_all (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {W : t1_H → ℝ}
    (H : ∀ z z' : t1_H, t1_L (t1_XX α x β y) (t1_PP r a b α x β y) W z (t1_XX α x β y z') ≤ W z') :
    ∀ Y ∈ t1_CT, BddAbove (range fun z => t1_L (t1_XX α x β y) (t1_PP r a b α x β y) W z Y) := by
  obtain ⟨w0, h1, h2, h3⟩ := (t1_ax hr hd hc 0).1.exists
  obtain ⟨w1, k1, k2, k3⟩ := (t1_ax hr hd hc (Fin.last n)).2.1.exists
  obtain ⟨w2, l1, l2, l3⟩ := (t1_ay hr hd hc (Fin.last m)).2.1.exists
  have b0 := t1_bd (r := r) (a := a) (b := b) (α := α) (β := β) h1 h2
  have b1 := t1_bd (r := r) (a := a) (b := b) (α := α) (β := β) k1 k2
  have b2 := t1_bd (r := r) (a := a) (b := b) (α := α) (β := β) l1 l2
  have e0 : ∑ l with l.val < (0 : Fin (n + 1)).val, α l = 0 := by simp
  have e1 : ∑ l with l.val < (Fin.last n).val + 1, α l = 1 := by
    rw [Finset.filter_true_of_mem (fun l _ => l.isLt), hd.α_sum]
  have e2 : ∑ l with l.val < (Fin.last m).val + 1, β l = 1 := by
    rw [Finset.filter_true_of_mem (fun l _ => l.isLt), hd.β_sum]
  rw [h3, e0] at b0
  rw [k3, e1] at b1
  rw [l3, e2] at b2
  exact fun Y hY => t1_bdd H b0 b1 b2 hY

theorem t1_trace (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {W : t1_H → ℝ}
    (H : ∀ z z' : t1_H, t1_L (t1_XX α x β y) (t1_PP r a b α x β y) W z (t1_XX α x β y z') ≤ W z')
    {Y : Plane} (hY : Y ∈ t1_CT) (hYT : Y ∉ Tri) :
    t1_F (t1_XX α x β y) (t1_PP r a b α x β y) W Y =
      trc (t1_F (t1_XX α x β y) (t1_PP r a b α x β y) W ![0, 0]) α s β t Y := by
  have B := t1_bdd_all hr hd hc H
  have hX : ∀ z : t1_H, t1_XX α x β y z ∈ Tri := fun z => t1_mem hd hc.gap z.2
  have hXs : ∀ Y ∈ Tri, ∃ z : t1_H, t1_XX α x β y z = Y := fun Y hY => by
    obtain ⟨z, hz, e⟩ := t1_surj hd hc.gap hY
    exact ⟨⟨z, hz⟩, e⟩
  set F := t1_F (t1_XX α x β y) (t1_PP r a b α x β y) W with hF
  have supp : ∀ {w : ℝ} {K Y : Plane}, ((∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y (w : ℂ) = K) → Y ∈ t1_CT →
      F K + t1_dot (Pm r a b α x β y (w : ℂ)) (Y - K) ≤ F Y := by
    intro w K Y h hY
    have := t1_supp H B hX hXs (t1_bd (r := r) (a := a) (b := b) (α := α) (β := β) h.1 h.2.1) hY
    rwa [h.2.2] at this
  have mA : ∀ q ∈ Icc (0 : ℝ) 1, (![q, 0] : Plane) ∈ t1_CT := fun q hq => by
    simpa [t1_CT] using hq
  have mB : ∀ q ∈ Icc (0 : ℝ) 1, (![0, q] : Plane) ∈ t1_CT := fun q hq => by
    simpa [t1_CT] using hq
  have mC : ∀ q ∈ Icc (0 : ℝ) 1, (![1 - q, q] : Plane) ∈ t1_CT := fun q hq => by
    simpa [t1_CT, and_comm] using hq
  have sA : ∀ (S c q : ℝ) (l : Filter ℝ) [l.NeBot], (∀ᶠ w in l, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y ((w : ℝ) : ℂ) = ![S, 0]) →
      Tendsto (fun w : ℝ => Pm r a b α x β y (w : ℂ) 0) l (𝓝 c) → q ∈ Icc (0 : ℝ) 1 →
      F ![S, 0] + c * (q - S) ≤ F ![q, 0] := by
    intro S c q l _ h1 h2 hq
    refine le_of_tendsto ((h2.mul_const (q - S)).const_add (F ![S, 0])) ?_
    filter_upwards [h1] with w hw
    have := supp hw (mA q hq)
    simpa [t1_dot] using this
  have sB : ∀ (S c q : ℝ) (l : Filter ℝ) [l.NeBot], (∀ᶠ w in l, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y ((w : ℝ) : ℂ) = ![0, S]) →
      Tendsto (fun w : ℝ => Pm r a b α x β y (w : ℂ) 1) l (𝓝 c) → q ∈ Icc (0 : ℝ) 1 →
      F ![0, S] + c * (q - S) ≤ F ![0, q] := by
    intro S c q l _ h1 h2 hq
    refine le_of_tendsto ((h2.mul_const (q - S)).const_add (F ![0, S])) ?_
    filter_upwards [h1] with w hw
    have := supp hw (mB q hq)
    simpa [t1_dot] using this
  have sC : ∀ (S q : ℝ) (l : Filter ℝ) [l.NeBot], (∀ᶠ w in l, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y ((w : ℝ) : ℂ) = ![1 - S, S]) →
      Tendsto (fun w : ℝ => w⁻¹) l (𝓝 0) → (∀ᶠ w in l, w ≠ 0) → q ∈ Icc (0 : ℝ) 1 →
      F ![1 - S, S] + (b - a) * (q - S) ≤ F ![1 - q, q] := by
    intro S q l _ h1 h2 h3 hq
    refine le_of_tendsto (((t1_hyp (r := r) (a := a) (b := b) (x := x) (y := y) hd h2
      h3).mul_const (q - S)).const_add (F ![1 - S, S])) ?_
    filter_upwards [h1] with w hw
    have := supp hw (mC q hq)
    simp only [t1_dot, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    linarith
  have gA : ∀ q ∈ Icc (0 : ℝ) 1, F ![q, 0] = F ![0, 0] + pl α s q := fun q hq =>
    t1_leg hd.α_pos hd.α_sum (fun q => F ![q, 0]) (fun p hp q hq τ hτ => by
      have := t1_F_conv B (mA p hp) (mA q hq) (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
      have e : (1 - τ) • (![p, 0] : Plane) + τ • ![q, 0] = ![(1 - τ) * p + τ * q, 0] := by
        ext i; fin_cases i <;> simp
      rwa [e] at this)
      (fun i q hq => sA _ _ q _ (t1_ax hr hd hc i).1
        ((t1_ax hr hd hc i).2.2.mono_left nhdsWithin_le_nhds) hq)
      (fun i q hq => sA _ _ q _ (t1_ax hr hd hc i).2.1
        ((t1_ax hr hd hc i).2.2.mono_left nhdsWithin_le_nhds) hq) hq
  have gB : ∀ q ∈ Icc (0 : ℝ) 1, F ![0, q] = F ![0, 0] + pl β t q := fun q hq =>
    t1_leg hd.β_pos hd.β_sum (fun q => F ![0, q]) (fun p hp q hq τ hτ => by
      have := t1_F_conv B (mB p hp) (mB q hq) (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
      have e : (1 - τ) • (![0, p] : Plane) + τ • ![0, q] = ![0, (1 - τ) * p + τ * q] := by
        ext i; fin_cases i <;> simp
      rwa [e] at this)
      (fun i q hq => sB _ _ q _ (t1_ay hr hd hc i).1
        ((t1_ay hr hd hc i).2.2.mono_left nhdsWithin_le_nhds) hq)
      (fun i q hq => sB _ _ q _ (t1_ay hr hd hc i).2.1
        ((t1_ay hr hd hc i).2.2.mono_left nhdsWithin_le_nhds) hq) hq
  have cbot : ∀ᶠ w : ℝ in atBot, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y (w : ℂ) = ![1 - 0, 0] := by
    filter_upwards [eventually_all.2 fun i => eventually_lt_atBot (x i),
      eventually_all.2 fun j => eventually_lt_atBot (y j)] with w h1 h2
    refine ⟨fun i => (h1 i).ne, fun j => (h2 j).ne, ?_⟩
    rw [Xm, t1_im_b, t1_im_b, Finset.filter_true_of_mem fun i _ => h1 i,
      Finset.filter_true_of_mem fun j _ => h2 j, hd.α_sum, hd.β_sum, sub_self, sub_zero]
  have ctop : ∀ᶠ w : ℝ in atTop, (∀ i, w ≠ x i) ∧ (∀ j, w ≠ y j) ∧
      Xm α x β y (w : ℂ) = ![1 - 1, 1] := by
    filter_upwards [eventually_all.2 fun i => eventually_gt_atTop (x i),
      eventually_all.2 fun j => eventually_gt_atTop (y j)] with w h1 h2
    refine ⟨fun i => (h1 i).ne', fun j => (h2 j).ne', ?_⟩
    rw [Xm, t1_im_b, t1_im_b, Finset.filter_false_of_mem fun i _ => (h1 i).not_gt,
      Finset.filter_false_of_mem fun j _ => (h2 j).not_gt, Finset.sum_empty, Finset.sum_empty,
      sub_self, sub_zero]
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have gC : ∀ q ∈ Icc (0 : ℝ) 1, F ![1 - q, q] = (1 - q) * F ![1, 0] + q * F ![0, 1] := by
    intro q hq
    have u1 : ∀ q ∈ Icc (0 : ℝ) 1, F ![1 - 0, 0] + (b - a) * (q - 0) ≤ F ![1 - q, q] := fun q hq =>
      sC 0 q atBot cbot tendsto_inv_atBot_zero (eventually_ne_atBot 0) hq
    have u2 : ∀ q ∈ Icc (0 : ℝ) 1, F ![1 - 1, 1] + (b - a) * (q - 1) ≤ F ![1 - q, q] := fun q hq =>
      sC 1 q atTop ctop tendsto_inv_atTop_zero (eventually_ne_atTop 0) hq
    have v1 := u1 1 i1
    have v2 := u2 0 i0
    have v3 := u1 q hq
    have v4 := t1_F_conv B (mA 1 i1) (mB 1 i1) (sub_nonneg.mpr hq.2) hq.1 (by ring)
    have e : (1 - q) • (![1, 0] : Plane) + q • ![0, 1] = ![1 - q, q] := by
      ext i; fin_cases i <;> simp
    rw [e] at v4
    simp only [sub_zero, sub_self] at v1 v2 v3
    have v5 : F ![0, 1] = F ![1, 0] + (b - a) := by linarith
    refine le_antisymm v4 ?_
    rw [v5]; linarith
  have eY : Y = ![Y 0, Y 1] := by ext i; fin_cases i <;> rfl
  have iY0 : Y 0 ∈ Icc (0 : ℝ) 1 := ⟨hY.1, by linarith [hY.2.1, hY.2.2]⟩
  have iY1 : Y 1 ∈ Icc (0 : ℝ) 1 := ⟨hY.2.1, by linarith [hY.1, hY.2.2]⟩
  unfold trc
  split_ifs with h
  · have e1 : Y = ![1 - Y 1, Y 1] := by rw [← h, add_sub_cancel_right]; exact eY
    have e2 : Y 0 = 1 - Y 1 := by linarith
    conv_lhs => rw [e1]
    rw [gC _ iY1, gA 1 i1, gB 1 i1, e2]; ring
  · have h' : Y 0 + Y 1 < 1 := lt_of_le_of_ne hY.2.2 h
    rcases hY.1.eq_or_lt with h0 | h0
    · conv_lhs => rw [eY, ← h0]
      rw [gB _ iY1, ← h0, t1_pl_zero s hd.α_pos, add_zero]
    · rcases hY.2.1.eq_or_lt with h1 | h1
      · conv_lhs => rw [eY, ← h1]
        rw [gA _ iY0, ← h1, t1_pl_zero t hd.β_pos, add_zero]
      · exact absurd ⟨h0, h1, h'⟩ hYT

end Last

theorem solve_cfg {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) (c : ℝ) :
    ∃ u, solves Tri (fun _ => 1) (trc c α s β t) u (r ^ 2) ∧
      (∀ z : ℂ, 0 < z.im → Xm α x β y z ∈ Tri ∧ ∀ Y ∈ Tri, u (Xm α x β y z) +
        ∑ i, Pm r a b α x β y z i * (Y i - Xm α x β y z i) ≤ u Y) ∧
      ∀ Y ∈ Tri, ∃ z : ℂ, 0 < z.im ∧ Xm α x β y z = Y := by
  obtain ⟨V, hV⟩ := t1_pot r a b 0 α x β y
  have hg := hc.gap
  have hZ : ∀ Y : Plane, ∃ z : ℂ, Y ∈ Tri → 0 < z.im ∧ Xm α x β y z = Y := fun Y => by
    by_cases hY : Y ∈ Tri
    · obtain ⟨z, hz⟩ := t1_surj hd hg hY
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hY⟩
  choose Z hZ using hZ
  obtain ⟨U0, hU⟩ : ∃ U0 : Plane → ℝ, ∀ Y, U0 Y = V (Z Y) := ⟨fun Y => V (Z Y), fun _ => rfl⟩
  have hU0 : ∀ z : ℂ, 0 < z.im → U0 (Xm α x β y z) = V z := fun z hz => by
    have h := hZ _ (t1_mem hd hg hz)
    rw [hU, t1_inj hd hg h.1 hz h.2]
  have H : ∀ z z' : t1_H, t1_L (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1) z
      (t1_XX α x β y z') ≤ V z'.1 := fun z z' => by
    have := t1_subgrad hr hd hg hV hU0 z.2 (t1_mem hd hg z'.2)
    rw [hU0 _ z.2, hU0 _ z'.2, Fin.sum_univ_two] at this
    exact this
  set k := c - t1_F (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1) ![0, 0] with hk
  have hV' : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ (fun z => V z + k) z ∧
      HasFDerivAt (fun z => V z + k)
        (t1_dV (Pm r a b α x β y z) (t1_DX (t1_dW α x z) (t1_dW β y z))) z := fun z hz =>
    ⟨(hV z hz).1.add contDiffAt_const, (hV z hz).2.add_const k⟩
  have H' : ∀ z z' : t1_H, t1_L (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1 + k) z
      (t1_XX α x β y z') ≤ V z'.1 + k := fun z z' => by
    have := H z z'
    simp only [t1_L] at this ⊢
    linarith
  have B := t1_bdd_all hr hd hc H
  have B' := t1_bdd_all hr hd hc H'
  have hUF : ∀ z : ℂ, 0 < z.im →
      t1_F (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1 + k) (Xm α x β y z) =
        (fun z => V z + k) z := fun z hz => t1_F_X H' ⟨z, hz⟩
  have h00 : t1_F (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1 + k) ![0, 0] = c := by
    have e1 := ciSup_add (B ![0, 0] (by simp [t1_CT])) k
    have e2 : t1_F (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1 + k) ![0, 0] =
        t1_F (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1) ![0, 0] + k := by
      unfold t1_F
      rw [e1]
      congr 1; funext z; simp only [t1_L]; ring
    rw [e2, hk]; ring
  refine ⟨t1_F (t1_XX α x β y) (t1_PP r a b α x β y) (fun z => V z.1 + k),
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun z hz => ⟨t1_mem hd hg hz, fun Y hY => ?_⟩, fun Y hY => ?_⟩
  · exact (t1_F_cont B').mono (closure_minimal t1_tri_ct t1_ct_closed)
  · exact ⟨t1_tri_convex, fun X hX Y hY p q hp hq hpq =>
      t1_F_conv B' (t1_tri_ct hX) (t1_tri_ct hY) hp hq hpq⟩
  · intro Y hY
    obtain ⟨z, hz, rfl⟩ := t1_surj hd hg hY
    exact (t1_U_smooth hd hg (fun z hz => (hV' z hz).1) hUF hz).contDiffWithinAt
  · intro Y hY
    rw [t1_tri_open.frontier_eq] at hY
    rw [t1_trace hr hd hc H' (closure_minimal t1_tri_ct t1_ct_closed hY.1) hY.2, h00]
  · intro Y hY
    obtain ⟨z, hz, rfl⟩ := t1_surj hd hg hY
    rw [t1_det hd hg hV' hUF hz, mul_one]
  · exact t1_subgrad hr hd hg hV' hUF hz hY
  · exact t1_surj hd hg hY

end T1


/-! ### T2: limits of piecewise linear data -/

noncomputable def t2_Wd {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) : ℂ :=
  (1 / Real.pi : ℝ) * ∑ i, (α i : ℂ) * (z - (x i : ℂ))⁻¹

theorem t2_slit {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z - (x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simpa using hz.ne'

theorem t2_deriv {n : ℕ} (α x : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (Wf α x) (t2_Wd α x z) z := by
  unfold Wf t2_Wd
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_)
  have h := (Complex.hasDerivAt_log (t2_slit hz (x i))).comp z ((hasDerivAt_id z).sub_const (x i : ℂ))
  simpa [Function.comp_def] using h

theorem t2_Wd_norm {n : ℕ} {α : Fin n → ℝ} (x : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (h1 : ∑ i, α i = 1) {z : ℂ} (hz : 1 / 2 < z.im) : ‖t2_Wd α x z‖ ≤ 1 := by
  unfold t2_Wd
  have hp := Real.pi_gt_three
  have h2 : ‖∑ i, (α i : ℂ) * (z - (x i : ℂ))⁻¹‖ ≤ 2 := by
    calc ‖∑ i, (α i : ℂ) * (z - (x i : ℂ))⁻¹‖ ≤ ∑ i, ‖(α i : ℂ) * (z - (x i : ℂ))⁻¹‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, α i * 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hα i), norm_inv]
          refine mul_le_mul_of_nonneg_left ?_ (hα i).le
          have h3 := Complex.abs_im_le_norm (z - (x i : ℂ))
          have h4 : (z - (x i : ℂ)).im = z.im := by simp
          rw [h4, abs_of_pos (by linarith)] at h3
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
      _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / Real.pi * _ ≤ 1 / Real.pi * 2 := by gcongr
    _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith

/-- normalised angle `arg (I - x) / π` -/
noncomputable def t2_th (x : ℝ) : ℝ := 1 / 2 + Real.arctan x / Real.pi

theorem t2_arg (x : ℝ) : Complex.arg (Complex.I - (x : ℂ)) = Real.pi * t2_th x := by
  have hp := Real.pi_pos
  have h0 : Real.pi * t2_th x = Real.arctan x + Real.pi / 2 := by unfold t2_th; field_simp; ring
  rw [h0]
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Complex.I - (x : ℂ) = (Real.sqrt (1 + x ^ 2) : ℝ) *
      (Complex.cos ((Real.arctan x + Real.pi / 2 : ℝ) : ℂ) +
        Complex.sin ((Real.arctan x + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.sin_arctan, Real.cos_arctan]
    have hs' : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
    ring
  rw [h1, Complex.arg_mul_cos_add_sin_mul_I hs]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], by linarith [Real.arctan_lt_pi_div_two x]⟩

theorem t2_th_pos (x : ℝ) : 0 < t2_th x := by
  unfold t2_th
  have hp := Real.pi_pos
  have := Real.neg_pi_div_two_lt_arctan x
  have h : -(1 / 2) < Real.arctan x / Real.pi := by rw [lt_div_iff₀ hp]; linarith
  linarith

theorem t2_th_lt (x : ℝ) : t2_th x < 1 := by
  unfold t2_th
  have hp := Real.pi_pos
  have := Real.arctan_lt_pi_div_two x
  have h : Real.arctan x / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hp]; linarith
  linarith

theorem t2_th_lt_iff {x y : ℝ} : t2_th x < t2_th y ↔ x < y := by
  unfold t2_th
  rw [add_lt_add_iff_left, div_lt_div_iff_of_pos_right Real.pi_pos]
  exact Real.arctan_strictMono.lt_iff_lt

noncomputable def t2_cot (q : ℝ) : ℝ := Real.tan (Real.pi * q - Real.pi / 2)

theorem t2_th_cot {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : t2_th (t2_cot q) = q := by
  have hp := Real.pi_pos
  unfold t2_th t2_cot
  rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
  field_simp; ring

theorem t2_le_of_th {q x : ℝ} (h0 : 0 < q) (h1 : q < 1) (h : q ≤ t2_th x) : t2_cot q ≤ x := by
  by_contra hn
  push Not at hn
  have := t2_th_lt_iff.mpr hn
  rw [t2_th_cot h0 h1] at this
  linarith

theorem t2_ge_of_th {q x : ℝ} (h0 : 0 < q) (h1 : q < 1) (h : t2_th x ≤ q) : x ≤ t2_cot q := by
  by_contra hn
  push Not at hn
  have := t2_th_lt_iff.mpr hn
  rw [t2_th_cot h0 h1] at this
  linarith

theorem t2_th_sub {x y : ℝ} (h : x < y) : t2_th y - t2_th x ≤ y - x := by
  have hp := Real.pi_gt_three
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) h
    Real.continuous_arctan.continuousOn (fun x _ => Real.hasDerivAt_arctan x)
  have h1 : 1 / (1 + c ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg c]
  rw [hc, div_le_one (by linarith)] at h1
  have h2 : t2_th y - t2_th x = (Real.arctan y - Real.arctan x) / Real.pi := by
    unfold t2_th; ring
  have h3 : 0 < Real.arctan y - Real.arctan x := sub_pos.mpr (Real.arctan_strictMono h)
  rw [h2, div_le_iff₀ (by linarith)]
  nlinarith

theorem t2_Wf_im {n : ℕ} (α x : Fin n → ℝ) :
    (Wf α x Complex.I).im = ∑ i, α i * t2_th (x i) := by
  unfold Wf
  rw [Complex.im_ofReal_mul, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_ofReal_mul, Complex.log_im, t2_arg]
  have := Real.pi_pos.ne'
  field_simp

/-- affine gauge -/
theorem t2_gauge {n : ℕ} {α : Fin n → ℝ} (x : Fin n → ℝ) (h1 : ∑ i, α i = 1) {w η : ℝ}
    (hη : 0 < η) {z : ℂ} (hz : 0 < z.im) :
    Wf α (fun i => (x i - w) / η) z = Wf α x (w + η * z) - (Real.log η / Real.pi : ℝ) := by
  unfold Wf
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have h2 : ∀ i, Complex.log ((w : ℂ) + η * z - (x i : ℂ)) =
      (Real.log η : ℂ) + Complex.log (z - (((x i - w) / η : ℝ) : ℂ)) := by
    intro i
    have h3 : (w : ℂ) + η * z - (x i : ℂ) = (η : ℂ) * (z - (((x i - w) / η : ℝ) : ℂ)) := by
      push_cast; field_simp; ring
    rw [h3, Complex.log_ofReal_mul hη (Complex.slitPlane_ne_zero (t2_slit hz _))]
  simp_rw [h2, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h3 : ∑ i, (α i : ℂ) = 1 := by exact_mod_cast h1
  rw [h3]
  push_cast
  ring

theorem t2_Wd_re {n : ℕ} (α x : Fin n → ℝ) :
    (t2_Wd α x Complex.I).re = -(1 / Real.pi * ∑ i, α i * (x i / (1 + x i ^ 2))) := by
  unfold t2_Wd
  rw [Complex.re_ofReal_mul, Complex.re_sum, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
  simp
  ring

theorem t2_Wd_im {n : ℕ} (α x : Fin n → ℝ) :
    (t2_Wd α x Complex.I).im = -(1 / Real.pi * ∑ i, α i * (1 / (1 + x i ^ 2))) := by
  unfold t2_Wd
  rw [Complex.im_ofReal_mul, Complex.im_sum, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_apply]
  simp
  ring

/-- uniform lower bound for the Jacobian -/
theorem t2_jac {n m : ℕ} {α x : Fin n → ℝ} {β y : Fin m → ℝ} {R p q : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (h1 : ∑ i, α i = 1) (h2 : ∑ j, β j = 1)
    (hg : ∀ i j, x i < y j) (hx : ∀ i, |x i| ≤ R) (hy : ∀ j, |y j| ≤ R)
    (hp : ∑ i, α i * t2_th (x i) = p) (hq : ∑ j, β j * t2_th (y j) = 1 - q) :
    (1 - p - q) / (Real.pi ^ 2 * (1 + R ^ 2) ^ 2) ≤
      (t2_Wd α x Complex.I).im * (t2_Wd β y Complex.I).re -
        (t2_Wd α x Complex.I).re * (t2_Wd β y Complex.I).im := by
  have hpi := Real.pi_pos
  rw [t2_Wd_re, t2_Wd_re, t2_Wd_im, t2_Wd_im]
  have e1 : -(1 / Real.pi * ∑ i, α i * (1 / (1 + x i ^ 2))) *
        -(1 / Real.pi * ∑ i, β i * (y i / (1 + y i ^ 2))) -
      -(1 / Real.pi * ∑ i, α i * (x i / (1 + x i ^ 2))) *
        -(1 / Real.pi * ∑ i, β i * (1 / (1 + y i ^ 2))) =
      1 / Real.pi ^ 2 * ∑ i, ∑ j, α i * β j * ((y j - x i) / ((1 + x i ^ 2) * (1 + y j ^ 2))) := by
    have a1 : (∑ i, α i * (1 / (1 + x i ^ 2))) * (∑ i, β i * (y i / (1 + y i ^ 2))) -
        (∑ i, α i * (x i / (1 + x i ^ 2))) * (∑ i, β i * (1 / (1 + y i ^ 2))) =
        ∑ i, ∑ j, α i * β j * ((y j - x i) / ((1 + x i ^ 2) * (1 + y j ^ 2))) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have b1 : (1 + x i ^ 2) ≠ 0 := by positivity
      have b2 : (1 + y j ^ 2) ≠ 0 := by positivity
      field_simp
    rw [← a1]; field_simp
  rw [e1]
  have e2 : ∑ i, ∑ j, α i * β j * (t2_th (y j) - t2_th (x i)) = 1 - p - q := by
    have a1 : ∀ i, ∑ j, α i * β j * (t2_th (y j) - t2_th (x i)) =
        α i * (1 - q) - α i * t2_th (x i) := by
      intro i
      have : ∀ j, α i * β j * (t2_th (y j) - t2_th (x i)) =
          α i * (β j * t2_th (y j)) - α i * t2_th (x i) * β j := fun j => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hq, h2, mul_one]
    simp_rw [a1, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, hp]
    ring
  have e3 : (1 - p - q) / (1 + R ^ 2) ^ 2 ≤
      ∑ i, ∑ j, α i * β j * ((y j - x i) / ((1 + x i ^ 2) * (1 + y j ^ 2))) := by
    rw [← e2, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (hα i) (hβ j)).le
    have b1 : x i ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; gcongr; exact hx i
    have b2 : y j ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; gcongr; exact hy j
    have b3 := t2_th_sub (hg i j)
    have b4 : 0 < y j - x i := sub_pos.mpr (hg i j)
    refine (div_le_div_of_nonneg_right b3 (by positivity)).trans ?_
    refine div_le_div_of_nonneg_left b4.le (by positivity) ?_
    rw [sq (1 + R ^ 2)]
    gcongr
  calc (1 - p - q) / (Real.pi ^ 2 * (1 + R ^ 2) ^ 2)
      = 1 / Real.pi ^ 2 * ((1 - p - q) / (1 + R ^ 2) ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/-- positions are bounded in the gauge with a fixed interior point: one side -/
theorem t2_pos_one {r Λ₀ Λ p q : ℝ} (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    ∃ R : ℝ, ∀ (n m : ℕ) (α s x : Fin (n + 1) → ℝ) (β t y : Fin (m + 1) → ℝ) (a b : ℝ),
      Dat α s β t → Cfg r α s x β t y a b →
      ∑ i, α i * t2_th (x i) = p → ∑ j, β j * t2_th (y j) = 1 - q →
      (∀ i, s i ≤ Λ₀) → ∑ i with s i < -Λ, α i ≤ p / 4 → ∀ i, |x i| ≤ R := by
  have hπ := Real.pi_pos
  set k := r / Real.pi with hk
  have hkp : 0 < k := div_pos hr hπ
  let L1 := t2_cot p
  let L2 := t2_cot (p / 4)
  let U1 := t2_cot (1 - q)
  let U2 := t2_cot (1 - q / 4)
  let E := Real.exp (2 * (Λ₀ + Λ) / (k * q))
  refine ⟨|U1| + |L2| + |L1| + |U2 - L2| * E, ?_⟩
  intro n m α s x β t y a b hd hc hP hQ hs hT i'
  have hE : 0 < E := Real.exp_pos _
  have hyL : ∀ j, L1 ≤ y j := fun j => by
    refine t2_le_of_th hp (by linarith) ?_
    calc p = ∑ i, α i * t2_th (x i) := hP.symm
      _ ≤ ∑ i, α i * t2_th (y j) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (t2_th_lt_iff.mpr (hc.gap i j)).le (hd.α_pos i).le
      _ = t2_th (y j) := by rw [← Finset.sum_mul, hd.α_sum, one_mul]
  have hxU : ∀ i, x i ≤ U1 := fun i => by
    refine t2_ge_of_th (by linarith) (by linarith) ?_
    calc t2_th (x i) = ∑ j, β j * t2_th (x i) := by rw [← Finset.sum_mul, hd.β_sum, one_mul]
      _ ≤ ∑ j, β j * t2_th (y j) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (t2_th_lt_iff.mpr (hc.gap i j)).le (hd.β_pos j).le
      _ = 1 - q := hQ
  obtain ⟨i₀, hi1, hi2⟩ : ∃ i, p / 4 ≤ t2_th (x i) ∧ -Λ ≤ s i := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ i, α i * t2_th (x i) ≤ ∑ i, ((if s i < -Λ then α i else 0) + α i * (p / 4)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := hd.α_pos i
      by_cases h : s i < -Λ
      · rw [if_pos h]; nlinarith [t2_th_lt (x i)]
      · rw [if_neg h]
        have h3 : t2_th (x i) < p / 4 := by
          by_contra h4; push Not at h4; exact h (hcon i h4)
        nlinarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hd.α_sum, ← Finset.sum_filter, hP] at h1
    linarith
  have hx0 : L2 ≤ x i₀ := t2_le_of_th (by linarith) (by linarith) hi1
  have hM : 0 ≤ Λ₀ + Λ := by linarith [hs i₀]
  let J := Finset.univ.filter fun j => t2_th (y j) ≤ 1 - q / 4
  have hJ : 3 * q / 4 ≤ ∑ j ∈ J, β j := by
    have h1 : ∑ j, β j * (1 - t2_th (y j)) ≤
        ∑ j, ((if t2_th (y j) ≤ 1 - q / 4 then β j else 0) + β j * (q / 4)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := hd.β_pos j
      by_cases h : t2_th (y j) ≤ 1 - q / 4
      · rw [if_pos h]; nlinarith [t2_th_pos (y j)]
      · rw [if_neg h]; push Not at h; nlinarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hd.β_sum, ← Finset.sum_filter] at h1
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hd.β_sum, hQ] at h1
    linarith
  have hlow : L1 - |U2 - L2| * E ≤ x i' ∨ x i₀ ≤ x i' := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hterm : ∀ j, (if t2_th (y j) ≤ 1 - q / 4 then β j else 0) * (2 * (Λ₀ + Λ) / (k * q)) ≤
        β j * Real.log (y j - x i') - β j * Real.log (y j - x i₀) := by
      intro j
      have g0 : 0 < y j - x i₀ := sub_pos.mpr (hc.gap i₀ j)
      have hb := hd.β_pos j
      by_cases h : t2_th (y j) ≤ 1 - q / 4
      · rw [if_pos h, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ hb.le
        have hy2 : y j ≤ U2 := t2_ge_of_th (by linarith) (by linarith) h
        have hD : 0 < U2 - L2 := by linarith
        rw [abs_of_pos hD] at h1
        have h3 : (y j - x i₀) * E ≤ y j - x i' := by
          have : (y j - x i₀) * E ≤ (U2 - L2) * E := by gcongr
          linarith [hyL j]
        rw [le_sub_iff_add_le, ← Real.log_exp (2 * (Λ₀ + Λ) / (k * q)), add_comm,
          ← Real.log_mul g0.ne' (Real.exp_pos _).ne']
        exact Real.log_le_log (by positivity) h3
      · rw [if_neg h, zero_mul, ← mul_sub]
        exact mul_nonneg hb.le (sub_nonneg.mpr (Real.log_le_log g0 (by linarith)))
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_sub_distrib] at hsum
    have hsd : s i' - s i₀ = k * (∑ j, β j * Real.log (y j - x i') -
        ∑ j, β j * Real.log (y j - x i₀)) := by
      rw [hc.hs i', hc.hs i₀]; ring
    have h4 : 3 * q / 4 * (2 * (Λ₀ + Λ) / (k * q)) ≤ ∑ j, β j * Real.log (y j - x i') -
        ∑ j, β j * Real.log (y j - x i₀) :=
      le_trans (mul_le_mul_of_nonneg_right hJ (by positivity)) hsum
    have h5 : k * (3 * q / 4 * (2 * (Λ₀ + Λ) / (k * q))) = 3 / 2 * (Λ₀ + Λ) := by field_simp; ring
    have h6 := mul_le_mul_of_nonneg_left h4 hkp.le
    rw [h5, ← hsd] at h6
    have h7 : s i' - s i₀ ≤ Λ₀ + Λ := by linarith [hs i']
    have h8 : Λ₀ + Λ = 0 := by linarith
    -- then the inequality is strict on a nonempty set
    have hE1 : E = 1 := by simp only [E]; rw [h8]; simp
    have h9 : ∑ j, β j * Real.log (y j - x i₀) < ∑ j, β j * Real.log (y j - x i') := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (sub_pos.mpr (hc.gap i₀ j)) (by linarith))
        (hd.β_pos j)
    have h10 : 0 < s i' - s i₀ := by rw [hsd]; exact mul_pos hkp (by linarith)
    linarith
  have t1 := abs_nonneg U1
  have t2 := abs_nonneg L2
  have t3 := abs_nonneg L1
  have t4 : 0 ≤ |U2 - L2| * E := by positivity
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hlow with h | h
    · linarith [neg_abs_le L1]
    · linarith [neg_abs_le L2]
  · linarith [hxU i', le_abs_self U1]

theorem t2_th_neg (x : ℝ) : t2_th (-x) = 1 - t2_th x := by
  unfold t2_th; rw [Real.arctan_neg]; ring

theorem t2_pos {r Λ₀ Λ p q : ℝ} (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    ∃ R : ℝ, ∀ (n m : ℕ) (α s x : Fin (n + 1) → ℝ) (β t y : Fin (m + 1) → ℝ) (a b : ℝ),
      Dat α s β t → Cfg r α s x β t y a b →
      ∑ i, α i * t2_th (x i) = p → ∑ j, β j * t2_th (y j) = 1 - q →
      (∀ i, s i ≤ Λ₀) → (∀ j, t j ≤ Λ₀) → ∑ i with s i < -Λ, α i ≤ p / 4 →
      ∑ j with t j < -Λ, β j ≤ q / 4 → (∀ i, |x i| ≤ R) ∧ ∀ j, |y j| ≤ R := by
  obtain ⟨R1, h1⟩ := t2_pos_one (Λ₀ := Λ₀) (Λ := Λ) hr hp hq hpq
  obtain ⟨R2, h2⟩ := t2_pos_one (Λ₀ := Λ₀) (Λ := Λ) hr hq hp (by linarith)
  refine ⟨max R1 R2, fun n m α s x β t y a b hd hc hP hQ hs ht hT hT' => ⟨fun i => ?_, fun j => ?_⟩⟩
  · exact (h1 n m α s x β t y a b hd hc hP hQ hs hT i).trans (le_max_left _ _)
  · have h := h2 m n β t (fun j => -y j) α s (fun i => -x i) b a
      ⟨hd.β_pos, hd.α_pos, hd.β_sum, hd.α_sum, hd.t_mono, hd.s_mono⟩
      ⟨fun j i => neg_lt_neg (hc.gap i j),
        fun j => by simp_rw [neg_sub_neg]; exact hc.ht j,
        fun i => by simp_rw [neg_sub_neg]; exact hc.hs i⟩
      (by simp_rw [t2_th_neg, mul_sub, Finset.sum_sub_distrib, mul_one, hd.β_sum, hQ]; ring)
      (by simp_rw [t2_th_neg, mul_sub, Finset.sum_sub_distrib, mul_one, hd.α_sum, hP])
      ht hT' j
    rw [abs_neg] at h
    exact h.trans (le_max_right _ _)

theorem t2_ulim {E : Type} [NormedAddCommGroup E] [ProperSpace E] (U : Ultrafilter ℕ) (v : ℕ → E)
    (R : ℝ) (h : ∀ᶠ n in (U : Filter ℕ), ‖v n‖ ≤ R) : ∃ l, Tendsto v U (𝓝 l) := by
  obtain ⟨l, _, hl⟩ := (isCompact_closedBall (0 : E) R).ultrafilter_le_nhds (U.map v) (by
    rw [le_principal_iff]
    exact h.mono fun n hn => by simpa using hn)
  exact ⟨l, hl⟩

theorem t2_lip {f f' : ℂ → ℂ} (hd : ∀ z : ℂ, 1 / 2 < z.im → HasDerivAt f (f' z) z)
    (hb : ∀ z : ℂ, 1 / 2 < z.im → ‖f' z‖ ≤ 1) {z w : ℂ} (hz : 1 / 2 < z.im) (hw : 1 / 2 < w.im) :
    ‖f w - f z‖ ≤ ‖w - z‖ := by
  have h := (convex_halfSpace_im_gt (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := 1) (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => hb x hx) hz hw
  simpa using h

/-- pointwise limits of the holomorphic functions are holomorphic, with derivatives converging -/
theorem t2_hol {l : Filter ℕ} [l.NeBot] {f f' : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hd : ∀ n, ∀ z : ℂ, 1 / 2 < z.im → HasDerivAt (f n) (f' n z) z)
    (hb : ∀ n, ∀ z : ℂ, 1 / 2 < z.im → ‖f' n z‖ ≤ 1)
    (hF : ∀ z : ℂ, 1 / 2 < z.im → Tendsto (fun n => f n z) l (𝓝 (F z))) :
    DifferentiableOn ℂ F {z : ℂ | 1 / 2 < z.im} ∧
      ∀ z : ℂ, 1 / 2 < z.im → Tendsto (fun n => f' n z) l (𝓝 (deriv F z)) := by
  have hH : IsOpen {z : ℂ | 1 / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hFl : ∀ z w : ℂ, 1 / 2 < z.im → 1 / 2 < w.im → ‖F w - F z‖ ≤ ‖w - z‖ := fun z w hz hw =>
    le_of_tendsto ((hF w hw).sub (hF z hz)).norm
      (Eventually.of_forall fun n => t2_lip (hd n) (hb n) hz hw)
  have hloc : TendstoLocallyUniformlyOn f F l {z : ℂ | 1 / 2 < z.im} := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    refine ⟨Metric.ball z (ε / 3) ∩ {z : ℂ | 1 / 2 < z.im},
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (by positivity)))
        self_mem_nhdsWithin, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp (hF z hz)) (ε / 3) (by positivity)] with n hn w hw
    have h1 := hFl w z hw.2 hz
    have h2 := t2_lip (hd n) (hb n) hz hw.2
    have h3 : ‖w - z‖ < ε / 3 := by simpa [dist_eq_norm] using hw.1
    rw [dist_eq_norm] at hn
    rw [dist_eq_norm]
    have e : F w - f n w = -(F z - F w) - (f n z - F z) - (f n w - f n z) := by ring
    rw [e]
    calc ‖-(F z - F w) - (f n z - F z) - (f n w - f n z)‖
        ≤ ‖-(F z - F w)‖ + ‖f n z - F z‖ + ‖f n w - f n z‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ < ε := by rw [norm_neg]; rw [norm_sub_rev z w] at h1; linarith
  have hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (f n) {z : ℂ | 1 / 2 < z.im} :=
    Eventually.of_forall fun n z hz => (hd n z hz).differentiableAt.differentiableWithinAt
  refine ⟨hloc.differentiableOn hdiff hH, fun z hz => ?_⟩
  have h := (hloc.deriv hdiff hH).tendsto_at hz
  refine h.congr fun n => ?_
  simp [(hd n z hz).deriv]

/-- a continuous selection of subgradients is the derivative -/
noncomputable def t2_L : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q 0 • ContinuousLinearMap.proj 0 + q 1 • ContinuousLinearMap.proj 1
      map_add' := fun p q => by ext v; simp; ring
      map_smul' := fun c q => by ext v; simp; ring }

theorem t2_L_apply (q v : Plane) : t2_L q v = q 0 * v 0 + q 1 * v 1 := by
  simp [t2_L]

theorem t2_L_le (q v : Plane) : |t2_L q v| ≤ 2 * ‖q‖ * ‖v‖ := by
  rw [t2_L_apply]
  have h0 := norm_le_pi_norm q 0
  have h1 := norm_le_pi_norm q 1
  have h2 := norm_le_pi_norm v 0
  have h3 := norm_le_pi_norm v 1
  rw [Real.norm_eq_abs] at h0 h1 h2 h3
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a := mul_le_mul h0 h2 (abs_nonneg _) (norm_nonneg _)
  have b := mul_le_mul h1 h3 (abs_nonneg _) (norm_nonneg _)
  linarith

theorem t2_grad {Ω : Set Plane} {u : Plane → ℝ} {q : Plane → Plane} {Y : Plane}
    (hq : ContinuousAt q Y) (hΩ : ∀ᶠ Y' in 𝓝 Y, Y' ∈ Ω)
    (hs : ∀ᶠ Y' in 𝓝 Y, ∀ Z ∈ Ω, u Y' + t2_L (q Y') (Z - Y') ≤ u Z) :
    HasFDerivAt u (t2_L (q Y)) Y := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hY := hΩ.self_of_nhds
  have hsY := hs.self_of_nhds
  filter_upwards [hΩ, hs, (Metric.continuousAt_iff'.mp hq) (c / 2) (by positivity)] with Y' h1 h2 h3
  have a := hsY Y' h1
  have b := h2 Y hY
  have e : t2_L (q Y') (Y - Y') = -(t2_L (q Y') (Y' - Y)) := by rw [← map_neg, neg_sub]
  have d := t2_L_le (q Y' - q Y) (Y' - Y)
  rw [map_sub t2_L, sub_apply] at d
  rw [dist_eq_norm] at h3
  have d' : 2 * ‖q Y' - q Y‖ * ‖Y' - Y‖ ≤ c * ‖Y' - Y‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith [le_abs_self (t2_L (q Y') (Y' - Y) - t2_L (q Y) (Y' - Y))]

/-- local regularity from a holomorphic representation of points and subgradients -/
theorem t2_reg {Ω : Set Plane} (hΩo : IsOpen Ω) {u : Plane → ℝ} {f g : ℂ → ℂ} {r a b : ℝ}
    {Y₀ : Plane} (hY₀ : Y₀ ∈ Ω)
    (hf : DifferentiableOn ℂ f {z : ℂ | 1 / 2 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 / 2 < z.im})
    (hX : (![(f Complex.I).im, 1 - (g Complex.I).im] : Plane) = Y₀)
    (hJ : (deriv f Complex.I).re * (deriv g Complex.I).im -
      (deriv f Complex.I).im * (deriv g Complex.I).re ≠ 0)
    (hs : ∀ z : ℂ, 1 / 2 < z.im → (![(f z).im, 1 - (g z).im] : Plane) ∈ Ω → ∀ Z ∈ Ω,
      u ![(f z).im, 1 - (g z).im] + t2_L ![r * (g z).re + a, r * (f z).re + b]
        (Z - ![(f z).im, 1 - (g z).im]) ≤ u Z) :
    ContDiffAt ℝ ∞ u Y₀ ∧ (hessian u Y₀).det = r ^ 2 := by
  have hH : IsOpen {z : ℂ | 1 / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hI : (Complex.I : ℂ) ∈ {z : ℂ | 1 / 2 < z.im} := by
    show 1 / 2 < Complex.I.im; norm_num
  have hIn := hH.mem_nhds hI
  let X : ℂ → Plane := fun z => ![(f z).im, 1 - (g z).im]
  let Q : ℂ → Plane := fun z => ![r * (g z).re + a, r * (f z).re + b]
  have hfs : ContDiffAt ℝ ∞ f Complex.I :=
    ((hf.contDiffOn hH (n := ∞)).contDiffAt hIn).restrict_scalars ℝ
  have hgs : ContDiffAt ℝ ∞ g Complex.I :=
    ((hg.contDiffOn hH (n := ∞)).contDiffAt hIn).restrict_scalars ℝ
  have imS : ∀ {h : ℂ → ℂ}, ContDiffAt ℝ ∞ h Complex.I → ContDiffAt ℝ ∞ (fun z => (h z).im) Complex.I :=
    fun hh => Complex.imCLM.contDiff.contDiffAt.comp _ hh
  have reS : ∀ {h : ℂ → ℂ}, ContDiffAt ℝ ∞ h Complex.I → ContDiffAt ℝ ∞ (fun z => (h z).re) Complex.I :=
    fun hh => Complex.reCLM.contDiff.contDiffAt.comp _ hh
  have hXs : ContDiffAt ℝ ∞ X Complex.I := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact imS hfs
    · exact contDiffAt_const.sub (imS hgs)
  have hQs : ContDiffAt ℝ ∞ Q Complex.I := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiffAt_const.mul (reS hgs)).add contDiffAt_const
    · exact (contDiffAt_const.mul (reS hfs)).add contDiffAt_const
  set f' := deriv f Complex.I with hf'
  set g' := deriv g Complex.I with hg'
  have hfd : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ) Complex.I :=
    ((hf.differentiableAt hIn).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hgd : HasFDerivAt g ((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ) Complex.I :=
    ((hg.differentiableAt hIn).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  let DX : ℂ →L[ℝ] Plane := ContinuousLinearMap.pi
    ![Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ),
      -(Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ))]
  let DQ : ℂ →L[ℝ] Plane := ContinuousLinearMap.pi
    ![r • (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ)),
      r • (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ))]
  have hDX : HasFDerivAt X DX Complex.I := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact Complex.imCLM.hasFDerivAt.comp _ hfd
    · exact (Complex.imCLM.hasFDerivAt.comp _ hgd).const_sub 1
  have hDQ : HasFDerivAt Q DQ Complex.I := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact ((Complex.reCLM.hasFDerivAt.comp _ hgd).const_mul r).add_const a
    · exact ((Complex.reCLM.hasFDerivAt.comp _ hfd).const_mul r).add_const b
  have dx : ∀ v : ℂ, DX v = ![(v * f').im, -(v * g').im] := by
    intro v; ext i; fin_cases i <;> simp [DX]
  have dq : ∀ v : ℂ, DQ v = ![r * (v * g').re, r * (v * f').re] := by
    intro v; ext i; fin_cases i <;> simp [DQ]
  have hinj : Function.Injective DX.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : DX v = 0 := hv
    rw [dx] at hv'
    have e0 := congrFun hv' 0
    have e1 := congrFun hv' 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Complex.mul_im] at e0 e1
    have h1 : v.re * (f'.re * g'.im - f'.im * g'.re) = 0 := by linear_combination -g'.re * e0 - f'.re * e1
    have h2 : v.im * (f'.re * g'.im - f'.im * g'.re) = 0 := by linear_combination g'.im * e0 + f'.im * e1
    exact Complex.ext ((mul_eq_zero.mp h1).resolve_right hJ) ((mul_eq_zero.mp h2).resolve_right hJ)
  let e : ℂ ≃L[ℝ] Plane := (LinearEquiv.ofInjectiveOfFinrankEq DX.toLinearMap hinj
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] Plane) = DX := by ext v : 1; rfl
  have hDX' : HasFDerivAt X (e : ℂ →L[ℝ] Plane) Complex.I := by rw [he]; exact hDX
  have hXI : X Complex.I = Y₀ := hX
  let Z : Plane → ℂ := hXs.localInverse hDX' (by simp)
  have hZs : ContDiffAt ℝ ∞ Z Y₀ := by
    have := hXs.to_localInverse hDX' (by simp)
    rwa [hXI] at this
  have hst := hXs.hasStrictFDerivAt' hDX' (by simp)
  have hr1 : ∀ᶠ Y in 𝓝 Y₀, X (Z Y) = Y := by
    have := hst.eventually_right_inverse
    rwa [hXI] at this
  have hl1 : ∀ᶠ z in 𝓝 Complex.I, Z (X z) = z := hst.eventually_left_inverse
  have hZ0 : Z Y₀ = Complex.I := by rw [← hXI]; exact hl1.self_of_nhds
  let q : Plane → Plane := fun Y => Q (Z Y)
  have hqs : ContDiffAt ℝ ∞ q Y₀ := by
    have h0 : ContDiffAt ℝ ∞ Q (Z Y₀) := by rw [hZ0]; exact hQs
    exact h0.comp Y₀ hZs
  have hZH : ∀ᶠ Y in 𝓝 Y₀, 1 / 2 < (Z Y).im := by
    have h1 : Tendsto Z (𝓝 Y₀) (𝓝 Complex.I) := by
      have := hZs.continuousAt.tendsto; rwa [hZ0] at this
    exact h1.eventually hIn
  have hsub : ∀ᶠ Y in 𝓝 Y₀, ∀ W ∈ Ω, u Y + t2_L (q Y) (W - Y) ≤ u W := by
    filter_upwards [hr1, hZH, hΩo.mem_nhds hY₀] with Y h1 h2 h3 W hW
    have h4 := hs (Z Y) h2 (by
      have : (![(f (Z Y)).im, 1 - (g (Z Y)).im] : Plane) = Y := h1
      rw [this]; exact h3) W hW
    have : (![(f (Z Y)).im, 1 - (g (Z Y)).im] : Plane) = Y := h1
    rw [this] at h4
    exact h4
  have hqc : ∀ᶠ Y in 𝓝 Y₀, ContinuousAt q Y :=
    ((hqs.of_le (m := 1) (by simp)).eventually (by simp)).mono fun Y hY => hY.continuousAt
  have hder : ∀ᶠ Y in 𝓝 Y₀, HasFDerivAt u (t2_L (q Y)) Y := by
    filter_upwards [hsub.eventually_nhds, hqc, hΩo.eventually_mem hY₀ |>.eventually_nhds]
      with Y h1 h2 h3
    exact t2_grad h2 h3 h1
  have hLq : ContDiffAt ℝ ∞ (fun Y => t2_L (q Y)) Y₀ := t2_L.contDiff.contDiffAt.comp _ hqs
  refine ⟨?_, ?_⟩
  · refine contDiffAt_infty.mpr fun n => ?_
    refine ContDiffAt.of_le (n := ((n : ℕ) : WithTop ℕ∞) + 1) ?_ (by exact_mod_cast Nat.le_succ n)
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun Y => t2_L (q Y), ?_, hLq.of_le (by
      exact_mod_cast le_top)⟩
    exact ⟨_, hder, fun Y hY => hY⟩
  · have hev : fderiv ℝ u =ᶠ[𝓝 Y₀] fun Y => t2_L (q Y) := hder.mono fun Y hY => hY.fderiv
    have hqd : HasFDerivAt q (fderiv ℝ q Y₀) Y₀ := (hqs.differentiableAt (by simp)).hasFDerivAt
    set K := fderiv ℝ q Y₀ with hK
    have hHe : ∀ i j, hessian u Y₀ i j = K (Pi.single i 1) j := by
      intro i j
      have h1 : fderiv ℝ (fun y => fderiv ℝ u y) Y₀ = t2_L.comp K := by
        rw [show (fun y => fderiv ℝ u y) = fderiv ℝ u from rfl, hev.fderiv_eq]
        exact (t2_L.hasFDerivAt.comp Y₀ hqd).fderiv
      simp only [hessian, h1, ContinuousLinearMap.comp_apply, t2_L_apply]
      fin_cases j <;> simp
    have hchain : K.comp DX = DQ := by
      have h0 : HasFDerivAt q K (X Complex.I) := by rw [hXI]; exact hqd
      have h1 : HasFDerivAt (fun z => q (X z)) (K.comp DX) Complex.I := h0.comp Complex.I hDX
      have h2 : (fun z => q (X z)) =ᶠ[𝓝 Complex.I] Q := hl1.mono fun z hz => by
        show Q (Z (X z)) = Q z; rw [hz]
      exact (h1.congr_of_eventuallyEq h2.symm).unique hDQ
    have hKl : ∀ (c d : ℝ) (j : Fin 2), K ![c, d] j =
        c * K (Pi.single 0 1) j + d * K (Pi.single 1 1) j := by
      intro c d j
      have h1 : (![c, d] : Plane) = c • Pi.single 0 1 + d • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [h1, map_add, map_smul, map_smul]; simp
    have h1 := congrArg (fun L : ℂ →L[ℝ] Plane => L 1) hchain
    have h2 := congrArg (fun L : ℂ →L[ℝ] Plane => L Complex.I) hchain
    simp only [ContinuousLinearMap.comp_apply, dx, dq] at h1 h2
    have a0 := congrFun h1 0
    have a1 := congrFun h1 1
    have b0 := congrFun h2 0
    have b1 := congrFun h2 1
    rw [hKl] at a0 a1 b0 b1
    simp only [one_mul, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      zero_sub, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1 b0 b1
    rw [Matrix.det_fin_two, hHe, hHe, hHe, hHe]
    have hfin : (f'.re * g'.im - f'.im * g'.re) *
        (K (Pi.single 0 1) 0 * K (Pi.single 1 1) 1 - K (Pi.single 0 1) 1 * K (Pi.single 1 1) 0 - r ^ 2) = 0 := by
      linear_combination (f'.im * K (Pi.single 0 1) 0 + -g'.im * K (Pi.single 1 1) 0) * b1 +
        (r * -f'.im) * a0 - (f'.im * K (Pi.single 0 1) 1 + -g'.im * K (Pi.single 1 1) 1) * b0 -
        (r * -g'.im) * a1
    have := (mul_eq_zero.mp hfin).resolve_left hJ
    linarith

theorem t2_tri_open : IsOpen Tri := by
  have h0 : Continuous fun X : Plane => X 0 := continuous_apply 0
  have h1 : Continuous fun X : Plane => X 1 := continuous_apply 1
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt (h0.add h1) continuous_const))

theorem t2_tri_bdd : Bornology.IsBounded Tri := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset fun X hX => ?_
  obtain ⟨h0, h1, h2⟩ := hX
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · constructor <;> simp only [Fin.zero_eta] <;> linarith
  · constructor <;> simp only [Fin.mk_one] <;> linarith

/-- change of gauge sending an interior point to the image of `I` -/
theorem t2_regauge {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {z : ℂ} (hz : 0 < z.im) :
    ∃ (x' : Fin (n + 1) → ℝ) (y' : Fin (m + 1) → ℝ) (a' b' : ℝ), Cfg r α s x' β t y' a' b' ∧
      Xm α x' β y' Complex.I = Xm α x β y z := by
  have hlog : ∀ i j, Real.log ((y j - z.re) / z.im - (x i - z.re) / z.im) =
      Real.log (y j - x i) - Real.log z.im := fun i j => by
    rw [← sub_div, sub_sub_sub_cancel_right,
      Real.log_div (sub_pos.mpr (hc.gap i j)).ne' hz.ne']
  refine ⟨fun i => (x i - z.re) / z.im, fun j => (y j - z.re) / z.im,
    a + r / Real.pi * Real.log z.im, b + r / Real.pi * Real.log z.im, ⟨fun i j => ?_, fun i => ?_,
      fun j => ?_⟩, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith [hc.gap i j]) hz
  · simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd.β_sum]
    rw [hc.hs i]; ring
  · simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd.α_sum]
    rw [hc.ht j]; ring
  · have hI : 0 < Complex.I.im := by simp
    unfold Xm
    rw [t2_gauge x hd.α_sum hz hI, t2_gauge y hd.β_sum hz hI, Complex.re_add_im]
    simp

theorem t2_tend {u : Plane → ℝ} {U : ℕ → Plane → ℝ} {l : Filter ℕ} {Xn : ℕ → Plane} {X : Plane}
    (hU : TendstoUniformlyOn U u l Tri) (hu : ContinuousAt u X) (hX : Tendsto Xn l (𝓝 X))
    (hXn : ∀ n, Xn n ∈ Tri) : Tendsto (fun n => U n (Xn n)) l (𝓝 (u X)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.mp hU (ε / 2) (by positivity)
  have h2 := Metric.tendsto_nhds.mp (hu.tendsto.comp hX) (ε / 2) (by positivity)
  filter_upwards [h1, h2] with n a b
  have a' := a (Xn n) (hXn n)
  rw [dist_comm] at a'
  exact (dist_triangle _ (u (Xn n)) _).trans_lt (by simp only [Function.comp] at b; linarith)

theorem t2_L_tend {l : Filter ℕ} {p q : ℕ → Plane} {P Q : Plane} (hp : Tendsto p l (𝓝 P))
    (hq : Tendsto q l (𝓝 Q)) : Tendsto (fun n => t2_L (p n) (q n)) l (𝓝 (t2_L P Q)) := by
  have hp' := tendsto_pi_nhds.mp hp
  have hq' := tendsto_pi_nhds.mp hq
  simp_rw [t2_L_apply]
  exact ((hp' 0).mul (hq' 0)).add ((hp' 1).mul (hq' 1))

set_option maxHeartbeats 1000000 in
/-- regularity of the limit at one point -/
theorem t2_point {r Λ₀ : ℝ} (hr : 0 < r) (N M : ℕ → ℕ)
    (α s : ∀ n, Fin (N n + 1) → ℝ) (β t : ∀ n, Fin (M n + 1) → ℝ) (c : ℕ → ℝ)
    (hd : ∀ n, Dat (α n) (s n) (β n) (t n))
    (hs : ∀ n i, s n i ≤ Λ₀) (ht : ∀ n j, t n j ≤ Λ₀)
    (hsT : ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, ∀ n, ∑ i with s n i < -Λ, α n i ≤ ε)
    (htT : ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, ∀ n, ∑ j with t n j < -Λ, β n j ≤ ε)
    (U : ℕ → Plane → ℝ) (u : Plane → ℝ)
    (hUs : ∀ n, solves Tri (fun _ => 1) (trc (c n) (α n) (s n) (β n) (t n)) (U n) (r ^ 2))
    (hUu : TendstoUniformlyOn U u atTop Tri) (huc : ContinuousOn u Tri)
    {Y₀ : Plane} (hY₀ : Y₀ ∈ Tri)
    (hg : ∀ n, ∃ (x : Fin (N n + 1) → ℝ) (y : Fin (M n + 1) → ℝ) (a b : ℝ),
      Cfg r (α n) (s n) x (β n) (t n) y a b ∧ Xm (α n) x (β n) y Complex.I = Y₀) :
    ContDiffAt ℝ ∞ u Y₀ ∧ (hessian u Y₀).det = r ^ 2 := by
  obtain ⟨hp, hq, hpq⟩ := hY₀
  have hY₀ : Y₀ ∈ Tri := ⟨hp, hq, hpq⟩
  choose x y a b hc hI using hg
  have hII : 0 < Complex.I.im := by simp
  -- subgradients
  have hsub : ∀ n, ∀ z : ℂ, 0 < z.im → Xm (α n) (x n) (β n) (y n) z ∈ Tri ∧ ∀ Y ∈ Tri,
      U n (Xm (α n) (x n) (β n) (y n) z) + t2_L (Pm r (a n) (b n) (α n) (x n) (β n) (y n) z)
        (Y - Xm (α n) (x n) (β n) (y n) z) ≤ U n Y := by
    intro n z hz
    obtain ⟨u', hu', h1, -⟩ := solve_cfg hr (hd n) (hc n) (c n)
    have heq : ∀ Y ∈ Tri, U n Y = u' Y := fun Y hY => by
      have := bd_stab (e := 0) t2_tri_open t2_tri_bdd (by positivity) (hUs n) hu'
        (fun x _ => by simp) hY
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
    obtain ⟨h2, h3⟩ := h1 z hz
    refine ⟨h2, fun Y hY => ?_⟩
    have h4 := h3 Y hY
    rw [Fin.sum_univ_two] at h4
    rw [heq _ h2, heq _ hY, t2_L_apply]
    exact h4
  -- bounds
  obtain ⟨Λa, hΛa⟩ := hsT (Y₀ 0 / 4) (by linarith)
  obtain ⟨Λb, hΛb⟩ := htT (Y₀ 1 / 4) (by linarith)
  obtain ⟨R, hR⟩ := t2_pos (Λ₀ := Λ₀) (Λ := max Λa Λb) hr hp hq hpq
  have hth0 : ∀ n, ∑ i, α n i * t2_th (x n i) = Y₀ 0 := fun n => by
    rw [← t2_Wf_im]; exact congrFun (hI n) 0
  have hth1 : ∀ n, ∑ j, β n j * t2_th (y n j) = 1 - Y₀ 1 := fun n => by
    rw [← t2_Wf_im]
    have h := congrFun (hI n) 1
    have h' : 1 - (Wf (β n) (y n) Complex.I).im = Y₀ 1 := h
    linarith
  have hb : ∀ n, (∀ i, |x n i| ≤ R) ∧ ∀ j, |y n j| ≤ R := fun n => by
    refine hR _ _ _ _ _ _ _ _ _ _ (hd n) (hc n) (hth0 n) (hth1 n) (hs n) (ht n) ?_ ?_
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ((hd n).α_pos i).le)
        (hΛa n)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith [le_max_left Λa Λb]
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ((hd n).β_pos i).le)
        (hΛb n)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith [le_max_right Λa Λb]
  have hjac := fun n => t2_jac (hd n).α_pos (hd n).β_pos (hd n).α_sum (hd n).β_sum (hc n).gap
    (hb n).1 (hb n).2 (hth0 n) (hth1 n)
  -- normalised holomorphic functions
  let f : ℕ → ℂ → ℂ := fun n z =>
    Wf (α n) (x n) z - ((Wf (α n) (x n) Complex.I).re : ℂ)
  let g : ℕ → ℂ → ℂ := fun n z =>
    Wf (β n) (y n) z - ((Wf (β n) (y n) Complex.I).re : ℂ)
  let A : ℕ → ℝ := fun n => r * (Wf (β n) (y n) Complex.I).re + a n
  let B : ℕ → ℝ := fun n => r * (Wf (α n) (x n) Complex.I).re + b n
  have hXf : ∀ n z, Xm (α n) (x n) (β n) (y n) z = ![(f n z).im, 1 - (g n z).im] := fun n z => by
    simp [Xm, f, g]
  have hPf : ∀ n z, Pm r (a n) (b n) (α n) (x n) (β n) (y n) z =
      ![r * (g n z).re + A n, r * (f n z).re + B n] := fun n z => by
    simp only [Pm, f, g, A, B, Complex.sub_re, Complex.ofReal_re]
    congr 1
    · ring
    · congr 1; ring
  have hfd : ∀ n, ∀ z : ℂ, 1 / 2 < z.im → HasDerivAt (f n) (t2_Wd (α n) (x n) z) z :=
    fun n z hz => (t2_deriv _ _ (by linarith)).sub_const _
  have hgd : ∀ n, ∀ z : ℂ, 1 / 2 < z.im → HasDerivAt (g n) (t2_Wd (β n) (y n) z) z :=
    fun n z hz => (t2_deriv _ _ (by linarith)).sub_const _
  have hfb : ∀ n, ∀ z : ℂ, 1 / 2 < z.im → ‖t2_Wd (α n) (x n) z‖ ≤ 1 :=
    fun n z hz => t2_Wd_norm _ (hd n).α_pos (hd n).α_sum hz
  have hgb : ∀ n, ∀ z : ℂ, 1 / 2 < z.im → ‖t2_Wd (β n) (y n) z‖ ≤ 1 :=
    fun n z hz => t2_Wd_norm _ (hd n).β_pos (hd n).β_sum hz
  have hIh : 1 / 2 < Complex.I.im := by norm_num
  have hfI : ∀ n, ‖f n Complex.I‖ ≤ 1 := fun n => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : (f n Complex.I).re = 0 := by simp [f]
    have h2 : (f n Complex.I).im = Y₀ 0 := by
      have := congrFun (hI n) 0; rw [hXf] at this; exact this
    rw [h1, h2, abs_zero, abs_of_pos hp]; linarith
  have hgI : ∀ n, ‖g n Complex.I‖ ≤ 1 := fun n => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : (g n Complex.I).re = 0 := by simp [g]
    have h2 : 1 - (g n Complex.I).im = Y₀ 1 := by
      have := congrFun (hI n) 1; rw [hXf] at this; exact this
    have h3 : (g n Complex.I).im = 1 - Y₀ 1 := by linarith
    rw [h1, h3, abs_zero, abs_of_pos (by linarith)]; linarith
  let V : Ultrafilter ℕ := hyperfilter ℕ
  have hV : (V : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hfl : ∀ z : ℂ, ∃ l, 1 / 2 < z.im → Tendsto (fun n => f n z) V (𝓝 l) := fun z => by
    by_cases hz : 1 / 2 < z.im
    · obtain ⟨l, hl⟩ := t2_ulim V (fun n => f n z) (‖z - Complex.I‖ + 1)
        (Eventually.of_forall fun n => by
          have h1 := t2_lip (hfd n) (hfb n) hIh hz
          calc ‖f n z‖ = ‖(f n z - f n Complex.I) + f n Complex.I‖ := by rw [sub_add_cancel]
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (hfI n)))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hz⟩
  have hgl : ∀ z : ℂ, ∃ l, 1 / 2 < z.im → Tendsto (fun n => g n z) V (𝓝 l) := fun z => by
    by_cases hz : 1 / 2 < z.im
    · obtain ⟨l, hl⟩ := t2_ulim V (fun n => g n z) (‖z - Complex.I‖ + 1)
        (Eventually.of_forall fun n => by
          have h1 := t2_lip (hgd n) (hgb n) hIh hz
          calc ‖g n z‖ = ‖(g n z - g n Complex.I) + g n Complex.I‖ := by rw [sub_add_cancel]
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (hgI n)))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f' hf' using hfl
  choose g' hg' using hgl
  obtain ⟨hfh, hfder⟩ := t2_hol hfd hfb hf'
  obtain ⟨hgh, hgder⟩ := t2_hol hgd hgb hg'
  have hut : TendstoUniformlyOn U u (V : Filter ℕ) Tri :=
    fun v hv => hV (hUu v hv)
  have hup : ∀ Y ∈ Tri, Tendsto (fun n => U n Y) (V : Filter ℕ) (𝓝 (u Y)) :=
    fun Y hY => hut.tendsto_at hY
  -- the constants are bounded
  obtain ⟨ρ, hρ, hρT⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (![Y₀ 0 + ρ, Y₀ 1] : Plane) ∈ Tri ∧
      (![Y₀ 0 - ρ, Y₀ 1] : Plane) ∈ Tri ∧ (![Y₀ 0, Y₀ 1 + ρ] : Plane) ∈ Tri ∧
      (![Y₀ 0, Y₀ 1 - ρ] : Plane) ∈ Tri := by
    have h1 := min_le_left (min (Y₀ 0) (Y₀ 1)) (1 - Y₀ 0 - Y₀ 1)
    have h2 := min_le_right (min (Y₀ 0) (Y₀ 1)) (1 - Y₀ 0 - Y₀ 1)
    have h3 := min_le_left (Y₀ 0) (Y₀ 1)
    have h4 := min_le_right (Y₀ 0) (Y₀ 1)
    have h5 : 0 < min (min (Y₀ 0) (Y₀ 1)) (1 - Y₀ 0 - Y₀ 1) :=
      lt_min (lt_min hp hq) (by linarith)
    refine ⟨min (min (Y₀ 0) (Y₀ 1)) (1 - Y₀ 0 - Y₀ 1) / 2, by linarith, ?_, ?_, ?_, ?_⟩ <;>
    · refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hAB : ∀ n, ∀ Y ∈ Tri, U n Y₀ + (A n * (Y 0 - Y₀ 0) + B n * (Y 1 - Y₀ 1)) ≤ U n Y := by
    intro n Y hY
    have h := (hsub n Complex.I hII).2 Y hY
    rw [hI n, hPf, t2_L_apply] at h
    have h1 : (f n Complex.I).re = 0 := by simp [f]
    have h2 : (g n Complex.I).re = 0 := by simp [g]
    simpa [h1, h2] using h
  have hbd1 : ∀ Y ∈ Tri, ∀ᶠ n in (V : Filter ℕ), U n Y - U n Y₀ ≤ u Y - u Y₀ + 1 := fun Y hY =>
    ((hup Y hY).sub (hup Y₀ hY₀)).eventually_le_const (by linarith)
  obtain ⟨Al, hAl⟩ : ∃ l, Tendsto A V (𝓝 l) := by
    refine t2_ulim V A ((|u ![Y₀ 0 + ρ, Y₀ 1] - u Y₀ + 1| + |u ![Y₀ 0 - ρ, Y₀ 1] - u Y₀ + 1|) / ρ) ?_
    filter_upwards [hbd1 _ hρT.1, hbd1 _ hρT.2.1] with n h1 h2
    have h3 := hAB n _ hρT.1
    have h4 := hAB n _ hρT.2.1
    simp at h3 h4
    rw [Real.norm_eq_abs, le_div_iff₀ hρ, ← abs_of_pos hρ, ← abs_mul, abs_of_pos hρ, abs_le]
    have k1 := le_abs_self (u ![Y₀ 0 + ρ, Y₀ 1] - u Y₀ + 1)
    have k2 := le_abs_self (u ![Y₀ 0 - ρ, Y₀ 1] - u Y₀ + 1)
    have k3 := abs_nonneg (u ![Y₀ 0 + ρ, Y₀ 1] - u Y₀ + 1)
    have k4 := abs_nonneg (u ![Y₀ 0 - ρ, Y₀ 1] - u Y₀ + 1)
    constructor <;> linarith
  obtain ⟨Bl, hBl⟩ : ∃ l, Tendsto B V (𝓝 l) := by
    refine t2_ulim V B ((|u ![Y₀ 0, Y₀ 1 + ρ] - u Y₀ + 1| + |u ![Y₀ 0, Y₀ 1 - ρ] - u Y₀ + 1|) / ρ) ?_
    filter_upwards [hbd1 _ hρT.2.2.1, hbd1 _ hρT.2.2.2] with n h1 h2
    have h3 := hAB n _ hρT.2.2.1
    have h4 := hAB n _ hρT.2.2.2
    simp at h3 h4
    rw [Real.norm_eq_abs, le_div_iff₀ hρ, ← abs_of_pos hρ, ← abs_mul, abs_of_pos hρ, abs_le]
    have k1 := le_abs_self (u ![Y₀ 0, Y₀ 1 + ρ] - u Y₀ + 1)
    have k2 := le_abs_self (u ![Y₀ 0, Y₀ 1 - ρ] - u Y₀ + 1)
    have k3 := abs_nonneg (u ![Y₀ 0, Y₀ 1 + ρ] - u Y₀ + 1)
    have k4 := abs_nonneg (u ![Y₀ 0, Y₀ 1 - ρ] - u Y₀ + 1)
    constructor <;> linarith
  have him : ∀ {h : ℕ → ℂ} {l : ℂ}, Tendsto h V (𝓝 l) → Tendsto (fun n => (h n).im) V (𝓝 l.im) :=
    fun hh => (Complex.continuous_im.tendsto _).comp hh
  have hre : ∀ {h : ℕ → ℂ} {l : ℂ}, Tendsto h V (𝓝 l) → Tendsto (fun n => (h n).re) V (𝓝 l.re) :=
    fun hh => (Complex.continuous_re.tendsto _).comp hh
  have hXl : ∀ z : ℂ, 1 / 2 < z.im → Tendsto (fun n => Xm (α n) (x n) (β n) (y n) z) V
      (𝓝 ![(f' z).im, 1 - (g' z).im]) := fun z hz => by
    simp_rw [hXf]
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact him (hf' z hz)
    · exact tendsto_const_nhds.sub (him (hg' z hz))
  refine t2_reg (f := f') (g := g') (r := r) (a := Al) (b := Bl) t2_tri_open hY₀ hfh hgh ?_ ?_ ?_
  · exact tendsto_nhds_unique (hXl _ hIh) (by simp_rw [hI]; exact tendsto_const_nhds)
  · have h1 := ((hre (hfder _ hIh)).mul (him (hgder _ hIh))).sub
      ((him (hfder _ hIh)).mul (hre (hgder _ hIh)))
    have h2 : 0 < (1 - Y₀ 0 - Y₀ 1) / (Real.pi ^ 2 * (1 + R ^ 2) ^ 2) :=
      div_pos (by linarith) (by positivity)
    have h3 := le_of_tendsto (b := -((1 - Y₀ 0 - Y₀ 1) / (Real.pi ^ 2 * (1 + R ^ 2) ^ 2))) h1
      (Eventually.of_forall fun n => by linarith [hjac n])
    exact (lt_of_le_of_lt h3 (by linarith)).ne
  · intro z hz hXz Z hZ
    have hz0 : 0 < z.im := by linarith
    have h1 : Tendsto (fun n => U n (Xm (α n) (x n) (β n) (y n) z)) V
        (𝓝 (u ![(f' z).im, 1 - (g' z).im])) :=
      t2_tend hut (huc.continuousAt (t2_tri_open.mem_nhds hXz)) (hXl z hz)
        fun n => (hsub n z hz0).1
    have h2 : Tendsto (fun n => Pm r (a n) (b n) (α n) (x n) (β n) (y n) z) V
        (𝓝 ![r * (g' z).re + Al, r * (f' z).re + Bl]) := by
      simp_rw [hPf]
      refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i
      · exact ((hre (hg' z hz)).const_mul r).add hAl
      · exact ((hre (hf' z hz)).const_mul r).add hBl
    have h3 : Tendsto (fun n => t2_L (Pm r (a n) (b n) (α n) (x n) (β n) (y n) z)
        (Z - Xm (α n) (x n) (β n) (y n) z)) V
        (𝓝 (t2_L ![r * (g' z).re + Al, r * (f' z).re + Bl] (Z - ![(f' z).im, 1 - (g' z).im]))) :=
      t2_L_tend h2 (tendsto_const_nhds.sub (hXl z hz))
    exact le_of_tendsto_of_tendsto' (h1.add h3) (hup Z hZ) fun n => (hsub n z hz0).2 Z hZ

/-- T2 -/
theorem limit_exists {r Λ₀ : ℝ} (hr : 0 < r) (N M : ℕ → ℕ)
    (α s : ∀ n, Fin (N n + 1) → ℝ) (β t : ∀ n, Fin (M n + 1) → ℝ) (c : ℕ → ℝ)
    (hd : ∀ n, Dat (α n) (s n) (β n) (t n))
    (hs : ∀ n i, s n i ≤ Λ₀) (ht : ∀ n j, t n j ≤ Λ₀)
    (hsT : ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, ∀ n, ∑ i with s n i < -Λ, α n i ≤ ε)
    (htT : ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, ∀ n, ∑ j with t n j < -Λ, β n j ≤ ε)
    (ψ : Plane → ℝ)
    (hψ : TendstoUniformlyOn (fun n => trc (c n) (α n) (s n) (β n) (t n)) ψ atTop (frontier Tri)) :
    ∃ u, solves Tri (fun _ => 1) ψ u (r ^ 2) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hconf : ∀ n, ∃ (x : Fin (N n + 1) → ℝ) (y : Fin (M n + 1) → ℝ) (a b : ℝ),
      Cfg r (α n) (s n) x (β n) (t n) y a b := fun n => by
    obtain ⟨x, y, a, b, h1, h2, h3⟩ := config_exists (div_pos hr Real.pi_pos) (hd n).α_pos
      (hd n).β_pos (hd n).α_sum (hd n).β_sum (s n) (t n)
    exact ⟨x, y, a, b, h1, h2, h3⟩
  choose x y a b hc using hconf
  have hsol := fun n => solve_cfg hr (hd n) (hc n) (c n)
  choose U hU1 _ hU3 using hsol
  have hcl : ∀ X ∈ closure Tri, X ∉ Tri → X ∈ frontier Tri := fun X hX hn => by
    rw [frontier, t2_tri_open.interior_eq]; exact ⟨hX, hn⟩
  have hcau : UniformCauchySeqOn U atTop (closure Tri) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.uniformCauchySeqOn_iff.mp hψ.uniformCauchySeqOn (ε / 2) (by positivity)
    refine ⟨K, fun m hm n hn X hX => ?_⟩
    by_cases hXT : X ∈ Tri
    · rw [Real.dist_eq]
      have := bd_stab t2_tri_open t2_tri_bdd hr2 (hU1 m) (hU1 n)
        (fun Y hY => by have := hK m hm n hn Y hY; rw [Real.dist_eq] at this; exact this.le) hXT
      linarith
    · have hXf := hcl X hX hXT
      rw [(hU1 m).2.2.2.1 hXf, (hU1 n).2.2.2.1 hXf]
      linarith [hK m hm n hn X hXf]
  have hlim : ∀ X ∈ closure Tri, ∃ l, Tendsto (fun n => U n X) atTop (𝓝 l) := fun X hX =>
    cauchySeq_tendsto_of_complete (hcau.cauchySeq hX)
  choose! u hu using hlim
  have hun : TendstoUniformlyOn U u atTop (closure Tri) := hcau.tendstoUniformlyOn_of_tendsto hu
  have hucl : ContinuousOn u (closure Tri) :=
    hun.continuousOn (Eventually.of_forall fun n => (hU1 n).1).frequently
  have hpt : ∀ Y₀ ∈ Tri, ContDiffAt ℝ ∞ u Y₀ ∧ (hessian u Y₀).det = r ^ 2 := by
    intro Y₀ hY₀
    refine t2_point hr N M α s β t c hd hs ht hsT htT U u hU1 (hun.mono subset_closure)
      (hucl.mono subset_closure) hY₀ fun n => ?_
    obtain ⟨z, hz, hzY⟩ := hU3 n Y₀ hY₀
    obtain ⟨x', y', a', b', h1, h2⟩ := t2_regauge (hd n) (hc n) hz
    exact ⟨x', y', a', b', h1, h2.trans hzY⟩
  refine ⟨u, hucl, ⟨(hU1 0).2.1.1, ?_⟩, fun Y hY => (hpt Y hY).1.contDiffWithinAt, ?_, ?_⟩
  · intro X hX Y hY p q hp hq hpq
    have hm := (hU1 0).2.1.1 hX hY hp hq hpq
    exact le_of_tendsto_of_tendsto' (hu _ (subset_closure hm))
      (((hu X (subset_closure hX)).const_smul p).add ((hu Y (subset_closure hY)).const_smul q))
      fun n => (hU1 n).2.1.2 hX hY hp hq hpq
  · intro X hX
    refine tendsto_nhds_unique (hu X (frontier_subset_closure hX)) ?_
    refine (hψ.tendsto_at hX).congr fun n => ?_
    exact ((hU1 n).2.2.2.1 hX).symm
  · intro Y hY
    rw [(hpt Y hY).2]; ring


/-! ### T3a: concavity of the interior value in the corner value -/

theorem t3a_line {F F' : ℂ → ℂ} {z d : ℂ} {t : ℝ} (h : HasDerivAt F (F' (z + t * d)) (z + t * d)) :
    HasDerivAt (fun s : ℝ => F (z + s * d)) (d * F' (z + t * d)) t := by
  have h1 : HasDerivAt (fun s : ℝ => z + (s : ℂ) * d) d t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add z
  exact h.scomp t h1

theorem t3a_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem t3a_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

/-- second variation along a direction `d` at a local maximum -/
theorem t3a_second {Ω : Set Plane} {u v : Plane → ℝ} {r a b δ : ℝ}
    {W₁ W₁' W₁'' W₂ W₂' W₂'' Φ Φ' Φ'' : ℂ → ℂ} (ho : IsOpen Ω)
    (h1 : ∀ z : ℂ, 0 < z.im → HasDerivAt W₁ (W₁' z) z)
    (h1' : ∀ z : ℂ, 0 < z.im → HasDerivAt W₁' (W₁'' z) z)
    (h2 : ∀ z : ℂ, 0 < z.im → HasDerivAt W₂ (W₂' z) z)
    (h2' : ∀ z : ℂ, 0 < z.im → HasDerivAt W₂' (W₂'' z) z)
    (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (Φ' z) z)
    (hΦ' : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ' (Φ'' z) z)
    (hX : ∀ z : ℂ, 0 < z.im → (![(W₁ z).im, 1 - (W₂ z).im] : Plane) ∈ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (hg0 : ∀ z : ℂ, 0 < z.im → fderiv ℝ u ![(W₁ z).im, 1 - (W₂ z).im] (Pi.single 0 1) =
      r * (W₂ z).re + a)
    (hg1 : ∀ z : ℂ, 0 < z.im → fderiv ℝ u ![(W₁ z).im, 1 - (W₂ z).im] (Pi.single 1 1) =
      r * (W₁ z).re + b)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (d : ℂ)
    (hmax : IsLocalMax (fun z : ℂ => v ![(W₁ z).im, 1 - (W₂ z).im] - u ![(W₁ z).im, 1 - (W₂ z).im] -
      (Φ z).re + δ * Real.exp (-z.im)) z₀) :
    fderiv ℝ (fderiv ℝ v) ![(W₁ z₀).im, 1 - (W₂ z₀).im] ![(d * W₁' z₀).im, -(d * W₂' z₀).im]
        ![(d * W₁' z₀).im, -(d * W₂' z₀).im] +
      (fderiv ℝ v ![(W₁ z₀).im, 1 - (W₂ z₀).im] - fderiv ℝ u ![(W₁ z₀).im, 1 - (W₂ z₀).im])
        ![(d * (d * W₁'' z₀)).im, -(d * (d * W₂'' z₀)).im] -
      ((d * W₁' z₀).im * (r * (d * W₂' z₀).re) + -(d * W₂' z₀).im * (r * (d * W₁' z₀).re)) -
      (d * (d * Φ'' z₀)).re + δ * (Real.exp (-z₀.im) * d.im ^ 2) ≤ 0 := by
  set c : ℝ → ℂ := fun t => z₀ + t * d with hc
  have hc0 : c 0 = z₀ := by simp [hc]
  have hcc : Continuous c := by simp only [hc]; fun_prop
  have him : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (c t).im := by
    have : ContinuousAt (fun t => (c t).im) 0 := (Complex.continuous_im.comp hcc).continuousAt
    exact this.eventually (lt_mem_nhds (by simpa [hc0] using hz₀))
  let X : ℝ → Plane := fun t => ![(W₁ (c t)).im, 1 - (W₂ (c t)).im]
  let D : ℝ → Plane := fun t => ![(d * W₁' (c t)).im, -(d * W₂' (c t)).im]
  have hXd : ∀ t, 0 < (c t).im → HasDerivAt X (D t) t := by
    intro t ht
    refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simpa [X, D] using t3a_im (t3a_line (h1 _ ht))
    · simpa [X, D] using (t3a_im (t3a_line (h2 _ ht))).const_sub 1
  have hDd : HasDerivAt D ![(d * (d * W₁'' z₀)).im, -(d * (d * W₂'' z₀)).im] 0 := by
    have e0 : 0 < (c 0).im := by rw [hc0]; exact hz₀
    refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · have := t3a_im ((t3a_line (h1' _ e0)).const_mul d)
      simpa [D, hc] using this
    · have := (t3a_im ((t3a_line (h2' _ e0)).const_mul d)).fun_neg
      simpa [D, hc] using this
  have hfst : ∀ (f : Plane → ℝ), ContDiffOn ℝ ∞ f Ω → ∀ t, 0 < (c t).im →
      HasDerivAt (fun s => f (X s)) (fderiv ℝ f (X t) (D t)) t := by
    intro f hf t ht
    have hd : DifferentiableAt ℝ f (X t) :=
      (hf.contDiffAt (ho.mem_nhds (hX _ ht))).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt t (hXd t ht)
  have e0 : 0 < (c 0).im := by rw [hc0]; exact hz₀
  have hX0 : X 0 = ![(W₁ z₀).im, 1 - (W₂ z₀).im] := by simp only [X, hc0]
  have hD0 : D 0 = ![(d * W₁' z₀).im, -(d * W₂' z₀).im] := by simp only [D, hc0]
  have hff : ∀ (f : Plane → ℝ), ContDiffOn ℝ ∞ f Ω →
      HasDerivAt (fun s => fderiv ℝ f (X s)) (fderiv ℝ (fderiv ℝ f) (X 0) (D 0)) 0 := by
    intro f hf
    have hf2 : ContDiffAt ℝ 2 f (X 0) :=
      (hf.contDiffAt (ho.mem_nhds (hX _ e0))).of_le (by decide)
    have hd : DifferentiableAt ℝ (fderiv ℝ f) (X 0) :=
      (hf2.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiableAt (by decide)
    exact hd.hasFDerivAt.comp_hasDerivAt 0 (hXd 0 e0)
  -- the second derivative of `u` along the curve
  have huu : fderiv ℝ (fderiv ℝ u) (X 0) (D 0) (D 0) =
      (d * W₁' z₀).im * (r * (d * W₂' z₀).re) + -(d * W₂' z₀).im * (r * (d * W₁' z₀).re) := by
    have a0 : fderiv ℝ (fderiv ℝ u) (X 0) (D 0) (Pi.single 0 1) = r * (d * W₂' z₀).re := by
      have k1 := (hff u hu).clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single 0 1 : Plane))
      simp only [map_zero, add_zero] at k1
      have k2 : HasDerivAt (fun s => r * (W₂ (c s)).re + a) (r * (d * W₂' z₀).re) 0 := by
        have := ((t3a_re (t3a_line (h2 _ e0))).const_mul r).add_const a
        simpa [hc] using this
      refine k1.unique (k2.congr_of_eventuallyEq ?_)
      filter_upwards [him] with t ht using hg0 _ ht
    have a1 : fderiv ℝ (fderiv ℝ u) (X 0) (D 0) (Pi.single 1 1) = r * (d * W₁' z₀).re := by
      have k1 := (hff u hu).clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single 1 1 : Plane))
      simp only [map_zero, add_zero] at k1
      have k2 : HasDerivAt (fun s => r * (W₁ (c s)).re + b) (r * (d * W₁' z₀).re) 0 := by
        have := ((t3a_re (t3a_line (h1 _ e0))).const_mul r).add_const b
        simpa [hc] using this
      refine k1.unique (k2.congr_of_eventuallyEq ?_)
      filter_upwards [him] with t ht using hg1 _ ht
    have hdec := plane_decomp (D 0)
    have : fderiv ℝ (fderiv ℝ u) (X 0) (D 0) (D 0) =
        D 0 0 * fderiv ℝ (fderiv ℝ u) (X 0) (D 0) (Pi.single 0 1) +
        D 0 1 * fderiv ℝ (fderiv ℝ u) (X 0) (D 0) (Pi.single 1 1) := by
      generalize fderiv ℝ (fderiv ℝ u) (X 0) (D 0) = L
      conv_lhs => rw [hdec]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [this, a0, a1, hD0]
    simp
  let γ : ℝ → ℝ := fun t => v (X t) - u (X t) - (Φ (c t)).re + δ * Real.exp (-(c t).im)
  let γ' : ℝ → ℝ := fun t => fderiv ℝ v (X t) (D t) - fderiv ℝ u (X t) (D t) -
    (d * Φ' (c t)).re + δ * (Real.exp (-(c t).im) * -d.im)
  have himd : ∀ t, HasDerivAt (fun s => (c s).im) d.im t := by
    intro t
    have := t3a_im (t3a_line (F := id) (F' := fun _ => 1) (z := z₀) (d := d) (t := t) (hasDerivAt_id _))
    simpa [hc] using this
  have hγ : ∀ t, 0 < (c t).im → HasDerivAt γ (γ' t) t := by
    intro t ht
    exact (((hfst v hv t ht).sub (hfst u hu t ht)).sub (t3a_re (t3a_line (hΦ _ ht)))).add
      ((himd t).neg.exp.const_mul δ)
  have hmaxγ : IsLocalMax γ 0 := by
    have hc' : Tendsto c (𝓝 0) (𝓝 z₀) := by simpa [hc0] using hcc.tendsto 0
    have := hc'.eventually hmax
    filter_upwards [this] with t ht
    have h0 : γ 0 = v ![(W₁ z₀).im, 1 - (W₂ z₀).im] - u ![(W₁ z₀).im, 1 - (W₂ z₀).im] -
      (Φ z₀).re + δ * Real.exp (-z₀.im) := by simp only [γ, hX0, hc0]
    rw [h0]
    exact ht
  have hγ2 : HasDerivAt γ' (fderiv ℝ (fderiv ℝ v) (X 0) (D 0) (D 0) +
      fderiv ℝ v (X 0) ![(d * (d * W₁'' z₀)).im, -(d * (d * W₂'' z₀)).im] -
      (fderiv ℝ (fderiv ℝ u) (X 0) (D 0) (D 0) +
        fderiv ℝ u (X 0) ![(d * (d * W₁'' z₀)).im, -(d * (d * W₂'' z₀)).im]) -
      (d * (d * Φ'' z₀)).re + δ * (Real.exp (-(c 0).im) * -d.im * -d.im)) 0 := by
    have k3 : HasDerivAt (fun t : ℝ => (d * Φ' (c t)).re) (d * (d * Φ'' z₀)).re 0 := by
      have := t3a_re ((t3a_line (hΦ' _ e0)).const_mul d)
      simpa [hc] using this
    exact ((((hff v hv).clm_apply hDd).sub ((hff u hu).clm_apply hDd)).sub k3).add
      (((himd 0).neg.exp.mul_const (-d.im)).const_mul δ)
  have hfin := second_deriv_nonpos_of_isLocalMax hmaxγ (him.mono fun t ht => (hγ t ht).differentiableAt)
    (hγ2.congr_of_eventuallyEq (him.mono fun t ht => (hγ t ht).deriv))
  rw [huu, hX0, hD0, hc0] at hfin
  simp only [sub_apply]
  linarith

theorem t3a_quad {A B C r p q p' q' : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdet : A * C - B ^ 2 = r ^ 2) :
    2 * r * (p * q' - q * p') ≤ (p ^ 2 * A + 2 * p * q * B + q ^ 2 * C) +
      (p' ^ 2 * A + 2 * p' * q' * B + q' ^ 2 * C) := by
  have hpsd : ∀ x y : ℝ, 0 ≤ x ^ 2 * A + 2 * x * y * B + y ^ 2 * C := by
    intro x y
    rcases hA.eq_or_lt with h | h
    · have hB : B = 0 := by
        rw [← h] at hdet
        have : B ^ 2 ≤ 0 := by nlinarith [sq_nonneg r]
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
      rw [← h, hB]; nlinarith [mul_nonneg (sq_nonneg y) hC]
    · have : 0 ≤ A * (x ^ 2 * A + 2 * x * y * B + y ^ 2 * C) := by
        have : A * (x ^ 2 * A + 2 * x * y * B + y ^ 2 * C) =
          (x * A + y * B) ^ 2 + y ^ 2 * (A * C - B ^ 2) := by ring
        rw [this, hdet]; positivity
      exact nonneg_of_mul_nonneg_right this h
  set S := p ^ 2 * A + 2 * p * q * B + q ^ 2 * C with hS
  set S' := p' ^ 2 * A + 2 * p' * q' * B + q' ^ 2 * C with hS'
  have h1 := hpsd p q
  have h2 := hpsd p' q'
  have hlag : S * S' = (p * p' * A + (p * q' + q * p') * B + q * q' * C) ^ 2 +
      (A * C - B ^ 2) * (p * q' - q * p') ^ 2 := by simp only [hS, hS']; ring
  rw [hdet] at hlag
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by linarith))
  nlinarith [sq_nonneg (S - S'), sq_nonneg (p * p' * A + (p * q' + q * p') * B + q * q' * C)]

/-- no interior local maximum -/
theorem t3a_no_max {Ω : Set Plane} {u v : Plane → ℝ} {r a b δ : ℝ}
    {W₁ W₁' W₁'' W₂ W₂' W₂'' Φ Φ' Φ'' : ℂ → ℂ} (ho : IsOpen Ω) (hδ : 0 < δ)
    (h1 : ∀ z : ℂ, 0 < z.im → HasDerivAt W₁ (W₁' z) z)
    (h1' : ∀ z : ℂ, 0 < z.im → HasDerivAt W₁' (W₁'' z) z)
    (h2 : ∀ z : ℂ, 0 < z.im → HasDerivAt W₂ (W₂' z) z)
    (h2' : ∀ z : ℂ, 0 < z.im → HasDerivAt W₂' (W₂'' z) z)
    (hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (Φ' z) z)
    (hΦ' : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ' (Φ'' z) z)
    (hX : ∀ z : ℂ, 0 < z.im → (![(W₁ z).im, 1 - (W₂ z).im] : Plane) ∈ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω) (hvc : ConvexOn ℝ Ω v)
    (hdet : ∀ x ∈ Ω, (hessian v x).det = r ^ 2)
    (hg0 : ∀ z : ℂ, 0 < z.im → fderiv ℝ u ![(W₁ z).im, 1 - (W₂ z).im] (Pi.single 0 1) =
      r * (W₂ z).re + a)
    (hg1 : ∀ z : ℂ, 0 < z.im → fderiv ℝ u ![(W₁ z).im, 1 - (W₂ z).im] (Pi.single 1 1) =
      r * (W₁ z).re + b)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ¬ IsLocalMax (fun z : ℂ => v ![(W₁ z).im, 1 - (W₂ z).im] - u ![(W₁ z).im, 1 - (W₂ z).im] -
      (Φ z).re + δ * Real.exp (-z.im)) z₀ := by
  intro hmax
  have k1 := t3a_second ho h1 h1' h2 h2' hΦ hΦ' hX hu hv hg0 hg1 hz₀ 1 hmax
  have k2 := t3a_second ho h1 h1' h2 h2' hΦ hΦ' hX hu hv hg0 hg1 hz₀ Complex.I hmax
  have hvat := hv.contDiffAt (ho.mem_nhds (hX _ hz₀))
  have hpsd := fun h => sndFDeriv_nonneg_of_convex ho (hX _ hz₀) hvc hv h
  have p0 := hpsd ![1, 0]
  have p1 := hpsd ![0, 1]
  rw [sndFDeriv_eq_quad _ hvat] at k1 k2 p0 p1
  have hD := hdet _ (hX _ hz₀)
  rw [Matrix.det_fin_two, hessian_symm hvat] at hD
  have e1 : (![(Complex.I * (Complex.I * W₁'' z₀)).im, -(Complex.I * (Complex.I * W₂'' z₀)).im] : Plane) =
      -![(1 * (1 * W₁'' z₀)).im, -(1 * (1 * W₂'' z₀)).im] := by
    ext i; fin_cases i <;> simp
  rw [e1, map_neg] at k2
  generalize hg : (fderiv ℝ v ![(W₁ z₀).im, 1 - (W₂ z₀).im] -
    fderiv ℝ u ![(W₁ z₀).im, 1 - (W₂ z₀).im]) ![(1 * (1 * W₁'' z₀)).im, -(1 * (1 * W₂'' z₀)).im] = T at k1 k2
  generalize hessian v ![(W₁ z₀).im, 1 - (W₂ z₀).im] 0 0 = A at *
  generalize hessian v ![(W₁ z₀).im, 1 - (W₂ z₀).im] 0 1 = B at *
  generalize hessian v ![(W₁ z₀).im, 1 - (W₂ z₀).im] 1 1 = C at *
  have hA : 0 ≤ A := by simpa using p0
  have hC : 0 ≤ C := by simpa using p1
  have q1 := t3a_quad (p := (W₁' z₀).re) (q := -(W₂' z₀).re) (p' := (W₁' z₀).im)
    (q' := -(W₂' z₀).im) hA hC (by linarith : A * C - B ^ 2 = r ^ 2)
  have he : 0 < δ * Real.exp (-z₀.im) := by positivity
  simp at k1 k2
  nlinarith

theorem t3a_tri_open : IsOpen Tri := by
  refine (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem t3a_tri_bdd : Bornology.IsBounded Tri := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset fun X hX => ?_
  obtain ⟨h0, h1, h2⟩ := hX
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

theorem t3a_ne {z q : ℂ} (hz : 0 < z.im) (hq : q.im ≤ 0) : z - q ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem t3a_log1 {z q : ℂ} (c : ℂ) (hz : 0 < z.im) (hq : q.im ≤ 0) :
    HasDerivAt (fun z => c * Complex.log (z - q)) (c / (z - q)) z := by
  have hs : z - q ∈ Complex.slitPlane := Or.inr (by rw [Complex.sub_im]; intro h; linarith)
  simpa [div_eq_mul_inv] using (((hasDerivAt_id z).sub_const q).clog hs).const_mul c

theorem t3a_log2 {z q : ℂ} (c : ℂ) (hz : 0 < z.im) (hq : q.im ≤ 0) :
    HasDerivAt (fun z => c / (z - q)) (-c / (z - q) ^ 2) z := by
  have := (hasDerivAt_const z c).fun_div ((hasDerivAt_id z).sub_const q) (t3a_ne hz hq)
  simpa using this

theorem t3a_W1 {n : ℕ} (α x : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (Wf α x) ((1 / Real.pi : ℝ) * ∑ i, (α i : ℂ) / (z - (x i : ℂ))) z :=
  (HasDerivAt.fun_sum fun i _ => t3a_log1 (α i : ℂ) hz (by simp)).const_mul _

theorem t3a_W2 {n : ℕ} (α x : Fin n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun z : ℂ => ((1 / Real.pi : ℝ) : ℂ) * ∑ i, (α i : ℂ) / (z - (x i : ℂ)))
      ((1 / Real.pi : ℝ) * ∑ i, -(α i : ℂ) / (z - (x i : ℂ)) ^ 2) z :=
  (HasDerivAt.fun_sum fun i _ => t3a_log2 (α i : ℂ) hz (by simp)).const_mul _

theorem t3a_im_W {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) :
    (Wf α x z).im = 1 / Real.pi * ∑ i, α i * Complex.arg (z - (x i : ℂ)) := by
  unfold Wf
  rw [Complex.im_ofReal_mul, Complex.im_sum]
  simp only [Complex.im_ofReal_mul, Complex.log_im]

theorem t3a_arg {p x : ℝ} (h : x ≠ p) :
    Tendsto (fun z : ℂ => Complex.arg (z - (x : ℂ))) (𝓝[{z : ℂ | 0 < z.im}] (p : ℂ))
      (𝓝 (if p < x then Real.pi else 0)) := by
  split_ifs with hx
  · have h1 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := (p : ℂ) - (x : ℂ)) (by simp; linarith) (by simp)
    refine h1.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact ((continuous_id.sub continuous_const).tendsto (p : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have : 0 < z.im := hz
      simpa using this.le
  · have hlt : x < p := lt_of_le_of_ne (not_lt.mp hx) h
    have h0 : Complex.arg ((p : ℂ) - (x : ℂ)) = 0 := by
      rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (by linarith)]
    rw [← h0]
    have hc : ContinuousAt (fun z : ℂ => Complex.arg (z - (x : ℂ))) (p : ℂ) :=
      ContinuousAt.comp (f := fun z : ℂ => z - (x : ℂ)) (g := Complex.arg)
        (Complex.continuousAt_arg (Or.inl (by simp; linarith))) (by fun_prop)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem t3a_W_lim {n : ℕ} (α x : Fin n → ℝ) {p : ℝ} (h : ∀ i, x i ≠ p) :
    Tendsto (fun z : ℂ => (Wf α x z).im) (𝓝[{z : ℂ | 0 < z.im}] (p : ℂ))
      (𝓝 (∑ i with p < x i, α i)) := by
  simp_rw [t3a_im_W]
  have h1 : (∑ i with p < x i, α i) =
      1 / Real.pi * ∑ i, α i * (if p < x i then Real.pi else 0) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · field_simp
    · simp
  rw [h1]
  exact (tendsto_finsetSum _ fun i _ => (t3a_arg (h i)).const_mul (α i)).const_mul _

theorem t3a_x_anti {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) : StrictAnti x := by
  intro i j hij
  by_contra hn
  push Not at hn
  have h1 := hd.s_mono hij
  rw [hc.hs i, hc.hs j] at h1
  have h2 : ∑ l, β l * Real.log (y l - x j) ≤ ∑ l, β l * Real.log (y l - x i) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [hc.gap j l]) (by linarith)) (hd.β_pos l).le
  have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hr Real.pi_pos).le
  linarith

theorem t3a_y_mono {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) : StrictMono y := by
  intro i j hij
  by_contra hn
  push Not at hn
  have h1 := hd.t_mono hij
  rw [hc.ht i, hc.ht j] at h1
  have h2 : ∑ l, α l * Real.log (y j - x l) ≤ ∑ l, α l * Real.log (y i - x l) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [hc.gap l j]) (by linarith)) (hd.α_pos l).le
  have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hr Real.pi_pos).le
  linarith

theorem t3a_pl0 {n : ℕ} {α s : Fin n → ℝ} (hα : ∀ i, 0 < α i) : pl α s 0 = 0 := by
  unfold pl
  refine Finset.sum_eq_zero fun l _ => ?_
  have h : 0 ≤ ∑ i with i < l, α i := Finset.sum_nonneg fun i _ => (hα i).le
  rw [max_eq_right (by linarith), min_eq_left (hα l).le, mul_zero]

/-- the solution of a configuration has gradient `Pm` -/
theorem t3a_grad {n m : ℕ} {r a b c : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b)
    {u : Plane → ℝ} (hu : solves Tri (fun _ => 1) (trc c α s β t) u (r ^ 2)) {z : ℂ} (hz : 0 < z.im) :
    Xm α x β y z ∈ Tri ∧ ∀ i, fderiv ℝ u (Xm α x β y z) (Pi.single i 1) = Pm r a b α x β y z i := by
  obtain ⟨u', hu', hsub, -⟩ := solve_cfg hr hd hc c
  obtain ⟨hX, hsb⟩ := hsub z hz
  refine ⟨hX, ?_⟩
  have heq : ∀ Y ∈ Tri, u Y = u' Y := fun Y hY => by
    have := bd_stab (e := 0) t3a_tri_open t3a_tri_bdd (by positivity) hu hu' (by simp) hY
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  let L : Plane →L[ℝ] ℝ := Pm r a b α x β y z 0 • ContinuousLinearMap.proj 0 +
    Pm r a b α x β y z 1 • ContinuousLinearMap.proj 1
  have hL : ∀ Y, L Y = Pm r a b α x β y z 0 * Y 0 + Pm r a b α x β y z 1 * Y 1 := fun Y => by simp [L]
  have hlm : IsLocalMin (fun Y => u Y - L Y) (Xm α x β y z) := by
    filter_upwards [t3a_tri_open.mem_nhds hX] with Y hY
    have := hsb Y hY
    rw [Fin.sum_univ_two] at this
    rw [heq Y hY, heq _ hX, hL, hL]
    linarith
  have hdu : DifferentiableAt ℝ u (Xm α x β y z) :=
    (hu.2.2.1.contDiffAt (t3a_tri_open.mem_nhds hX)).differentiableAt (by simp)
  have h1 := hlm.fderiv_eq_zero
  rw [fderiv_fun_sub hdu L.differentiableAt, L.fderiv] at h1
  rw [sub_eq_zero.mp h1]
  intro i
  rw [hL]
  fin_cases i <;> simp

/-- boundary value of the comparison function off the atoms -/
theorem t3a_bdry {n m : ℕ} {r a b c e : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b)
    {u v ψ : Plane → ℝ} (hu : solves Tri (fun _ => 1) (trc c α s β t) u (r ^ 2))
    (hv : solves Tri (fun _ => 1) ψ v (r ^ 2)) (h0 : ψ 0 = c + e)
    (hA : ∀ l : Fin (n + 1), ψ ![∑ i with i ≤ l, α i, 0] = trc c α s β t ![∑ i with i ≤ l, α i, 0])
    (hB : ∀ l : Fin (m + 1), ψ ![0, ∑ j with j ≤ l, β j] = trc c α s β t ![0, ∑ j with j ≤ l, β j])
    {p : ℝ} (hx : ∀ i, x i ≠ p) (hy : ∀ j, y j ≠ p) :
    Tendsto (fun z : ℂ => v (Xm α x β y z) - u (Xm α x β y z) -
      e * ((Complex.arg (z - (y 0 : ℂ)) - Complex.arg (z - (x 0 : ℂ))) / Real.pi))
      (𝓝[{z : ℂ | 0 < z.im}] (p : ℂ)) (𝓝 0) := by
  have hxa := t3a_x_anti hr hd hc
  have hya := t3a_y_mono hr hd hc
  let Q : Plane := ![∑ i with p < x i, α i, 1 - ∑ j with p < y j, β j]
  have hXQ : Tendsto (Xm α x β y) (𝓝[{z : ℂ | 0 < z.im}] (p : ℂ)) (𝓝 Q) := by
    refine tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simpa [Xm, Q] using t3a_W_lim α x hx
    · simpa [Xm, Q] using (t3a_W_lim β y hy).const_sub 1
  have hev : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (p : ℂ), Xm α x β y z ∈ Tri := by
    filter_upwards [self_mem_nhdsWithin] with z hz using (t3a_grad hr hd hc hu hz).1
  have hne : (𝓝[{z : ℂ | 0 < z.im}] (p : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : closure {z : ℂ | 0 < z.im} = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [this]; simp
  have hQcl : Q ∈ closure Tri := mem_closure_of_tendsto hXQ hev
  have hlim : ∀ f : Plane → ℝ, ContinuousOn f (closure Tri) →
      Tendsto (fun z => f (Xm α x β y z)) (𝓝[{z : ℂ | 0 < z.im}] (p : ℂ)) (𝓝 (f Q)) := by
    intro f hf
    exact (hf Q hQcl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hXQ, hev.mono fun z hz => subset_closure hz⟩)
  have harg := (((t3a_arg (hy 0)).sub (t3a_arg (hx 0))).div_const Real.pi).const_mul e
  have hmain := ((hlim v hv.1).sub (hlim u hu.1)).sub harg
  suffices hz : v Q - u Q - e * (((if p < y 0 then Real.pi else 0) -
      (if p < x 0 then Real.pi else 0)) / Real.pi) = 0 by
    rw [hz] at hmain; exact hmain
  have hfr : (Q 0 = 0 ∨ Q 1 = 0) → v Q = ψ Q ∧ u Q = trc c α s β t Q := by
    intro h
    have : Q ∈ frontier Tri := by
      rw [frontier, t3a_tri_open.interior_eq]
      refine ⟨hQcl, fun hT => ?_⟩
      rcases h with h | h
      · exact absurd hT.1 (by rw [h]; exact lt_irrefl _)
      · exact absurd hT.2.1 (by rw [h]; exact lt_irrefl _)
    exact ⟨hv.2.2.2.1 this, hu.2.2.2.1 this⟩
  have hx0 : ∀ i, x i ≤ x 0 := fun i => hxa.antitone (Fin.zero_le i)
  have hy0 : ∀ j, y 0 ≤ y j := fun j => hya.monotone (Fin.zero_le j)
  have hg := hc.gap 0 0
  have allβ : p < y 0 → ∑ j with p < y j, β j = 1 := fun h => by
    rw [Finset.filter_true_of_mem fun j _ => h.trans_le (hy0 j)]; exact hd.β_sum
  have noα : x 0 < p → ∑ i with p < x i, α i = 0 := fun h => by
    rw [Finset.filter_false_of_mem fun i _ => not_lt.mpr ((hx0 i).trans h.le)]; simp
  rcases lt_or_gt_of_ne (hx 0) with h1 | h1
  · rcases lt_or_gt_of_ne (hy 0) with h2 | h2
    · -- beyond `y 0`
      let S := Finset.univ.filter fun j => y j < p
      have hSne : S.Nonempty := ⟨0, by simp [S, h2]⟩
      let l := S.max' hSne
      have hl : y l < p := by have := S.max'_mem hSne; simpa [S] using this
      have hSl : (Finset.univ.filter fun j => j ≤ l) = Finset.univ.filter fun j => ¬ p < y j := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        refine ⟨fun hj => (hya.monotone hj).trans hl.le, fun hj => S.le_max' j ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne hj (hy j)
      have hsum : 1 - ∑ j with p < y j, β j = ∑ j with j ≤ l, β j := by
        rw [hSl, ← hd.β_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => p < y j) β]
        ring
      have hQ : Q = ![0, ∑ j with j ≤ l, β j] := by simp only [Q, noα h1, hsum]
      obtain ⟨q1, q2⟩ := hfr (Or.inl (by simp [hQ]))
      rw [q1, q2, hQ, hB l, if_neg (by linarith), if_neg (by linarith)]
      simp
    · have hQ : Q = 0 := by
        simp only [Q, noα h1, allβ h2]; ext i; fin_cases i <;> simp
      obtain ⟨q1, q2⟩ := hfr (Or.inl (by simp [hQ]))
      have ht0 : trc c α s β t 0 = c := by
        simp [trc, t3a_pl0 hd.α_pos, t3a_pl0 hd.β_pos]
      rw [q1, q2, hQ, h0, ht0, if_pos h2, if_neg (by linarith), sub_zero,
        div_self Real.pi_pos.ne']
      ring
  · have h2 : p < y 0 := by linarith
    let S := Finset.univ.filter fun i => p < x i
    have hSne : S.Nonempty := ⟨0, by simp [S, h1]⟩
    let l := S.max' hSne
    have hl : p < x l := by have := S.max'_mem hSne; simpa [S] using this
    have hSl : (Finset.univ.filter fun i => i ≤ l) = Finset.univ.filter fun i => p < x i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi => hl.trans_le (hxa.antitone hi), fun hi => S.le_max' i (by simp [S, hi])⟩
    have hQ : Q = ![∑ i with i ≤ l, α i, 0] := by simp only [Q, allβ h2, hSl, sub_self]
    obtain ⟨q1, q2⟩ := hfr (Or.inr (by simp [hQ]))
    rw [q1, q2, hQ, hA l, if_pos h2, if_pos h1]
    simp

theorem t3a_max {G : ℂ → ℝ} {ℓ R : ℝ} (hc : ∀ z : ℂ, 0 < z.im → ContinuousAt G z)
    (hb : ∀ p : ℝ, ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (p : ℂ), G z < ℓ)
    (hR : ∀ z : ℂ, 0 < z.im → R < ‖z‖ → G z < ℓ) {z₁ : ℂ} (h1 : 0 < z₁.im) (hz₁ : ℓ ≤ G z₁) :
    ∃ z₀ : ℂ, 0 < z₀.im ∧ IsLocalMax G z₀ := by
  let K : Set ℂ := {z | 0 < z.im ∧ ℓ ≤ G z}
  have hKcl : IsClosed K := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hfr := mem_closure_iff_frequently.mp hz
    have him : 0 ≤ z.im := by
      by_contra hn
      push Not at hn
      refine hfr ?_
      filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hn)] with w hw hK
      exact absurd hK.1 (not_lt.mpr (le_of_lt hw))
    rcases him.eq_or_lt with h | h
    · exfalso
      have hzr : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [← h]
      have := hb z.re
      rw [← hzr, eventually_nhdsWithin_iff] at this
      exact hfr (this.mono fun w hw hK => absurd (hw hK.1) (not_lt.mpr hK.2))
    · refine ⟨h, ?_⟩
      by_contra hn
      push Not at hn
      exact hfr (((hc z h).eventually (gt_mem_nhds hn)).mono
        fun w hw hK => absurd hw (not_lt.mpr hK.2))
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra hn
    push Not at hn
    exact absurd (hR z hz.1 hn) (not_lt.mpr hz.2)
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKb
  obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn ⟨z₁, h1, hz₁⟩
    (fun z hz => (hc z hz.1).continuousWithinAt)
  refine ⟨z₀, hz₀.1, ?_⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀.1] with z hz
  by_cases h : ℓ ≤ G z
  · exact hmax ⟨hz, h⟩
  · exact (not_le.mp h).le.trans hz₀.2

theorem t3a_norm {z : ℂ} (hz : 0 < z.im) : 1 ≤ ‖z + Complex.I‖ ∧ ‖z‖ ≤ ‖z + Complex.I‖ := by
  refine ⟨?_, ?_⟩
  · have := Complex.abs_im_le_norm (z + Complex.I)
    have h : (z + Complex.I).im = z.im + 1 := by simp
    rw [h] at this
    linarith [le_abs_self (z.im + 1)]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith

theorem t3a_barrier {σ : Type} [Fintype σ] (P : σ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    Real.log ‖z + Complex.I‖ - ∑ p, Real.log (1 + |P p|) ≤
      (1 + (Fintype.card σ : ℝ)) * Real.log ‖z + Complex.I‖ - ∑ p, Real.log ‖z - (P p : ℂ)‖ ∧
    ∀ q, -Real.log ‖z - (P q : ℂ)‖ - ∑ p, Real.log (1 + |P p|) ≤
      (1 + (Fintype.card σ : ℝ)) * Real.log ‖z + Complex.I‖ - ∑ p, Real.log ‖z - (P p : ℂ)‖ := by
  classical
  obtain ⟨n1, n2⟩ := t3a_norm hz
  have hl : 0 ≤ Real.log ‖z + Complex.I‖ := Real.log_nonneg n1
  have hd : ∀ p, -Real.log (1 + |P p|) ≤ Real.log ‖z + Complex.I‖ - Real.log ‖z - (P p : ℂ)‖ := by
    intro p
    have h1 : ‖z - (P p : ℂ)‖ ≤ (1 + |P p|) * ‖z + Complex.I‖ := by
      have := norm_sub_le z (P p : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      nlinarith [abs_nonneg (P p)]
    have h2 : 0 < ‖z - (P p : ℂ)‖ := norm_pos_iff.mpr (t3a_ne hz (by simp))
    have h3 := Real.log_le_log h2 h1
    rw [Real.log_mul (by positivity) (by positivity)] at h3
    linarith
  have hexp : (1 + (Fintype.card σ : ℝ)) * Real.log ‖z + Complex.I‖ - ∑ p, Real.log ‖z - (P p : ℂ)‖ =
      Real.log ‖z + Complex.I‖ + ∑ p, (Real.log ‖z + Complex.I‖ - Real.log ‖z - (P p : ℂ)‖) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hexp]
  refine ⟨?_, fun q => ?_⟩
  · have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hd p
    rw [Finset.sum_neg_distrib] at this
    linarith
  · have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ.erase q) => hd p
    rw [Finset.sum_neg_distrib] at h1
    have h4 := Finset.add_sum_erase Finset.univ
      (fun p => Real.log ‖z + Complex.I‖ - Real.log ‖z - (P p : ℂ)‖) (Finset.mem_univ q)
    have h2 := Finset.add_sum_erase Finset.univ (fun p => Real.log (1 + |P p|)) (Finset.mem_univ q)
    have h3 : 0 ≤ Real.log (1 + |P q|) := Real.log_nonneg (by linarith [abs_nonneg (P q)])
    linarith

theorem corner_ineq {n m : ℕ} {r a b c e : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b)
    {u v ψ : Plane → ℝ} (hu : solves Tri (fun _ => 1) (trc c α s β t) u (r ^ 2))
    (hv : solves Tri (fun _ => 1) ψ v (r ^ 2)) (h0 : ψ 0 = c + e)
    (hA : ∀ l : Fin (n + 1), ψ ![∑ i with i ≤ l, α i, 0] = trc c α s β t ![∑ i with i ≤ l, α i, 0])
    (hB : ∀ l : Fin (m + 1), ψ ![0, ∑ j with j ≤ l, β j] = trc c α s β t ![0, ∑ j with j ≤ l, β j])
    {z : ℂ} (hz : 0 < z.im) :
    v (Xm α x β y z) - u (Xm α x β y z) ≤
      e * ((Complex.arg (z - (y 0 : ℂ)) - Complex.arg (z - (x 0 : ℂ))) / Real.pi) := by
  by_contra hcon
  push Not at hcon
  let P : Fin (n + 1) ⊕ Fin (m + 1) → ℝ := Sum.elim x y
  let C : ℝ := ∑ p, Real.log (1 + |P p|)
  have hC : 0 ≤ C := Finset.sum_nonneg fun p _ => Real.log_nonneg (by linarith [abs_nonneg (P p)])
  let N : ℝ := (Fintype.card (Fin (n + 1) ⊕ Fin (m + 1)) : ℝ)
  let B : ℂ → ℝ := fun z => (1 + N) * Real.log ‖z + Complex.I‖ - ∑ p, Real.log ‖z - (P p : ℂ)‖
  let H : ℂ → ℝ := fun z =>
    e * ((Complex.arg (z - (y 0 : ℂ)) - Complex.arg (z - (x 0 : ℂ))) / Real.pi)
  let g : ℂ → ℝ := fun z => v (Xm α x β y z) - u (Xm α x β y z)
  have hB1 : ∀ z : ℂ, 0 < z.im → Real.log ‖z + Complex.I‖ - C ≤ B z := fun z hz =>
    (t3a_barrier P hz).1
  have hB2 : ∀ z : ℂ, 0 < z.im → ∀ q, -Real.log ‖z - (P q : ℂ)‖ - C ≤ B z := fun z hz =>
    (t3a_barrier P hz).2
  have hB0 : ∀ z : ℂ, 0 < z.im → 0 ≤ B z + C := fun z hz => by
    linarith [hB1 z hz, Real.log_nonneg (t3a_norm hz).1]
  let τ : ℝ := g z - H z
  have hτ : 0 < τ := by simp only [τ, g, H]; linarith
  let ε : ℝ := τ / (2 * (B z + C + 1))
  have hBz := hB0 z hz
  have hε : 0 < ε := div_pos hτ (by linarith)
  have hετ : ε * (B z + C + 1) = τ / 2 := by simp only [ε]; field_simp
  let Φ : ℂ → ℂ := fun z => (-Complex.I * (e / Real.pi : ℝ)) * Complex.log (z - (y 0 : ℂ)) +
    (Complex.I * (e / Real.pi : ℝ)) * Complex.log (z - (x 0 : ℂ)) +
    ((ε * (1 + N) : ℝ) : ℂ) * Complex.log (z - -Complex.I) +
    ∑ p, ((-ε : ℝ) : ℂ) * Complex.log (z - (P p : ℂ))
  let Φ' : ℂ → ℂ := fun z => (-Complex.I * (e / Real.pi : ℝ)) / (z - (y 0 : ℂ)) +
    (Complex.I * (e / Real.pi : ℝ)) / (z - (x 0 : ℂ)) +
    ((ε * (1 + N) : ℝ) : ℂ) / (z - -Complex.I) + ∑ p, ((-ε : ℝ) : ℂ) / (z - (P p : ℂ))
  let Φ'' : ℂ → ℂ := fun z => -(-Complex.I * (e / Real.pi : ℝ)) / (z - (y 0 : ℂ)) ^ 2 +
    -(Complex.I * (e / Real.pi : ℝ)) / (z - (x 0 : ℂ)) ^ 2 +
    -((ε * (1 + N) : ℝ) : ℂ) / (z - -Complex.I) ^ 2 +
    ∑ p, -((-ε : ℝ) : ℂ) / (z - (P p : ℂ)) ^ 2
  have hΦ : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (Φ' z) z := fun z hz =>
    (((t3a_log1 _ hz (by simp)).add (t3a_log1 _ hz (by simp))).add (t3a_log1 _ hz (by simp))).add
      (HasDerivAt.fun_sum fun p _ => t3a_log1 _ hz (by simp))
  have hΦ' : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ' (Φ'' z) z := fun z hz =>
    (((t3a_log2 _ hz (by simp)).add (t3a_log2 _ hz (by simp))).add (t3a_log2 _ hz (by simp))).add
      (HasDerivAt.fun_sum fun p _ => t3a_log2 _ hz (by simp))
  have hΦre : ∀ z, (Φ z).re = H z + ε * B z := by
    intro z
    have i1 : ∀ (q : ℝ) (w : ℂ), (-Complex.I * (q : ℂ) * w).re = q * w.im := fun q w => by simp
    have i2 : ∀ (q : ℝ) (w : ℂ), (Complex.I * (q : ℂ) * w).re = -(q * w.im) := fun q w => by simp
    simp only [Φ, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul, i1, i2, Complex.log_im,
      Complex.log_re, sub_neg_eq_add, H, B]
    rw [← Finset.mul_sum]
    ring
  let G : ℂ → ℝ := fun z => v (Xm α x β y z) - u (Xm α x β y z) - (Φ z).re +
    ε * Real.exp (-z.im)
  have hG : ∀ z, G z = g z - H z - ε * B z + ε * Real.exp (-z.im) := fun z => by
    simp only [G, g, hΦre]; ring
  have hexp : ∀ z : ℂ, 0 < z.im → Real.exp (-z.im) ≤ 1 := fun z hz =>
    Real.exp_le_one_iff.mpr (by linarith)
  let ℓ : ℝ := G z
  have hℓ : ε * C + ε + τ / 2 ≤ ℓ := by
    have : ℓ = τ - ε * B z + ε * Real.exp (-z.im) := by simp only [ℓ, hG, τ]
    have h2 : 0 < ε * Real.exp (-z.im) := by positivity
    have h3 : ε * (B z + C + 1) = ε * B z + ε * C + ε := by ring
    rw [this]; linarith
  have hT := fun (z : ℂ) (hz : 0 < z.im) => t3a_grad hr hd hc hu hz
  -- bounds
  have hcomp : IsCompact (closure Tri) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure t3a_tri_bdd.closure
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hv.1.sub hu.1)
  have hgM : ∀ z : ℂ, 0 < z.im → g z ≤ M := fun z hz =>
    (le_abs_self _).trans (hM _ (subset_closure (hT z hz).1))
  have hHM : ∀ z, -H z ≤ 2 * |e| := by
    intro z
    refine (neg_le_abs _).trans ?_
    simp only [H]
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg e)
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    have a1 := Complex.abs_arg_le_pi (z - (y 0 : ℂ))
    have a2 := Complex.abs_arg_le_pi (z - (x 0 : ℂ))
    exact (abs_sub _ _).trans (by linarith)
  have hsmall : ∀ z : ℂ, 0 < z.im → (M + 2 * |e| + ε + |ℓ| + 1) / ε ≤ B z → G z < ℓ := by
    intro z hz hBig
    rw [div_le_iff₀ hε] at hBig
    rw [hG]
    have h1 := hgM z hz
    have h2 := hHM z
    have h3 := mul_le_mul_of_nonneg_left (hexp z hz) hε.le
    have h4 := neg_abs_le ℓ
    linarith
  have k1 : ∀ w : ℂ, 0 < w.im → ContinuousAt G w := by
    intro w hw
    have c1 : ContinuousAt (Xm α x β y) w := by
      refine continuousAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact Complex.continuous_im.continuousAt.comp (t3a_W1 α x hw).continuousAt
      · exact continuousAt_const.sub
          (Complex.continuous_im.continuousAt.comp (t3a_W1 β y hw).continuousAt)
    have c2 : ∀ f : Plane → ℝ, ContDiffOn ℝ ∞ f Tri → ContinuousAt (fun z => f (Xm α x β y z)) w :=
      fun f hf => ContinuousAt.comp (g := f)
        (hf.contDiffAt (t3a_tri_open.mem_nhds (hT w hw).1)).continuousAt c1
    have c3 : ContinuousAt (fun z => (Φ z).re) w :=
      Complex.continuous_re.continuousAt.comp (hΦ w hw).continuousAt
    exact (((c2 v hv.2.2.1).sub (c2 u hu.2.2.1)).sub c3).add (by fun_prop)
  have k2 : ∀ p : ℝ, ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (p : ℂ), G w < ℓ := by
    intro p
    by_cases hp : ∃ q, P q = p
    · obtain ⟨q, rfl⟩ := hp
      have h1 : Tendsto (fun z : ℂ => ‖z - (P q : ℂ)‖) (𝓝[{z : ℂ | 0 < z.im}] (P q : ℂ))
          (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : ContinuousAt (fun z : ℂ => ‖z - (P q : ℂ)‖) (P q : ℂ) := by fun_prop
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact norm_pos_iff.mpr (t3a_ne hw (by simp))
      have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
      filter_upwards [self_mem_nhdsWithin, h2.eventually (eventually_le_atBot
        (-((M + 2 * |e| + ε + |ℓ| + 1) / ε + C)))] with w hw hlog
      refine hsmall w hw ?_
      have := hB2 w hw q
      simp only [Function.comp_apply] at hlog
      linarith
    · push Not at hp
      have h1 := t3a_bdry hr hd hc hu hv h0 hA hB (p := p) (fun i => hp (Sum.inl i))
        (fun j => hp (Sum.inr j))
      filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds (half_pos hτ))] with w hw hlt
      have h2 : g w - H w < τ / 2 := hlt
      rw [hG]
      have h3 := mul_le_mul_of_nonneg_left (hexp w hw) hε.le
      have h4 := mul_nonneg hε.le (hB0 w hw)
      linarith
  have k3 : ∀ w : ℂ, 0 < w.im →
      Real.exp ((M + 2 * |e| + ε + |ℓ| + 1) / ε + C) < ‖w‖ → G w < ℓ := by
    intro w hw hRw
    refine hsmall w hw ?_
    have h1 := hB1 w hw
    have h2 : (M + 2 * |e| + ε + |ℓ| + 1) / ε + C ≤ Real.log ‖w + Complex.I‖ := by
      rw [Real.le_log_iff_exp_le (by linarith [(t3a_norm hw).1])]
      exact hRw.le.trans (t3a_norm hw).2
    linarith
  obtain ⟨z₀, hz₀, hmax⟩ := t3a_max k1 k2 k3 hz le_rfl
  exact t3a_no_max t3a_tri_open hε (fun z hz => t3a_W1 α x hz) (fun z hz => t3a_W2 α x hz)
      (fun z hz => t3a_W1 β y hz) (fun z hz => t3a_W2 β y hz) hΦ hΦ' (fun z hz => (hT z hz).1)
      hu.2.2.1 hv.2.2.1 hv.2.1 (fun X hX => by rw [hv.2.2.2.2 X hX, mul_one])
      (fun z hz => (hT z hz).2 0) (fun z hz => (hT z hz).2 1) hz₀ hmax


/-! ### T3b: stability of the corner arc -/

theorem t3b_ent_tangent {G m : ℝ} (hG : 0 ≤ G) (hm : 0 < m) :
    ent m + Real.log m * (G - m) ≤ ent G := by
  unfold ent
  rcases hG.eq_or_lt with h | h
  · rw [← h]; simp; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hm h)
    rw [Real.log_div hm.ne' h.ne'] at h1
    have h2 : G * (m / G) = m := by field_simp
    nlinarith

theorem t3b_log_mono {m g U : ℝ} (hm : 0 < m) (hg : 0 < g) (hmU : m ≤ U) (hgU : g ≤ U) :
    (m - g) ^ 2 / U ≤ (Real.log m - Real.log g) * (m - g) := by
  have hU : 0 < U := hm.trans_le hmU
  rw [div_le_iff₀ hU]
  rcases le_total g m with h | h
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hg hm)
    rw [Real.log_div hg.ne' hm.ne'] at h1
    have h2 : m * (g / m) = g := by field_simp
    have h3 : m - g ≤ m * (Real.log m - Real.log g) := by nlinarith
    have h4 : 0 ≤ Real.log m - Real.log g := sub_nonneg.mpr (Real.log_le_log hg h)
    have h5 : m - g ≤ U * (Real.log m - Real.log g) := h3.trans (by gcongr)
    nlinarith [mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr h)]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hm hg)
    rw [Real.log_div hm.ne' hg.ne'] at h1
    have h2 : g * (m / g) = m := by field_simp
    have h3 : g - m ≤ g * (Real.log g - Real.log m) := by nlinarith
    have h4 : 0 ≤ Real.log g - Real.log m := sub_nonneg.mpr (Real.log_le_log hm h)
    have h5 : g - m ≤ U * (Real.log g - Real.log m) := h3.trans (by gcongr)
    nlinarith [mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr h)]

theorem t3b_ent_strong {G g U : ℝ} (hG : 0 ≤ G) (hg : 0 < g) (hGU : G ≤ U) (hgU : g ≤ U) :
    ent g + Real.log g * (G - g) + (G - g) ^ 2 / (4 * U) ≤ ent G := by
  have hm : 0 < (G + g) / 2 := by linarith
  have h1 := t3b_ent_tangent hG hm
  have h2 := t3b_ent_tangent hm.le hg
  have h3 := t3b_log_mono hm hg (by linarith : (G + g) / 2 ≤ U) hgU
  have h4 : ((G + g) / 2 - g) ^ 2 / U = (G - g) ^ 2 / (4 * U) := by
    have : U ≠ 0 := (hg.trans_le hgU).ne'
    field_simp; ring
  rw [h4] at h3
  nlinarith

theorem t3b_ent_abs {u U : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) : |ent u| ≤ 1 + U ^ 2 := by
  refine abs_le.mpr ⟨by nlinarith [ent_ge hu, sq_nonneg U], ?_⟩
  unfold ent
  rcases hu.eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · have h1 := Real.log_le_sub_one_of_pos h
    nlinarith

section T3bGen

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem t3b_energy {k a b U : ℝ} (hk : 0 ≤ k) {α s x x₁ : ι → ℝ} {β t y y₁ : κ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hgap : ∀ i j, x i < y j)
    (hs : ∀ i, s i = k * ∑ j, β j * Real.log (y j - x i) + a)
    (ht : ∀ j, t j = k * ∑ i, α i * Real.log (y j - x i) + b)
    (h0 : ∀ i j, x₁ i ≤ y₁ j) (hU : ∀ i j, y j - x i ≤ U) (hU₁ : ∀ i j, y₁ j - x₁ i ≤ U) :
    k * ∑ i, ∑ j, α i * β j * (((y₁ j - x₁ i) - (y j - x i)) ^ 2 / (4 * U)) +
      a * ∑ i, α i * (x₁ i - x i) - b * ∑ j, β j * (y₁ j - y j) ≤
      energy k α β s t (x₁, y₁) - energy k α β s t (x, y) := by
  have h1 : ∑ i, ∑ j, α i * β j * (ent (y j - x i) +
      Real.log (y j - x i) * ((y₁ j - x₁ i) - (y j - x i)) +
      ((y₁ j - x₁ i) - (y j - x i)) ^ 2 / (4 * U)) ≤
      ∑ i, ∑ j, α i * β j * ent (y₁ j - x₁ i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (t3b_ent_strong (sub_nonneg.mpr (h0 i j))
        (sub_pos.mpr (hgap i j)) (hU₁ i j) (hU i j)) (mul_nonneg (hα i) (hβ j))
  have h2 : k * ∑ i, ∑ j, α i * β j * (Real.log (y j - x i) * ((y₁ j - x₁ i) - (y j - x i))) =
      ∑ j, β j * (y₁ j - y j) * (t j - b) - ∑ i, α i * (x₁ i - x i) * (s i - a) := by
    have e1 : ∀ j, β j * (y₁ j - y j) * (t j - b) =
        k * ∑ i, α i * β j * (Real.log (y j - x i) * (y₁ j - y j)) := fun j => by
      rw [ht j, add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ i, α i * (x₁ i - x i) * (s i - a) =
        k * ∑ j, α i * β j * (Real.log (y j - x i) * (x₁ i - x i)) := fun i => by
      rw [hs i, add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1, e2]
    have e3 : ∑ j, ∑ i, α i * β j * (Real.log (y j - x i) * (y₁ j - y j)) =
        ∑ i, ∑ j, α i * β j * (Real.log (y j - x i) * (y₁ j - y j)) := Finset.sum_comm
    rw [← Finset.mul_sum, ← Finset.mul_sum, e3, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 := mul_le_mul_of_nonneg_left h1 hk
  have h4 : k * ∑ i, ∑ j, α i * β j * (ent (y j - x i) +
      Real.log (y j - x i) * ((y₁ j - x₁ i) - (y j - x i)) +
      ((y₁ j - x₁ i) - (y j - x i)) ^ 2 / (4 * U)) =
      k * ∑ i, ∑ j, α i * β j * ent (y j - x i) +
      k * ∑ i, ∑ j, α i * β j * (Real.log (y j - x i) * ((y₁ j - x₁ i) - (y j - x i))) +
      k * ∑ i, ∑ j, α i * β j * (((y₁ j - x₁ i) - (y j - x i)) ^ 2 / (4 * U)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  have h5 : ∑ j, β j * (y₁ j - y j) * (t j - b) =
      ∑ j, β j * t j * y₁ j - ∑ j, β j * t j * y j - b * ∑ j, β j * (y₁ j - y j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h6 : ∑ i, α i * (x₁ i - x i) * (s i - a) =
      ∑ i, α i * s i * x₁ i - ∑ i, α i * s i * x i - a * ∑ i, α i * (x₁ i - x i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4, h2, h5, h6] at h3
  simp only [energy]
  linarith

theorem t3b_avg {α f : ι → ℝ} {M : ℝ} (hα : ∀ i, 0 ≤ α i) (h1 : ∑ i, α i = 1)
    (hf : ∀ i, |f i| ≤ M) : |∑ i, α i * f i| ≤ M := by
  calc |∑ i, α i * f i| ≤ ∑ i, |α i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, α i * M := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hα i)]; exact mul_le_mul_of_nonneg_left (hf i) (hα i)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

/-- gaps between atoms carrying a fixed amount of mass are bounded below -/
theorem t3b_gap {k₀ Λ B μ : ℝ} (hk₀ : 0 < k₀) (hΛ : 0 ≤ Λ) (hB : 1 ≤ B) (hμ : 0 < μ) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 2 ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (k a b : ℝ) (α s x : ι → ℝ)
      (β t y : κ → ℝ), k₀ ≤ k → (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) → ∑ i, α i = 1 → ∑ j, β j = 1 →
      (∀ i j, x i < y j) → (∀ i, s i = k * ∑ j, β j * Real.log (y j - x i) + a) →
      (∀ j, t j = k * ∑ i, α i * Real.log (y j - x i) + b) →
      (∀ i, |s i| ≤ Λ) → (∀ j, |t j| ≤ Λ) → (∀ i, |x i| ≤ B) → (∀ j, |y j| ≤ B) →
      ∑ i, α i * x i = 0 → ∑ j, β j * y j = 1 → ∀ i j, μ ≤ α i * β j → g ≤ y j - x i := by
  set c := 2 * (Λ * (3 * B)) / (k₀ * μ) with hc
  refine ⟨min (1 / 2) (Real.exp (-c)), lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, ?_⟩
  intro ι κ _ _ k a b α s x β t y hk hα hβ hα1 hβ1 hgap hs ht hsΛ htΛ hxB hyB hx0 hy1 i₀ j₀ hij
  have hk' : 0 < k := hk₀.trans_le hk
  by_contra hcon
  push Not at hcon
  have hg1 := lt_min_iff.mp hcon
  have hg := sub_pos.mpr (hgap i₀ j₀)
  -- each term is nonpositive
  have hterm : ∀ i j, α i * β j * (Real.log (y j - x i) * (1 - (y j - x i))) ≤ 0 := by
    intro i j
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hα i) (hβ j)) ?_
    have hp := sub_pos.mpr (hgap i j)
    rcases le_total (y j - x i) 1 with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le h) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg h) (by linarith)
  have hsum : k * ∑ i, ∑ j, α i * β j * (Real.log (y j - x i) * (1 - (y j - x i))) =
      ∑ j, β j * ((1 - y j) * t j) + ∑ i, α i * (x i * s i) := by
    have e1 : ∑ j, β j * ((1 - y j) * t j) =
        k * ∑ j, ∑ i, α i * β j * (Real.log (y j - x i) * (1 - y j)) := by
      have : ∑ j, β j * ((1 - y j) * b) = 0 := by
        have : ∑ j, β j * ((1 - y j) * b) = b * (∑ j, β j - ∑ j, β j * y j) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hβ1, hy1]; ring
      rw [← sub_zero (∑ j, β j * ((1 - y j) * t j)), ← this, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht j]
      have : ∑ i, α i * β j * (Real.log (y j - x i) * (1 - y j)) =
          β j * (1 - y j) * ∑ i, α i * Real.log (y j - x i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    have e2 : ∑ i, α i * (x i * s i) =
        k * ∑ i, ∑ j, α i * β j * (Real.log (y j - x i) * x i) := by
      have : ∑ i, α i * (x i * a) = 0 := by
        have : ∑ i, α i * (x i * a) = a * ∑ i, α i * x i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hx0]; ring
      rw [← sub_zero (∑ i, α i * (x i * s i)), ← this, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs i]
      have : ∑ j, α i * β j * (Real.log (y j - x i) * x i) =
          α i * x i * ∑ j, β j * Real.log (y j - x i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    have e3 : ∑ j, ∑ i, α i * β j * (Real.log (y j - x i) * (1 - y j)) =
        ∑ i, ∑ j, α i * β j * (Real.log (y j - x i) * (1 - y j)) := Finset.sum_comm
    rw [e1, e2, e3, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlow : -(Λ * (3 * B)) ≤ ∑ j, β j * ((1 - y j) * t j) + ∑ i, α i * (x i * s i) := by
    have a1 := t3b_avg (f := fun j => (1 - y j) * t j) (M := (2 * B) * Λ) hβ hβ1 fun j => by
      rw [abs_mul]
      have : |1 - y j| ≤ 2 * B := by
        have := abs_le.mp (hyB j); exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul this (htΛ j) (abs_nonneg _) (by linarith)
    have a2 := t3b_avg (f := fun i => x i * s i) (M := B * Λ) hα hα1 fun i => by
      rw [abs_mul]; exact mul_le_mul (hxB i) (hsΛ i) (abs_nonneg _) (by linarith)
    have b1 := (abs_le.mp a1).1
    have b2 := (abs_le.mp a2).1
    nlinarith
  have hone : ∑ i, ∑ j, α i * β j * (Real.log (y j - x i) * (1 - (y j - x i))) ≤
      α i₀ * β j₀ * (Real.log (y j₀ - x i₀) * (1 - (y j₀ - x i₀))) :=
    (sum_le_one (fun i => Finset.sum_nonpos fun j _ => hterm i j) i₀).trans
      (sum_le_one (fun j => hterm i₀ j) j₀)
  have hlog : Real.log (y j₀ - x i₀) < -c := by
    have := Real.log_lt_log hg hg1.2
    rwa [Real.log_exp] at this
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hkey : k * (α i₀ * β j₀ * (Real.log (y j₀ - x i₀) * (1 - (y j₀ - x i₀)))) <
      -(Λ * (3 * B)) := by
    have q1 : Real.log (y j₀ - x i₀) * (1 - (y j₀ - x i₀)) < -c / 2 := by nlinarith [hg1.1]
    have q2 : k₀ * μ ≤ k * (α i₀ * β j₀) := mul_le_mul hk hij hμ.le hk'.le
    have q3 : k₀ * μ * (c / 2) = Λ * (3 * B) := by rw [hc]; field_simp
    have q4 : 0 < k * (α i₀ * β j₀) := (by positivity : 0 < k₀ * μ).trans_le q2
    have q5 := mul_lt_mul_of_pos_left q1 q4
    have q6 := mul_le_mul_of_nonneg_right q2 (by positivity : 0 ≤ c / 2)
    nlinarith
  have := mul_le_mul_of_nonneg_left hone hk'.le
  linarith

end T3bGen

theorem t3b_sum_cut {n : ℕ} (α : Fin (n + 1) → ℝ) (d : ℝ) (f : Fin (n + 2) → ℝ) :
    ∑ i, cut α d i * f i = ∑ i, α i * f i.succ + d * (f 0 - f 1) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := n)]
  simp [cut, Fin.succ_ne_zero]
  ring

theorem t3b_arctan {a b M : ℝ} (hab : a ≤ b) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    (b - a) / (1 + M ^ 2) ≤ Real.arctan b - Real.arctan a ∧
      Real.arctan b - Real.arctan a ≤ b - a := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) h
      Real.continuous_arctan.continuousOn (fun x _ => Real.hasDerivAt_arctan x)
    have hba : 0 < b - a := sub_pos.mpr h
    rw [eq_div_iff hba.ne'] at e
    have hcM : c ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs c]
      have : |c| ≤ M := abs_le.mpr ⟨by linarith [hc.1, (abs_le.mp ha).1], by
        linarith [hc.2, (abs_le.mp hb).2]⟩
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h1 : 1 / (1 + M ^ 2) ≤ 1 / (1 + c ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (1 + c ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg c]
    rw [← e]
    constructor
    · rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right h1 hba.le
    · nlinarith

theorem t3b_arg {z : ℂ} (hz : 0 < z.im) (p : ℝ) :
    Complex.arg (z - (p : ℂ)) = Real.pi / 2 - Real.arctan ((z.re - p) / z.im) := by
  set u := (z.re - p) / z.im with hu
  have hq : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : z - (p : ℂ) = ((z.im * Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) *
      (Complex.cos ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ) +
        Complex.sin ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      rw [hu]; field_simp; ring
    · simp only [Complex.sub_im, Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      field_simp; ring
  rw [h1, Complex.arg_mul_cos_add_sin_mul_I (mul_pos hz hq)]
  have h2 := Real.arctan_lt_pi_div_two u
  have h3 := Real.neg_pi_div_two_lt_arctan u
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

theorem t3b_arg_mem {z : ℂ} (hz : 0 < z.im) (p : ℝ) :
    0 ≤ Complex.arg (z - (p : ℂ)) ∧ Complex.arg (z - (p : ℂ)) ≤ Real.pi := by
  rw [t3b_arg hz]
  have h2 := Real.arctan_lt_pi_div_two ((z.re - p) / z.im)
  have h3 := Real.neg_pi_div_two_lt_arctan ((z.re - p) / z.im)
  exact ⟨by linarith, by linarith⟩

theorem t3b_arg_mono {z : ℂ} (hz : 0 < z.im) {p q : ℝ} (h : p ≤ q) :
    Complex.arg (z - (p : ℂ)) ≤ Complex.arg (z - (q : ℂ)) := by
  rw [t3b_arg hz, t3b_arg hz]
  have : Real.arctan ((z.re - q) / z.im) ≤ Real.arctan ((z.re - p) / z.im) :=
    Real.arctan_strictMono.monotone (by gcongr)
  linarith

theorem t3b_arg_up {z : ℂ} (hz : 0 < z.im) {p q : ℝ} (h : p ≤ q) :
    Complex.arg (z - (q : ℂ)) - Complex.arg (z - (p : ℂ)) ≤ (q - p) / z.im := by
  rw [t3b_arg hz, t3b_arg hz]
  have h1 : (z.re - q) / z.im ≤ (z.re - p) / z.im := by gcongr
  have := (t3b_arctan h1 (le_max_left _ (|(z.re - p) / z.im|)) (le_max_right _ _)).2
  have e : (z.re - p) / z.im - (z.re - q) / z.im = (q - p) / z.im := by ring
  linarith

theorem t3b_arg_lip {z : ℂ} (hz : 0 < z.im) (p q : ℝ) :
    |Complex.arg (z - (q : ℂ)) - Complex.arg (z - (p : ℂ))| ≤ |q - p| / z.im := by
  rcases le_total p q with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (t3b_arg_mono hz h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact t3b_arg_up hz h
  · rw [abs_sub_comm, abs_sub_comm q p, abs_of_nonneg (sub_nonneg.mpr (t3b_arg_mono hz h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact t3b_arg_up hz h

theorem t3b_arg_low {z : ℂ} {c R B p q : ℝ} (hc : 0 < c) (hz : c ≤ z.im) (hzR : z.im ≤ R)
    (hre : |z.re| ≤ R) (hp : |p| ≤ B) (hq : |q| ≤ B) (h : p ≤ q) :
    (q - p) / (R * (1 + ((R + B) / c) ^ 2)) ≤
      Complex.arg (z - (q : ℂ)) - Complex.arg (z - (p : ℂ)) := by
  have hz0 : 0 < z.im := hc.trans_le hz
  have hR : 0 < R := hz0.trans_le hzR
  have hb : ∀ v : ℝ, |v| ≤ B → |(z.re - v) / z.im| ≤ (R + B) / c := by
    intro v hv
    rw [abs_div, abs_of_pos hz0]
    have : |z.re - v| ≤ R + B := (abs_sub _ _).trans (by linarith)
    have hRB : 0 ≤ R + B := (abs_nonneg _).trans this
    gcongr
  rw [t3b_arg hz0, t3b_arg hz0]
  have h1 : (z.re - q) / z.im ≤ (z.re - p) / z.im := by gcongr
  have h2 := (t3b_arctan h1 (hb q hq) (hb p hp)).1
  have e : (z.re - p) / z.im - (z.re - q) / z.im = (q - p) / z.im := by ring
  rw [e, div_div] at h2
  have h3 : (q - p) / (R * (1 + ((R + B) / c) ^ 2)) ≤ (q - p) / (z.im * (1 + ((R + B) / c) ^ 2)) := by
    have := sub_nonneg.mpr h
    gcongr
  linarith

theorem t3b_arg_right {z : ℂ} (hz : 0 < z.im) {p : ℝ} (h : p < z.re) :
    Complex.arg (z - (p : ℂ)) ≤ z.im / (z.re - p) := by
  have h0 : 0 < z.re - p := sub_pos.mpr h
  rw [t3b_arg hz]
  have h1 := Real.arctan_inv_of_pos (div_pos h0 hz)
  rw [← h1, inv_div]
  have := (t3b_arctan (a := 0) (div_pos hz h0).le (by simp) le_rfl).2
  simpa using this

theorem t3b_arg_left {z : ℂ} (hz : 0 < z.im) {p : ℝ} (h : z.re < p) :
    Real.pi - Complex.arg (z - (p : ℂ)) ≤ z.im / (p - z.re) := by
  have h0 : 0 < p - z.re := sub_pos.mpr h
  rw [t3b_arg hz]
  have e : (z.re - p) / z.im = -((p - z.re) / z.im) := by ring
  rw [e, Real.arctan_neg]
  have h1 := Real.arctan_inv_of_pos (div_pos h0 hz)
  rw [inv_div] at h1
  have := (t3b_arctan (a := 0) (div_pos hz h0).le (by simp) le_rfl).2
  simp only [Real.arctan_zero, sub_zero] at this
  linarith

theorem t3b_Wim {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) :
    (Wf α x z).im = 1 / Real.pi * ∑ i, α i * Complex.arg (z - (x i : ℂ)) := by
  unfold Wf
  rw [Complex.im_ofReal_mul, Complex.im_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul, Complex.log_im]

theorem t3b_Xm {n m : ℕ} {α x : Fin n → ℝ} {β y : Fin m → ℝ} {z : ℂ} {X₀ : Plane}
    (h : Xm α x β y z = X₀) :
    ∑ i, α i * Complex.arg (z - (x i : ℂ)) = Real.pi * X₀ 0 ∧
      ∑ j, β j * Complex.arg (z - (y j : ℂ)) = Real.pi * (1 - X₀ 1) := by
  have h0 : (Wf α x z).im = X₀ 0 := by rw [← h]; simp [Xm]
  have h1 : (Wf β y z).im = 1 - X₀ 1 := by rw [← h]; simp [Xm]
  rw [t3b_Wim] at h0 h1
  rw [← h0, ← h1]
  constructor <;> field_simp

/-- points over a fixed interior point stay in a compact part of the half plane -/
theorem t3b_box {ι κ : Type} [Fintype ι] [Fintype κ] {α x : ι → ℝ} {β y : κ → ℝ}
    {δ τ g B P Q A₀ A₁ : ℝ} {z : ℂ} (hz : 0 < z.im) (hδ : 0 < δ) (hτ : 0 < τ) (hg : 0 < g)
    (hB : 0 < B) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hα1 : ∑ i, α i = 1) (hβ1 : ∑ j, β j = 1)
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ j, |y j| ≤ B) (hPQ : g ≤ Q - P)
    (hP : ∑ i, α i * (if x i ≤ P then 0 else 1) ≤ δ / 2)
    (hQ : ∑ j, β j * (if Q ≤ y j then 0 else 1) ≤ δ / 2)
    (h0 : ∑ i, α i * Complex.arg (z - (x i : ℂ)) = Real.pi * A₀)
    (h1 : ∑ j, β j * Complex.arg (z - (y j : ℂ)) = Real.pi * (1 - A₁))
    (hA₀ : δ ≤ A₀) (hA₁ : δ ≤ A₁) (hA : τ ≤ 1 - A₀ - A₁) :
    δ * g / 2 ≤ z.im ∧ z.im ≤ B + 2 * B / τ + 2 * B / τ ^ 2 ∧
      |z.re| ≤ B + 2 * B / τ + 2 * B / τ ^ 2 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  constructor
  · rcases le_total ((P + Q) / 2) z.re with h | h
    · have e : ∑ i, α i * Complex.arg (z - (x i : ℂ)) ≤
          ∑ i, (α i * (2 * z.im / g) + Real.pi * (α i * (if x i ≤ P then 0 else 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hi
        · have h2 : x i < z.re := by linarith
          have h3 := t3b_arg_right hz h2
          have h4 : z.im / (z.re - x i) ≤ 2 * z.im / g := by
            rw [div_le_div_iff₀ (by linarith) hg]; nlinarith
          have := mul_le_mul_of_nonneg_left (h3.trans h4) (hα i)
          linarith
        · have h5 := mul_le_mul_of_nonneg_left (t3b_arg_mem hz (x i)).2 (hα i)
          have h6 : 0 ≤ α i * (2 * z.im / g) := mul_nonneg (hα i) (by positivity)
          linarith
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hα1, one_mul, h0] at e
      have h7 : Real.pi * δ / 2 ≤ 2 * z.im / g := by nlinarith
      rw [le_div_iff₀ hg] at h7
      nlinarith [mul_pos hδ hg]
    · have e : ∑ j, β j * (Real.pi - Complex.arg (z - (y j : ℂ))) ≤
          ∑ j, (β j * (2 * z.im / g) + Real.pi * (β j * (if Q ≤ y j then 0 else 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hi
        · have h2 : z.re < y i := by linarith
          have h3 := t3b_arg_left hz h2
          have h4 : z.im / (y i - z.re) ≤ 2 * z.im / g := by
            rw [div_le_div_iff₀ (by linarith) hg]; nlinarith
          have := mul_le_mul_of_nonneg_left (h3.trans h4) (hβ i)
          linarith
        · have h5 := mul_le_mul_of_nonneg_left
            (by linarith [(t3b_arg_mem hz (y i)).1] : Real.pi - Complex.arg (z - (y i : ℂ)) ≤ Real.pi)
            (hβ i)
          have h6 : 0 ≤ β i * (2 * z.im / g) := mul_nonneg (hβ i) (by positivity)
          linarith
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hβ1, one_mul] at e
      simp_rw [mul_sub] at e
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hβ1, h1] at e
      have h7 : Real.pi * δ / 2 ≤ 2 * z.im / g := by nlinarith
      rw [le_div_iff₀ hg] at h7
      nlinarith [mul_pos hδ hg]
  · have hD : Real.pi * τ ≤ Complex.arg (z - (B : ℂ)) - Complex.arg (z - ((-B : ℝ) : ℂ)) := by
      have a1 : Real.pi * (1 - A₁) ≤ Complex.arg (z - (B : ℂ)) := by
        rw [← h1]
        calc ∑ j, β j * Complex.arg (z - (y j : ℂ)) ≤ ∑ j, β j * Complex.arg (z - (B : ℂ)) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (t3b_arg_mono hz (abs_le.mp (hy j)).2) (hβ j)
          _ = _ := by rw [← Finset.sum_mul, hβ1, one_mul]
      have a2 : Complex.arg (z - ((-B : ℝ) : ℂ)) ≤ Real.pi * A₀ := by
        rw [← h0]
        calc Complex.arg (z - ((-B : ℝ) : ℂ)) = ∑ i, α i * Complex.arg (z - ((-B : ℝ) : ℂ)) := by
              rw [← Finset.sum_mul, hα1, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (t3b_arg_mono hz (abs_le.mp (hx j)).1) (hα j)
      nlinarith
    have him : z.im ≤ 2 * B / τ := by
      have h2 := hD.trans (t3b_arg_up hz (by linarith : -B ≤ B))
      rw [le_div_iff₀ hz] at h2
      rw [le_div_iff₀ hτ]
      nlinarith [mul_pos hτ hz]
    have hp1 : 0 < 2 * B / τ := by positivity
    have hp2 : 0 < 2 * B / τ ^ 2 := by positivity
    have hq : 2 * B / τ ^ 2 * τ = 2 * B / τ := by field_simp
    refine ⟨by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
    · by_contra hcon
      push Not at hcon
      have h3 := t3b_arg_left (p := -B) hz (by linarith)
      have h4 := (t3b_arg_mem hz B).2
      have h5 : z.im / (-B - z.re) ≤ τ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    · by_contra hcon
      push Not at hcon
      have h3 := t3b_arg_right (p := B) hz (by linarith)
      have h4 := (t3b_arg_mem hz (-B)).1
      have h5 : z.im / (z.re - B) ≤ τ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith

theorem t3b_pos {ι κ : Type} [Fintype ι] [Fintype κ] {α x : ι → ℝ} {β y : κ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hα1 : ∑ i, α i = 1) (hβ1 : ∑ j, β j = 1)
    (h : ∀ i j, x i ≤ y j) (h2 : ∑ i, α i * x i = 0) (h3 : ∑ j, β j * y j = 1) :
    (∀ i, x i ≤ 1 ∧ -1 ≤ α i * x i) ∧ ∀ j, 0 ≤ y j ∧ β j * y j ≤ 1 := by
  classical
  have hx1 : ∀ i, x i ≤ 1 := by
    intro i
    calc x i = ∑ j, β j * x i := by rw [← Finset.sum_mul, hβ1, one_mul]
      _ ≤ ∑ j, β j * y j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h i j) (hβ j)
      _ = 1 := h3
  have hy0 : ∀ j, 0 ≤ y j := by
    intro j
    calc 0 = ∑ i, α i * x i := h2.symm
      _ ≤ ∑ i, α i * y j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h i j) (hα i)
      _ = y j := by rw [← Finset.sum_mul, hα1, one_mul]
  refine ⟨fun i => ⟨hx1 i, ?_⟩, fun j => ⟨hy0 j, ?_⟩⟩
  · have h4 : ∑ l ∈ Finset.univ.erase i, α l * x l ≤ ∑ l ∈ Finset.univ.erase i, α l :=
      Finset.sum_le_sum fun l _ => by nlinarith [hα l, hx1 l]
    have h5 := Finset.add_sum_erase Finset.univ (fun l => α l * x l) (Finset.mem_univ i)
    have h6 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    linarith [hα i]
  · have h4 : β j * y j ≤ ∑ l, β l * y l :=
      Finset.single_le_sum (f := fun l => β l * y l)
        (fun l _ => mul_nonneg (hβ l) (hy0 l)) (Finset.mem_univ j)
    linarith

theorem t3b_xlt {κ : Type} [Fintype κ] {k a p q : ℝ} {β y : κ → ℝ} (hk : 0 ≤ k)
    (hβ : ∀ j, 0 ≤ β j) (hq : ∀ j, q < y j)
    (h : k * ∑ j, β j * Real.log (y j - p) + a < k * ∑ j, β j * Real.log (y j - q) + a) :
    q < p := by
  by_contra hcon
  push Not at hcon
  have : ∑ j, β j * Real.log (y j - q) ≤ ∑ j, β j * Real.log (y j - p) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (sub_pos.mpr (hq j)) (by linarith)) (hβ j)
  have := mul_le_mul_of_nonneg_left this hk
  linarith

theorem t3b_ylt {ι : Type} [Fintype ι] {k b p q : ℝ} {α x : ι → ℝ} (hk : 0 ≤ k)
    (hα : ∀ i, 0 ≤ α i) (hq : ∀ i, x i < q)
    (h : k * ∑ i, α i * Real.log (p - x i) + b < k * ∑ i, α i * Real.log (q - x i) + b) :
    p < q := by
  by_contra hcon
  push Not at hcon
  have : ∑ i, α i * Real.log (q - x i) ≤ ∑ i, α i * Real.log (p - x i) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (sub_pos.mpr (hq j)) (by linarith)) (hα j)
  have := mul_le_mul_of_nonneg_left this hk
  linarith

/-- uniform bounds in the normalised gauge -/
theorem t3b_norm {k₀ Λ μ δ τ : ℝ} (hk₀ : 0 < k₀) (hΛ : 0 ≤ Λ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ B g c R : ℝ, 1 ≤ B ∧ 0 < g ∧ 0 < c ∧ 0 < R ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (k a b : ℝ) (α s x : ι → ℝ) (β t y : κ → ℝ),
      k₀ ≤ k → (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) → ∑ i, α i = 1 → ∑ j, β j = 1 →
      (∀ i j, x i < y j) → (∀ i, s i = k * ∑ j, β j * Real.log (y j - x i) + a) →
      (∀ j, t j = k * ∑ i, α i * Real.log (y j - x i) + b) →
      (∀ i, |s i| ≤ Λ) → (∀ j, |t j| ≤ Λ) →
      (∀ i, ∃ i', μ ≤ α i' ∧ x i' ≤ x i) → (∀ j, ∃ j', μ ≤ β j' ∧ y j ≤ y j') →
      ∑ i, α i * x i = 0 → ∑ j, β j * y j = 1 →
      (∀ i, |x i| ≤ B) ∧ (∀ j, |y j| ≤ B) ∧
      (∀ i j, μ ≤ α i → μ ≤ β j → g ≤ y j - x i) ∧
      ∀ i j, μ ≤ α i → μ ≤ β j → ∑ l, α l * (if x l ≤ x i then 0 else 1) ≤ δ / 2 →
        ∑ l, β l * (if y j ≤ y l then 0 else 1) ≤ δ / 2 → ∀ (z : ℂ) (A₀ A₁ : ℝ), 0 < z.im →
        ∑ i, α i * Complex.arg (z - (x i : ℂ)) = Real.pi * A₀ →
        ∑ j, β j * Complex.arg (z - (y j : ℂ)) = Real.pi * (1 - A₁) →
        δ ≤ A₀ → δ ≤ A₁ → τ ≤ 1 - A₀ - A₁ → c ≤ z.im ∧ z.im ≤ R ∧ |z.re| ≤ R := by
  have hB : (1 : ℝ) ≤ 1 / μ := by rw [le_div_iff₀ hμ]; linarith
  have hB0 : 0 < 1 / μ := by positivity
  obtain ⟨g, hg, -, H⟩ := t3b_gap hk₀ hΛ hB (mul_pos hμ hμ)
  refine ⟨1 / μ, g, δ * g / 2, 1 / μ + 2 * (1 / μ) / τ + 2 * (1 / μ) / τ ^ 2, hB, hg,
    by positivity, by positivity, ?_⟩
  intro ι κ _ _ k a b α s x β t y hk hα hβ hα1 hβ1 hgap hs ht hsΛ htΛ hxl hyl h0 h1
  obtain ⟨p1, p2⟩ := t3b_pos hα hβ hα1 hβ1 (fun i j => (hgap i j).le) h0 h1
  have hx : ∀ i, |x i| ≤ 1 / μ := by
    intro i
    obtain ⟨i', hi', hl⟩ := hxl i
    refine abs_le.mpr ⟨?_, (p1 i).1.trans hB⟩
    have : -(1 / μ) ≤ x i' := by
      rw [neg_le, le_div_iff₀ hμ]
      rcases le_total 0 (x i') with h | h
      · nlinarith
      · nlinarith [(p1 i').2]
    linarith
  have hy : ∀ j, |y j| ≤ 1 / μ := by
    intro j
    obtain ⟨j', hj', hl⟩ := hyl j
    refine abs_le.mpr ⟨by linarith [(p2 j).1], hl.trans ?_⟩
    rw [le_div_iff₀ hμ]
    nlinarith [(p2 j').1, (p2 j').2]
  have hgg : ∀ i j, μ ≤ α i → μ ≤ β j → g ≤ y j - x i := fun i j hi hj =>
    H k a b α s x β t y hk hα hβ hα1 hβ1 hgap hs ht hsΛ htΛ hx hy h0 h1 i j
      (mul_le_mul hi hj hμ.le (hα i))
  refine ⟨hx, hy, hgg, ?_⟩
  intro i j hi hj hP hQ z A₀ A₁ hz e0 e1 hA₀ hA₁ hA
  exact t3b_box hz hδ hτ hg hB0 hα hβ hα1 hβ1 hx hy (hgg i j hi hj) hP hQ e0 e1 hA₀ hA₁ hA

theorem t3b_low {n : ℕ} {α : Fin (n + 1) → ℝ} (h : ∀ i, 0 < α i) :
    ∃ μ, 0 < μ ∧ μ ≤ 1 ∧ ∀ i, μ ≤ α i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  exact ⟨min 1 (α i), lt_min one_pos (h i), min_le_left _ _,
    fun j => (min_le_right _ _).trans (hi j (Finset.mem_univ j))⟩

theorem t3b_up {n : ℕ} (s : Fin n → ℝ) : ∃ M, 0 ≤ M ∧ ∀ i, |s i| ≤ M :=
  ⟨∑ i, |s i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i =>
    Finset.single_le_sum (f := fun i => |s i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩

theorem t3b_gauge {n m : ℕ} {r a b l u : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hα : ∑ i, α i = 1) (hβ : ∑ j, β j = 1) (hl : 0 < l) (h : Cfg r α s x β t y a b) :
    Cfg r α s (fun i => l * x i + u) β t (fun j => l * y j + u) (a - r / Real.pi * Real.log l)
      (b - r / Real.pi * Real.log l) := by
  have hlog : ∀ i j, Real.log (l * y j + u - (l * x i + u)) =
      Real.log l + Real.log (y j - x i) := by
    intro i j
    rw [← Real.log_mul hl.ne' (sub_pos.mpr (h.gap i j)).ne']
    congr 1; ring
  refine ⟨fun i j => by nlinarith [h.gap i j], fun i => ?_, fun j => ?_⟩
  · simp_rw [hlog, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hβ]
    rw [h.hs i]; ring
  · simp_rw [hlog, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hα]
    rw [h.ht j]; ring

theorem t3b_gauge_ex {n m : ℕ} {α x : Fin (n + 1) → ℝ} {β y : Fin (m + 1) → ℝ}
    (hα0 : ∀ i, 0 < α i) (hβ0 : ∀ j, 0 < β j)
    (hα : ∑ i, α i = 1) (hβ : ∑ j, β j = 1) (h : ∀ i j, x i < y j) :
    ∃ l u : ℝ, 0 < l ∧ ∑ i, α i * (l * x i + u) = 0 ∧ ∑ j, β j * (l * y j + u) = 1 := by
  have h1 : ∀ j, ∑ i, α i * x i < y j := by
    intro j
    calc ∑ i, α i * x i < ∑ i, α i * y j :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            mul_lt_mul_of_pos_left (h i j) (hα0 i)
      _ = y j := by rw [← Finset.sum_mul, hα, one_mul]
  have h2 : ∑ i, α i * x i < ∑ j, β j * y j := by
    calc ∑ i, α i * x i = ∑ j, β j * ∑ i, α i * x i := by rw [← Finset.sum_mul, hβ, one_mul]
      _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
            mul_lt_mul_of_pos_left (h1 j) (hβ0 j)
  have h3 := sub_pos.mpr h2
  set X := ∑ i, α i * x i with hX
  set Y := ∑ j, β j * y j with hY
  refine ⟨1 / (Y - X), -(X / (Y - X)), by positivity, ?_, ?_⟩
  · have : ∀ i, α i * (1 / (Y - X) * x i + -(X / (Y - X))) =
        1 / (Y - X) * (α i * x i) - α i * (X / (Y - X)) := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hα, ← hX]
    ring
  · have : ∀ i, β i * (1 / (Y - X) * y i + -(X / (Y - X))) =
        1 / (Y - X) * (β i * y i) - β i * (X / (Y - X)) := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hβ, ← hY]
    field_simp

theorem t3b_arg_aff {l : ℝ} (hl : 0 < l) (u p : ℝ) (z : ℂ) :
    Complex.arg (((l : ℂ) * z + (u : ℂ)) - ((l * p + u : ℝ) : ℂ)) = Complex.arg (z - (p : ℂ)) := by
  have : ((l : ℂ) * z + (u : ℂ)) - ((l * p + u : ℝ) : ℂ) = (l : ℂ) * (z - (p : ℂ)) := by
    push_cast; ring
  rw [this, Complex.arg_real_mul _ hl]

theorem t3b_base_bounds {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {ra rb : ℝ}
    (hd : Dat α s β t) (hra : 0 < ra) (hrb : ra ≤ rb) {X₀ : Plane} (hX₀ : X₀ ∈ Tri) :
    ∃ R g : ℝ, 0 < R ∧ 0 < g ∧ ∀ r ∈ Icc ra rb, ∀ x y a b, Cfg r α s x β t y a b →
      Xm α x β y Complex.I = X₀ →
      (∀ i, |x i| ≤ R) ∧ (∀ j, |y j| ≤ R) ∧ g ≤ y 0 - x 0 := by
  obtain ⟨hX1, hX2, hX3⟩ := hX₀
  obtain ⟨μ₁, m1, m2, m3⟩ := t3b_low hd.α_pos
  obtain ⟨μ₂, m4, m5, m6⟩ := t3b_low hd.β_pos
  obtain ⟨Λ₁, l1, l2⟩ := t3b_up s
  obtain ⟨Λ₂, l3, l4⟩ := t3b_up t
  have hpi := Real.pi_pos
  obtain ⟨B, g, c, R, hB, hg, hc, hR, H⟩ := t3b_norm (k₀ := ra / Real.pi) (Λ := Λ₁ + Λ₂)
    (μ := min μ₁ μ₂) (δ := min (X₀ 0) (X₀ 1)) (τ := 1 - X₀ 0 - X₀ 1) (by positivity) (by positivity)
    (lt_min m1 m4) ((min_le_left _ _).trans m2) (lt_min hX1 hX2) (by linarith)
  refine ⟨(B + R) / c, g / R, by positivity, by positivity, ?_⟩
  intro r hr x y a b hcfg hz
  have hr0 : 0 < r := hra.trans_le hr.1
  have hk : ra / Real.pi ≤ r / Real.pi := by gcongr; exact hr.1
  have hk0 : 0 < r / Real.pi := by positivity
  obtain ⟨l, u, hl, e1, e2⟩ := t3b_gauge_ex hd.α_pos hd.β_pos hd.α_sum hd.β_sum hcfg.gap
  have hc' := t3b_gauge (u := u) hd.α_sum hd.β_sum hl hcfg
  have hα : ∀ i, 0 ≤ α i := fun i => (hd.α_pos i).le
  have hβ : ∀ i, 0 ≤ β i := fun i => (hd.β_pos i).le
  have hμα : ∀ i, min μ₁ μ₂ ≤ α i := fun i => (min_le_left _ _).trans (m3 i)
  have hμβ : ∀ i, min μ₁ μ₂ ≤ β i := fun i => (min_le_right _ _).trans (m6 i)
  obtain ⟨hx, hy, hgap, hbox⟩ := H (r / Real.pi) _ _ α s _ β t _ hk hα hβ hd.α_sum hd.β_sum
    hc'.gap hc'.hs hc'.ht (fun i => (l2 i).trans (by linarith)) (fun i => (l4 i).trans (by linarith))
    (fun i => ⟨i, hμα i, le_rfl⟩) (fun i => ⟨i, hμβ i, le_rfl⟩) e1 e2
  obtain ⟨z1, z2⟩ := t3b_Xm hz
  have hx0 : ∀ i, x i ≤ x 0 := by
    intro i
    rcases eq_or_ne i 0 with h | h
    · rw [h]
    · have := hd.s_mono (Fin.pos_iff_ne_zero.mpr h)
      rw [hcfg.hs 0, hcfg.hs i] at this
      exact (t3b_xlt hk0.le hβ (hcfg.gap i) this).le
  have hy0 : ∀ i, y 0 ≤ y i := by
    intro i
    rcases eq_or_ne i 0 with h | h
    · rw [h]
    · have := hd.t_mono (Fin.pos_iff_ne_zero.mpr h)
      rw [hcfg.ht 0, hcfg.ht i] at this
      exact (t3b_ylt hk0.le hα (fun l => hcfg.gap l i) this).le
  have hδ0 : 0 ≤ min (X₀ 0) (X₀ 1) / 2 := by have := lt_min hX1 hX2; linarith
  have hb := hbox 0 0 (hμα 0) (hμβ 0)
    (by
      refine le_trans (le_of_eq ?_) hδ0
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_pos (by nlinarith [hx0 i]), mul_zero])
    (by
      refine le_trans (le_of_eq ?_) hδ0
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_pos (by nlinarith [hy0 i]), mul_zero])
    ((l : ℂ) * Complex.I + (u : ℂ)) (X₀ 0) (X₀ 1) (by simpa using hl)
    (by simp_rw [t3b_arg_aff hl]; exact z1) (by simp_rw [t3b_arg_aff hl]; exact z2)
    (min_le_left _ _) (min_le_right _ _) le_rfl
  have him : ((l : ℂ) * Complex.I + (u : ℂ)).im = l := by simp
  have hre : ((l : ℂ) * Complex.I + (u : ℂ)).re = u := by simp
  rw [him, hre] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  have key : ∀ p : ℝ, |l * p + u| ≤ B → |p| ≤ (B + R) / c := by
    intro p hp
    rw [le_div_iff₀ hc]
    have h1 : |l * p| ≤ B + R := by
      have : l * p = (l * p + u) - u := by ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add hp b3)
    rw [abs_mul, abs_of_pos hl] at h1
    nlinarith [abs_nonneg p]
  refine ⟨fun i => key _ (hx i), fun j => key _ (hy j), ?_⟩
  have h5 : g ≤ l * y 0 + u - (l * x 0 + u) := hgap 0 0 (hμα 0) (hμβ 0)
  rw [div_le_iff₀ hR]
  nlinarith [hcfg.gap 0 0]

theorem t3b_log_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Real.log u - Real.log v ≤ (u - v) / v := by
  rw [← Real.log_div hu.ne' hv.ne', sub_div, div_self hv.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hu hv)

theorem t3b_log_abs {u g U : ℝ} (hg : 0 < g) (h1 : g ≤ u) (h2 : u ≤ U) :
    |Real.log u| ≤ U + 1 / g := by
  have hu := hg.trans_le h1
  have a1 := Real.log_le_sub_one_of_pos hu
  have a2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at a2
  have a3 : u⁻¹ ≤ 1 / g := by rw [← one_div]; exact one_div_le_one_div_of_le hg h1
  have a4 : 0 < 1 / g := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem t3b_log_lip {u v g : ℝ} (hg : 0 < g) (hu : g ≤ u) (hv : g ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / g := by
  have hu0 := hg.trans_le hu
  have hv0 := hg.trans_le hv
  have h1 := t3b_log_sub hu0 hv0
  have h2 := t3b_log_sub hv0 hu0
  have h3 : (u - v) / v ≤ |u - v| / g :=
    (div_le_div_of_nonneg_right (le_abs_self _) hv0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hg hv)
  have h4 : (v - u) / u ≤ |u - v| / g := by
    rw [abs_sub_comm]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hu0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hg hu)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem t3b_lb {κ : Type} [Fintype κ] {β u : κ → ℝ} {N U μ : ℝ} (hN : 0 ≤ N) (hU : 1 ≤ U)
    (hμ : 0 < μ) (hβ : ∀ j, μ ≤ β j) (h1 : ∑ j, β j = 1) (hu : ∀ j, 0 < u j) (huU : ∀ j, u j ≤ U)
    (h : -N ≤ ∑ j, β j * Real.log (u j)) (j : κ) : Real.exp (-((N + U) / μ)) ≤ u j := by
  classical
  have hUl : Real.log U ≤ U := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hle : Real.exp (-((N + U) / μ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_nonpos]; positivity)
  rcases le_total 1 (u j) with h2 | h2
  · linarith
  · rw [← Real.le_log_iff_exp_le (hu j)]
    have h3 := Real.log_nonpos (hu j).le h2
    have h4 : ∑ l ∈ Finset.univ.erase j, β l * Real.log (u l) ≤ ∑ l ∈ Finset.univ.erase j, β l * U :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        ((Real.log_le_log (hu l) (huU l)).trans hUl) (hμ.le.trans (hβ l))
    have h5 := Finset.add_sum_erase Finset.univ (fun l => β l * Real.log (u l)) (Finset.mem_univ j)
    have h6 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
    rw [← Finset.sum_mul] at h4
    have h7 : -(N + U) ≤ μ * Real.log (u j) := by
      have := hβ j
      nlinarith
    rw [neg_le, le_div_iff₀ hμ]; linarith

/-- the position solving the perturbed equation is close to the one solving the base equation -/
theorem t3b_new {κ : Type} [Fintype κ] {β y Y : κ → ℝ} {p P ξ w q D g G U : ℝ}
    (hg : 0 < g) (hG : 0 < G) (hU : 0 < U) (hD : 0 ≤ D) (hβ : ∀ j, 0 ≤ β j) (h1 : ∑ j, β j = 1)
    (hY : ∀ j, |Y j - y j| ≤ D) (hP : |P - p| ≤ D) (g1 : ∀ j, g ≤ y j - p) (g2 : ∀ j, g ≤ Y j - P)
    (g3 : ∀ j, G ≤ y j - ξ) (g4 : ∀ j, G ≤ Y j - w) (u3 : ∀ j, y j - ξ ≤ U) (u4 : ∀ j, Y j - w ≤ U)
    (hq : q ≤ 0)
    (e : ∑ j, β j * Real.log (Y j - w) - ∑ j, β j * Real.log (Y j - P) + q =
      ∑ j, β j * Real.log (y j - ξ) - ∑ j, β j * Real.log (y j - p)) :
    w - ξ ≤ U * (D / G + 2 * D / g) ∧ ξ - w ≤ U * (D / G + 2 * D / g - q) := by
  have hz : |∑ j, β j * Real.log (Y j - P) - ∑ j, β j * Real.log (y j - p)| ≤ 2 * D / g := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine t3b_avg hβ h1 fun j => (t3b_log_lip hg (g2 j) (g1 j)).trans ?_
    have : |Y j - P - (y j - p)| ≤ 2 * D := by
      have : Y j - P - (y j - p) = (Y j - y j) - (P - p) := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith [hY j])
    gcongr
  obtain ⟨z1, z2⟩ := abs_le.mp hz
  have hDG : 0 ≤ D / G := by positivity
  have hDg : 0 ≤ 2 * D / g := by positivity
  constructor
  · rcases le_total w ξ with h | h
    · have : 0 ≤ U * (D / G + 2 * D / g) := by positivity
      linarith
    · have hA : ∑ j, β j * Real.log (Y j - w) - ∑ j, β j * Real.log (y j - ξ) ≤
          D / G - (w - ξ) / U := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        calc _ ≤ ∑ j, β j * (D / G - (w - ξ) / U) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hβ j)
              have hv := hG.trans_le (g3 j)
              refine (t3b_log_sub (hG.trans_le (g4 j)) hv).trans ?_
              have e1 : (Y j - w - (y j - ξ)) / (y j - ξ) =
                (Y j - y j) / (y j - ξ) - (w - ξ) / (y j - ξ) := by ring
              have e2 : (Y j - y j) / (y j - ξ) ≤ D / G :=
                (div_le_div_of_nonneg_right ((le_abs_self _).trans (hY j)) hv.le).trans
                  (div_le_div_of_nonneg_left hD hG (g3 j))
              have e3 : (w - ξ) / U ≤ (w - ξ) / (y j - ξ) :=
                div_le_div_of_nonneg_left (by linarith) hv (u3 j)
              linarith
          _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
      have : (w - ξ) / U ≤ D / G + 2 * D / g := by linarith
      rwa [div_le_iff₀' hU] at this
  · rcases le_total ξ w with h | h
    · have : 0 ≤ U * (D / G + 2 * D / g - q) := mul_nonneg hU.le (by linarith)
      linarith
    · have hA : ∑ j, β j * Real.log (y j - ξ) - ∑ j, β j * Real.log (Y j - w) ≤
          D / G - (ξ - w) / U := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        calc _ ≤ ∑ j, β j * (D / G - (ξ - w) / U) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hβ j)
              have hv := hG.trans_le (g4 j)
              refine (t3b_log_sub (hG.trans_le (g3 j)) hv).trans ?_
              have e1 : (y j - ξ - (Y j - w)) / (Y j - w) =
                (y j - Y j) / (Y j - w) - (ξ - w) / (Y j - w) := by ring
              have e2 : (y j - Y j) / (Y j - w) ≤ D / G :=
                (div_le_div_of_nonneg_right ((neg_le_abs _).trans' (by linarith) |>.trans (hY j))
                  hv.le).trans (div_le_div_of_nonneg_left hD hG (g4 j))
              have e3 : (ξ - w) / U ≤ (ξ - w) / (Y j - w) :=
                div_le_div_of_nonneg_left (by linarith) hv (u4 j)
              linarith
          _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
      have : (ξ - w) / U ≤ D / G + 2 * D / g - q := by linarith
      rwa [div_le_iff₀' hU] at this

set_option maxHeartbeats 1000000 in
/-- quantitative inverse: nearly equal angle averages force nearly equal angles -/
theorem t3b_inv {c R B g : ℝ} (hc : 0 < c) (hR : 0 < R) (hB : 0 < B) (hg : 0 < g) :
    ∃ C, 0 < C ∧ ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (α x : ι → ℝ) (β y : κ → ℝ) (P Q ε : ℝ)
      (z z' : ℂ), (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) → ∑ i, α i = 1 → ∑ j, β j = 1 →
      (∀ i, x i ≤ P) → (∀ j, Q ≤ y j) → (∀ i, |x i| ≤ B) → (∀ j, |y j| ≤ B) → |P| ≤ B → |Q| ≤ B →
      g ≤ Q - P → 0 ≤ ε → c ≤ z.im → z.im ≤ R → |z.re| ≤ R → c ≤ z'.im → z'.im ≤ R → |z'.re| ≤ R →
      |∑ i, α i * Complex.arg (z' - (x i : ℂ)) - ∑ i, α i * Complex.arg (z - (x i : ℂ))| ≤ ε →
      |∑ j, β j * Complex.arg (z' - (y j : ℂ)) - ∑ j, β j * Complex.arg (z - (y j : ℂ))| ≤ ε →
      ∀ q : ℝ, |q| ≤ B →
        |Complex.arg (z' - (q : ℂ)) - Complex.arg (z - (q : ℂ))| ≤ C * ε := by
  set K := 1 / (R * (1 + ((R + (B + 1)) / c) ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  have hpi := Real.pi_pos
  refine ⟨Real.pi / K + (1 / K + 2 * B * (2 / (K * g))) / c, by positivity, ?_⟩
  intro ι κ _ _ α x β y P Q ε z z' hα hβ hα1 hβ1 hxP hyQ hxB hyB hPB hQB hPQ hε z1 z2 z3 z4 z5 z6 h0 h1
  wlog hzz : z.im ≤ z'.im generalizing z z'
  · intro q hq
    rw [abs_sub_comm]
    exact this z' z z4 z5 z6 z1 z2 z3 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      (le_of_not_ge hzz) q hq
  intro q hq
  have hz : 0 < z.im := hc.trans_le z1
  have hz' : 0 < z'.im := hc.trans_le z4
  have hE1 : 0 ≤ (1 / K + 2 * B * (2 / (K * g))) / c := by positivity
  rcases le_or_gt K ε with hs | hs
  · have a1 := t3b_arg_mem hz q
    have a2 := t3b_arg_mem hz' q
    have a3 : |Complex.arg (z' - (q : ℂ)) - Complex.arg (z - (q : ℂ))| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have a4 : Real.pi ≤ Real.pi / K * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK0]; nlinarith
    nlinarith [mul_nonneg hE1 hε]
  set l := z'.im / z.im with hl
  have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ hz]; linarith
  set u := z'.re - l * z.re with hu
  have hzz' : z' = (l : ℂ) * z + (u : ℂ) := by
    apply Complex.ext
    · simp [hu]
    · simp [hl]; field_simp
  have harg : ∀ p : ℝ, Complex.arg (z - (p : ℂ)) = Complex.arg (z' - ((l * p + u : ℝ) : ℂ)) := by
    intro p
    rw [hzz', t3b_arg_aff (by linarith)]
  have hlowK : ∀ p p' : ℝ, |p| ≤ B + 1 → |p'| ≤ B + 1 → p ≤ p' →
      (p' - p) * K ≤ Complex.arg (z' - (p' : ℂ)) - Complex.arg (z' - (p : ℂ)) := by
    intro p p' hp hp' hpp
    have := t3b_arg_low hc z4 z5 z6 hp hp' hpp
    rw [div_eq_mul_one_div] at this
    exact this
  -- upper bound of the shift at `Q`
  have hDQ : l * Q + u - Q ≤ ε / K := by
    by_contra hcon
    push Not at hcon
    have hεK : 0 ≤ ε / K := by positivity
    have hεK1 : ε / K < 1 := by rwa [div_lt_one hK0]
    obtain ⟨T, t1, t2⟩ := exists_between (lt_min hcon hεK1)
    obtain ⟨t2, t3⟩ := lt_min_iff.mp t2
    have : T * K ≤ ∑ j, β j * (Complex.arg (z - (y j : ℂ)) - Complex.arg (z' - (y j : ℂ))) := by
      calc T * K = ∑ j, β j * (T * K) := by rw [← Finset.sum_mul, hβ1, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hβ j)
          rw [harg (y j)]
          obtain ⟨b1, b2⟩ := abs_le.mp (hyB j)
          have h2 := hlowK (y j) (y j + T) (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
          have h3 : y j + T ≤ l * y j + u := by nlinarith [hyQ j]
          have h4 := t3b_arg_mono hz' h3
          have h5 : (y j + T - y j) * K = T * K := by ring
          linarith
    simp_rw [mul_sub] at this
    rw [Finset.sum_sub_distrib] at this
    have h6 := (abs_le.mp h1).1
    rw [div_lt_iff₀ hK0] at t1
    linarith
  have hDP : -(ε / K) ≤ l * P + u - P := by
    by_contra hcon
    push Not at hcon
    have hεK : 0 ≤ ε / K := by positivity
    have hεK1 : ε / K < 1 := by rwa [div_lt_one hK0]
    obtain ⟨T, t1, t2⟩ := exists_between (lt_min (lt_neg.mp hcon) hεK1)
    obtain ⟨t2, t3⟩ := lt_min_iff.mp t2
    have : T * K ≤ ∑ j, α j * (Complex.arg (z' - (x j : ℂ)) - Complex.arg (z - (x j : ℂ))) := by
      calc T * K = ∑ j, α j * (T * K) := by rw [← Finset.sum_mul, hα1, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hα j)
          rw [harg (x j)]
          obtain ⟨b1, b2⟩ := abs_le.mp (hxB j)
          have h2 := hlowK (x j - T) (x j) (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
          have h3 : l * x j + u ≤ x j - T := by nlinarith [hxP j]
          have h4 := t3b_arg_mono hz' h3
          have h5 : (x j - (x j - T)) * K = T * K := by ring
          linarith
    simp_rw [mul_sub] at this
    rw [Finset.sum_sub_distrib] at this
    have h6 := (abs_le.mp h0).2
    rw [div_lt_iff₀ hK0] at t1
    linarith
  have hl2 : l - 1 ≤ 2 / (K * g) * ε := by
    have h2 : (l - 1) * g ≤ 2 * (ε / K) := by nlinarith
    have h3 : 2 / (K * g) * ε = 2 * (ε / K) / g := by field_simp
    rw [h3, le_div_iff₀ hg]; exact h2
  have hD : |l * q + u - q| ≤ (1 / K + 2 * B * (2 / (K * g))) * ε := by
    obtain ⟨b1, b2⟩ := abs_le.mp hq
    obtain ⟨b3, b4⟩ := abs_le.mp hPB
    obtain ⟨b5, b6⟩ := abs_le.mp hQB
    have h2 : 1 / K * ε = ε / K := by ring
    have h3 : 0 ≤ l - 1 := by linarith
    have h4 := mul_le_mul_of_nonneg_left hl2 (by linarith : 0 ≤ 2 * B)
    have h5 := mul_nonneg h3 (by linarith : 0 ≤ q - P + 2 * B)
    have h6 := mul_nonneg h3 (by linarith : 0 ≤ Q - q + 2 * B)
    have h7 : (1 / K + 2 * B * (2 / (K * g))) * ε = ε / K + 2 * B * (2 / (K * g) * ε) := by ring
    rw [h7]
    clear_value l u K
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [harg q, abs_sub_comm]
  refine (t3b_arg_lip hz' q (l * q + u)).trans ?_
  have h7 : |l * q + u - q| / z'.im ≤ (1 / K + 2 * B * (2 / (K * g))) * ε / c :=
    (div_le_div_of_nonneg_right hD hz'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hc z4)
  have h8 : 0 ≤ Real.pi / K * ε := by positivity
  have h9 : (Real.pi / K + (1 / K + 2 * B * (2 / (K * g))) / c) * ε =
    Real.pi / K * ε + (1 / K + 2 * B * (2 / (K * g))) * ε / c := by ring
  linarith

theorem t3b_sum_cut_one {n : ℕ} (α : Fin (n + 1) → ℝ) (d : ℝ) : ∑ i, cut α d i = ∑ i, α i := by
  have := t3b_sum_cut α d (fun _ => 1)
  simpa using this

theorem t3b_energy_cut {n m : ℕ} (k d e sn tn : ℝ) (α s : Fin (n + 1) → ℝ) (β t : Fin (m + 1) → ℝ)
    (p : Fin (n + 2) → ℝ) (q : Fin (m + 2) → ℝ) :
    energy k (cut α d) (cut β e) (Fin.cons sn s) (Fin.cons tn t) (p, q) =
      energy k α β s t (fun i => p i.succ, fun j => q j.succ) +
      k * (e * ∑ i, α i * (ent (q 0 - p i.succ) - ent (q 1 - p i.succ)) +
        d * (∑ j, cut β e j * ent (q j - p 0) - ∑ j, cut β e j * ent (q j - p 1))) +
      d * (sn * p 0 - s 0 * p 1) - e * (tn * q 0 - t 0 * q 1) := by
  have h1 : ∑ i, ∑ j, cut α d i * cut β e j * ent (q j - p i) =
      ∑ i, ∑ j, α i * β j * ent (q j.succ - p i.succ) +
        (e * ∑ i, α i * (ent (q 0 - p i.succ) - ent (q 1 - p i.succ)) +
        d * (∑ j, cut β e j * ent (q j - p 0) - ∑ j, cut β e j * ent (q j - p 1))) := by
    have e1 : ∀ i, ∑ j, cut α d i * cut β e j * ent (q j - p i) =
        cut α d i * ∑ j, cut β e j * ent (q j - p i) := fun i => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1]
    rw [t3b_sum_cut α d (fun i => ∑ j, cut β e j * ent (q j - p i))]
    have e2 : ∀ i : Fin (n + 1), α i * ∑ j, cut β e j * ent (q j - p i.succ) =
        ∑ j, α i * β j * ent (q j.succ - p i.succ) +
          e * (α i * (ent (q 0 - p i.succ) - ent (q 1 - p i.succ))) := fun i => by
      rw [t3b_sum_cut β e (fun j => ent (q j - p i.succ)), mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    simp_rw [e2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have h2 : ∑ i, cut α d i * (Fin.cons sn s : Fin (n + 2) → ℝ) i * p i =
      ∑ i, α i * s i * p i.succ + d * (sn * p 0 - s 0 * p 1) := by
    simp_rw [mul_assoc]
    rw [t3b_sum_cut α d (fun i => (Fin.cons sn s : Fin (n + 2) → ℝ) i * p i)]
    rfl
  have h3 : ∑ i, cut β e i * (Fin.cons tn t : Fin (m + 2) → ℝ) i * q i =
      ∑ i, β i * t i * q i.succ + e * (tn * q 0 - t 0 * q 1) := by
    simp_rw [mul_assoc]
    rw [t3b_sum_cut β e (fun i => (Fin.cons tn t : Fin (m + 2) → ℝ) i * q i)]
    rfl
  simp only [energy]
  rw [h1, h2, h3]
  ring

theorem t3b_mul_bd {d ε u M : ℝ} (hd : 0 ≤ d) (h : d ≤ ε) (hu : |u| ≤ M) : |d * u| ≤ ε * M := by
  rw [abs_mul, abs_of_nonneg hd]
  exact mul_le_mul h hu (abs_nonneg _) (hd.trans h)

set_option maxHeartbeats 1000000 in
/-- strong convexity turns the small energy difference into close gaps -/
theorem t3b_quad {n m : ℕ} {k a b a' b' d e ε Λ A B sn tn : ℝ} {α s x : Fin (n + 1) → ℝ}
    {β t y : Fin (m + 1) → ℝ} {x' : Fin (n + 2) → ℝ} {y' : Fin (m + 2) → ℝ}
    (hk : 0 ≤ k) (hB : 1 ≤ B) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hα1 : ∑ i, α i = 1) (hβ1 : ∑ j, β j = 1) (hcα : ∀ i, 0 ≤ cut α d i) (hcβ : ∀ j, 0 ≤ cut β e j)
    (hd0 : 0 ≤ d) (hdε : d ≤ ε) (he0 : 0 ≤ e) (heε : e ≤ ε)
    (hgap : ∀ i j, x i < y j) (hs : ∀ i, s i = k * ∑ j, β j * Real.log (y j - x i) + a)
    (ht : ∀ j, t j = k * ∑ i, α i * Real.log (y j - x i) + b)
    (hgap' : ∀ i j, x' i < y' j)
    (hs' : ∀ i, (Fin.cons sn s : Fin (n + 2) → ℝ) i =
      k * ∑ j, cut β e j * Real.log (y' j - x' i) + a')
    (ht' : ∀ j, (Fin.cons tn t : Fin (m + 2) → ℝ) j =
      k * ∑ i, cut α d i * Real.log (y' j - x' i) + b')
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ j, |y j| ≤ B) (hx' : ∀ i, |x' i| ≤ B) (hy' : ∀ j, |y' j| ≤ B)
    (hsΛ : |s 0| ≤ Λ) (htΛ : |t 0| ≤ Λ) (hsn : |sn| ≤ Λ) (htn : |tn| ≤ Λ)
    (ha : |a| ≤ A) (hb : |b| ≤ A)
    (n1 : ∑ i, α i * x i = 0) (n2 : ∑ j, β j * y j = 1)
    (n3 : ∑ i, cut α d i * x' i = 0) (n4 : ∑ j, cut β e j * y' j = 1) :
    k * ∑ i, ∑ j, α i * β j * (((y' j.succ - x' i.succ) - (y j - x i)) ^ 2 / (4 * (2 * B))) ≤
      ε * (4 * (1 + (2 * B) ^ 2) * k + 8 * (Λ * B) + 4 * (A * B)) := by
  have hB0 : 0 < B := by linarith
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hsn
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hε : 0 ≤ ε := hd0.trans hdε
  have hU : ∀ p q : ℝ, |p| ≤ B → |q| ≤ B → q - p ≤ 2 * B := fun p q h1 h2 => by
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have S1 := t3b_energy (x₁ := fun i => x' i.succ) (y₁ := fun j => y' j.succ) hk hα hβ hgap hs ht
    (fun i j => (hgap' _ _).le) (fun i j => hU _ _ (hx i) (hy j)) (fun i j => hU _ _ (hx' _) (hy' _))
  have cx0 : ∀ i, |(Fin.cons (x 0) x : Fin (n + 2) → ℝ) i| ≤ B :=
    Fin.cases (by simpa using hx 0) (fun i => by simpa using hx i)
  have cy0 : ∀ i, |(Fin.cons (y 0) y : Fin (m + 2) → ℝ) i| ≤ B :=
    Fin.cases (by simpa using hy 0) (fun i => by simpa using hy i)
  have cg : ∀ i j, (Fin.cons (x 0) x : Fin (n + 2) → ℝ) i ≤ (Fin.cons (y 0) y : Fin (m + 2) → ℝ) j := by
    refine Fin.cases (Fin.cases ?_ fun j => ?_) (fun i => Fin.cases ?_ fun j => ?_)
    · simpa using (hgap 0 0).le
    · simpa using (hgap 0 j).le
    · simpa using (hgap i 0).le
    · simpa using (hgap i j).le
  have S2 := t3b_energy (x₁ := (Fin.cons (x 0) x : Fin (n + 2) → ℝ))
    (y₁ := (Fin.cons (y 0) y : Fin (m + 2) → ℝ)) hk hcα hcβ hgap' hs' ht'
    cg (fun i j => hU _ _ (hx' i) (hy' j)) (fun i j => hU _ _ (cx0 i) (cy0 j))
  have Q0 : 0 ≤ k * ∑ i, ∑ j, cut α d i * cut β e j *
      (((Fin.cons (y 0) y : Fin (m + 2) → ℝ) j - (Fin.cons (x 0) x : Fin (n + 2) → ℝ) i -
        (y' j - x' i)) ^ 2 / (4 * (2 * B))) :=
    mul_nonneg hk (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hcα i) (hcβ j)) (by positivity))
  have c1 : (Fin.cons (x 0) x : Fin (n + 2) → ℝ) 1 = x 0 := rfl
  have c2 : (Fin.cons (y 0) y : Fin (m + 2) → ℝ) 1 = y 0 := rfl
  have G1 : ∑ i, cut α d i * ((Fin.cons (x 0) x : Fin (n + 2) → ℝ) i - x' i) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, n3, t3b_sum_cut, c1]
    simp [n1]
  have G2 : ∑ i, cut β e i * ((Fin.cons (y 0) y : Fin (m + 2) → ℝ) i - y' i) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, n4, t3b_sum_cut, c2]
    simp [n2]
  have G3 : ∑ i, α i * (x' i.succ - x i) = - (d * (x' 0 - x' 1)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, n1]
    rw [t3b_sum_cut] at n3
    linarith
  have G4 : ∑ i, β i * (y' i.succ - y i) = - (e * (y' 0 - y' 1)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, n2]
    rw [t3b_sum_cut] at n4
    linarith
  rw [G1, G2, t3b_energy_cut, t3b_energy_cut, c1, c2] at S2
  simp only [Fin.cons_zero, Fin.cons_succ, sub_self, mul_zero, Finset.sum_const_zero] at S2
  rw [G3, G4] at S1
  have W : ∀ i j, |ent (y' j - x' i)| ≤ 1 + (2 * B) ^ 2 := fun i j =>
    t3b_ent_abs (sub_nonneg.mpr (hgap' i j).le) (hU _ _ (hx' i) (hy' j))
  have R1 : |∑ i, α i * (ent (y' 0 - x' i.succ) - ent (y' 1 - x' i.succ))| ≤
      2 * (1 + (2 * B) ^ 2) := t3b_avg hα hα1 fun i =>
    (abs_sub _ _).trans (by linarith [W i.succ 0, W i.succ 1])
  have cb1 : ∑ j, cut β e j = 1 := by rw [t3b_sum_cut_one, hβ1]
  have R2 : |∑ j, cut β e j * ent (y' j - x' 0) - ∑ j, cut β e j * ent (y' j - x' 1)| ≤
      2 * (1 + (2 * B) ^ 2) := (abs_sub _ _).trans (by
    linarith [t3b_avg hcβ cb1 (fun j => W 0 j), t3b_avg hcβ cb1 (fun j => W 1 j)])
  have R1' := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (t3b_mul_bd he0 heε R1)) hk
  have R2' := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (t3b_mul_bd hd0 hdε R2)) hk
  have P2 : ∀ σ₁ σ₂ p₁ p₂ : ℝ, |σ₁| ≤ Λ → |σ₂| ≤ Λ → |p₁| ≤ B → |p₂| ≤ B →
      |σ₁ * p₁ - σ₂ * p₂| ≤ 2 * (Λ * B) := fun σ₁ σ₂ p₁ p₂ h1 h2 h3 h4 =>
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul]
      have := mul_le_mul h1 h3 (abs_nonneg _) hΛ
      have := mul_le_mul h2 h4 (abs_nonneg _) hΛ
      linarith)
  have L1 := abs_le.mp (t3b_mul_bd hd0 hdε (P2 _ _ _ _ hsn hsΛ (hx' 0) (hx' 1)))
  have L2 := abs_le.mp (t3b_mul_bd he0 heε (P2 _ _ _ _ htn htΛ (hy' 0) (hy' 1)))
  have L3 := abs_le.mp (t3b_mul_bd hd0 hdε (P2 _ _ _ _ hsn hsΛ (hx 0) (hx 0)))
  have L4 := abs_le.mp (t3b_mul_bd he0 heε (P2 _ _ _ _ htn htΛ (hy 0) (hy 0)))
  have P3 : ∀ c p₁ p₂ : ℝ, |c| ≤ A → |p₁| ≤ B → |p₂| ≤ B → |c * (p₁ - p₂)| ≤ 2 * (A * B) :=
    fun c p₁ p₂ h1 h2 h3 => by
      rw [abs_mul]
      have := mul_le_mul h1 ((abs_sub p₁ p₂).trans (add_le_add h2 h3)) (abs_nonneg _) hA
      linarith
  have L5 := abs_le.mp (t3b_mul_bd hd0 hdε (P3 _ _ _ ha (hx' 0) (hx' 1)))
  have L6 := abs_le.mp (t3b_mul_bd he0 heε (P3 _ _ _ hb (hy' 0) (hy' 1)))
  linarith [L1.1, L1.2, L2.1, L2.2, L3.1, L3.2, L4.1, L4.2, L5.1, L5.2, L6.1, L6.2]

theorem t3b_close {n m : ℕ} {k k₀ V d e ε B μ : ℝ} {α x : Fin (n + 1) → ℝ}
    {β y : Fin (m + 1) → ℝ} {x' : Fin (n + 2) → ℝ} {y' : Fin (m + 2) → ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (hB : 1 ≤ B) (hμ : 0 < μ) (hα : ∀ i, μ ≤ α i) (hβ : ∀ j, μ ≤ β j)
    (hα1 : ∑ i, α i = 1) (hβ1 : ∑ j, β j = 1)
    (hd0 : 0 ≤ d) (hdε : d ≤ ε) (he0 : 0 ≤ e) (heε : e ≤ ε) (hε1 : ε ≤ 1) (hV : 0 ≤ V)
    (hx' : ∀ i, |x' i| ≤ B) (hy' : ∀ j, |y' j| ≤ B)
    (n1 : ∑ i, α i * x i = 0) (n2 : ∑ j, β j * y j = 1)
    (n3 : ∑ i, cut α d i * x' i = 0) (n4 : ∑ j, cut β e j * y' j = 1)
    (hq : k * ∑ i, ∑ j, α i * β j * (((y' j.succ - x' i.succ) - (y j - x i)) ^ 2 / (4 * (2 * B))) ≤
      ε * V) :
    (∀ i, |x' i.succ - x i| ≤ (Real.sqrt (8 * B * V / (k₀ * μ ^ 2)) + 2 * B) * Real.sqrt ε) ∧
    ∀ j, |y' j.succ - y j| ≤ (Real.sqrt (8 * B * V / (k₀ * μ ^ 2)) + 2 * B) * Real.sqrt ε := by
  have hB0 : 0 < B := by linarith
  have hε : 0 ≤ ε := hd0.trans hdε
  have hα0 : ∀ i, 0 ≤ α i := fun i => hμ.le.trans (hα i)
  have hβ0 : ∀ i, 0 ≤ β i := fun i => hμ.le.trans (hβ i)
  have hk1 : 0 < k := hk₀.trans_le hk
  have key : ∀ i j, |(y' j.succ - x' i.succ) - (y j - x i)| ≤
      Real.sqrt (8 * B * V / (k₀ * μ ^ 2)) * Real.sqrt ε := by
    intro i j
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    set D := (y' j.succ - x' i.succ) - (y j - x i) with hD
    have h1 : α i * β j * (D ^ 2 / (4 * (2 * B))) ≤
        ∑ i, ∑ j, α i * β j * (((y' j.succ - x' i.succ) - (y j - x i)) ^ 2 / (4 * (2 * B))) := by
      have nn : ∀ i j, 0 ≤ α i * β j *
          (((y' j.succ - x' i.succ) - (y j - x i)) ^ 2 / (4 * (2 * B))) := fun i j =>
        mul_nonneg (mul_nonneg (hα0 i) (hβ0 j)) (by positivity)
      exact (Finset.single_le_sum (f := fun j => α i * β j *
          (((y' j.succ - x' i.succ) - (y j - x i)) ^ 2 / (4 * (2 * B)))) (fun j _ => nn i j)
          (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, α i * β j *
          (((y' j.succ - x' i.succ) - (y j - x i)) ^ 2 / (4 * (2 * B))))
          (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ i))
    have h2 : k₀ * (μ ^ 2 * (D ^ 2 / (4 * (2 * B)))) ≤ ε * V := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left h1 hk1.le).trans hq)
      have h3 : μ ^ 2 ≤ α i * β j := by
        rw [sq]; exact mul_le_mul (hα i) (hβ j) hμ.le (hα0 i)
      gcongr
    have h4 : k₀ * (μ ^ 2 * (D ^ 2 / (4 * (2 * B)))) = D ^ 2 * (k₀ * μ ^ 2) / (8 * B) := by
      field_simp; ring
    rw [h4, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hse : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2B : ∀ p q : ℝ, |p| ≤ B → |q| ≤ B → |p - q| ≤ 2 * B := fun p q h1 h2 =>
    (abs_sub _ _).trans (by linarith)
  have m1 := t3b_mul_bd hd0 (hdε.trans hse) (h2B _ _ (hx' 0) (hx' 1))
  have m2 := t3b_mul_bd he0 (heε.trans hse) (h2B _ _ (hy' 0) (hy' 1))
  rw [t3b_sum_cut] at n3 n4
  constructor
  · intro i
    have h1 := t3b_avg hβ0 hβ1 (fun j => key i j)
    have h2 : ∑ j, β j * (y' j.succ - x' i.succ - (y j - x i)) =
        -(e * (y' 0 - y' 1)) - (x' i.succ - x i) := by
      have : ∀ j, β j * (y' j.succ - x' i.succ - (y j - x i)) =
        β j * y' j.succ - β j * y j - β j * (x' i.succ - x i) := fun j => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hβ1, n2]
      linarith
    rw [h2] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    obtain ⟨a3, a4⟩ := abs_le.mp m2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro j
    have h1 := t3b_avg hα0 hα1 (fun i => key i j)
    have h2 : ∑ i, α i * (y' j.succ - x' i.succ - (y j - x i)) =
        (d * (x' 0 - x' 1)) + (y' j.succ - y j) := by
      have : ∀ i, α i * (y' j.succ - x' i.succ - (y j - x i)) =
        α i * (y' j.succ - y j) - α i * x' i.succ + α i * x i := fun j => by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hα1, n1]
      linarith
    rw [h2] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    obtain ⟨a3, a4⟩ := abs_le.mp m1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem t3b_side {κ : Type} [Fintype κ] {β y Y : κ → ℝ} {k k₀ p P ξ w q D g U μ σ S : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (hg : 0 < g) (hU : 1 ≤ U) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hσ : 0 ≤ σ) (hσS : σ ≤ S) (hβ : ∀ j, μ ≤ β j) (h1 : ∑ j, β j = 1)
    (hY : ∀ j, |Y j - y j| ≤ D) (hP : |P - p| ≤ D) (g1 : ∀ j, g ≤ y j - p) (g2 : ∀ j, g ≤ Y j - P)
    (f1 : ∀ j, y j - p ≤ U) (f2 : ∀ j, Y j - P ≤ U)
    (g3 : ∀ j, 0 < y j - ξ) (g4 : ∀ j, 0 < Y j - w) (u3 : ∀ j, y j - ξ ≤ U) (u4 : ∀ j, Y j - w ≤ U)
    (hq : q ≤ 0)
    (e1 : k * (∑ j, β j * Real.log (y j - ξ) - ∑ j, β j * Real.log (y j - p)) = -σ)
    (e2 : k * (∑ j, β j * Real.log (Y j - w) - ∑ j, β j * Real.log (Y j - P) + q) = -σ) :
    w - ξ ≤ U * (D / Real.exp (-((U + 1 / g + S / k₀ + U) / μ)) + 2 * D / g) ∧
      ξ - w ≤ U * (D / Real.exp (-((U + 1 / g + S / k₀ + U) / μ)) + 2 * D / g - q) := by
  have hk1 : 0 < k := hk₀.trans_le hk
  have hS : 0 ≤ S := hσ.trans hσS
  have hβ0 : ∀ j, 0 ≤ β j := fun j => hμ.le.trans (hβ j)
  have r1 : σ / k ≤ S / k₀ := div_le_div₀ hS hσS hk₀ hk
  have e1' : ∑ j, β j * Real.log (y j - ξ) - ∑ j, β j * Real.log (y j - p) = -(σ / k) := by
    rw [← neg_div, eq_div_iff hk1.ne', ← e1]; ring
  have e2' : ∑ j, β j * Real.log (Y j - w) - ∑ j, β j * Real.log (Y j - P) + q = -(σ / k) := by
    rw [← neg_div, eq_div_iff hk1.ne', ← e2]; ring
  have b1 := (abs_le.mp (t3b_avg hβ0 h1 fun j => t3b_log_abs hg (g1 j) (f1 j))).1
  have b2 := (abs_le.mp (t3b_avg hβ0 h1 fun j => t3b_log_abs hg (g2 j) (f2 j))).1
  have hN : 0 ≤ U + 1 / g + S / k₀ := by positivity
  exact t3b_new hg (Real.exp_pos _) (by linarith) hD hβ0 h1 hY hP g1 g2
    (t3b_lb hN hU hμ hβ h1 g3 u3 (by linarith)) (t3b_lb hN hU hμ hβ h1 g4 u4 (by linarith))
    u3 u4 hq (by linarith)

theorem t3b_br {h M e g U u₁ u₂ u₃ u₄ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hM : 0 ≤ M) (he : 0 ≤ e)
    (heM : e ≤ M * h) (hg : 0 < g) (hU : 0 < U) (h1 : h ^ 2 ≤ u₁) (h2 : 0 < u₂) (h2' : u₂ ≤ U)
    (h3 : 0 < u₃) (h3' : u₃ ≤ U) (h4 : g ≤ u₄) (h4' : u₄ ≤ U) :
    -(e * (Real.log u₁ - Real.log u₂ - Real.log u₃ + Real.log u₄)) ≤
      M * (4 + 3 * U + 1 / g) * Real.sqrt h := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hss : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have hs1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh1
  have a1 : -Real.log u₁ ≤ 4 / Real.sqrt h := by
    have b1 := Real.log_le_log (by positivity) h1
    have b2 : Real.log (h ^ 2) = 4 * Real.log (Real.sqrt h) := by
      rw [Real.log_pow, Real.log_sqrt hh.le]; push_cast; ring
    have b3 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at b3
    have b4 : 4 / Real.sqrt h = 4 * (Real.sqrt h)⁻¹ := by rw [div_eq_mul_inv]
    linarith
  have a2 := Real.log_le_sub_one_of_pos h2
  have a3 := Real.log_le_sub_one_of_pos h3
  have a4 := (abs_le.mp (t3b_log_abs hg h4 h4')).1
  have a5 : -(Real.log u₁ - Real.log u₂ - Real.log u₃ + Real.log u₄) ≤
      4 / Real.sqrt h + (3 * U + 1 / g) := by linarith
  have a6 : 0 ≤ 4 / Real.sqrt h + (3 * U + 1 / g) := by positivity
  calc -(e * (Real.log u₁ - Real.log u₂ - Real.log u₃ + Real.log u₄))
      = e * -(Real.log u₁ - Real.log u₂ - Real.log u₃ + Real.log u₄) := by ring
    _ ≤ e * (4 / Real.sqrt h + (3 * U + 1 / g)) := mul_le_mul_of_nonneg_left a5 he
    _ ≤ M * h * (4 / Real.sqrt h + (3 * U + 1 / g)) := mul_le_mul_of_nonneg_right heM a6
    _ = M * (4 * Real.sqrt h + (3 * U + 1 / g) * h) := by
        have e4 : h * (4 / Real.sqrt h) = 4 * Real.sqrt h := by
          rw [mul_div_assoc', div_eq_iff hs.ne']; linear_combination (-4) * hss
        linear_combination M * e4
    _ ≤ M * (4 * Real.sqrt h + (3 * U + 1 / g) * Real.sqrt h) := by
        have : h ≤ Real.sqrt h := by nlinarith
        gcongr
    _ = _ := by ring

theorem t3b_br_neg {P w v Y : ℝ} (h1 : P ≤ w) (h2 : w < v) (h3 : v ≤ Y) :
    Real.log (v - w) - Real.log (Y - w) - Real.log (v - P) + Real.log (Y - P) ≤ 0 := by
  have a1 : 0 < v - w := by linarith
  have a2 : 0 < Y - w := by linarith
  have a3 : 0 < v - P := by linarith
  have a4 : 0 < Y - P := by linarith
  have := Real.log_le_log (mul_pos a1 a4) (by nlinarith : (v - w) * (Y - P) ≤ (Y - w) * (v - P))
  rw [Real.log_mul a1.ne' a4.ne', Real.log_mul a2.ne' a3.ne'] at this
  linarith

theorem t3b_angle {z z' : ℂ} {c E ρ B ξ υ w v h₂ : ℝ} (hc : 0 < c) (hz : c ≤ z.im) (hz' : c ≤ z'.im)
    (hE : ∀ q : ℝ, |q| ≤ B → |Complex.arg (z' - (q : ℂ)) - Complex.arg (z - (q : ℂ))| ≤ E)
    (hE0 : 0 ≤ E) (hρ : 0 ≤ ρ) (hw : |w| ≤ B) (hv : |v| ≤ B) (hwv : w < v) (h₂0 : 0 ≤ h₂)
    (r1 : w - ξ ≤ ρ) (r2 : υ - v ≤ ρ) (r3 : h₂ ≤ v - w → ξ - w ≤ ρ ∧ v - υ ≤ ρ) :
    |(Complex.arg (z' - (v : ℂ)) - Complex.arg (z' - (w : ℂ))) / Real.pi -
      max 0 ((Complex.arg (z - (υ : ℂ)) - Complex.arg (z - (ξ : ℂ))) / Real.pi)| ≤
      2 * E + (2 * ρ + h₂) / c := by
  have hz0 := hc.trans_le hz
  have hz0' := hc.trans_le hz'
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpi0 := Real.pi_pos
  have hT : 0 ≤ Complex.arg (z' - (v : ℂ)) - Complex.arg (z' - (w : ℂ)) :=
    sub_nonneg.mpr (t3b_arg_mono hz0' hwv.le)
  have hred : ∀ u M : ℝ, 0 ≤ M → |u| ≤ M → |u / Real.pi| ≤ M := fun u M hM hu => by
    rw [abs_div, abs_of_pos hpi0, div_le_iff₀ hpi0]
    nlinarith
  have hRHS : 0 ≤ 2 * E + (2 * ρ + h₂) / c := by positivity
  have hlip : ∀ p q : ℝ, |q - p| ≤ ρ → |Complex.arg (z - (q : ℂ)) - Complex.arg (z - (p : ℂ))| ≤ ρ / c :=
    fun p q h => (t3b_arg_lip hz0 p q).trans
      ((div_le_div_of_nonneg_right h hz0.le).trans (div_le_div_of_nonneg_left hρ hc hz))
  have hsplit : (2 * ρ + h₂) / c = ρ / c + ρ / c + h₂ / c := by ring
  have hh2c : 0 ≤ h₂ / c := by positivity
  rcases le_or_gt h₂ (v - w) with hs | hs
  · obtain ⟨r4, r5⟩ := r3 hs
    have A : |(Complex.arg (z' - (v : ℂ)) - Complex.arg (z' - (w : ℂ))) -
        (Complex.arg (z - (υ : ℂ)) - Complex.arg (z - (ξ : ℂ)))| ≤ 2 * E + (2 * ρ + h₂) / c := by
      obtain ⟨a1, a2⟩ := abs_le.mp (hE v hv)
      obtain ⟨a3, a4⟩ := abs_le.mp (hE w hw)
      obtain ⟨a5, a6⟩ := abs_le.mp (hlip υ v (abs_le.mpr ⟨by linarith, by linarith⟩))
      obtain ⟨a7, a8⟩ := abs_le.mp (hlip ξ w (abs_le.mpr ⟨by linarith, by linarith⟩))
      rw [hsplit]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have A' := hred _ _ hRHS A
    rw [sub_div] at A'
    have hT' := div_nonneg hT hpi0.le
    obtain ⟨a1, a2⟩ := abs_le.mp A'
    rcases le_total ((Complex.arg (z - (υ : ℂ)) - Complex.arg (z - (ξ : ℂ))) / Real.pi) 0 with h | h
    · rw [max_eq_left h]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_right h]; exact A'
  · have b1 : (Complex.arg (z' - (v : ℂ)) - Complex.arg (z' - (w : ℂ))) / Real.pi ≤
        2 * E + (2 * ρ + h₂) / c := by
      refine (le_abs_self _).trans (hred _ _ hRHS ?_)
      rw [abs_of_nonneg hT]
      have := (t3b_arg_up hz0' hwv.le).trans ((div_le_div_of_nonneg_right hs.le hz0'.le).trans
        (div_le_div_of_nonneg_left h₂0 hc hz'))
      have : 0 ≤ ρ / c := by positivity
      linarith
    have b2 : (Complex.arg (z - (υ : ℂ)) - Complex.arg (z - (ξ : ℂ))) / Real.pi ≤
        2 * E + (2 * ρ + h₂) / c := by
      rcases le_total υ ξ with h | h
      · have := t3b_arg_mono hz0 h
        exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hpi0.le).trans hRHS
      · refine (le_abs_self _).trans (hred _ _ hRHS ?_)
        rw [abs_of_nonneg (sub_nonneg.mpr (t3b_arg_mono hz0 h))]
        have h5 : υ - ξ ≤ 2 * ρ + h₂ := by linarith
        have := (t3b_arg_up hz0 h).trans ((div_le_div_of_nonneg_right h5 hz0.le).trans
          (div_le_div_of_nonneg_left (by positivity) hc hz))
        linarith
    have b3 := div_nonneg hT hpi0.le
    have b4 : 0 ≤ max 0 ((Complex.arg (z - (υ : ℂ)) - Complex.arg (z - (ξ : ℂ))) / Real.pi) :=
      le_max_left _ _
    have b5 := max_le hRHS b2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem t3b_cut_succ {n : ℕ} {α : Fin (n + 1) → ℝ} {μ d : ℝ} (h : ∀ i, μ ≤ α i) (hμ : 0 ≤ μ)
    (hd : d ≤ μ / 2) (i : Fin (n + 1)) : μ / 2 ≤ cut α d i.succ := by
  simp only [cut, Fin.cons_succ]
  split_ifs with hi
  · linarith [h 0]
  · linarith [h i]

theorem t3b_cut_nonneg {n : ℕ} {α : Fin (n + 1) → ℝ} {μ d : ℝ} (h : ∀ i, μ ≤ α i) (hμ : 0 ≤ μ)
    (hd0 : 0 ≤ d) (hd : d ≤ μ / 2) : ∀ i, 0 ≤ cut α d i :=
  Fin.cases (by simpa [cut] using hd0) fun i => (by linarith : 0 ≤ μ / 2).trans (t3b_cut_succ h hμ hd i)

theorem t3b_mono_x {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hβ : ∀ j, 0 ≤ β j) (hs : StrictMono s) (h : Cfg r α s x β t y a b)
    {i j : Fin (n + 1)} (hij : i ≤ j) : x j ≤ x i := by
  rcases hij.eq_or_lt with h1 | h1
  · rw [h1]
  · have := hs h1
    rw [h.hs i, h.hs j] at this
    exact (t3b_xlt (by have := Real.pi_pos; positivity) hβ (h.gap j) this).le

theorem t3b_mono_y {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hr : 0 < r) (hα : ∀ j, 0 ≤ α j) (ht : StrictMono t) (h : Cfg r α s x β t y a b)
    {i j : Fin (m + 1)} (hij : i ≤ j) : y i ≤ y j := by
  rcases hij.eq_or_lt with h1 | h1
  · rw [h1]
  · have := ht h1
    rw [h.ht i, h.ht j] at this
    exact (t3b_ylt (by have := Real.pi_pos; positivity) hα (fun l => h.gap l j) this).le

theorem t3b_cons_mono {n : ℕ} {s : Fin (n + 1) → ℝ} {c : ℝ} (hs : StrictMono s) (hc : c < s 0) :
    StrictMono (Fin.cons c s : Fin (n + 2) → ℝ) := by
  rw [Fin.strictMono_iff_lt_succ]
  refine Fin.cases ?_ fun i => ?_
  · simpa using hc
  · simpa using hs (Fin.castSucc_lt_succ (i := i))

theorem t3b_sum_shift {n : ℕ} {α x : Fin (n + 1) → ℝ} {x' : Fin (n + 2) → ℝ} {z z' : ℂ}
    {d ε D c T : ℝ} (hα : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (hc : 0 < c) (hz' : c ≤ z'.im)
    (hd0 : 0 ≤ d) (hd : d ≤ ε) (hD : 0 ≤ D) (hX : ∀ i, |x' i.succ - x i| ≤ D)
    (h : ∑ i, α i * Complex.arg (z - (x i : ℂ)) = T)
    (h' : ∑ i, cut α d i * Complex.arg (z' - (x' i : ℂ)) = T) :
    |∑ i, α i * Complex.arg (z' - (x i : ℂ)) - ∑ i, α i * Complex.arg (z - (x i : ℂ))| ≤
      D / c + ε * Real.pi := by
  have hz0 := hc.trans_le hz'
  have hpi := Real.pi_pos
  rw [t3b_sum_cut α d (fun i => Complex.arg (z' - (x' i : ℂ)))] at h'
  have h1 : |∑ i, α i * (Complex.arg (z' - (x' i.succ : ℂ)) - Complex.arg (z' - (x i : ℂ)))| ≤ D / c :=
    t3b_avg hα hα1 fun i => (t3b_arg_lip hz0 _ _).trans
      ((div_le_div_of_nonneg_right (hX i) hz0.le).trans (div_le_div_of_nonneg_left hD hc hz'))
  simp_rw [mul_sub] at h1
  rw [Finset.sum_sub_distrib] at h1
  have b0 := t3b_arg_mem hz0 (x' 0)
  have b1 := t3b_arg_mem hz0 (x' 1)
  have h2 := abs_le.mp (t3b_mul_bd hd0 hd (abs_le.mpr ⟨by linarith, by linarith⟩ :
    |Complex.arg (z' - (x' 0 : ℂ)) - Complex.arg (z' - (x' 1 : ℂ))| ≤ Real.pi))
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  rw [h]
  exact abs_le.mpr ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩

set_option maxHeartbeats 20000000 in
theorem t3b_core {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {s' t' ra rb : ℝ}
    (hd : Dat α s β t) (hs' : s' < s 0) (ht' : t' < t 0) (hra : 0 < ra) (hrb : ra ≤ rb)
    {A₀ A₁ : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA : A₀ + A₁ < 1) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C ∧ ∀ r ∈ Icc ra rb, ∀ l ∈ Ioc (0 : ℝ) 1, ∀ h ∈ Ioo 0 h₀,
      ∀ (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) (a b : ℝ), Cfg r α s x β t y a b →
      ∑ i, α i * x i = 0 → ∑ j, β j * y j = 1 →
      ∀ z : ℂ, 0 < z.im → ∑ i, α i * Complex.arg (z - (x i : ℂ)) = Real.pi * A₀ →
        ∑ j, β j * Complex.arg (z - (y j : ℂ)) = Real.pi * (1 - A₁) →
      ∀ (x' : Fin (n + 2) → ℝ) (y' : Fin (m + 2) → ℝ) (a' b' : ℝ),
        Cfg r (cut α (h / (s 0 - s'))) (Fin.cons (s 0 - l * (s 0 - s')) s) x'
          (cut β (h / (t 0 - t'))) (Fin.cons (t 0 - l * (t 0 - t')) t) y' a' b' →
      ∑ i, cut α (h / (s 0 - s')) i * x' i = 0 → ∑ j, cut β (h / (t 0 - t')) j * y' j = 1 →
      ∀ z' : ℂ, 0 < z'.im →
        ∑ i, cut α (h / (s 0 - s')) i * Complex.arg (z' - (x' i : ℂ)) = Real.pi * A₀ →
        ∑ j, cut β (h / (t 0 - t')) j * Complex.arg (z' - (y' j : ℂ)) = Real.pi * (1 - A₁) →
      ∀ ξ υ : ℝ, ξ ∈ Ioo (x 0) (y 0) → υ ∈ Ioo (x 0) (y 0) →
        r / Real.pi * ∑ j, β j * Real.log (y j - ξ) + a = s 0 - l * (s 0 - s') →
        r / Real.pi * ∑ i, α i * Real.log (υ - x i) + b = t 0 - l * (t 0 - t') →
      |(Complex.arg (z' - (y' 0 : ℂ)) - Complex.arg (z' - (x' 0 : ℂ))) / Real.pi -
        max 0 ((Complex.arg (z - (υ : ℂ)) - Complex.arg (z - (ξ : ℂ))) / Real.pi)| ≤
        C * Real.sqrt h := by
  obtain ⟨μ₁, m1, m2, m3⟩ := t3b_low hd.α_pos
  obtain ⟨μ₂, m4, m5, m6⟩ := t3b_low hd.β_pos
  obtain ⟨Λ₁, l1, l2⟩ := t3b_up s
  obtain ⟨Λ₂, l3, l4⟩ := t3b_up t
  have hpi := Real.pi_pos
  set S := s 0 - s' with hS
  set T := t 0 - t' with hT
  have hS0 : 0 < S := sub_pos.mpr hs'
  have hT0 : 0 < T := sub_pos.mpr ht'
  set μ := min μ₁ μ₂ with hμ
  have hμ0 : 0 < μ := lt_min m1 m4
  have hμ1 : μ ≤ 1 := (min_le_left _ _).trans m2
  have hμα : ∀ i, μ ≤ α i := fun i => (min_le_left _ _).trans (m3 i)
  have hμβ : ∀ i, μ ≤ β i := fun i => (min_le_right _ _).trans (m6 i)
  set δ := min A₀ A₁ with hδ
  have hδ0 : 0 < δ := lt_min hA₀ hA₁
  have hδA0 : δ ≤ A₀ := min_le_left _ _
  have hδA1 : δ ≤ A₁ := min_le_right _ _
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by linarith)
  set Λ := Λ₁ + Λ₂ + S + T with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set k₀ := ra / Real.pi with hk₀
  set k₁ := rb / Real.pi with hk₁
  have hk₀0 : 0 < k₀ := by positivity
  have hk₁0 : 0 < k₁ := div_pos (hra.trans_le hrb) hpi
  obtain ⟨B, g, c, R, hB, hg, hc, hR, H⟩ := t3b_norm (k₀ := k₀) (Λ := Λ)
    (μ := μ / 2) (δ := δ) (τ := 1 - A₀ - A₁) hk₀0 hΛ0 (by positivity) (by linarith) hδ0 (by linarith)
  have hB0 : 0 < B := by linarith
  obtain ⟨Ci, hCi, HI⟩ := t3b_inv (c := c) (R := R) (B := B) (g := g) hc hR hB0 hg
  set A := Λ + k₁ * (2 * B + 1 / g) with hAdef
  set V := 4 * (1 + (2 * B) ^ 2) * k₁ + 8 * (Λ * B) + 4 * (A * B) with hV
  have hAA : 0 ≤ A := by positivity
  have hV0 : 0 ≤ V := by positivity
  set M := 1 / S + 1 / T with hM
  have hM0 : 0 < M := by positivity
  set K := (Real.sqrt (8 * B * V / (k₀ * μ ^ 2)) + 2 * B) * Real.sqrt M with hK
  have hK0 : 0 ≤ K := by positivity
  set G₁ := Real.exp (-((2 * B + 1 / g + S / k₀ + 2 * B) / μ)) with hG₁
  set G₂ := Real.exp (-((2 * B + 1 / g + T / k₀ + 2 * B) / μ)) with hG₂
  have hG₁0 : 0 < G₁ := Real.exp_pos _
  have hG₂0 : 0 < G₂ := Real.exp_pos _
  set J := M * (4 + 3 * (2 * B) + 1 / g) with hJ
  have hJ0 : 0 ≤ J := by positivity
  set ρ := 2 * B * (K / G₁ + K / G₂ + 2 * K / g + J) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  refine ⟨2 * (Ci * (K / c + M * Real.pi)) + (2 * ρ + 1) / c, min 1 (min (μ / 2) (δ / 2) / M),
    by positivity, min_le_left _ _, by positivity, ?_⟩
  clear_value ρ J G₁ G₂ K M V A k₁ k₀ Λ δ μ S T
  intro r hr l hl h hh x y a b cfg n1 n2 z hz e0 e1 x' y' a' b' cfg' n3 n4 z' hz' e0' e1' ξ υ hξ hυ
    eξ eυ
  have hr0 : 0 < r := hra.trans_le hr.1
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hMh : M * h ≤ min (μ / 2) (δ / 2) := by
    have := hh.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hM0] at this; linarith only [this]
  set k := r / Real.pi with hk
  have hs1 : ∀ i, s i = k * ∑ j, β j * Real.log (y j - x i) + a := cfg.hs
  have ht1 : ∀ j, t j = k * ∑ i, α i * Real.log (y j - x i) + b := cfg.ht
  have hs2 : ∀ i, (Fin.cons (s 0 - l * S) s : Fin (n + 2) → ℝ) i =
      k * ∑ j, cut β (h / T) j * Real.log (y' j - x' i) + a' := cfg'.hs
  have ht2 : ∀ j, (Fin.cons (t 0 - l * T) t : Fin (m + 2) → ℝ) j =
      k * ∑ i, cut α (h / S) i * Real.log (y' j - x' i) + b' := cfg'.ht
  have hkk₀ : k₀ ≤ k := by rw [hk, hk₀]; gcongr; exact hr.1
  have hkk₁ : k ≤ k₁ := by rw [hk, hk₁]; gcongr; exact hr.2
  have hk0 : 0 < k := hk₀0.trans_le hkk₀
  set d := h / S with hdd
  set e := h / T with hee
  have hd0 : 0 < d := by positivity
  have he0 : 0 < e := by positivity
  have hde : d + e = M * h := by rw [hdd, hee, hM]; ring
  clear_value d e k
  have hdε : d ≤ M * h := by linarith only [hde, he0]
  have heε : e ≤ M * h := by linarith only [hde, hd0]
  have hε1 : M * h ≤ 1 := hMh.trans ((min_le_left _ _).trans (by linarith only [hμ1]))
  have hdμ : d ≤ μ / 2 := hdε.trans (hMh.trans (min_le_left _ _))
  have heμ : e ≤ μ / 2 := heε.trans (hMh.trans (min_le_left _ _))
  have hdδ : d ≤ δ / 2 := hdε.trans (hMh.trans (min_le_right _ _))
  have heδ : e ≤ δ / 2 := heε.trans (hMh.trans (min_le_right _ _))
  have hα0 : ∀ i, 0 ≤ α i := fun i => hμ0.le.trans (hμα i)
  have hβ0 : ∀ i, 0 ≤ β i := fun i => hμ0.le.trans (hμβ i)
  have hcα := t3b_cut_nonneg hμα hμ0.le hd0.le hdμ
  have hcβ := t3b_cut_nonneg hμβ hμ0.le he0.le heμ
  have hcα' := t3b_cut_succ hμα hμ0.le hdμ
  have hcβ' := t3b_cut_succ hμβ hμ0.le heμ
  have hlS : 0 < l * S := mul_pos hl.1 hS0
  have hlT : 0 < l * T := mul_pos hl.1 hT0
  have hlS1 : l * S ≤ S := mul_le_of_le_one_left hS0.le hl.2
  have hlT1 : l * T ≤ T := mul_le_of_le_one_left hT0.le hl.2
  have hsΛ : ∀ i, |s i| ≤ Λ := fun i => (l2 i).trans (by linarith only [hΛ, l3, hS0, hT0])
  have htΛ : ∀ i, |t i| ≤ Λ := fun i => (l4 i).trans (by linarith only [hΛ, l1, hS0, hT0])
  have hsn : |s 0 - l * S| ≤ Λ := (abs_sub _ _).trans (by
    rw [abs_of_pos hlS]; linarith only [l2 0, hlS1, hΛ, l3, hT0])
  have htn : |t 0 - l * T| ≤ Λ := (abs_sub _ _).trans (by
    rw [abs_of_pos hlT]; linarith only [l4 0, hlT1, hΛ, l1, hS0])
  have ms := t3b_cons_mono hd.s_mono (by linarith only [hlS] : s 0 - l * S < s 0)
  have mt := t3b_cons_mono hd.t_mono (by linarith only [hlT] : t 0 - l * T < t 0)
  have xm : ∀ i, x i ≤ x 0 := fun i => t3b_mono_x hr0 hβ0 hd.s_mono cfg (Fin.zero_le i)
  have ym : ∀ i, y 0 ≤ y i := fun i => t3b_mono_y hr0 hα0 hd.t_mono cfg (Fin.zero_le i)
  have xm' : ∀ i j, i ≤ j → x' j ≤ x' i := fun i j hij => t3b_mono_x hr0 hcβ ms cfg' hij
  have ym' : ∀ i j, i ≤ j → y' i ≤ y' j := fun i j hij => t3b_mono_y hr0 hcα mt cfg' hij
  have one_le : ∀ {N : ℕ} (i : Fin (N + 1)), (1 : Fin (N + 2)) ≤ i.succ := fun i => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_le_succ_iff]; exact Fin.zero_le i
  have hδA : (0 : ℝ) ≤ δ / 2 := by positivity
  obtain ⟨hx, hy, hgap, hbox⟩ := H k a b α s x β t y hkk₀ hα0 hβ0 hd.α_sum hd.β_sum
    cfg.gap hs1 ht1 hsΛ htΛ (fun i => ⟨i, by linarith only [hμα i, hμ0], le_rfl⟩)
    (fun i => ⟨i, by linarith only [hμβ i, hμ0], le_rfl⟩) n1 n2
  have hgap0 : ∀ i j, g ≤ y j - x i := fun i j =>
    hgap i j (by linarith only [hμα i, hμ0]) (by linarith only [hμβ j, hμ0])
  obtain ⟨z1, z2, z3⟩ := hbox 0 0 (by linarith only [hμα 0, hμ0]) (by linarith only [hμβ 0, hμ0])
    (le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => by rw [if_pos (xm i), mul_zero])) hδA)
    (le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => by rw [if_pos (ym i), mul_zero])) hδA)
    z A₀ A₁ hz e0 e1 hδA0 hδA1 le_rfl
  have ca1 : ∑ i, cut α d i = 1 := by rw [t3b_sum_cut_one, hd.α_sum]
  have cb1 : ∑ i, cut β e i = 1 := by rw [t3b_sum_cut_one, hd.β_sum]
  have hμα1 : μ / 2 ≤ cut α d 1 := hcα' 0
  have hμβ1 : μ / 2 ≤ cut β e 1 := hcβ' 0
  obtain ⟨hx', hy', hgap', hbox'⟩ := H k a' b' _ _ x' _ _ y' hkk₀ hcα hcβ ca1 cb1
    cfg'.gap hs2 ht2
    (Fin.cases (by simpa using hsn) fun i => by simpa using hsΛ i)
    (Fin.cases (by simpa using htn) fun i => by simpa using htΛ i)
    (Fin.cases ⟨1, hμα1, xm' _ _ (Fin.zero_le _)⟩ fun i => ⟨i.succ, hcα' i, le_rfl⟩)
    (Fin.cases ⟨1, hμβ1, ym' _ _ (Fin.zero_le _)⟩ fun i => ⟨i.succ, hcβ' i, le_rfl⟩) n3 n4
  have hgap1 : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)), g ≤ y' j.succ - x' i.succ := fun i j => hgap' _ _ (hcα' i) (hcβ' j)
  have ite1 : ∀ (P : Prop) [Decidable P], (if P then (0 : ℝ) else 1) ≤ 1 := fun P _ => by
    split_ifs <;> norm_num
  obtain ⟨z4, z5, z6⟩ := hbox' 1 1 hμα1 hμβ1
    (by
      rw [t3b_sum_cut α d (fun l => if x' l ≤ x' 1 then (0 : ℝ) else 1)]
      rw [Finset.sum_eq_zero fun i _ => by rw [if_pos (xm' _ _ (one_le i)), mul_zero]]
      rw [if_pos (le_refl (x' 1))]
      have := mul_le_mul_of_nonneg_left (ite1 (x' 0 ≤ x' 1)) hd0.le
      linarith only [this, hdδ])
    (by
      rw [t3b_sum_cut β e (fun l => if y' 1 ≤ y' l then (0 : ℝ) else 1)]
      rw [Finset.sum_eq_zero fun i _ => by rw [if_pos (ym' _ _ (one_le i)), mul_zero]]
      rw [if_pos (le_refl (y' 1))]
      have := mul_le_mul_of_nonneg_left (ite1 (y' 1 ≤ y' 0)) he0.le
      linarith only [this, heδ])
    z' A₀ A₁ hz' e0' e1' hδA0 hδA1 le_rfl
  have h2B : ∀ p q : ℝ, |p| ≤ B → |q| ≤ B → q - p ≤ 2 * B := fun p q h1 h2 => by
    linarith only [(abs_le.mp h1).1, (abs_le.mp h2).2]
  -- the two constants
  have ha : |a| ≤ A := by
    have h1 := t3b_avg hβ0 hd.β_sum fun j => t3b_log_abs hg (hgap0 0 j) (h2B _ _ (hx 0) (hy j))
    have h2 : a = s 0 - k * ∑ j, β j * Real.log (y j - x 0) := by linarith only [hs1 0]
    rw [h2, hAdef]
    refine (abs_sub _ _).trans (add_le_add (hsΛ 0) ?_)
    rw [abs_mul, abs_of_pos hk0]
    exact mul_le_mul hkk₁ h1 (abs_nonneg _) hk₁0.le
  have hb : |b| ≤ A := by
    have h1 := t3b_avg hα0 hd.α_sum fun j => t3b_log_abs hg (hgap0 j 0) (h2B _ _ (hx j) (hy 0))
    have h2 : b = t 0 - k * ∑ j, α j * Real.log (y 0 - x j) := by linarith only [ht1 0]
    rw [h2, hAdef]
    refine (abs_sub _ _).trans (add_le_add (htΛ 0) ?_)
    rw [abs_mul, abs_of_pos hk0]
    exact mul_le_mul hkk₁ h1 (abs_nonneg _) hk₁0.le
  have hquad := t3b_quad hk0.le hB hα0 hβ0 hd.α_sum hd.β_sum hcα hcβ hd0.le hdε he0.le heε cfg.gap
    hs1 ht1 cfg'.gap hs2 ht2 hx hy hx' hy' (hsΛ 0) (htΛ 0) hsn htn ha hb n1 n2 n3 n4
  have hquad' := hquad.trans (mul_le_mul_of_nonneg_left (by rw [hV]; gcongr :
    4 * (1 + (2 * B) ^ 2) * k + 8 * (Λ * B) + 4 * (A * B) ≤ V) (hd0.le.trans hdε))
  have hcl := t3b_close hk₀0 hkk₀ hB hμ0 hμα hμβ hd.α_sum hd.β_sum hd0.le hdε he0.le heε hε1 hV0
    hx' hy' n1 n2 n3 n4 hquad'
  have hDe : (Real.sqrt (8 * B * V / (k₀ * μ ^ 2)) + 2 * B) * Real.sqrt (M * h) =
      K * Real.sqrt h := by rw [Real.sqrt_mul hM0.le, hK]; ring
  rw [hDe] at hcl
  obtain ⟨cx, cy⟩ := hcl
  set σ := Real.sqrt h with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hh0
  have hσσ : σ * σ = h := Real.mul_self_sqrt hh0.le
  have hσ1 : σ ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hhσ : h ≤ σ := hσσ.symm.le.trans (mul_le_of_le_one_left hσ0.le hσ1)
  have hDn : 0 ≤ K * σ := by positivity
  -- the new atoms
  have hw1 : x' 1 ≤ x' 0 := xm' _ _ (Fin.zero_le _)
  have hv1 : y' 0 ≤ y' 1 := ym' _ _ (Fin.zero_le _)
  have hwv := cfg'.gap 0 0
  have hbrn := t3b_br_neg hw1 hwv hv1
  set br := Real.log (y' 0 - x' 0) - Real.log (y' 1 - x' 0) - Real.log (y' 0 - x' 1) +
    Real.log (y' 1 - x' 1) with hbr
  have E1 : k * (∑ j, β j * Real.log (y' j.succ - x' 0) - ∑ j, β j * Real.log (y' j.succ - x' 1) +
      e * br) = -(l * S) := by
    have q0 := hs2 0
    have q1 := hs2 1
    rw [t3b_sum_cut β e (fun j => Real.log (y' j - x' 0))] at q0
    rw [t3b_sum_cut β e (fun j => Real.log (y' j - x' 1))] at q1
    have r0 : (Fin.cons (s 0 - l * S) s : Fin (n + 2) → ℝ) 0 = s 0 - l * S := rfl
    have r1 : (Fin.cons (s 0 - l * S) s : Fin (n + 2) → ℝ) 1 = s 0 := rfl
    rw [r0] at q0
    rw [r1] at q1
    rw [hbr]
    linear_combination q1 - q0
  have E2 : k * (∑ i, α i * Real.log (y' 0 - x' i.succ) - ∑ i, α i * Real.log (y' 1 - x' i.succ) +
      d * br) = -(l * T) := by
    have q0 := ht2 0
    have q1 := ht2 1
    rw [t3b_sum_cut α d (fun j => Real.log (y' 0 - x' j))] at q0
    rw [t3b_sum_cut α d (fun j => Real.log (y' 1 - x' j))] at q1
    have r0 : (Fin.cons (t 0 - l * T) t : Fin (m + 2) → ℝ) 0 = t 0 - l * T := rfl
    have r1 : (Fin.cons (t 0 - l * T) t : Fin (m + 2) → ℝ) 1 = t 0 := rfl
    rw [r0] at q0
    rw [r1] at q1
    rw [hbr]
    linear_combination q1 - q0
  have F1 : k * (∑ j, β j * Real.log (y j - ξ) - ∑ j, β j * Real.log (y j - x 0)) = -(l * S) := by
    linear_combination eξ + hs1 0
  have F2 : k * (∑ i, α i * Real.log (υ - x i) - ∑ i, α i * Real.log (y 0 - x i)) = -(l * T) := by
    linear_combination eυ + ht1 0
  have hξB : |ξ| ≤ B := abs_le.mpr ⟨by linarith only [(abs_le.mp (hx 0)).1, hξ.1],
    by linarith only [(abs_le.mp (hy 0)).2, hξ.2]⟩
  have hυB : |υ| ≤ B := abs_le.mpr ⟨by linarith only [(abs_le.mp (hx 0)).1, hυ.1],
    by linarith only [(abs_le.mp (hy 0)).2, hυ.2]⟩
  obtain ⟨X1, X2⟩ := t3b_side (y := y) (Y := fun j => y' j.succ) (p := x 0) (P := x' 1) (ξ := ξ)
    (w := x' 0) (q := e * br) (U := 2 * B) hk₀0 hkk₀ hg (by linarith only [hB]) hμ0 hDn hlS.le hlS1 hμβ
    hd.β_sum cy (cx 0) (fun j => hgap0 0 j) (fun j => hgap1 0 j) (fun j => h2B _ _ (hx 0) (hy j))
    (fun j => h2B _ _ (hx' _) (hy' _)) (fun j => by linarith only [hξ.2, ym j])
    (fun j => sub_pos.mpr (cfg'.gap _ _)) (fun j => h2B _ _ hξB (hy j))
    (fun j => h2B _ _ (hx' _) (hy' _)) (mul_nonpos_of_nonneg_of_nonpos he0.le hbrn) F1 E1
  obtain ⟨Y1, Y2⟩ := t3b_side (y := fun i => -x i) (Y := fun i => -x' i.succ) (p := -y 0)
    (P := -y' 1) (ξ := -υ) (w := -y' 0) (q := d * br) (U := 2 * B) hk₀0 hkk₀ hg (by linarith only [hB]) hμ0
    hDn hlT.le hlT1 hμα hd.α_sum
    (fun i => by rw [neg_sub_neg, abs_sub_comm]; exact cx i)
    (by rw [neg_sub_neg, abs_sub_comm]; exact cy 0)
    (fun j => by rw [neg_sub_neg]; exact hgap0 j 0) (fun j => by rw [neg_sub_neg]; exact hgap1 j 0)
    (fun j => by rw [neg_sub_neg]; exact h2B _ _ (hx j) (hy 0))
    (fun j => by rw [neg_sub_neg]; exact h2B _ _ (hx' _) (hy' _))
    (fun j => by rw [neg_sub_neg]; linarith only [hυ.1, xm j])
    (fun j => by rw [neg_sub_neg]; exact sub_pos.mpr (cfg'.gap _ _))
    (fun j => by rw [neg_sub_neg]; exact h2B _ _ (hx j) hυB)
    (fun j => by rw [neg_sub_neg]; exact h2B _ _ (hx' _) (hy' _))
    (mul_nonpos_of_nonneg_of_nonpos hd0.le hbrn)
    (by simp_rw [neg_sub_neg]; exact F2) (by simp_rw [neg_sub_neg]; exact E2)
  rw [neg_sub_neg] at Y1 Y2
  rw [← hG₁] at X1 X2
  rw [← hG₂] at Y1 Y2
  have hKG₁ : K * σ / G₁ = K / G₁ * σ := by ring
  have hKG₂ : K * σ / G₂ = K / G₂ * σ := by ring
  have hKg : 2 * (K * σ) / g = 2 * K / g * σ := by ring
  rw [hKG₁, hKg] at X1 X2
  rw [hKG₂, hKg] at Y1 Y2
  have p1 : 0 ≤ K / G₁ * σ := by positivity
  have p2 : 0 ≤ K / G₂ * σ := by positivity
  have p3 : 0 ≤ J * σ := by positivity
  have hρσ : ρ * σ = 2 * B * (K / G₁ * σ + K / G₂ * σ + 2 * K / g * σ + J * σ) := by rw [hρ]; ring
  have hle : ∀ u, u ≤ K / G₁ * σ + K / G₂ * σ + 2 * K / g * σ + J * σ → 2 * B * u ≤ ρ * σ :=
    fun u hu => by rw [hρσ]; exact mul_le_mul_of_nonneg_left hu (by linarith only [hB0])
  have hbrb : h ^ 2 ≤ y' 0 - x' 0 → -(e * br) ≤ J * σ ∧ -(d * br) ≤ J * σ := by
    intro hq
    have t1 : 0 < y' 1 - x' 0 := by linarith only [hwv, hv1]
    have t2 : 0 < y' 0 - x' 1 := by linarith only [hwv, hw1]
    rw [hJ]
    exact ⟨t3b_br hh0 hh1 hM0.le he0.le heε hg (by linarith only [hB0]) hq t1 (h2B _ _ (hx' _) (hy' _)) t2
        (h2B _ _ (hx' _) (hy' _)) (hgap1 0 0) (h2B _ _ (hx' _) (hy' _)),
      t3b_br hh0 hh1 hM0.le hd0.le hdε hg (by linarith only [hB0]) hq t1 (h2B _ _ (hx' _) (hy' _)) t2
        (h2B _ _ (hx' _) (hy' _)) (hgap1 0 0) (h2B _ _ (hx' _) (hy' _))⟩
  -- the angles
  have hεσ : M * h ≤ M * σ := by gcongr
  have I0 := t3b_sum_shift hα0 hd.α_sum hc z4 hd0.le (hdε.trans hεσ) hDn cx e0 e0'
  have I1 := t3b_sum_shift hβ0 hd.β_sum hc z4 he0.le (heε.trans hεσ) hDn cy e1 e1'
  have HE := HI α x β y (x 0) (y 0) (K * σ / c + M * σ * Real.pi) z z' hα0 hβ0 hd.α_sum hd.β_sum
    xm ym hx hy (hx 0) (hy 0) (hgap0 0 0) (by positivity) z1 z2 z3 z4 z5 z6 I0 I1
  have fin := t3b_angle (h₂ := h ^ 2) (ρ := ρ * σ) hc z1 z4 HE (by positivity) (by positivity)
    (hx' 0) (hy' 0) hwv (by positivity) (X1.trans (hle _ (by linarith only [p2, p3])))
    (Y1.trans (hle _ (by linarith only [p1, p3]))) (fun hq => by
      obtain ⟨b1, b2⟩ := hbrb hq
      exact ⟨X2.trans (hle _ (by linarith only [p2, b1])), Y2.trans (hle _ (by linarith only [p1, b2]))⟩)
  refine fin.trans ?_
  have hh2 : h ^ 2 ≤ σ := by
    rw [sq]; exact (mul_le_of_le_one_left hh0.le hh1).trans hhσ
  have w1 : (2 * (ρ * σ) + h ^ 2) / c ≤ (2 * ρ + 1) / c * σ := by
    rw [div_mul_eq_mul_div]
    gcongr
    linarith only [hh2]
  have w2 : 2 * (Ci * (K * σ / c + M * σ * Real.pi)) = 2 * (Ci * (K / c + M * Real.pi)) * σ := by ring
  rw [w2]
  linarith only [w1]

theorem t3b_cut_pos {n : ℕ} {α : Fin (n + 1) → ℝ} {d : ℝ} (h : ∀ i, 0 < α i) (hd0 : 0 < d)
    (hd : d < α 0) : ∀ i, 0 < cut α d i := by
  refine Fin.cases (by simpa [cut] using hd0) fun i => ?_
  simp only [cut, Fin.cons_succ]
  split_ifs with hi
  · linarith
  · exact h i

theorem t3b_shift_log {ι : Type} [Fintype ι] {β u v : ι → ℝ} {k L a : ℝ} (hβ : ∑ j, β j = 1)
    (hL : 0 < L) (hu : ∀ j, 0 < u j) (hv : ∀ j, v j = L * u j) :
    k * ∑ j, β j * Real.log (v j) + (a - k * Real.log L) = k * ∑ j, β j * Real.log (u j) + a := by
  have : ∀ j, β j * Real.log (v j) = β j * Real.log L + β j * Real.log (u j) := fun j => by
    rw [hv j, Real.log_mul hL.ne' (hu j).ne']; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hβ]
  ring

set_option maxHeartbeats 2000000 in
theorem cluster_stab {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {s' t' ra rb : ℝ}
    (hd : Dat α s β t) (hs' : s' < s 0) (ht' : t' < t 0) (hra : 0 < ra) (hrb : ra ≤ rb)
    {X₀ : Plane} (hX₀ : X₀ ∈ Tri) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ r ∈ Icc ra rb, ∀ l ∈ Ioc (0 : ℝ) 1, ∀ h ∈ Ioo 0 h₀,
      ∀ (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) (a b : ℝ), Cfg r α s x β t y a b →
      ∀ z : ℂ, 0 < z.im → Xm α x β y z = X₀ →
      ∀ (x' : Fin (n + 2) → ℝ) (y' : Fin (m + 2) → ℝ) (a' b' : ℝ),
        Cfg r (cut α (h / (s 0 - s'))) (Fin.cons (s 0 - l * (s 0 - s')) s) x'
          (cut β (h / (t 0 - t'))) (Fin.cons (t 0 - l * (t 0 - t')) t) y' a' b' →
      ∀ z' : ℂ, 0 < z'.im →
        Xm (cut α (h / (s 0 - s'))) x' (cut β (h / (t 0 - t'))) y' z' = X₀ →
      ∀ ξ υ : ℝ, ξ ∈ Ioo (x 0) (y 0) → υ ∈ Ioo (x 0) (y 0) →
        r / Real.pi * ∑ j, β j * Real.log (y j - ξ) + a = s 0 - l * (s 0 - s') →
        r / Real.pi * ∑ i, α i * Real.log (υ - x i) + b = t 0 - l * (t 0 - t') →
      |(Complex.arg (z' - (y' 0 : ℂ)) - Complex.arg (z' - (x' 0 : ℂ))) / Real.pi -
        max 0 ((Complex.arg (z - (υ : ℂ)) - Complex.arg (z - (ξ : ℂ))) / Real.pi)| ≤
        C * h ^ (1 / 3 : ℝ) := by
  obtain ⟨hX1, hX2, hX3⟩ := hX₀
  obtain ⟨C, h₀, hh₀, hh₁, hC, H⟩ := t3b_core hd hs' ht' hra hrb hX1 hX2 hX3
  have hS0 : 0 < s 0 - s' := sub_pos.mpr hs'
  have hT0 : 0 < t 0 - t' := sub_pos.mpr ht'
  refine ⟨C, min h₀ (min (α 0 * (s 0 - s')) (β 0 * (t 0 - t'))),
    lt_min hh₀ (lt_min (mul_pos (hd.α_pos 0) hS0) (mul_pos (hd.β_pos 0) hT0)), ?_⟩
  intro r hr l hl h hh x y a b cfg z hz hzX x' y' a' b' cfg' z' hz' hzX' ξ υ hξ hυ eξ eυ
  obtain ⟨hh0, hh2⟩ := hh
  obtain ⟨hh3, hh4⟩ := lt_min_iff.mp hh2
  obtain ⟨hh5, hh6⟩ := lt_min_iff.mp hh4
  have cα := t3b_cut_pos hd.α_pos (div_pos hh0 hS0) (by rwa [div_lt_iff₀ hS0])
  have cβ := t3b_cut_pos hd.β_pos (div_pos hh0 hT0) (by rwa [div_lt_iff₀ hT0])
  have ca1 : ∑ i, cut α (h / (s 0 - s')) i = 1 := by rw [t3b_sum_cut_one, hd.α_sum]
  have cb1 : ∑ i, cut β (h / (t 0 - t')) i = 1 := by rw [t3b_sum_cut_one, hd.β_sum]
  obtain ⟨L, u, hL, n1, n2⟩ := t3b_gauge_ex hd.α_pos hd.β_pos hd.α_sum hd.β_sum cfg.gap
  obtain ⟨L', u', hL', n3, n4⟩ := t3b_gauge_ex cα cβ ca1 cb1 cfg'.gap
  obtain ⟨z1, z2⟩ := t3b_Xm hzX
  obtain ⟨z3, z4⟩ := t3b_Xm hzX'
  have him : ∀ (L u : ℝ) (z : ℂ), 0 < L → 0 < z.im → 0 < ((L : ℂ) * z + (u : ℂ)).im :=
    fun L u z h1 h2 => by simpa using mul_pos h1 h2
  have hxy : ∀ i, x i < y 0 ∧ x 0 < y 0 := fun i => ⟨cfg.gap i 0, cfg.gap 0 0⟩
  have hr0 : 0 < r := hra.trans_le hr.1
  have xm : ∀ i, x i ≤ x 0 := fun i =>
    t3b_mono_x hr0 (fun j => (hd.β_pos j).le) hd.s_mono cfg (Fin.zero_le i)
  have ym : ∀ i, y 0 ≤ y i := fun i =>
    t3b_mono_y hr0 (fun j => (hd.α_pos j).le) hd.t_mono cfg (Fin.zero_le i)
  have key := H r hr l hl h ⟨hh0, hh3⟩ _ _ _ _ (t3b_gauge (u := u) hd.α_sum hd.β_sum hL cfg) n1 n2
    ((L : ℂ) * z + (u : ℂ)) (him L u z hL hz) (by simp_rw [t3b_arg_aff hL]; exact z1)
    (by simp_rw [t3b_arg_aff hL]; exact z2) _ _ _ _ (t3b_gauge (u := u') ca1 cb1 hL' cfg') n3 n4
    ((L' : ℂ) * z' + (u' : ℂ)) (him L' u' z' hL' hz') (by simp_rw [t3b_arg_aff hL']; exact z3)
    (by simp_rw [t3b_arg_aff hL']; exact z4) (L * ξ + u) (L * υ + u)
    ⟨by nlinarith [hξ.1], by nlinarith [hξ.2]⟩ ⟨by nlinarith [hυ.1], by nlinarith [hυ.2]⟩
    (by
      rw [← eξ]
      exact t3b_shift_log hd.β_sum hL (fun j => by linarith [hξ.2, ym j]) (fun j => by ring))
    (by
      rw [← eυ]
      exact t3b_shift_log hd.α_sum hL (fun j => by linarith [hυ.1, xm j]) (fun j => by ring))
  rw [t3b_arg_aff hL, t3b_arg_aff hL, t3b_arg_aff hL', t3b_arg_aff hL'] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge hh0 (hh3.le.trans hh₁) (by norm_num)


theorem t4_sum {n : ℕ} (α : Fin (n + 1) → ℝ) (d : ℝ) (k : Fin n) :
    ∑ i with i < k.succ.succ, cut α d i = ∑ i with i < k.succ, α i := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := n)]
  have h1 : (1 : Fin (n + 2)) < k.succ.succ := by simp [Fin.lt_def]
  simp [cut, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.succ_ne_zero, h1]
  ring

/-- T4a: exact effect of a cut on the piecewise linear function -/
theorem pl_cut {n : ℕ} {α s : Fin (n + 1) → ℝ} {d σ q : ℝ} (hd : 0 < d) (hd' : d < α 0)
    (hα : ∀ i, 0 < α i) (hq : 0 ≤ q) :
    pl (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) q + (s 0 - σ) * d =
      pl α s q + (s 0 - σ) * max (d - q) 0 := by
  have e0 : ∑ i with i < (0 : Fin (n + 2)), cut α d i = 0 := by simp
  have e1 : ∑ i with i < (0 : Fin (n + 1)).succ, cut α d i = d := by
    simp only [Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp [cut, Fin.succ_lt_succ_iff]
  have e2 : ∑ i with i < (0 : Fin (n + 1)), α i = 0 := by simp
  unfold pl
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := n), e0, e1, e2]
  have h1 : ∀ k : Fin n, (Fin.cons σ s : Fin (n + 2) → ℝ) k.succ.succ *
      min (max (q - ∑ i with i < k.succ.succ, cut α d i) 0) (cut α d k.succ.succ) =
      s k.succ * min (max (q - ∑ i with i < k.succ, α i) 0) (α k.succ) := by
    intro k
    rw [t4_sum]
    simp [cut, Fin.succ_ne_zero]
  simp_rw [h1]
  have h2 : (Fin.cons σ s : Fin (n + 2) → ℝ) 0 = σ := rfl
  have h3 : (Fin.cons σ s : Fin (n + 2) → ℝ) (Fin.succ 0) = s 0 := rfl
  have h4 : cut α d 0 = d := rfl
  have h5 : cut α d (Fin.succ 0) = α 0 - d := by simp [cut]
  rw [h2, h3, h4, h5, sub_zero, max_eq_left hq]
  rcases le_total q d with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : q - d ≤ 0),
      min_eq_left (by linarith : (0 : ℝ) ≤ α 0 - d), min_eq_left (by linarith : q ≤ α 0),
      max_eq_left (by linarith : 0 ≤ d - q)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ q - d),
      max_eq_right (by linarith : d - q ≤ 0)]
    rcases le_total q (α 0) with h' | h'
    · rw [min_eq_left (by linarith : q - d ≤ α 0 - d), min_eq_left h']; ring
    · rw [min_eq_right (by linarith : α 0 - d ≤ q - d), min_eq_right h']; ring

theorem t4_cut_pos {n : ℕ} {α : Fin (n + 1) → ℝ} {d : ℝ} (hα : ∀ i, 0 < α i) (h1 : 0 < d)
    (h2 : d < α 0) : ∀ i, 0 < cut α d i := by
  intro i
  refine Fin.cases h1 (fun k => ?_) i
  simp only [cut, Fin.cons_succ]
  split_ifs
  · linarith
  · exact hα k

theorem t4_cut_sum {n : ℕ} (α : Fin (n + 1) → ℝ) (d : ℝ) : ∑ i, cut α d i = ∑ i, α i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := n)]
  simp [cut, Fin.succ_ne_zero]
  ring

theorem t4_cons_mono {n : ℕ} {s : Fin (n + 1) → ℝ} {σ : ℝ} (hs : StrictMono s) (h : σ < s 0) :
    StrictMono (Fin.cons σ s : Fin (n + 2) → ℝ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  refine Fin.cases h (fun k => ?_) i
  exact hs (Fin.castSucc_lt_succ (i := k))

/-- T4a': a cut of admissible data is admissible -/
theorem dat_cut {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {d d' σ τ : ℝ}
    (hd : Dat α s β t) (h1 : 0 < d) (h2 : d < α 0) (h3 : 0 < d') (h4 : d' < β 0)
    (h5 : σ < s 0) (h6 : τ < t 0) :
    Dat (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) (cut β d') (Fin.cons τ t : Fin (m + 2) → ℝ) where
  α_pos := t4_cut_pos hd.α_pos h1 h2
  β_pos := t4_cut_pos hd.β_pos h3 h4
  α_sum := (t4_cut_sum α d).trans hd.α_sum
  β_sum := (t4_cut_sum β d').trans hd.β_sum
  s_mono := t4_cons_mono hd.s_mono h5
  t_mono := t4_cons_mono hd.t_mono h6

theorem t4_open : IsOpen Tri := by
  have h1 : IsOpen {X : Plane | 0 < X 0} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {X : Plane | 0 < X 1} := isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {X : Plane | X 0 + X 1 < 1} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

theorem t4_closure {X : Plane} (hX : X ∈ closure Tri) : 0 ≤ X 0 ∧ 0 ≤ X 1 ∧ X 0 + X 1 ≤ 1 := by
  have h1 : IsClosed {X : Plane | 0 ≤ X 0} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {X : Plane | 0 ≤ X 1} := isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {X : Plane | X 0 + X 1 ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have h4 : Tri ⊆ {X : Plane | 0 ≤ X 0} ∩ ({X : Plane | 0 ≤ X 1} ∩ {X : Plane | X 0 + X 1 ≤ 1}) :=
    fun Y hY => ⟨hY.1.le, hY.2.1.le, hY.2.2.le⟩
  exact closure_minimal h4 (h1.inter (h2.inter h3)) hX

theorem t4_frontier {X : Plane} (hX : X ∈ frontier Tri) :
    0 ≤ X 0 ∧ 0 ≤ X 1 ∧ (X 0 + X 1 = 1 ∨ (X 0 + X 1 ≠ 1 ∧ (X 0 = 0 ∨ X 1 = 0))) := by
  rw [frontier, t4_open.interior_eq] at hX
  obtain ⟨h1, h2, h3⟩ := t4_closure hX.1
  refine ⟨h1, h2, ?_⟩
  by_cases h : X 0 + X 1 = 1
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    by_contra hn
    push Not at hn
    exact hX.2 ⟨lt_of_le_of_ne h1 (Ne.symm hn.1), lt_of_le_of_ne h2 (Ne.symm hn.2),
      lt_of_le_of_ne h3 h⟩

/-- T4a'': the trace is raised by at most `e` near the corner and unchanged elsewhere -/
theorem trc_cut {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {d d' σ τ e c : ℝ}
    (hd : Dat α s β t) (h1 : 0 < d) (h2 : d < α 0) (h3 : 0 < d') (h4 : d' < β 0)
    (h5 : (s 0 - σ) * d = e) (h6 : (t 0 - τ) * d' = e) (he : 0 ≤ e) :
    ∀ X ∈ frontier Tri,
      |trc (c + e) (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) (cut β d')
        (Fin.cons τ t : Fin (m + 2) → ℝ) X - trc c α s β t X| ≤ e := by
  intro X hX
  obtain ⟨hx, hy, h⟩ := t4_frontier hX
  have ha1 : α 0 ≤ 1 := by
    rw [← hd.α_sum]
    exact Finset.single_le_sum (f := α) (fun i _ => (hd.α_pos i).le) (Finset.mem_univ 0)
  have hb1 : β 0 ≤ 1 := by
    rw [← hd.β_sum]
    exact Finset.single_le_sum (f := β) (fun i _ => (hd.β_pos i).le) (Finset.mem_univ 0)
  have hσ : 0 ≤ s 0 - σ := by
    by_contra hn; push Not at hn; nlinarith
  have hτ : 0 ≤ t 0 - τ := by
    by_contra hn; push Not at hn; nlinarith
  unfold trc
  rcases h with h | ⟨h, h'⟩
  · have a := pl_cut (s := s) (σ := σ) (q := 1) h1 h2 hd.α_pos zero_le_one
    have b := pl_cut (s := t) (σ := τ) (q := 1) h3 h4 hd.β_pos zero_le_one
    rw [max_eq_right (by linarith : d - 1 ≤ 0), mul_zero, add_zero, h5] at a
    rw [max_eq_right (by linarith : d' - 1 ≤ 0), mul_zero, add_zero, h6] at b
    rw [if_pos h, if_pos h, ← a, ← b]
    have : X 1 = 1 - X 0 := by linarith
    rw [this]
    refine le_trans (le_of_eq ?_) he
    rw [abs_eq_zero]; ring
  · have a := pl_cut (s := s) (σ := σ) h1 h2 hd.α_pos hx
    have b := pl_cut (s := t) (σ := τ) h3 h4 hd.β_pos hy
    rw [h5] at a
    rw [h6] at b
    rw [if_neg h, if_neg h]
    have ma : 0 ≤ (s 0 - σ) * max (d - X 0) 0 := mul_nonneg hσ (le_max_right _ _)
    have mb : 0 ≤ (t 0 - τ) * max (d' - X 1) 0 := mul_nonneg hτ (le_max_right _ _)
    have ma' : (s 0 - σ) * max (d - X 0) 0 ≤ e := by
      rw [← h5]; exact mul_le_mul_of_nonneg_left (max_le (by linarith) h1.le) hσ
    have mb' : (t 0 - τ) * max (d' - X 1) 0 ≤ e := by
      rw [← h6]; exact mul_le_mul_of_nonneg_left (max_le (by linarith) h3.le) hτ
    rcases h' with h' | h'
    · have : (s 0 - σ) * max (d - X 0) 0 = e := by
        rw [h', sub_zero, max_eq_left h1.le, h5]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have : (t 0 - τ) * max (d' - X 1) 0 = e := by
        rw [h', sub_zero, max_eq_left h3.le, h6]
      exact abs_le.mpr ⟨by linarith, by linarith⟩


/-! ### Elementary lemmas for the corner flip -/

theorem fl_diff_comb (h : ℝ) (m : ℕ) : ∀ (F G P Q : ℝ → ℝ) (t : ℝ),
    diff h m (fun s => F s - G s - P s + Q s) t =
      diff h m F t - diff h m G t - diff h m P t + diff h m Q t := by
  induction m with
  | zero => intro F G P Q t; rfl
  | succ m ih =>
    intro F G P Q t
    simp only [diff]
    rw [← ih]
    congr 1
    funext s; ring

theorem fl_diff_first {h : ℝ} (m : ℕ) : ∀ (F : ℝ → ℝ) (t e : ℝ),
    (∀ j : ℕ, 1 ≤ j → j ≤ m → |F (t + j * h)| ≤ e) →
      |diff h m F t - (-1) ^ m * F t| ≤ (2 ^ m - 1) * e := by
  induction m with
  | zero => intro F t e _; simp [diff]
  | succ m ih =>
    intro F t e H
    have h1 := ih (fun s => F (s + h) - F s) t (2 * e) (fun j hj hjm => by
      have a := H j hj (by omega)
      have b := H (j + 1) (by omega) (by omega)
      have e1 : t + ((j + 1 : ℕ) : ℝ) * h = t + j * h + h := by push_cast; ring
      rw [e1] at b
      have := abs_sub (F (t + j * h + h)) (F (t + j * h))
      calc |F (t + j * h + h) - F (t + j * h)| ≤ |F (t + j * h + h)| + |F (t + j * h)| := this
        _ ≤ 2 * e := by linarith)
    have h2 := H 1 le_rfl (by omega)
    simp only [Nat.cast_one, one_mul] at h2
    simp only [diff]
    have e2 : diff h m (fun s => F (s + h) - F s) t - (-1) ^ (m + 1) * F t =
        (diff h m (fun s => F (s + h) - F s) t - (-1) ^ m * (F (t + h) - F t)) +
          (-1) ^ m * F (t + h) := by rw [pow_succ]; ring
    rw [e2]
    have h3 : |(-1 : ℝ) ^ m * F (t + h)| ≤ e := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h2
    refine (abs_add_le _ _).trans ?_
    have : (2 ^ (m + 1) - 1) * e = (2 ^ m - 1) * (2 * e) + e := by rw [pow_succ]; ring
    rw [this]
    linarith

/-- the overlap identity for four corner arcs -/
theorem fl_overlap {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    max 0 (b - a) - max 0 (b' - a) - max 0 (b - a') + max 0 (b' - a') =
      max 0 (min a b' - max a' b) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- choice of the critical parameter for a decreasing function that drops -/
theorem fl_select {T : ℝ → ℝ} (hT : AntitoneOn T (Icc 1 (7 / 5)))
    (hdrop : T (12 / 10) < T (11 / 10)) :
    ∃ r₀ τ c : ℝ, r₀ ∈ Icc (11 / 10 : ℝ) (12 / 10) ∧ 0 < c ∧ τ ≤ T (11 / 10) ∧
      (∀ r ∈ Icc (1 : ℝ) (7 / 5), r₀ < r → T r ≤ τ) ∧
      (∀ r ∈ Icc (1 : ℝ) (7 / 5), r < r₀ → τ + c * (r₀ - r) ≤ T r) := by
  set c := 5 * (T (11 / 10) - T (12 / 10)) with hc
  have hc0 : 0 < c := by simp only [hc]; linarith
  let J : Set ℝ := Icc (11 / 10) (12 / 10)
  have hJ : ∀ r ∈ J, r ∈ Icc (1 : ℝ) (7 / 5) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let G : ℝ → ℝ := fun r => T r + c * r
  have hbdd : BddBelow (G '' J) := by
    refine ⟨T (12 / 10) + c, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have := hT (hJ r hr) (by norm_num : (12 / 10 : ℝ) ∈ Icc (1 : ℝ) (7 / 5)) hr.2
    have h2 : c * 1 ≤ c * r := mul_le_mul_of_nonneg_left (by linarith [hr.1]) hc0.le
    simp only [G]; linarith
  have hne : (G '' J).Nonempty := ⟨_, 11 / 10, ⟨le_rfl, by norm_num⟩, rfl⟩
  set M := sInf (G '' J) with hM
  have hseq : ∀ n : ℕ, ∃ r ∈ J, G r < M + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
      (show sInf (G '' J) < M + 1 / ((n : ℝ) + 1) by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact ⟨r, hr, h⟩
  choose q hq hqM using hseq
  obtain ⟨r₀, hr₀, f, hf, hlim⟩ := isCompact_Icc.tendsto_subseq hq
  have hMle : ∀ r ∈ J, M ≤ G r := fun r hr => csInf_le hbdd ⟨r, hr, rfl⟩
  have hM2 := hMle (12 / 10) ⟨by norm_num, le_rfl⟩
  have hM1 := hMle (11 / 10) ⟨le_rfl, by norm_num⟩
  simp only [G] at hM1 hM2
  refine ⟨r₀, M - c * r₀, c, hr₀, hc0, ?_, ?_, ?_⟩
  · have : c * (11 / 10) ≤ c * r₀ := mul_le_mul_of_nonneg_left hr₀.1 hc0.le
    linarith
  · intro r hr hlt
    have h1 : Tendsto (fun n => M + 1 / ((f n : ℝ) + 1) - c * q (f n)) atTop
        (𝓝 (M + 0 - c * r₀)) :=
      ((tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hf.tendsto_atTop))).sub (hlim.const_mul c)
    rw [add_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
    have h2 := hT (hJ _ (hq (f n))) hr hn.le
    have h3 := hqM (f n)
    simp only [G] at h3
    linarith
  · intro r hr hlt
    by_cases h : 11 / 10 ≤ r
    · have := hMle r ⟨h, by linarith [hr₀.2]⟩
      simp only [G] at this
      linarith
    · push Not at h
      have h2 := hT hr (by norm_num : (11 / 10 : ℝ) ∈ Icc (1 : ℝ) (7 / 5)) h.le
      have h3 : c * (11 / 10 - r) ≤ c * (1 / 10) :=
        mul_le_mul_of_nonneg_left (by linarith [hr.1]) hc0.le
      have h4 : c * (1 / 10) = (T (11 / 10) - T (12 / 10)) / 2 := by simp only [hc]; ring
      nlinarith

/-- summing one-sided increments -/
theorem fl_sum {S om : ℕ → ℝ} {e : ℝ} (he : 0 ≤ e) (h0 : ∀ k, 0 ≤ om k) (h1 : ∀ k, om k ≤ 1)
    (hf : |S 1 - S 0| ≤ e) (N : ℕ)
    (hi : ∀ k, 1 ≤ k → k < N + 1 → e * om (k + 1) ≤ S (k + 1) - S k ∧ S (k + 1) - S k ≤ e * om k) :
    ∀ k, k ≤ N → |S (k + 1) - S 0 - e * ∑ j ∈ Finset.range (k + 1), om (j + 1)| ≤ 2 * e := by
  have hf' := abs_le.mp hf
  have key : ∀ k, k ≤ N → S (k + 1) - S 0 ≤ e + e * ∑ j ∈ Finset.range (k + 1), om (j + 1) -
      e * om (k + 1) ∧ -e + e * ∑ j ∈ Finset.range (k + 1), om (j + 1) - e * om 1 ≤
        S (k + 1) - S 0 := by
    intro k
    induction k with
    | zero => intro _; simp only [zero_add, Finset.sum_range_one]; exact ⟨by linarith [hf'.2], by linarith [hf'.1]⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b⟩ := ih (by omega)
      obtain ⟨c, d⟩ := hi (k + 1) (by omega) (by omega)
      rw [Finset.sum_range_succ _ (k + 1), mul_add]
      constructor <;> linarith
  intro k hk
  obtain ⟨a, b⟩ := key k hk
  have c := mul_nonneg he (h0 (k + 1))
  have d := mul_le_mul_of_nonneg_left (h1 1) he
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- logarithmic potential on the left of its atoms -/
noncomputable def lpot {n : ℕ} (k a : ℝ) (γ q : Fin (n + 1) → ℝ) (w : ℝ) : ℝ :=
  k * ∑ j, γ j * Real.log (q j - w) + a

section lpot
variable {n : ℕ} {k a : ℝ} {γ q : Fin (n + 1) → ℝ}

theorem lpot_sub (w w' : ℝ) : lpot k a γ q w - lpot k a γ q w' =
    k * ∑ j, γ j * (Real.log (q j - w) - Real.log (q j - w')) := by
  simp only [lpot, mul_sub, Finset.sum_sub_distrib]; ring

theorem lpot_term (hk : 0 < k) (hγ : ∀ j, 0 < γ j) (hq : ∀ j, q 0 ≤ q j) {w w' : ℝ}
    (h : w ≤ w') (h' : w' < q 0) :
    k * (γ 0 * (Real.log (q 0 - w) - Real.log (q 0 - w'))) ≤
      lpot k a γ q w - lpot k a γ q w' := by
  rw [lpot_sub]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  refine Finset.single_le_sum (f := fun j => γ j * (Real.log (q j - w) - Real.log (q j - w')))
    (fun j _ => mul_nonneg (hγ j).le (sub_nonneg.mpr (Real.log_le_log ?_ ?_))) (Finset.mem_univ 0)
  · linarith [hq j]
  · linarith

theorem lpot_anti (hk : 0 < k) (hγ : ∀ j, 0 < γ j) (hq : ∀ j, q 0 ≤ q j) {w w' : ℝ}
    (h : w < w') (h' : w' < q 0) : lpot k a γ q w' < lpot k a γ q w := by
  have h1 := lpot_term (a := a) hk hγ hq h.le h'
  have h2 : Real.log (q 0 - w') < Real.log (q 0 - w) := Real.log_lt_log (by linarith) (by linarith)
  have := mul_pos hk (mul_pos (hγ 0) (sub_pos.mpr h2))
  linarith

theorem lpot_le_of_le (hk : 0 < k) (hγ : ∀ j, 0 < γ j) (hq : ∀ j, q 0 ≤ q j) {w w' : ℝ}
    (hw : w < q 0) (h : lpot k a γ q w' ≤ lpot k a γ q w) : w ≤ w' := by
  by_contra hn
  push Not at hn
  exact absurd (lpot_anti (a := a) hk hγ hq hn hw) (not_lt.mpr h)

/-- distance to the nearest atom from the value -/
theorem lpot_dist (hk : 0 < k) (hγ : ∀ j, 0 < γ j) (hq : ∀ j, q 0 ≤ q j) {w w' : ℝ}
    (h : w ≤ w') (h' : w' < q 0) :
    (q 0 - w) * Real.exp (-((lpot k a γ q w - lpot k a γ q w') / (k * γ 0))) ≤ q 0 - w' := by
  have h1 := lpot_term (a := a) hk hγ hq h h'
  have hkg : 0 < k * γ 0 := mul_pos hk (hγ 0)
  have h2 : Real.log (q 0 - w) - Real.log (q 0 - w') ≤
      (lpot k a γ q w - lpot k a γ q w') / (k * γ 0) := by
    rw [le_div_iff₀ hkg]; linarith
  have h3 : 0 < q 0 - w := by linarith
  have h4 : 0 < q 0 - w' := by linarith
  rw [← Real.log_le_log_iff (mul_pos h3 (Real.exp_pos _)) h4, Real.log_mul h3.ne'
    (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- the value moves at a bounded rate away from the atoms -/
theorem lpot_rate (hk : 0 < k) (hγ : ∀ j, 0 < γ j) (hγ1 : ∑ j, γ j = 1) (hq : ∀ j, q 0 ≤ q j)
    {w w' κ : ℝ} (hκ : 0 < κ) (h : w ≤ w') (h' : w' < q 0) (hw : κ ≤ q 0 - w) :
    min (κ / 2) (κ * (lpot k a γ q w - lpot k a γ q w') / (2 * k)) ≤ w' - w := by
  by_cases hc : κ / 2 ≤ w' - w
  · exact (min_le_left _ _).trans hc
  · push Not at hc
    refine (min_le_right _ _).trans ?_
    have h1 : lpot k a γ q w - lpot k a γ q w' ≤ k * (2 * (w' - w) / κ) := by
      rw [lpot_sub]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      calc ∑ j, γ j * (Real.log (q j - w) - Real.log (q j - w'))
          ≤ ∑ j, γ j * (2 * (w' - w) / κ) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hγ j).le
            have p1 : 0 < q j - w' := by linarith [hq j]
            have p2 : 0 < q j - w := by linarith
            rw [← Real.log_div p2.ne' p1.ne']
            have p3 := Real.log_le_sub_one_of_pos (div_pos p2 p1)
            have p4 : (q j - w) / (q j - w') - 1 = (w' - w) / (q j - w') := by
              field_simp; ring
            rw [p4] at p3
            refine p3.trans ?_
            rw [div_le_div_iff₀ p1 hκ]
            nlinarith [hq j]
        _ = 2 * (w' - w) / κ := by rw [← Finset.sum_mul, hγ1, one_mul]
    rw [div_le_iff₀ (by positivity)]
    have h2 : κ * (k * (2 * (w' - w) / κ)) = (w' - w) * (2 * k) := by field_simp
    nlinarith

theorem lpot_cont (hq : ∀ j, q 0 ≤ q j) : ContinuousOn (lpot k a γ q) (Iio (q 0)) := by
  unfold lpot
  refine (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
    ((continuousOn_const.sub continuousOn_id).log fun w (hw : w < q 0) => ?_))).add continuousOn_const
  have := hq j
  exact (by linarith : (0 : ℝ) < q j - w).ne'

/-- every lower value is taken between a point and the nearest atom -/
theorem lpot_exists (hk : 0 < k) (hγ : ∀ j, 0 < γ j) (hq : ∀ j, q 0 ≤ q j) {w₀ σ : ℝ}
    (hw : w₀ < q 0) (hσ : σ < lpot k a γ q w₀) : ∃ w ∈ Ioo w₀ (q 0), lpot k a γ q w = σ := by
  have hkg : 0 < k * γ 0 := mul_pos hk (hγ 0)
  let e := (q 0 - w₀) * Real.exp (-((lpot k a γ q w₀ - σ + 1) / (k * γ 0)))
  have hq0 : 0 < q 0 - w₀ := by linarith
  have he : 0 < e := mul_pos hq0 (Real.exp_pos _)
  have he1 : e < q 0 - w₀ := by
    have : Real.exp (-((lpot k a γ q w₀ - σ + 1) / (k * γ 0))) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact neg_neg_of_pos (div_pos (by linarith) hkg)
    nlinarith
  have h1 := lpot_term (a := a) hk hγ hq (by linarith : w₀ ≤ q 0 - e) (by linarith)
  have h2 : Real.log (q 0 - (q 0 - e)) = Real.log (q 0 - w₀) -
      (lpot k a γ q w₀ - σ + 1) / (k * γ 0) := by
    rw [sub_sub_cancel, Real.log_mul hq0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [h2, sub_sub_cancel, ← mul_assoc, mul_div_cancel₀ _ hkg.ne'] at h1
  have h3 : lpot k a γ q (q 0 - e) < σ := by linarith
  have h4 := intermediate_value_Ioo' (by linarith : w₀ ≤ q 0 - e)
    ((lpot_cont (k := k) (a := a) (γ := γ) hq).mono fun x hx => by
      simp only [mem_Iio]; linarith [hx.2])
  obtain ⟨w, hw1, hw2⟩ := h4 ⟨h3, hσ⟩
  exact ⟨w, ⟨hw1.1, by linarith [hw1.2]⟩, hw2⟩

end lpot


/-! ### The front of slopes at the corner -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-315938.R1.H1.lean (via LTS Wiki)
/-- comparison with ordered determinants, adapted from the equal case above -/
theorem fl_comparison {Ω : Set Plane} {a b : Plane → ℝ} {K : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ha_cont : ContinuousOn a (closure Ω)) (hb_cont : ContinuousOn b (closure Ω))
    (ha_conv : ConvexOn ℝ Ω a)
    (ha_sm : ContDiffOn ℝ ∞ a Ω) (hb_sm : ContDiffOn ℝ ∞ b Ω)
    (hdet_eq : ∀ x ∈ Ω, (hessian b x).det ≤ (hessian a x).det)
    (hdet_pos : ∀ x ∈ Ω, 0 < (hessian a x).det)
    (hbdy : ∀ y ∈ frontier Ω, a y - b y ≤ K) :
    ∀ x ∈ Ω, a x - b x ≤ K := by
  intro x hx
  have hcl_comp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hcl_ne : (closure Ω).Nonempty := ⟨x, subset_closure hx⟩
  have hq_cont : Continuous (fun z : Plane => z 0 ^ 2 + z 1 ^ 2) := by fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ closure Ω, z 0 ^ 2 + z 1 ^ 2 ≤ R := by
    obtain ⟨z₀, _, hz₀⟩ := hcl_comp.exists_isMaxOn hcl_ne hq_cont.continuousOn
    exact ⟨z₀ 0 ^ 2 + z₀ 1 ^ 2, fun z hz => hz₀ hz⟩
  have hR_nn : 0 ≤ R := le_trans (by positivity) (hR x (subset_closure hx))
  suffices hstep : ∀ ε : ℝ, 0 < ε → a x - b x ≤ K + ε * R by
    by_contra hlt
    push Not at hlt
    set δ := a x - b x - K
    have hδ : 0 < δ := by linarith
    have h := hstep (δ / (2 * (R + 1))) (by positivity)
    have hmul : δ / (2 * (R + 1)) * R ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  intro ε hε
  let g : Plane → ℝ := fun z => a z - b z + ε * (z 0 ^ 2 + z 1 ^ 2)
  have hg_cont : ContinuousOn g (closure Ω) :=
    (ha_cont.sub hb_cont).add (continuousOn_const.mul hq_cont.continuousOn)
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hcl_comp.exists_isMaxOn hcl_ne hg_cont
  have hx₀_not_in : x₀ ∉ Ω := by
    intro hx₀_in
    have ha_at : ContDiffAt ℝ ∞ a x₀ := ha_sm.contDiffAt (ho.mem_nhds hx₀_in)
    have hb_at : ContDiffAt ℝ ∞ b x₀ := hb_sm.contDiffAt (ho.mem_nhds hx₀_in)
    have ha2 : ContDiffAt ℝ 2 a x₀ := ha_at.of_le (by decide)
    have hb2 : ContDiffAt ℝ 2 b x₀ := hb_at.of_le (by decide)
    have hg_lmax : IsLocalMax g x₀ := by
      filter_upwards [ho.mem_nhds hx₀_in] with z hz
      exact hx₀_max (subset_closure hz)
    have hpd : ∀ u v : ℝ,
        2 * ε * (u ^ 2 + v ^ 2) ≤
          (hessian b x₀ 0 0 - hessian a x₀ 0 0) * u ^ 2 +
          2 * (hessian b x₀ 0 1 - hessian a x₀ 0 1) * u * v +
          (hessian b x₀ 1 1 - hessian a x₀ 1 1) * v ^ 2 := by
      intro u v
      let h : Plane := ![u, v]
      have hh0 : h 0 = u := rfl
      have hh1 : h 1 = v := rfl
      obtain ⟨hda, _, hd2a⟩ := sndFDeriv_line h ha_at
      obtain ⟨hdb, _, hd2b⟩ := sndFDeriv_line h hb_at
      let qL : ℝ → ℝ := fun r => ε * ((x₀ 0 + r * h 0) ^ 2 + (x₀ 1 + r * h 1) ^ 2)
      have hqL_d1 : ∀ r : ℝ, HasDerivAt qL
          (2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1)) r := by
        intro r
        have h0 : HasDerivAt (fun t : ℝ => (x₀ 0 + t * h 0) ^ 2)
            (2 * (x₀ 0 + r * h 0) * h 0) r := by
          have hl : HasDerivAt (fun t : ℝ => x₀ 0 + t * h 0) (1 * h 0) r :=
            ((hasDerivAt_id r).mul_const (h 0)).const_add (x₀ 0)
          have hp : HasDerivAt (fun t : ℝ => (x₀ 0 + t * h 0) ^ 2)
              (((2 : ℕ) : ℝ) * (x₀ 0 + r * h 0) ^ (2 - 1) * (1 * h 0)) r := hl.pow 2
          have heq : ((2 : ℕ) : ℝ) * (x₀ 0 + r * h 0) ^ (2 - 1) * (1 * h 0) =
              2 * (x₀ 0 + r * h 0) * h 0 := by norm_num
          rwa [heq] at hp
        have h1 : HasDerivAt (fun t : ℝ => (x₀ 1 + t * h 1) ^ 2)
            (2 * (x₀ 1 + r * h 1) * h 1) r := by
          have hl : HasDerivAt (fun t : ℝ => x₀ 1 + t * h 1) (1 * h 1) r :=
            ((hasDerivAt_id r).mul_const (h 1)).const_add (x₀ 1)
          have hp : HasDerivAt (fun t : ℝ => (x₀ 1 + t * h 1) ^ 2)
              (((2 : ℕ) : ℝ) * (x₀ 1 + r * h 1) ^ (2 - 1) * (1 * h 1)) r := hl.pow 2
          have heq : ((2 : ℕ) : ℝ) * (x₀ 1 + r * h 1) ^ (2 - 1) * (1 * h 1) =
              2 * (x₀ 1 + r * h 1) * h 1 := by norm_num
          rwa [heq] at hp
        have htot : HasDerivAt qL (ε * (2 * (x₀ 0 + r * h 0) * h 0 + 2 * (x₀ 1 + r * h 1) * h 1)) r :=
          (h0.add h1).const_mul ε
        have heq : ε * (2 * (x₀ 0 + r * h 0) * h 0 + 2 * (x₀ 1 + r * h 1) * h 1) =
            2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1) := by ring
        rwa [heq] at htot
      have hqL_d2 : HasDerivAt (deriv qL) (2 * ε * (h 0 ^ 2 + h 1 ^ 2)) 0 := by
        have hlin : HasDerivAt
            (fun r : ℝ => 2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1))
            (2 * ε * (h 0 ^ 2 + h 1 ^ 2)) 0 := by
          have ha0 : HasDerivAt (fun r : ℝ => (x₀ 0 + r * h 0) * h 0) (h 0 * h 0) 0 := by
            have hl : HasDerivAt (fun r : ℝ => x₀ 0 + r * h 0) (1 * h 0) 0 :=
              ((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_add (x₀ 0)
            simpa using hl.mul_const (h 0)
          have ha1 : HasDerivAt (fun r : ℝ => (x₀ 1 + r * h 1) * h 1) (h 1 * h 1) 0 := by
            have hl : HasDerivAt (fun r : ℝ => x₀ 1 + r * h 1) (1 * h 1) 0 :=
              ((hasDerivAt_id (0 : ℝ)).mul_const (h 1)).const_add (x₀ 1)
            simpa using hl.mul_const (h 1)
          have htot : HasDerivAt
              (fun r : ℝ => 2 * ε * ((x₀ 0 + r * h 0) * h 0 + (x₀ 1 + r * h 1) * h 1))
              (2 * ε * (h 0 * h 0 + h 1 * h 1)) 0 := (ha0.add ha1).const_mul (2 * ε)
          have heq : 2 * ε * (h 0 * h 0 + h 1 * h 1) = 2 * ε * (h 0 ^ 2 + h 1 ^ 2) := by ring
          rwa [heq] at htot
        exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (hqL_d1 r).deriv)
      have hgL_eq : (fun r : ℝ => g (x₀ + r • h)) =
          fun r => a (x₀ + r • h) - b (x₀ + r • h) + qL r := by
        ext r; simp [g, qL]
      have hgL_max : IsLocalMax (fun r : ℝ => g (x₀ + r • h)) 0 := by
        simpa [IsLocalMax, IsMaxFilter, zero_smul, add_zero] using
          (tendsto_line_zero x₀ h).eventually hg_lmax
      have hgL_diff : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ => g (x₀ + t • h)) r := by
        rw [hgL_eq]
        filter_upwards [hda, hdb] with r hra hrb
        exact (hra.sub hrb).add (hqL_d1 r).differentiableAt
      have hgL_d1 : deriv (fun t : ℝ => g (x₀ + t • h)) =ᶠ[𝓝 (0 : ℝ)]
          fun r => deriv (fun t => a (x₀ + t • h)) r -
            deriv (fun t => b (x₀ + t • h)) r + deriv qL r := by
        rw [hgL_eq]
        filter_upwards [hda, hdb] with r hra hrb
        exact ((hra.hasDerivAt.sub hrb.hasDerivAt).add (hqL_d1 r).differentiableAt.hasDerivAt).deriv
      have hgL_d2 : HasDerivAt (deriv (fun t : ℝ => g (x₀ + t • h)))
          (fderiv ℝ (fderiv ℝ a) x₀ h h - fderiv ℝ (fderiv ℝ b) x₀ h h +
            2 * ε * (h 0 ^ 2 + h 1 ^ 2)) 0 :=
        ((hd2a.sub hd2b).add hqL_d2).congr_of_eventuallyEq hgL_d1
      have hle0 := second_deriv_nonpos_of_isLocalMax hgL_max hgL_diff hgL_d2
      rw [sndFDeriv_eq_quad h ha_at, sndFDeriv_eq_quad h hb_at, hh0, hh1] at hle0
      linarith
    have ha_psd : ∀ u v : ℝ,
        0 ≤ hessian a x₀ 0 0 * u ^ 2 + 2 * hessian a x₀ 0 1 * u * v + hessian a x₀ 1 1 * v ^ 2 := by
      intro u v
      let h : Plane := ![u, v]
      have hnn := sndFDeriv_nonneg_of_convex ho hx₀_in ha_conv ha_sm h
      rw [sndFDeriv_eq_quad h ha_at] at hnn
      have hh0 : h 0 = u := rfl
      have hh1 : h 1 = v := rfl
      rw [hh0, hh1] at hnn
      linarith
    have hasym : hessian a x₀ 1 0 = hessian a x₀ 0 1 := by
      unfold hessian
      exact (ha2.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)
    have hbsym : hessian b x₀ 1 0 = hessian b x₀ 0 1 := by
      unfold hessian
      exact (hb2.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)
    have hdetA : (hessian a x₀).det = hessian a x₀ 0 0 * hessian a x₀ 1 1 - hessian a x₀ 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, hasym]; ring
    have hdetB : (hessian b x₀).det = hessian b x₀ 0 0 * hessian b x₀ 1 1 - hessian b x₀ 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, hbsym]; ring
    have hstrict := det_strict_mono_2x2 ha_psd (by rw [← hdetA]; exact hdet_pos x₀ hx₀_in) hε hpd
    have hdet_eq0 := hdet_eq x₀ hx₀_in
    rw [hdetA, hdetB] at hdet_eq0
    have hrew : (hessian a x₀ 0 0 + (hessian b x₀ 0 0 - hessian a x₀ 0 0)) *
        (hessian a x₀ 1 1 + (hessian b x₀ 1 1 - hessian a x₀ 1 1)) -
        (hessian a x₀ 0 1 + (hessian b x₀ 0 1 - hessian a x₀ 0 1)) ^ 2 =
        hessian b x₀ 0 0 * hessian b x₀ 1 1 - hessian b x₀ 0 1 ^ 2 := by ring
    linarith
  have hx₀_fr : x₀ ∈ frontier Ω := by
    rw [frontier, ho.interior_eq]
    exact ⟨hx₀_cl, hx₀_not_in⟩
  have hgx : g x ≤ g x₀ := hx₀_max (subset_closure hx)
  have hq_nn : 0 ≤ ε * (x 0 ^ 2 + x 1 ^ 2) := by positivity
  have hbdy0 : a x₀ - b x₀ ≤ K := hbdy x₀ hx₀_fr
  have hq0 : ε * (x₀ 0 ^ 2 + x₀ 1 ^ 2) ≤ ε * R :=
    mul_le_mul_of_nonneg_left (hR x₀ hx₀_cl) hε.le
  dsimp [g] at hgx
  linarith

theorem Wf_im {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) :
    (Wf α x z).im = 1 / Real.pi * ∑ i, α i * Complex.arg (z - (x i : ℂ)) := by
  simp [Wf, Complex.log_im]

theorem Wf_re {n : ℕ} (α x : Fin n → ℝ) (z : ℂ) :
    (Wf α x z).re = 1 / Real.pi * ∑ i, α i * Real.log ‖z - (x i : ℂ)‖ := by
  simp [Wf, Complex.log_re]

section front

variable {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}

theorem fl_y (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) (j : Fin (m + 1)) :
    y 0 ≤ y j := by
  by_contra hn
  push Not at hn
  have h1 := hc.ht 0
  have h2 := hc.ht j
  have h3 : t 0 ≤ t j := hd.t_mono.monotone (Fin.zero_le j)
  have h4 : ∑ i, α i * Real.log (y j - x i) < ∑ i, α i * Real.log (y 0 - x i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => mul_lt_mul_of_pos_left
      (Real.log_lt_log (by linarith [hc.gap i j]) (by linarith)) (hd.α_pos i)
  have := mul_lt_mul_of_pos_left h4 (div_pos hr Real.pi_pos)
  linarith

theorem fl_x (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) (i : Fin (n + 1)) :
    x i ≤ x 0 := by
  by_contra hn
  push Not at hn
  have h1 := hc.hs 0
  have h2 := hc.hs i
  have h3 : s 0 ≤ s i := hd.s_mono.monotone (Fin.zero_le i)
  have h4 : ∑ j, β j * Real.log (y j - x i) < ∑ j, β j * Real.log (y j - x 0) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => mul_lt_mul_of_pos_left
      (Real.log_lt_log (by linarith [hc.gap i j]) (by linarith)) (hd.β_pos j)
  have := mul_lt_mul_of_pos_left h4 (div_pos hr Real.pi_pos)
  linarith

/-- the two slopes along the corner arc -/
noncomputable def F0 (r a : ℝ) (β y : Fin (m + 1) → ℝ) (w : ℝ) : ℝ := lpot (r / Real.pi) a β y w

noncomputable def F1 (r b : ℝ) (α x : Fin (n + 1) → ℝ) (w : ℝ) : ℝ :=
  lpot (r / Real.pi) b α (fun i => -x i) (-w)

theorem F0_x (hc : Cfg r α s x β t y a b) (i : Fin (n + 1)) : F0 r a β y (x i) = s i :=
  (hc.hs i).symm

theorem F1_eq (w : ℝ) : F1 r b α x w = r / Real.pi * ∑ i, α i * Real.log (w - x i) + b := by
  simp only [F1, lpot]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [neg_sub_neg]

theorem F1_y (hc : Cfg r α s x β t y a b) (j : Fin (m + 1)) : F1 r b α x (y j) = t j := by
  rw [F1_eq]; exact (hc.ht j).symm

/-- the approach to a point of the corner arc from above -/
noncomputable def up (w e : ℝ) : ℂ := (w : ℂ) + (e : ℂ) * Complex.I

theorem up_im (w e : ℝ) : (up w e).im = e := by simp [up]

theorem up_sub (w e q : ℝ) : up w e - (q : ℂ) = ((w - q : ℝ) : ℂ) + (e : ℂ) * Complex.I := by
  simp only [up]; push_cast; ring

theorem up_norm {w q : ℝ} (h : w ≠ q) :
    Tendsto (fun e : ℝ => Real.log ‖up w e - (q : ℂ)‖) (𝓝[>] 0) (𝓝 (Real.log |w - q|)) := by
  have h1 : ContinuousAt (fun e : ℝ => Real.log ‖up w e - (q : ℂ)‖) 0 := by
    refine ContinuousAt.log (by unfold up; fun_prop) ?_
    rw [up_sub]
    simpa [sub_eq_zero] using (by exact_mod_cast h : (w : ℂ) ≠ q)
  have h2 := h1.tendsto
  rw [up_sub] at h2
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem up_arg_pos {w q : ℝ} (h : q < w) :
    Tendsto (fun e : ℝ => Complex.arg (up w e - (q : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun e : ℝ => Complex.arg (up w e - (q : ℂ))) 0 := by
    have h3 : ContinuousAt (fun e : ℝ => up w e - (q : ℂ)) 0 := by unfold up; fun_prop
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) h3
    rw [up_sub, Complex.mem_slitPlane_iff]
    left; simp; linarith
  have h2 := h1.tendsto
  rw [up_sub] at h2
  simp only [Complex.ofReal_zero, zero_mul, add_zero,
    Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ w - q)] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem up_arg_neg {w q : ℝ} (h : w < q) :
    Tendsto (fun e : ℝ => Complex.arg (up w e - (q : ℂ))) (𝓝[>] 0) (𝓝 Real.pi) := by
  have h0 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := ((w - q : ℝ) : ℂ)) (by simp; linarith) (by simp)
  refine h0.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h3 : ContinuousAt (fun e : ℝ => up w e - (q : ℂ)) 0 := by unfold up; fun_prop
    have h2 := h3.tendsto
    rw [up_sub w 0] at h2
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with e he
    simp only [mem_setOf_eq, Complex.sub_im, up_im, Complex.ofReal_im, sub_zero]
    exact (le_of_lt he)

theorem up_X (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {w : ℝ}
    (hw : w ∈ Ioo (x 0) (y 0)) :
    Tendsto (fun e : ℝ => Xm α x β y (up w e)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simp only [Xm, Wf_im, Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply]
    have := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (up_arg_pos ((fl_x hr hd hc i).trans_lt hw.1)).const_mul (α i)).const_mul (1 / Real.pi)
    simpa using this
  · simp only [Xm, Wf_im, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    have := ((tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (up_arg_neg (hw.2.trans_le (fl_y hr hd hc j))).const_mul (β j)).const_mul
        (1 / Real.pi)).const_sub 1
    rw [← Finset.sum_mul, hd.β_sum, one_mul, one_div, inv_mul_cancel₀ Real.pi_ne_zero, sub_self]
      at this
    simpa using this

theorem up_P0 (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {w : ℝ}
    (hw : w ∈ Ioo (x 0) (y 0)) :
    Tendsto (fun e : ℝ => Pm r a b α x β y (up w e) 0) (𝓝[>] 0) (𝓝 (F0 r a β y w)) := by
  simp only [Pm, Wf_re, Matrix.cons_val_zero, F0, lpot]
  have := (((tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (up_norm (hw.2.trans_le (fl_y hr hd hc j)).ne).const_mul (β j)).const_mul
        (1 / Real.pi)).const_mul r).add_const a
  convert this using 2
  rw [← mul_assoc, mul_one_div]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by
    rw [abs_sub_comm, abs_of_pos (by linarith [hw.2.trans_le (fl_y hr hd hc j)])]

theorem up_P1 (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {w : ℝ}
    (hw : w ∈ Ioo (x 0) (y 0)) :
    Tendsto (fun e : ℝ => Pm r a b α x β y (up w e) 1) (𝓝[>] 0) (𝓝 (F1 r b α x w)) := by
  simp only [Pm, Wf_re, Matrix.cons_val_one, Matrix.cons_val_zero, F1_eq]
  have := (((tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (up_norm ((fl_x hr hd hc i).trans_lt hw.1).ne').const_mul (α i)).const_mul
        (1 / Real.pi)).const_mul r).add_const b
  convert this using 2
  rw [← mul_assoc, mul_one_div]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    rw [abs_of_pos (by linarith [(fl_x hr hd hc i).trans_lt hw.1])]

/-- near the corner arc the first coordinate is controlled by the second -/
theorem up_ratio (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {w : ℝ}
    (hw : w ∈ Ioo (x 0) (y 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Ioo (0 : ℝ) 1, 0 ≤ Xm α x β y (up w e) 0 ∧
      0 < Xm α x β y (up w e) 1 ∧ Xm α x β y (up w e) 0 ≤ C * Xm α x β y (up w e) 1 := by
  have hx0 : 0 < w - x 0 := by linarith [hw.1]
  have hy0 : 0 < y 0 - w := by linarith [hw.2]
  have hβ := hd.β_pos 0
  refine ⟨Real.pi * (y 0 - w + 1) / (2 * β 0 * (w - x 0)), by positivity, fun e he => ?_⟩
  have hsin : ∀ q : ℝ, Real.sin (Complex.arg (up w e - (q : ℂ))) = e / ‖up w e - (q : ℂ)‖ := by
    intro q
    rw [Complex.sin_arg]
    simp [up]
  have harg : ∀ q : ℝ, 0 < Complex.arg (up w e - (q : ℂ)) ∧ Complex.arg (up w e - (q : ℂ)) < Real.pi := by
    intro q
    have h1 : 0 < (up w e - (q : ℂ)).im := by simpa [up] using he.1
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h1.le) ?_, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
    · intro h; exact h1.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
    · intro h; exact h1.ne' (Complex.arg_eq_pi_iff.mp h).2
  have hX0 : Xm α x β y (up w e) 0 ≤ e / (2 * (w - x 0)) := by
    simp only [Xm, Wf_im, Matrix.cons_val_zero]
    have hterm : ∀ i, α i * Complex.arg (up w e - (x i : ℂ)) ≤
        α i * (Real.pi / 2 * (e / (w - x 0))) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (hd.α_pos i).le
      have hre : 0 < (up w e - (x i : ℂ)).re := by
        have := fl_x hr hd hc i
        simp [up]; linarith
      have h1 := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
      rw [abs_of_pos (harg (x i)).1] at h1
      have h2 := Real.mul_le_sin (harg (x i)).1.le h1
      rw [hsin] at h2
      have h3 : e / ‖up w e - (x i : ℂ)‖ ≤ e / (w - x 0) := by
        refine div_le_div_of_nonneg_left he.1.le hx0 ?_
        have := (Complex.abs_re_le_norm (up w e - (x i : ℂ)))
        have h4 : (up w e - (x i : ℂ)).re = w - x i := by simp [up]
        rw [h4, abs_of_pos (by linarith [fl_x hr hd hc i])] at this
        linarith [fl_x hr hd hc i]
      have h5 := h2.trans h3
      have hpi := Real.pi_pos
      have h6 : Complex.arg (up w e - (x i : ℂ)) =
          Real.pi / 2 * (2 / Real.pi * Complex.arg (up w e - (x i : ℂ))) := by field_simp
      rw [h6]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    calc 1 / Real.pi * ∑ i, α i * Complex.arg (up w e - (x i : ℂ))
        ≤ 1 / Real.pi * ∑ i, α i * (Real.pi / 2 * (e / (w - x 0))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
      _ = e / (2 * (w - x 0)) := by
          rw [← Finset.sum_mul, hd.α_sum, one_mul]
          field_simp
  have hX1 : β 0 * e / (Real.pi * (y 0 - w + 1)) ≤ Xm α x β y (up w e) 1 := by
    simp only [Xm, Wf_im, Matrix.cons_val_one, Matrix.cons_val_zero]
    have e1 : 1 - 1 / Real.pi * ∑ j, β j * Complex.arg (up w e - (y j : ℂ)) =
        1 / Real.pi * ∑ j, β j * (Real.pi - Complex.arg (up w e - (y j : ℂ))) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hd.β_sum]
      have := Real.pi_ne_zero
      field_simp
    rw [e1]
    have h1 : β 0 * (Real.pi - Complex.arg (up w e - (y 0 : ℂ))) ≤
        ∑ j, β j * (Real.pi - Complex.arg (up w e - (y j : ℂ))) :=
      Finset.single_le_sum (f := fun j => β j * (Real.pi - Complex.arg (up w e - (y j : ℂ))))
        (fun j _ => mul_nonneg (hd.β_pos j).le (by linarith [(harg (y j)).2])) (Finset.mem_univ 0)
    have h2 : e / (y 0 - w + 1) ≤ Real.pi - Complex.arg (up w e - (y 0 : ℂ)) := by
      have h3 := Real.sin_le (by linarith [(harg (y 0)).2] :
        0 ≤ Real.pi - Complex.arg (up w e - (y 0 : ℂ)))
      rw [Real.sin_pi_sub, hsin] at h3
      refine le_trans (div_le_div_of_nonneg_left he.1.le ?_ ?_) h3
      · rw [norm_pos_iff]; intro h
        have := congrArg Complex.im h
        simp [up] at this; linarith [he.1]
      · rw [up_sub]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_neg (by linarith), abs_of_pos he.1]
        linarith [he.2]
    calc β 0 * e / (Real.pi * (y 0 - w + 1)) = 1 / Real.pi * (β 0 * (e / (y 0 - w + 1))) := by
          have := Real.pi_ne_zero; field_simp
      _ ≤ 1 / Real.pi * ∑ j, β j * (Real.pi - Complex.arg (up w e - (y j : ℂ))) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 hβ.le).trans h1) (by positivity)
  have hpos : 0 < β 0 * e / (Real.pi * (y 0 - w + 1)) := by
    have := he.1; have := Real.pi_pos; positivity
  refine ⟨?_, hpos.trans_le hX1, ?_⟩
  · simp only [Xm, Wf_im, Matrix.cons_val_zero]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hd.α_pos i).le (harg (x i)).1.le)
  · refine hX0.trans ?_
    calc e / (2 * (w - x 0)) = Real.pi * (y 0 - w + 1) / (2 * β 0 * (w - x 0)) *
          (β 0 * e / (Real.pi * (y 0 - w + 1))) := by
          have := Real.pi_ne_zero; have := hβ.ne'; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hX1 (by have := Real.pi_pos; positivity)

end front


/-! ### Interface for the flip -/

/-- normalised configurations for all parameters, with the positions along the corner arc -/
structure Nrm {n m : ℕ} (α s : Fin (n + 1) → ℝ) (β t : Fin (m + 1) → ℝ) (X₀ : Plane)
    (x : ℝ → Fin (n + 1) → ℝ) (y : ℝ → Fin (m + 1) → ℝ) (a b : ℝ → ℝ) (ξ υ : ℝ → ℝ → ℝ) : Prop where
  dat : Dat α s β t
  mem : X₀ ∈ Tri
  cfg : ∀ r, 0 < r → Cfg r α s (x r) β t (y r) (a r) (b r)
  pt : ∀ r, 0 < r → Xm α (x r) β (y r) Complex.I = X₀
  ξ_mem : ∀ r, 0 < r → ∀ σ, σ < s 0 → ξ r σ ∈ Ioo (x r 0) (y r 0)
  ξ_eq : ∀ r, 0 < r → ∀ σ, σ < s 0 → F0 r (a r) β (y r) (ξ r σ) = σ
  υ_mem : ∀ r, 0 < r → ∀ τ, τ < t 0 → υ r τ ∈ Ioo (x r 0) (y r 0)
  υ_eq : ∀ r, 0 < r → ∀ τ, τ < t 0 → F1 r (b r) α (x r) (υ r τ) = τ

/-- the positive part of the arc from `p` to `q` seen from `i` -/
noncomputable def om0 (p q : ℝ) : ℝ :=
  max 0 ((Complex.arg (Complex.I - (q : ℂ)) - Complex.arg (Complex.I - (p : ℂ))) / Real.pi)

/-- second slope as a function of the first along the corner arc -/
noncomputable def Tf {n : ℕ} (α : Fin (n + 1) → ℝ) (x : ℝ → Fin (n + 1) → ℝ) (b : ℝ → ℝ)
    (ξ : ℝ → ℝ → ℝ) (r σ : ℝ) : ℝ := F1 r (b r) α (x r) (ξ r σ)


/-! ### Normalised configurations -/

theorem p1_regauge {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ}
    (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {z : ℂ} (hz : 0 < z.im) :
    Cfg r α s (fun i => (x i - z.re) / z.im) β t (fun j => (y j - z.re) / z.im)
      (a + r / Real.pi * Real.log z.im) (b + r / Real.pi * Real.log z.im) ∧
    Xm α (fun i => (x i - z.re) / z.im) β (fun j => (y j - z.re) / z.im) Complex.I =
      Xm α x β y z := by
  have hlog : ∀ i j, Real.log ((y j - z.re) / z.im - (x i - z.re) / z.im) =
      Real.log (y j - x i) - Real.log z.im := by
    intro i j
    rw [← sub_div, sub_sub_sub_cancel_right,
      Real.log_div (by linarith [hc.gap i j] : (0 : ℝ) < y j - x i).ne' hz.ne']
  have harg : ∀ q : ℝ, Complex.arg (Complex.I - (((q - z.re) / z.im : ℝ) : ℂ)) =
      Complex.arg (z - (q : ℂ)) := by
    intro q
    have h1 : z - (q : ℂ) = (z.im : ℂ) * (Complex.I - (((q - z.re) / z.im : ℝ) : ℂ)) := by
      apply Complex.ext
      · simp; field_simp; ring
      · simp
    rw [h1, Complex.arg_real_mul _ hz]
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, ?_⟩
  · exact (div_lt_div_iff_of_pos_right hz).mpr (by linarith [hc.gap i j])
  · simp only [hlog, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hd.β_sum, hc.hs i]; ring
  · simp only [hlog, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hd.α_sum, hc.ht j]; ring
  · funext i
    fin_cases i
    · simp only [Xm, Wf_im, harg, Fin.zero_eta, Matrix.cons_val_zero]
    · simp only [Xm, Wf_im, harg, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- P0 -/
theorem nrm_exists {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} (hd : Dat α s β t)
    {X₀ : Plane} (hX₀ : X₀ ∈ Tri) : ∃ x y a b ξ υ, Nrm α s β t X₀ x y a b ξ υ := by
  have key : ∀ r : ℝ, ∃ (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ) (a b : ℝ) (ξ υ : ℝ → ℝ), 0 < r →
      Cfg r α s x β t y a b ∧ Xm α x β y Complex.I = X₀ ∧
      (∀ σ, σ < s 0 → ξ σ ∈ Ioo (x 0) (y 0) ∧ F0 r a β y (ξ σ) = σ) ∧
      (∀ τ, τ < t 0 → υ τ ∈ Ioo (x 0) (y 0) ∧ F1 r b α x (υ τ) = τ) := by
    intro r
    by_cases hr : 0 < r
    · have hk : 0 < r / Real.pi := div_pos hr Real.pi_pos
      obtain ⟨x, y, a, b, h1, h2, h3⟩ :=
        config_exists hk hd.α_pos hd.β_pos hd.α_sum hd.β_sum s t
      have hc : Cfg r α s x β t y a b := ⟨h1, h2, h3⟩
      obtain ⟨u, -, -, hsurj⟩ := solve_cfg hr hd hc 0
      obtain ⟨z, hz, hzX⟩ := hsurj X₀ hX₀
      obtain ⟨hc', hX'⟩ := p1_regauge hd hc hz
      rw [hzX] at hX'
      set x' := fun i => (x i - z.re) / z.im
      set y' := fun j => (y j - z.re) / z.im
      set a' := a + r / Real.pi * Real.log z.im
      set b' := b + r / Real.pi * Real.log z.im
      have e1 : ∀ σ, ∃ w, σ < s 0 → w ∈ Ioo (x' 0) (y' 0) ∧ F0 r a' β y' w = σ := by
        intro σ
        by_cases h : σ < s 0
        · obtain ⟨w, hw, hw2⟩ := lpot_exists (a := a') hk hd.β_pos (fl_y hr hd hc') (hc'.gap 0 0)
            (σ := σ) (by have := F0_x hc' 0; unfold F0 at this; rw [this]; exact h)
          exact ⟨w, fun _ => ⟨hw, hw2⟩⟩
        · exact ⟨0, fun h' => absurd h' h⟩
      have e2 : ∀ τ, ∃ w, τ < t 0 → w ∈ Ioo (x' 0) (y' 0) ∧ F1 r b' α x' w = τ := by
        intro τ
        by_cases h : τ < t 0
        · obtain ⟨w, hw, hw2⟩ := lpot_exists (a := b') (q := fun i => -x' i) (w₀ := -y' 0) hk hd.α_pos
            (fun i => neg_le_neg (fl_x hr hd hc' i)) (neg_lt_neg (hc'.gap 0 0))
            (σ := τ) (by have := F1_y hc' 0; unfold F1 at this; rw [this]; exact h)
          refine ⟨-w, fun _ => ⟨⟨by linarith [hw.2], by linarith [hw.1]⟩, ?_⟩⟩
          simp only [F1, neg_neg]; exact hw2
        · exact ⟨0, fun h' => absurd h' h⟩
      choose ξ hξ using e1
      choose υ hυ using e2
      exact ⟨x', y', a', b', ξ, υ, fun _ => ⟨hc', hX', hξ, hυ⟩⟩
    · exact ⟨0, 0, 0, 0, 0, 0, fun h => absurd h hr⟩
  choose x y a b ξ υ h using key
  exact ⟨x, y, a, b, ξ, υ, hd, hX₀, fun r hr => (h r hr).1, fun r hr => (h r hr).2.1,
    fun r hr σ hσ => ((h r hr).2.2.1 σ hσ).1, fun r hr σ hσ => ((h r hr).2.2.1 σ hσ).2,
    fun r hr τ hτ => ((h r hr).2.2.2 τ hτ).1, fun r hr τ hτ => ((h r hr).2.2.2 τ hτ).2⟩

/-! ### The front -/

theorem p1_open : IsOpen Tri :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem p1_bdd : Bornology.IsBounded Tri := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset fun X hX => ?_
  obtain ⟨h0, h1, h2⟩ := hX
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

theorem p1_pl0 {n : ℕ} {α s : Fin n → ℝ} (hα : ∀ i, 0 < α i) : pl α s 0 = 0 := by
  unfold pl
  refine Finset.sum_eq_zero fun l _ => ?_
  have : 0 ≤ ∑ i with i < l, α i := Finset.sum_nonneg fun i _ => (hα i).le
  rw [max_eq_right (by linarith), min_eq_left (hα l).le, mul_zero]

/-- the set of slopes supporting `u` at the corner -/
def Sup0 (u : Plane → ℝ) (p q : ℝ) : Prop := ∀ Y ∈ Tri, p * Y 0 + q * Y 1 ≤ u Y

section p1
variable {n m : ℕ} {r a b : ℝ} {α s x : Fin (n + 1) → ℝ} {β t y : Fin (m + 1) → ℝ} {u : Plane → ℝ}

theorem p1_corner (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b)
    (hu : solves Tri (fun _ => 1) (trc 0 α s β t) u (r ^ 2))
    (hT : ∀ z : ℂ, 0 < z.im → Xm α x β y z ∈ Tri) {w : ℝ} (hw : w ∈ Ioo (x 0) (y 0)) :
    Tendsto (fun e : ℝ => u (Xm α x β y (up w e))) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, Xm α x β y (up w e) ∈ Tri := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact hT _ (by rw [up_im]; exact he)
  have h0c : (0 : Plane) ∈ closure Tri := mem_closure_of_tendsto (up_X hr hd hc hw) hev
  have h0n : (0 : Plane) ∉ Tri := fun h => absurd h.1 (by simp)
  have h0f : (0 : Plane) ∈ frontier Tri := by
    rw [frontier, p1_open.interior_eq]; exact ⟨h0c, h0n⟩
  have hu0 : u 0 = 0 := by
    rw [hu.2.2.2.1 h0f]
    simp [trc, p1_pl0 hd.α_pos, p1_pl0 hd.β_pos]
  have h1 := (hu.1 0 h0c).tendsto
  rw [hu0] at h1
  exact h1.comp (tendsto_nhdsWithin_iff.mpr ⟨up_X hr hd hc hw, hev.mono fun e he => subset_closure he⟩)

theorem p1_mem (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b)
    (hu : solves Tri (fun _ => 1) (trc 0 α s β t) u (r ^ 2))
    (hT : ∀ z : ℂ, 0 < z.im → Xm α x β y z ∈ Tri ∧ ∀ Y ∈ Tri, u (Xm α x β y z) +
        ∑ i, Pm r a b α x β y z i * (Y i - Xm α x β y z i) ≤ u Y)
    {w : ℝ} (hw : w ∈ Ioo (x 0) (y 0)) : Sup0 u (F0 r a β y w) (F1 r b α x w) := by
  intro Y hY
  have hX := tendsto_pi_nhds.mp (up_X hr hd hc hw)
  have h1 := (p1_corner hr hd hc hu (fun z hz => (hT z hz).1) hw).add
    (((up_P0 hr hd hc hw).mul ((hX 0).const_sub (Y 0))).add
      ((up_P1 hr hd hc hw).mul ((hX 1).const_sub (Y 1))))
  simp only [Pi.zero_apply, sub_zero, zero_add] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have := (hT (up w e) (by rw [up_im]; exact he)).2 Y hY
  rwa [Fin.sum_univ_two] at this

theorem p1_not_mem (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b)
    (hu : solves Tri (fun _ => 1) (trc 0 α s β t) u (r ^ 2))
    (hT : ∀ z : ℂ, 0 < z.im → Xm α x β y z ∈ Tri ∧ ∀ Y ∈ Tri, u (Xm α x β y z) +
        ∑ i, Pm r a b α x β y z i * (Y i - Xm α x β y z i) ≤ u Y)
    {w : ℝ} (hw : w ∈ Ioo (x 0) (y 0)) {q : ℝ} (hq : Sup0 u (F0 r a β y w) q) :
    q ≤ F1 r b α x w := by
  obtain ⟨C, hC, hrat⟩ := up_ratio hr hd hc hw
  have hX := tendsto_pi_nhds.mp (up_X hr hd hc hw)
  have h0 := p1_corner hr hd hc hu (fun z hz => (hT z hz).1) hw
  have key : ∀ e ∈ Ioo (0 : ℝ) 1, q ≤ Pm r a b α x β y (up w e) 1 +
      C * |Pm r a b α x β y (up w e) 0 - F0 r a β y w| := by
    intro e he
    have hz : 0 < (up w e).im := by rw [up_im]; exact he.1
    obtain ⟨hm, ht⟩ := hT _ hz
    have h1 : u (Xm α x β y (up w e)) +
        (Pm r a b α x β y (up w e) 0 * (0 - Xm α x β y (up w e) 0) +
          Pm r a b α x β y (up w e) 1 * (0 - Xm α x β y (up w e) 1)) ≤ 0 := by
      have h2 := (((hX 0).sub_const (Xm α x β y (up w e) 0)).const_mul
        (Pm r a b α x β y (up w e) 0)).add (((hX 1).sub_const (Xm α x β y (up w e) 1)).const_mul
        (Pm r a b α x β y (up w e) 1)) |>.const_add (u (Xm α x β y (up w e)))
      refine le_of_tendsto_of_tendsto h2 h0 ?_
      filter_upwards [self_mem_nhdsWithin] with e' he'
      have := ht _ (hT (up w e') (by rw [up_im]; exact he')).1
      rwa [Fin.sum_univ_two] at this
    have h3 := hq _ hm
    obtain ⟨g0, g1, g2⟩ := hrat e he
    set X0 := Xm α x β y (up w e) 0
    set X1 := Xm α x β y (up w e) 1
    set P0 := Pm r a b α x β y (up w e) 0
    set P1 := Pm r a b α x β y (up w e) 1
    have h4 : (P0 - F0 r a β y w) * X0 ≤ |P0 - F0 r a β y w| * (C * X1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) g0).trans
        (mul_le_mul_of_nonneg_left g2 (abs_nonneg _))
    have h5 : q * X1 ≤ (P1 + C * |P0 - F0 r a β y w|) * X1 := by linarith
    exact le_of_mul_le_mul_right h5 g1
  have hlim := (up_P1 hr hd hc hw).add
    ((((up_P0 hr hd hc hw).sub_const (F0 r a β y w)).abs).const_mul C)
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with e he using key e he

theorem p1_F1_strict (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {w w' : ℝ}
    (h : x 0 < w) (h' : w < w') : F1 r b α x w < F1 r b α x w' :=
  lpot_anti (div_pos hr Real.pi_pos) hd.α_pos (fun i => neg_le_neg (fl_x hr hd hc i))
    (neg_lt_neg h') (neg_lt_neg h)

theorem p1_F0_strict (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) {w w' : ℝ}
    (h : w < w') (h' : w' < y 0) : F0 r a β y w' < F0 r a β y w :=
  lpot_anti (div_pos hr Real.pi_pos) hd.β_pos (fl_y hr hd hc) h h'

theorem p1_y_strict (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) (j : Fin m) :
    y 0 < y j.succ := by
  refine lt_of_le_of_ne (fl_y hr hd hc _) fun h => ?_
  have h1 := hd.t_mono (Fin.succ_pos j)
  rw [hc.ht 0, hc.ht j.succ, h] at h1
  exact lt_irrefl _ h1

/-- lower bound for the drop of the front -/
theorem p1_low (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) :
    ∃ A c : ℝ, 0 < c ∧ ∀ w ∈ Ioo (x 0) (y 0),
      c * Real.exp ((F0 r a β y w - A) / (r / Real.pi * β 0)) ≤ t 0 - F1 r b α x w := by
  have hk : 0 < r / Real.pi := div_pos hr Real.pi_pos
  have hkb : 0 < r / Real.pi * β 0 := mul_pos hk (hd.β_pos 0)
  have hL : 0 < y 0 - x 0 := by linarith [hc.gap 0 0]
  refine ⟨r / Real.pi * ∑ j : Fin m, β j.succ * Real.log (y j.succ - x 0) + a,
    r / Real.pi * α 0 / (y 0 - x 0), div_pos (mul_pos hk (hd.α_pos 0)) hL, fun w hw => ?_⟩
  have hρ : 0 < y 0 - w := by linarith [hw.2]
  have h1 : F0 r a β y w ≤ r / Real.pi * β 0 * Real.log (y 0 - w) +
      (r / Real.pi * ∑ j : Fin m, β j.succ * Real.log (y j.succ - x 0) + a) := by
    unfold F0 lpot
    rw [Fin.sum_univ_succ]
    have : ∑ j : Fin m, β j.succ * Real.log (y j.succ - w) ≤
        ∑ j : Fin m, β j.succ * Real.log (y j.succ - x 0) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith [p1_y_strict hr hd hc j]) (by linarith [hw.1])) (hd.β_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left this hk.le]
  have h2 : Real.exp ((F0 r a β y w - (r / Real.pi * ∑ j : Fin m, β j.succ *
      Real.log (y j.succ - x 0) + a)) / (r / Real.pi * β 0)) ≤ y 0 - w := by
    rw [← Real.le_log_iff_exp_le hρ, div_le_iff₀ hkb]; linarith
  have h3 := lpot_term (a := b) (q := fun i => -x i) hk hd.α_pos
    (fun i => neg_le_neg (fl_x hr hd hc i)) (neg_le_neg hw.2.le) (neg_lt_neg hw.1)
  have h4 : F1 r b α x (y 0) = t 0 := F1_y hc 0
  unfold F1 at h4 ⊢
  rw [h4] at h3
  simp only [neg_sub_neg] at h3
  have h5 := Real.log_le_sub_one_of_pos (div_pos (by linarith [hw.1] : 0 < w - x 0) hL)
  rw [Real.log_div (by linarith [hw.1] : (0 : ℝ) < w - x 0).ne' hL.ne'] at h5
  have h6 : (w - x 0) / (y 0 - x 0) - 1 = -((y 0 - w) / (y 0 - x 0)) := by field_simp; ring
  rw [h6] at h5
  calc _ ≤ r / Real.pi * α 0 / (y 0 - x 0) * (y 0 - w) :=
        mul_le_mul_of_nonneg_left h2 (div_pos (mul_pos hk (hd.α_pos 0)) hL).le
    _ = r / Real.pi * (α 0 * ((y 0 - w) / (y 0 - x 0))) := by ring
    _ ≤ r / Real.pi * (α 0 * (Real.log (y 0 - x 0) - Real.log (w - x 0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (hd.α_pos 0).le) hk.le
    _ ≤ _ := h3

/-- upper bound for the drop of the front -/
theorem p1_high (hr : 0 < r) (hd : Dat α s β t) (hc : Cfg r α s x β t y a b) :
    ∃ A C σ₁ : ℝ, 0 < C ∧ ∀ w ∈ Ioo (x 0) (y 0), F0 r a β y w ≤ σ₁ →
      t 0 - F1 r b α x w ≤ C * Real.exp ((F0 r a β y w - A) / (r / Real.pi * β 0)) := by
  have hk : 0 < r / Real.pi := div_pos hr Real.pi_pos
  have hkb : 0 < r / Real.pi * β 0 := mul_pos hk (hd.β_pos 0)
  have hL : 0 < y 0 - x 0 := by linarith [hc.gap 0 0]
  set A := r / Real.pi * ∑ j : Fin m, β j.succ * Real.log (y j.succ - y 0) + a with hA
  refine ⟨A, 2 * (r / Real.pi) / (y 0 - x 0),
    r / Real.pi * β 0 * Real.log ((y 0 - x 0) / 4) + A, by positivity, fun w hw hσ => ?_⟩
  have hρ : 0 < y 0 - w := by linarith [hw.2]
  have h1 : r / Real.pi * β 0 * Real.log (y 0 - w) + A ≤ F0 r a β y w := by
    unfold F0 lpot
    rw [Fin.sum_univ_succ, hA]
    have : ∑ j : Fin m, β j.succ * Real.log (y j.succ - y 0) ≤
        ∑ j : Fin m, β j.succ * Real.log (y j.succ - w) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith [p1_y_strict hr hd hc j]) (by linarith [hw.2])) (hd.β_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left this hk.le]
  have h2 : y 0 - w ≤ Real.exp ((F0 r a β y w - A) / (r / Real.pi * β 0)) := by
    rw [← Real.log_le_iff_le_exp hρ, le_div_iff₀ hkb]; linarith
  have h2' : y 0 - w ≤ (y 0 - x 0) / 4 := by
    have : r / Real.pi * β 0 * Real.log (y 0 - w) ≤ r / Real.pi * β 0 * Real.log ((y 0 - x 0) / 4) := by
      linarith
    exact (Real.log_le_log_iff hρ (by linarith)).mp (le_of_mul_le_mul_left this hkb)
  have h3 := lpot_rate (a := b) (q := fun i => -x i) hk hd.α_pos hd.α_sum
    (fun i => neg_le_neg (fl_x hr hd hc i)) hL (neg_le_neg hw.2.le) (neg_lt_neg hw.1)
    (by linarith)
  have h4 : F1 r b α x (y 0) = t 0 := F1_y hc 0
  unfold F1 at h4 ⊢
  rw [h4] at h3
  have h5 : (y 0 - x 0) * (t 0 - lpot (r / Real.pi) b α (fun i => -x i) (-w)) / (2 * (r / Real.pi)) ≤
      y 0 - w := by
    rcases min_le_iff.mp h3 with h | h <;> linarith
  rw [div_le_iff₀ (by positivity)] at h5
  calc _ ≤ 2 * (r / Real.pi) / (y 0 - x 0) * (y 0 - w) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hL]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end p1

/-- P1 -/
theorem front {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {X₀ : Plane}
    {x : ℝ → Fin (n + 1) → ℝ} {y : ℝ → Fin (m + 1) → ℝ} {a b : ℝ → ℝ} {ξ υ : ℝ → ℝ → ℝ}
    (H : Nrm α s β t X₀ x y a b ξ υ) :
    (∀ r r' σ : ℝ, 0 < r → r ≤ r' → σ < s 0 → Tf α x b ξ r' σ ≤ Tf α x b ξ r σ) ∧
    (∀ r, 0 < r → ConcaveOn ℝ (Iio (s 0)) (Tf α x b ξ r)) ∧
    (∀ r, 0 < r → AntitoneOn (Tf α x b ξ r) (Iio (s 0))) ∧
    (∀ r, 0 < r → ∀ σ, σ < s 0 → Tf α x b ξ r σ < t 0) ∧
    (∀ r, 0 < r → ∀ M : ℝ, ∃ σ, σ < s 0 ∧ ∀ σ', σ ≤ σ' → σ' < s 0 → Tf α x b ξ r σ' ≤ M) ∧
    ∃ s', s' < s 0 ∧ Tf α x b ξ (12 / 10) s' < Tf α x b ξ (11 / 10) s' := by
  have hU : ∀ r, 0 < r → ∃ u, solves Tri (fun _ => 1) (trc 0 α s β t) u (r ^ 2) ∧
      (∀ σ, σ < s 0 → Sup0 u σ (Tf α x b ξ r σ)) ∧
      ∀ σ, σ < s 0 → ∀ q, Sup0 u σ q → q ≤ Tf α x b ξ r σ := by
    intro r hr
    obtain ⟨u, hu, hT, -⟩ := solve_cfg hr H.dat (H.cfg r hr) 0
    refine ⟨u, hu, fun σ hσ => ?_, fun σ hσ q hq => ?_⟩
    · have := p1_mem hr H.dat (H.cfg r hr) hu hT (H.ξ_mem r hr σ hσ)
      rwa [H.ξ_eq r hr σ hσ] at this
    · exact p1_not_mem hr H.dat (H.cfg r hr) hu hT (H.ξ_mem r hr σ hσ)
        (by rwa [H.ξ_eq r hr σ hσ])
  have hanti : ∀ r, 0 < r → ∀ σ w, σ < s 0 → w ∈ Ioo (x r 0) (y r 0) →
      F0 r (a r) β (y r) w ≤ σ → Tf α x b ξ r σ ≤ F1 r (b r) α (x r) w := by
    intro r hr σ w hσ hw h
    rw [← H.ξ_eq r hr σ hσ] at h
    have h1 := lpot_le_of_le (div_pos hr Real.pi_pos) H.dat.β_pos (fl_y hr H.dat (H.cfg r hr))
      (H.ξ_mem r hr σ hσ).2 h
    rcases h1.eq_or_lt with h2 | h2
    · unfold Tf; rw [h2]
    · exact (p1_F1_strict hr H.dat (H.cfg r hr) (H.ξ_mem r hr σ hσ).1 h2).le
  refine ⟨fun r r' σ hr hrr hσ => ?_, fun r hr => ⟨convex_Iio _, ?_⟩, fun r hr => ?_,
    fun r hr σ hσ => ?_, fun r hr M => ?_, ?_⟩
  · obtain ⟨u, hu, -, h1⟩ := hU r hr
    obtain ⟨u', hu', h2, -⟩ := hU r' (hr.trans_le hrr)
    refine h1 σ hσ _ fun Y hY => (h2 σ hσ Y hY).trans ?_
    have hr' : 0 < r' := hr.trans_le hrr
    have := fl_comparison (K := 0) p1_open p1_bdd hu'.1 hu.1 hu'.2.1 hu'.2.2.1 hu.2.2.1
      (fun X hX => by rw [hu.2.2.2.2 X hX, hu'.2.2.2.2 X hX]; nlinarith)
      (fun X hX => by rw [hu'.2.2.2.2 X hX]; positivity)
      (fun X hX => by rw [hu.2.2.2.1 hX, hu'.2.2.2.1 hX, sub_self]) Y hY
    linarith
  · intro σ hσ σ' hσ' p q hp hq hpq
    obtain ⟨u, hu, h1, h2⟩ := hU r hr
    refine h2 _ (convex_Iio (s 0) hσ hσ' hp hq hpq) _ fun Y hY => ?_
    have g1 := mul_le_mul_of_nonneg_left (h1 σ hσ Y hY) hp
    have g2 := mul_le_mul_of_nonneg_left (h1 σ' hσ' Y hY) hq
    have g3 : u Y = p * u Y + q * u Y := by rw [← add_mul, hpq, one_mul]
    simp only [smul_eq_mul]
    linarith
  · intro σ hσ σ' hσ' h
    exact hanti r hr σ' _ hσ' (H.ξ_mem r hr σ hσ) (by rw [H.ξ_eq r hr σ hσ]; exact h)
  · have := p1_F1_strict hr H.dat (H.cfg r hr) (H.ξ_mem r hr σ hσ).1 (H.ξ_mem r hr σ hσ).2
    rwa [F1_y (H.cfg r hr)] at this
  · have hM : min M (t 0 - 1) < t 0 := (min_le_right _ _).trans_lt (by linarith)
    have hw := H.υ_mem r hr _ hM
    refine ⟨F0 r (a r) β (y r) (υ r (min M (t 0 - 1))), ?_, fun σ' h1 h2 => ?_⟩
    · have := p1_F0_strict (a := a r) hr H.dat (H.cfg r hr) hw.1 hw.2
      rwa [F0_x (H.cfg r hr)] at this
    · refine (hanti r hr σ' _ h2 hw h1).trans ?_
      rw [H.υ_eq r hr _ hM]; exact min_le_left _ _
  · have h1 : (0 : ℝ) < 11 / 10 := by norm_num
    have h2 : (0 : ℝ) < 12 / 10 := by norm_num
    obtain ⟨A₁, C, σ₁, hC, g1⟩ := p1_high h1 H.dat (H.cfg _ h1)
    obtain ⟨A₂, c, hc, g2⟩ := p1_low h2 H.dat (H.cfg _ h2)
    set k₁ := (11 / 10 : ℝ) / Real.pi * β 0
    set k₂ := (12 / 10 : ℝ) / Real.pi * β 0
    have hb := H.dat.β_pos 0
    have hk₁ : 0 < k₁ := mul_pos (div_pos h1 Real.pi_pos) hb
    have hk₂ : 0 < k₂ := mul_pos (div_pos h2 Real.pi_pos) hb
    have hkk : k₁ < k₂ := mul_lt_mul_of_pos_right
      ((div_lt_div_iff_of_pos_right Real.pi_pos).mpr (by norm_num)) hb
    have hD : 0 < 1 / k₁ - 1 / k₂ := sub_pos.mpr (one_div_lt_one_div_of_lt hk₁ hkk)
    set L := Real.log c - A₂ / k₂ - Real.log C + A₁ / k₁
    let σ := min (min (s 0 - 1) σ₁) (L / (1 / k₁ - 1 / k₂) - 1)
    have hσ0 : σ < s 0 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hσ1 : σ ≤ σ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hσ2 : σ * (1 / k₁ - 1 / k₂) < L := by
      rw [← lt_div_iff₀ hD]
      exact (min_le_right _ _).trans_lt (by linarith)
    have e1 := g1 _ (H.ξ_mem _ h1 σ hσ0) (by rw [H.ξ_eq _ h1 σ hσ0]; exact hσ1)
    have e2 := g2 _ (H.ξ_mem _ h2 σ hσ0)
    rw [H.ξ_eq _ h1 σ hσ0] at e1
    rw [H.ξ_eq _ h2 σ hσ0] at e2
    refine ⟨σ, hσ0, ?_⟩
    have e3 : C * Real.exp ((σ - A₁) / k₁) < c * Real.exp ((σ - A₂) / k₂) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_mul hc.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
      have e4 : σ * (1 / k₁ - 1 / k₂) = σ / k₁ - σ / k₂ := by ring
      rw [e4] at hσ2
      rw [sub_div, sub_div]
      simp only [L] at hσ2
      linarith
    unfold Tf
    linarith


/-! ### Overlap of the four corner arcs -/

section overlap

theorem p2_rate {n : ℕ} {k a : ℝ} {γ q : Fin (n + 1) → ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hγ : ∀ j, 0 < γ j) (hγ1 : ∑ j, γ j = 1) (hq : ∀ j, q 0 ≤ q j) {w w' e D : ℝ} (he : 0 < e)
    (hD : 0 ≤ D) (hw : w < q 0) (hw' : w' < q 0)
    (hL : D ≤ lpot k a γ q w - lpot k a γ q w') (hew : e ≤ q 0 - w) :
    min (e / 2) (e * D / 2) ≤ w' - w := by
  have h1 : w ≤ w' := lpot_le_of_le (a := a) hk hγ hq hw (by linarith)
  refine le_trans (min_le_min le_rfl ?_) (lpot_rate (a := a) hk hγ hγ1 hq he h1 hw' hew)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h2 : D * k ≤ lpot k a γ q w - lpot k a γ q w' :=
    (mul_le_of_le_one_right hD hk1).trans hL
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem p2_dist {n : ℕ} {k a : ℝ} {γ q : Fin (n + 1) → ℝ} (hk : 1 / 4 ≤ k)
    (hγ : ∀ j, 0 < γ j) (hq : ∀ j, q 0 ≤ q j) {w w' g D : ℝ} (hg : 0 < g) (hD : 0 ≤ D)
    (hw : w ≤ w') (hw' : w' < q 0)
    (hL : lpot k a γ q w - lpot k a γ q w' ≤ D) (hgw : g ≤ q 0 - w) :
    g * Real.exp (-(4 * D / γ 0)) ≤ q 0 - w' := by
  have hk0 : 0 < k := by linarith
  refine le_trans ?_ (lpot_dist (a := a) hk0 hγ hq hw hw')
  refine mul_le_mul hgw (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by linarith)
  rw [div_le_div_iff₀ (mul_pos hk0 (hγ 0)) (hγ 0)]
  have h1 : D ≤ 4 * D * k := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (hL.trans h1) (hγ 0).le]

/-- normalised angle -/
noncomputable def p2A (w : ℝ) : ℝ := Complex.arg (Complex.I - (w : ℂ)) / Real.pi

theorem p2_om (p q : ℝ) : om0 p q = max 0 (p2A q - p2A p) := by simp only [om0, p2A, sub_div]

theorem p2_mono {p q : ℝ} (h : p ≤ q) : p2A p ≤ p2A q :=
  div_le_div_of_nonneg_right (t3b_arg_mono (z := Complex.I) (by simp) h) Real.pi_pos.le

theorem p2_low {B p q d : ℝ} (hp : |p| ≤ B) (hq : |q| ≤ B) (hd : 0 ≤ d) (h : d ≤ q - p) :
    d / (Real.pi * (1 + (1 + B) ^ 2)) ≤ p2A q - p2A p := by
  have h1 := t3b_arg_low (z := Complex.I) (c := 1) (R := 1) (B := B) one_pos (by simp) (by simp)
    (by simp) hp hq (by linarith : p ≤ q)
  simp only [div_one, one_mul] at h1
  have h2 : d / (1 + (1 + B) ^ 2) ≤ (q - p) / (1 + (1 + B) ^ 2) := by gcongr
  simp only [p2A]
  rw [← sub_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (h2.trans h1) Real.pi_pos.le

variable {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {X₀ : Plane}
    {x : ℝ → Fin (n + 1) → ℝ} {y : ℝ → Fin (m + 1) → ℝ} {a b : ℝ → ℝ} {ξ υ : ℝ → ℝ → ℝ}

theorem p2_k {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (7 / 5)) : 1 / 4 ≤ r / Real.pi ∧ r / Real.pi ≤ 1 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_le_four
  constructor
  · rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [hr.1]
  · rw [div_le_one Real.pi_pos]; linarith [hr.2]

theorem p2_qx (H : Nrm α s β t X₀ x y a b ξ υ) {r : ℝ} (hr : 0 < r) (i : Fin (n + 1)) :
    (fun i => -x r i) 0 ≤ (fun i => -x r i) i := neg_le_neg (fl_x hr H.dat (H.cfg r hr) i)

theorem p2_F1_le (H : Nrm α s β t X₀ x y a b ξ υ) {r p q : ℝ} (hr : 0 < r) (hq : x r 0 < q)
    (h : F1 r (b r) α (x r) p ≤ F1 r (b r) α (x r) q) : p ≤ q :=
  neg_le_neg_iff.mp (lpot_le_of_le (a := b r) (div_pos hr Real.pi_pos) H.dat.α_pos (p2_qx H hr)
    (neg_lt_neg hq) h)

theorem p2_F0_le (H : Nrm α s β t X₀ x y a b ξ υ) {r p q : ℝ} (hr : 0 < r) (hp : p < y r 0)
    (h : F0 r (a r) β (y r) q ≤ F0 r (a r) β (y r) p) : p ≤ q :=
  lpot_le_of_le (a := a r) (div_pos hr Real.pi_pos) H.dat.β_pos
    (fl_y hr H.dat (H.cfg r hr)) hp h

theorem p2_rate1 (H : Nrm α s β t X₀ x y a b ξ υ) {r p q e D : ℝ} (hr : r ∈ Icc (1 : ℝ) (7 / 5))
    (hp : x r 0 < p) (hq : x r 0 < q) (he : 0 < e) (hD : 0 ≤ D)
    (hL : D ≤ F1 r (b r) α (x r) q - F1 r (b r) α (x r) p) (hew : e ≤ q - x r 0) :
    min (e / 2) (e * D / 2) ≤ q - p := by
  have hr0 : 0 < r := by linarith [hr.1]
  have := p2_rate (a := b r) (div_pos hr0 Real.pi_pos) (p2_k hr).2 H.dat.α_pos H.dat.α_sum
    (p2_qx H hr0) he hD (neg_lt_neg hq) (neg_lt_neg hp) hL (by linarith)
  linarith

theorem p2_rate0 (H : Nrm α s β t X₀ x y a b ξ υ) {r p q e D : ℝ} (hr : r ∈ Icc (1 : ℝ) (7 / 5))
    (hp : p < y r 0) (hq : q < y r 0) (he : 0 < e) (hD : 0 ≤ D)
    (hL : D ≤ F0 r (a r) β (y r) p - F0 r (a r) β (y r) q) (hew : e ≤ y r 0 - p) :
    min (e / 2) (e * D / 2) ≤ q - p := by
  have hr0 : 0 < r := by linarith [hr.1]
  exact p2_rate (a := a r) (div_pos hr0 Real.pi_pos) (p2_k hr).2 H.dat.β_pos H.dat.β_sum
    (fl_y hr0 H.dat (H.cfg r hr0)) he hD hp hq hL hew

set_option maxHeartbeats 1600000 in
/-- P2 -/
theorem overlap (H : Nrm α s β t X₀ x y a b ξ υ) :
    ∃ s₁ s₂ t₁ t₂ r₀ κ : ℝ, s₁ < s 0 ∧ s₂ < s 0 ∧ t₁ < t 0 ∧ t₂ < t 0 ∧
      r₀ ∈ Icc (11 / 10 : ℝ) (12 / 10) ∧ 0 < κ ∧ κ < 1 ∧
      ∀ r ∈ Icc (1 : ℝ) (7 / 5), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ q : ℝ,
        q = om0 (ξ r (s 0 - l * (s 0 - s₁))) (υ r (t 0 - l * (t 0 - t₁))) -
            om0 (ξ r (s 0 - l * (s 0 - s₁))) (υ r (t 0 - l * (t 0 - t₂))) -
            om0 (ξ r (s 0 - l * (s 0 - s₂))) (υ r (t 0 - l * (t 0 - t₁))) +
            om0 (ξ r (s 0 - l * (s 0 - s₂))) (υ r (t 0 - l * (t 0 - t₂))) →
        0 ≤ q ∧ (r₀ < r → q = 0) ∧ (r < r₀ → 1 - κ * (r₀ - r) ≤ l → κ * (r₀ - r) ≤ q) := by
  obtain ⟨hmono, hconc, hanti, hlt, hbot, s₁, hs₁, hdrop⟩ := front H
  obtain ⟨r₀, τ, c₀, hr₀, hc₀, hτ, hsel1, hsel2⟩ := fl_select
    (T := fun r => Tf α x b ξ r s₁)
    (fun r hr r' _ h => hmono r r' s₁ (by linarith [hr.1]) h hs₁) hdrop
  have hτ0 : τ < t 0 := hτ.trans_lt (hlt _ (by norm_num) s₁ hs₁)
  obtain ⟨t₂, ht₂⟩ : ∃ t₂, t₂ = (τ + t 0) / 2 := ⟨_, rfl⟩
  have ht₂a : τ < t₂ := by linarith
  have ht₂b : t₂ < t 0 := by linarith
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := hbot 1 one_pos (t₂ - 1)
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = max σ₀ ((s₁ + s 0) / 2) := ⟨_, rfl⟩
  have hs₂a : s₁ < s₂ := by rw [hs₂]; exact lt_max_of_lt_right (by linarith)
  have hs₂b : s₂ < s 0 := by rw [hs₂]; exact max_lt hσ₀ (by linarith)
  have hs₂c : σ₀ ≤ s₂ := by rw [hs₂]; exact le_max_left _ _
  obtain ⟨R, g, hR, hg, hbase⟩ := t3b_base_bounds H.dat (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 7 / 5) H.mem
  obtain ⟨e₁, he₁⟩ : ∃ e, e = min (g / 2) (g * ((s 0 - s₁) / 2) / 2) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, e = g * Real.exp (-(4 * (t 0 - t₂) / α 0)) := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ e, e = g * Real.exp (-(4 * (s 0 - s₂) / β 0)) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := by
    rw [he₁]; have : 0 < s 0 - s₁ := by linarith
    exact lt_min (by positivity) (by positivity)
  have he₂0 : 0 < e₂ := by rw [he₂]; positivity
  have he₃0 : 0 < e₃ := by rw [he₃]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = min e₁ (min e₂ e₃) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min he₁0 (lt_min he₂0 he₃0)
  have hee₁ : e ≤ e₁ := by rw [he]; exact min_le_left _ _
  have hee₂ : e ≤ e₂ := by rw [he]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hee₃ : e ≤ e₃ := by rw [he]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d, hd⟩ : ∃ d, d = min (e / 2) (min (e * c₀ / 4) (min (e * (t₂ - τ) / 4)
    (e * (s₂ - s₁) / 4))) := ⟨_, rfl⟩
  have hd1 : d ≤ e / 2 := by rw [hd]; exact min_le_left _ _
  have hd2 : d ≤ e * c₀ / 4 := by rw [hd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ e * (t₂ - τ) / 4 := by
    rw [hd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 : d ≤ e * (s₂ - s₁) / 4 := by
    rw [hd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd0 : 0 < d := by
    have h1 : 0 < t₂ - τ := by linarith
    have h2 : 0 < s₂ - s₁ := by linarith
    rw [hd]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨L, hL⟩ : ∃ L, L = Real.pi * (1 + (1 + R) ^ 2) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; have := Real.pi_pos; positivity
  obtain ⟨T', hT'⟩ : ∃ T', T' = Tf α x b ξ (7 / 5) s₂ := ⟨_, rfl⟩
  have hT'0 : T' < t 0 := by rw [hT']; exact hlt _ (by norm_num) _ hs₂b
  have hs21 : 0 < s₂ - s₁ := by linarith
  have hs01 : 0 < s 0 - s₁ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = (t 0 - τ) + (s 0 - s₁) / (s₂ - s₁) * (t 0 - T') := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]; have : 0 < t 0 - T' := by linarith
    have : 0 < t 0 - τ := by linarith
    positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (1 / 2) (min (d / L) (min (c₀ / (2 * M))
    ((s₂ - s₁) / (s 0 - s₁)))) := ⟨_, rfl⟩
  have hκ1 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hκ2 : κ ≤ d / L := by rw [hκ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ c₀ / (2 * M) := by
    rw [hκ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ4 : κ ≤ (s₂ - s₁) / (s 0 - s₁) := by
    rw [hκ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ0 : 0 < κ := by
    rw [hκ]; exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (by positivity)))
  refine ⟨s₁, s₂, τ, t₂, r₀, κ, hs₁, hs₂b, hτ0, ht₂b, hr₀, hκ0, by linarith, ?_⟩
  intro r hr l hl q hq
  have hr0 : 0 < r := by linarith [hr.1]
  have hl0 := hl.1
  have hlm : 0 ≤ 1 - l := by linarith [hl.2]
  have w1 := mul_nonneg hlm hs01.le
  have w2 := mul_nonneg hlm (sub_nonneg.mpr hs₂b.le)
  have w3 := mul_nonneg hlm (sub_nonneg.mpr hτ0.le)
  have w4 := mul_nonneg hlm (sub_nonneg.mpr ht₂b.le)
  have w5 := mul_pos hl0 hs21
  have w6 := mul_pos hl0 (sub_pos.mpr ht₂a)
  -- the four values
  have hS1 : s 0 - l * (s 0 - s₁) < s 0 := by have := mul_pos hl0 hs01; linarith
  have hS2 : s 0 - l * (s 0 - s₂) < s 0 := by
    have := mul_pos hl0 (sub_pos.mpr hs₂b); linarith
  have hT1 : t 0 - l * (t 0 - τ) < t 0 := by have := mul_pos hl0 (sub_pos.mpr hτ0); linarith
  have hT2 : t 0 - l * (t 0 - t₂) < t 0 := by have := mul_pos hl0 (sub_pos.mpr ht₂b); linarith
  have mx1 := H.ξ_mem r hr0 _ hS1
  have mx2 := H.ξ_mem r hr0 _ hS2
  have mu1 := H.υ_mem r hr0 _ hT1
  have mu2 := H.υ_mem r hr0 _ hT2
  have ex1 := H.ξ_eq r hr0 _ hS1
  have ex2 := H.ξ_eq r hr0 _ hS2
  have eu1 := H.υ_eq r hr0 _ hT1
  have eu2 := H.υ_eq r hr0 _ hT2
  have tf1 : F1 r (b r) α (x r) (ξ r (s 0 - l * (s 0 - s₁))) =
      Tf α x b ξ r (s 0 - l * (s 0 - s₁)) := rfl
  have tf2 : F1 r (b r) α (x r) (ξ r (s 0 - l * (s 0 - s₂))) =
      Tf α x b ξ r (s 0 - l * (s 0 - s₂)) := rfl
  generalize ξ r (s 0 - l * (s 0 - s₁)) = p₁ at *
  generalize ξ r (s 0 - l * (s 0 - s₂)) = p₂ at *
  generalize υ r (t 0 - l * (t 0 - τ)) = q₁ at *
  generalize υ r (t 0 - l * (t 0 - t₂)) = q₂ at *
  have hp21 : p₂ ≤ p₁ := p2_F0_le H hr0 mx2.2 (by
    rw [ex1, ex2]; linarith)
  have hq12 : q₁ ≤ q₂ := p2_F1_le H hr0 mu2.1 (by
    rw [eu1, eu2]; linarith)
  rw [p2_om, p2_om, p2_om, p2_om, fl_overlap (p2_mono hp21) (p2_mono hq12)] at hq
  have hq0 : 0 ≤ q := by rw [hq]; exact le_max_left _ _
  refine ⟨hq0, fun h => ?_, fun h hl1 => ?_⟩
  · have h1 : p₁ ≤ q₁ := p2_F1_le H hr0 mu1.1 (by
      rw [tf1, eu1]
      have h2 := hanti r hr0 (show s₁ ∈ Iio (s 0) from hs₁) (show _ ∈ Iio (s 0) from hS1)
        (by linarith)
      have h3 := hsel1 r hr h
      linarith)
    have h4 := p2_mono h1
    rw [hq]
    refine max_eq_left ?_
    have h5 := min_le_left (p2A p₁) (p2A q₂)
    have h6 := le_max_right (p2A p₂) (p2A q₁)
    linarith
  · obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r₀ - r := ⟨_, rfl⟩
    rw [← hρ] at hl1 ⊢
    have hρ0 : 0 < ρ := by linarith
    have hρ1 : ρ ≤ 1 := by linarith [hr₀.2, hr.1]
    have hl2 : 1 / 2 ≤ l := by linarith [mul_le_of_le_one_right hκ0.le hρ1]
    have v1 := mul_le_mul_of_nonneg_right hl2 hs01.le
    have v2 := mul_le_mul_of_nonneg_right hl2 hs21.le
    have v3 := mul_le_mul_of_nonneg_right hl2 (sub_nonneg.mpr ht₂a.le)
    have hdρ1 : d * ρ ≤ d := mul_le_of_le_one_right hd0.le hρ1
    obtain ⟨hx, hy, hgap⟩ := hbase r hr (x r) (y r) (a r) (b r) (H.cfg r hr0) (H.pt r hr0)
    have hB : ∀ w ∈ Ioo (x r 0) (y r 0), |w| ≤ R := fun w hw =>
      abs_le.mpr ⟨by linarith [(abs_le.mp (hx 0)).1, hw.1], by linarith [(abs_le.mp (hy 0)).2, hw.2]⟩
    have hk := p2_k hr
    -- distances to the ends
    have hxy : x r 0 < y r 0 := (H.cfg r hr0).gap 0 0
    have E1 : e ≤ p₁ - x r 0 := by
      refine hee₁.trans ?_
      rw [he₁]
      refine p2_rate0 H hr hxy mx1.2 hg (by linarith) ?_ hgap
      rw [F0_x (H.cfg r hr0), ex1]
      linarith
    have E2 : e ≤ q₂ - x r 0 := by
      refine hee₂.trans ?_
      rw [he₂]
      have := p2_dist (a := b r) (k := r / Real.pi) (γ := α) (q := fun i => -x r i) (w := -y r 0)
        (w' := -q₂) (D := t 0 - t₂) hk.1 H.dat.α_pos (p2_qx H hr0) hg (by linarith)
        (by linarith [mu2.2]) (neg_lt_neg mu2.1) (by
          have h1 : lpot (r / Real.pi) (b r) α (fun i => -x r i) (-y r 0) = t 0 :=
            F1_y (H.cfg r hr0) 0
          have h2 : lpot (r / Real.pi) (b r) α (fun i => -x r i) (-q₂) = _ := eu2
          rw [h1, h2]
          linarith) (by linarith)
      linarith
    have E3 : e ≤ y r 0 - p₂ := by
      refine hee₃.trans ?_
      rw [he₃]
      refine p2_dist (a := a r) (k := r / Real.pi) (γ := β) (q := y r) (w := x r 0)
        (w' := p₂) (D := s 0 - s₂) hk.1 H.dat.β_pos (fl_y hr0 H.dat (H.cfg r hr0)) hg (by linarith)
        mx2.1.le mx2.2 ?_ hgap
      have h1 : lpot (r / Real.pi) (a r) β (y r) (x r 0) = s 0 := F0_x (H.cfg r hr0) 0
      have h2 : lpot (r / Real.pi) (a r) β (y r) p₂ = _ := ex2
      rw [h1, h2]
      linarith
    -- the four gaps
    have G1 : d * ρ ≤ p₁ - q₁ := by
      have hTlow : c₀ * ρ / 2 ≤ F1 r (b r) α (x r) p₁ - F1 r (b r) α (x r) q₁ := by
        rw [tf1, eu1]
        obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 - l) * ((s 0 - s₁) / (s₂ - s₁)) := ⟨_, rfl⟩
        have hθ0 : 0 ≤ θ := by
          rw [hθ]; exact mul_nonneg (by linarith [hl.2]) (by positivity)
        have h1l : 1 - l ≤ κ * ρ := by linarith
        have hθ1 : θ ≤ 1 := by
          have h1 : 1 - l ≤ (s₂ - s₁) / (s 0 - s₁) :=
            (h1l.trans (mul_le_of_le_one_right hκ0.le hρ1)).trans hκ4
          rw [hθ, ← mul_div_assoc, div_le_one hs21]
          rwa [le_div_iff₀ hs01] at h1
        have h2 := (hconc r hr0).2 (show s₁ ∈ Iio (s 0) from hs₁) (show s₂ ∈ Iio (s 0) from hs₂b)
          (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
        have h3 : (1 - θ) • s₁ + θ • s₂ = s 0 - l * (s 0 - s₁) := by
          simp only [smul_eq_mul]
          have : θ * (s₂ - s₁) = (1 - l) * (s 0 - s₁) := by
            rw [hθ, mul_assoc, div_mul_cancel₀ _ hs21.ne']
          linear_combination this
        rw [h3] at h2
        simp only [smul_eq_mul] at h2
        have h4 : T' ≤ Tf α x b ξ r s₂ := by
          rw [hT']; exact hmono r _ s₂ hr0 hr.2 hs₂b
        have h5 := hsel2 r hr h
        simp only [← hρ] at h5
        have h6 := hlt r hr0 s₁ hs₁
        have h7 : θ * (Tf α x b ξ r s₁ - Tf α x b ξ r s₂) ≤ θ * (t 0 - T') :=
          mul_le_mul_of_nonneg_left (by linarith) hθ0
        have h8 : (1 - l) * M ≤ c₀ * ρ / 2 := by
          calc (1 - l) * M ≤ κ * ρ * M := mul_le_mul_of_nonneg_right h1l hM0.le
            _ ≤ c₀ / (2 * M) * ρ * M := by gcongr
            _ = c₀ * ρ / 2 := by field_simp
        have h9 : (1 - l) * M = (1 - l) * (t 0 - τ) + θ * (t 0 - T') := by rw [hM, hθ]; ring
        linarith
      have h1 := p2_rate1 H hr mu1.1 mx1.1 he0 (by positivity) hTlow E1
      refine le_trans (le_min ?_ ?_) h1
      · linarith
      · have := mul_le_mul_of_nonneg_right hd2 hρ0.le
        linarith
    have G2 : d * ρ ≤ q₂ - q₁ := by
      have h1 := p2_rate1 (D := (t₂ - τ) / 2) H hr mu1.1 mu2.1 he0 (by linarith)
        (by rw [eu1, eu2]; linarith) E2
      refine le_trans (le_min ?_ ?_) h1
      · linarith
      · linarith
    have G3 : d * ρ ≤ q₂ - p₂ := by
      have h1 := p2_rate1 (D := 1) H hr mx2.1 mu2.1 he0 one_pos.le (by
        rw [tf2, eu2]
        have h2 := hanti r hr0 (show s₂ ∈ Iio (s 0) from hs₂b) (show _ ∈ Iio (s 0) from hS2)
          (by linarith)
        have h3 := hmono 1 r s₂ one_pos hr.1 hs₂b
        have h4 := hσ₀' s₂ hs₂c hs₂b
        linarith) E2
      refine le_trans (le_min ?_ ?_) h1
      · linarith
      · linarith
    have G4 : d * ρ ≤ p₁ - p₂ := by
      have h1 := p2_rate0 (D := (s₂ - s₁) / 2) H hr mx2.2 mx1.2 he0 (by linarith)
        (by rw [ex1, ex2]; linarith) E3
      refine le_trans (le_min ?_ ?_) h1
      · linarith
      · linarith
    have hdρ : 0 ≤ d * ρ := by positivity
    have A1 := p2_low (hB _ mu1) (hB _ mx1) hdρ G1
    have A2 := p2_low (hB _ mu1) (hB _ mu2) hdρ G2
    have A3 := p2_low (hB _ mx2) (hB _ mu2) hdρ G3
    have A4 := p2_low (hB _ mx2) (hB _ mx1) hdρ G4
    rw [← hL] at A1 A2 A3 A4
    have hfin : κ * ρ ≤ d * ρ / L := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hκ2 hρ0.le
    rw [hq]
    refine hfin.trans (le_trans ?_ (le_max_right _ _))
    rcases min_choice (p2A p₁) (p2A q₂) with h1 | h1 <;>
      rcases max_choice (p2A p₂) (p2A q₁) with h2 | h2 <;> rw [h1, h2] <;> linarith

end overlap


/-! ### Summing the corner increments -/

theorem p3_arg {z : ℂ} (hz : 0 < z.im) (p : ℝ) :
    Complex.arg (z - (p : ℂ)) = Real.pi / 2 - Real.arctan ((z.re - p) / z.im) := by
  set u := (z.re - p) / z.im with hu
  have hq : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : z - (p : ℂ) = ((z.im * Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) *
      (Complex.cos ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ) +
        Complex.sin ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      rw [hu]; field_simp; ring
    · simp only [Complex.sub_im, Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      field_simp; ring
  rw [h1, Complex.arg_mul_cos_add_sin_mul_I (mul_pos hz hq)]
  have h2 := Real.arctan_lt_pi_div_two u
  have h3 := Real.neg_pi_div_two_lt_arctan u
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

theorem p3_arg_mem {z : ℂ} (hz : 0 < z.im) (p : ℝ) :
    0 ≤ Complex.arg (z - (p : ℂ)) ∧ Complex.arg (z - (p : ℂ)) ≤ Real.pi := by
  rw [p3_arg hz]
  have h2 := Real.arctan_lt_pi_div_two ((z.re - p) / z.im)
  have h3 := Real.neg_pi_div_two_lt_arctan ((z.re - p) / z.im)
  exact ⟨by linarith, by linarith⟩

theorem p3_arg_mono {z : ℂ} (hz : 0 < z.im) {p q : ℝ} (h : p ≤ q) :
    Complex.arg (z - (p : ℂ)) ≤ Complex.arg (z - (q : ℂ)) := by
  rw [p3_arg hz, p3_arg hz]
  have : Real.arctan ((z.re - q) / z.im) ≤ Real.arctan ((z.re - p) / z.im) :=
    Real.arctan_strictMono.monotone (by gcongr)
  linarith

theorem p3_open : IsOpen Tri := by
  refine (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem p3_bdd : Bornology.IsBounded Tri := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset fun X hX => ?_
  obtain ⟨h0, h1, h2⟩ := hX
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

theorem p3_pl0 {n : ℕ} {α s : Fin n → ℝ} (hα : ∀ i, 0 < α i) : pl α s 0 = 0 := by
  unfold pl
  refine Finset.sum_eq_zero fun l _ => ?_
  have h : 0 ≤ ∑ i with i < l, α i := Finset.sum_nonneg fun i _ => (hα i).le
  rw [max_eq_right (by linarith), min_eq_left (hα l).le, mul_zero]

/-- initial sums of the cut masses pass the cut -/
theorem p3_part {n : ℕ} {α : Fin (n + 1) → ℝ} {d : ℝ} (hp : ∀ i, 0 < cut α d i) (l : Fin (n + 2)) :
    d ≤ ∑ i with i ≤ l, cut α d i := by
  have := Finset.single_le_sum (f := cut α d) (s := Finset.univ.filter (· ≤ l))
    (fun i _ => (hp i).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.zero_le l⟩)
  simpa [cut] using this

section
variable {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {d d' σ τ e c : ℝ}

theorem p3_trA (hd : Dat α s β t) (h1 : 0 < d) (h2 : d < α 0) (h3 : 0 < d') (h4 : d' < β 0)
    (h5 : (s 0 - σ) * d = e) (hd1 : d ≤ 1) {q : ℝ} (hq : d ≤ q)
    (hD : Dat (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) (cut β d') (Fin.cons τ t : Fin (m + 2) → ℝ)) :
    trc (c + e) (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) (cut β d')
      (Fin.cons τ t : Fin (m + 2) → ℝ) ![q, 0] = trc c α s β t ![q, 0] := by
  have hc : ∀ p, d ≤ p → pl (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) p = pl α s p - e := by
    intro p hp
    have := pl_cut (s := s) (σ := σ) h1 h2 hd.α_pos (h1.le.trans hp)
    rw [max_eq_right (by linarith), mul_zero, add_zero, h5] at this
    linarith
  simp only [trc, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_mul]
  split_ifs with h
  · rw [hc 1 hd1, h]; ring
  · rw [hc q hq, p3_pl0 hD.β_pos, p3_pl0 hd.β_pos]; ring

theorem p3_trB (hd : Dat α s β t) (h1 : 0 < d) (h2 : d < α 0) (h3 : 0 < d') (h4 : d' < β 0)
    (h6 : (t 0 - τ) * d' = e) (hd1 : d' ≤ 1) {q : ℝ} (hq : d' ≤ q)
    (hD : Dat (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) (cut β d') (Fin.cons τ t : Fin (m + 2) → ℝ)) :
    trc (c + e) (cut α d) (Fin.cons σ s : Fin (n + 2) → ℝ) (cut β d')
      (Fin.cons τ t : Fin (m + 2) → ℝ) ![0, q] = trc c α s β t ![0, q] := by
  have hc : ∀ p, d' ≤ p → pl (cut β d') (Fin.cons τ t : Fin (m + 2) → ℝ) p = pl β t p - e := by
    intro p hp
    have := pl_cut (s := t) (σ := τ) h3 h4 hd.β_pos (h3.le.trans hp)
    rw [max_eq_right (by linarith), mul_zero, add_zero, h6] at this
    linarith
  simp only [trc, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, zero_mul, add_zero]
  split_ifs with h
  · rw [hc 1 hd1, h]; ring
  · rw [hc q hq, p3_pl0 hD.α_pos, p3_pl0 hd.α_pos]; ring

theorem p3_tr0 {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {c : ℝ} (hd : Dat α s β t) :
    trc c α s β t 0 = c := by
  simp [trc, p3_pl0 hd.α_pos, p3_pl0 hd.β_pos]

end

/-- P3 -/
theorem corner_sum {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {X₀ : Plane}
    {x : ℝ → Fin (n + 1) → ℝ} {y : ℝ → Fin (m + 1) → ℝ} {a b : ℝ → ℝ} {ξ υ : ℝ → ℝ → ℝ}
    (H : Nrm α s β t X₀ x y a b ξ υ) (c : ℝ) {σ τ : ℝ} (hσ : σ < s 0) (hτ : τ < t 0) :
    ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ r ∈ Icc (1 : ℝ) (7 / 5), ∀ u v : Plane → ℝ,
      solves Tri (fun _ => 1) (trc c α s β t) u (r ^ 2) →
      solves Tri (fun _ => 1) (trc (c + h) (cut α (h / (s 0 - σ))) (Fin.cons σ s : Fin (n + 2) → ℝ)
        (cut β (h / (t 0 - τ))) (Fin.cons τ t : Fin (m + 2) → ℝ)) v (r ^ 2) →
      ∀ N : ℕ, 0 < N →
        |v X₀ - u X₀ - h / N * ∑ j ∈ Finset.range N,
          om0 (ξ r (s 0 - ((j + 1 : ℕ) : ℝ) / N * (s 0 - σ)))
            (υ r (t 0 - ((j + 1 : ℕ) : ℝ) / N * (t 0 - τ)))| ≤ 2 * h / N + C * h ^ (4 / 3 : ℝ) := by
  have hd := H.dat
  have hX₀ := H.mem
  have hsσ : 0 < s 0 - σ := by linarith
  have htτ : 0 < t 0 - τ := by linarith
  obtain ⟨C, h₀, hh₀, hC⟩ := cluster_stab (ra := 1) (rb := 7 / 5) hd hσ hτ one_pos (by norm_num) hX₀
  have hα0 := hd.α_pos 0
  have hβ0 := hd.β_pos 0
  refine ⟨max C 0, min h₀ (min (α 0 * (s 0 - σ)) (β 0 * (t 0 - τ))), le_max_right _ _,
    lt_min hh₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro h hh r hr u v hu hv N hN
  have hh0 : 0 < h := hh.1
  have hr0 : 0 < r := by linarith [hr.1]
  have hhC : h < h₀ := hh.2.trans_le (min_le_left _ _)
  have hhA : h < α 0 * (s 0 - σ) := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhB : h < β 0 * (t 0 - τ) := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set d := h / (s 0 - σ) with hd_def
  set d' := h / (t 0 - τ) with hd'_def
  have d1 : 0 < d := by positivity
  have d2 : d < α 0 := by rw [hd_def, div_lt_iff₀ hsσ]; exact hhA
  have d3 : 0 < d' := by positivity
  have d4 : d' < β 0 := by rw [hd'_def, div_lt_iff₀ htτ]; exact hhB
  have dA1 : d ≤ 1 := by
    have := Finset.single_le_sum (fun i _ => (hd.α_pos i).le) (Finset.mem_univ (0 : Fin (n + 1)))
    rw [hd.α_sum] at this; linarith
  have dB1 : d' ≤ 1 := by
    have := Finset.single_le_sum (fun i _ => (hd.β_pos i).le) (Finset.mem_univ (0 : Fin (m + 1)))
    rw [hd.β_sum] at this; linarith
  have e1 : ∀ l : ℝ, (s 0 - (s 0 - l * (s 0 - σ))) * d = l * h := fun l => by
    rw [hd_def]; field_simp; ring
  have e2 : ∀ l : ℝ, (t 0 - (t 0 - l * (t 0 - τ))) * d' = l * h := fun l => by
    rw [hd'_def]; field_simp; ring
  let S1 : ℝ → Fin (n + 2) → ℝ := fun l => Fin.cons (s 0 - l * (s 0 - σ)) s
  let T1 : ℝ → Fin (m + 2) → ℝ := fun l => Fin.cons (t 0 - l * (t 0 - τ)) t
  have hD : ∀ l : ℝ, 0 < l → Dat (cut α d) (S1 l) (cut β d') (T1 l) := fun l hl =>
    dat_cut hd d1 d2 d3 d4 (by have := mul_pos hl hsσ; linarith) (by have := mul_pos hl htτ; linarith)
  -- the solutions along the way
  have key : ∀ l : ℝ, 0 < l → ∃ (w : Plane → ℝ) (o : ℝ), 0 ≤ o ∧ o ≤ 1 ∧
      solves Tri (fun _ => 1) (trc (c + l * h) (cut α d) (S1 l) (cut β d') (T1 l)) w (r ^ 2) ∧
      (∀ l' : ℝ, 0 < l' → ∀ w' : Plane → ℝ,
        solves Tri (fun _ => 1) (trc (c + l' * h) (cut α d) (S1 l') (cut β d') (T1 l')) w' (r ^ 2) →
          w' X₀ - w X₀ ≤ (l' - l) * h * o) ∧
      (l ≤ 1 → |o - om0 (ξ r (s 0 - l * (s 0 - σ))) (υ r (t 0 - l * (t 0 - τ)))| ≤
        C * h ^ (1 / 3 : ℝ)) := by
    intro l hl
    obtain ⟨x', y', a', b', ξ', υ', H'⟩ := nrm_exists (hD l hl) hX₀
    have hcfg := H'.cfg r hr0
    have hpt := H'.pt r hr0
    obtain ⟨w, hw, -, -⟩ := solve_cfg hr0 (hD l hl) hcfg (c + l * h)
    have hI : 0 < Complex.I.im := by simp
    refine ⟨w, (Complex.arg (Complex.I - (y' r 0 : ℂ)) - Complex.arg (Complex.I - (x' r 0 : ℂ))) /
      Real.pi, ?_, ?_, hw, ?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr (p3_arg_mono hI (hcfg.gap 0 0).le)) Real.pi_pos.le
    · rw [div_le_one Real.pi_pos]
      linarith [(p3_arg_mem hI (y' r 0)).2, (p3_arg_mem hI (x' r 0)).1]
    · intro l' hl' w' hw'
      have h1 := corner_ineq (e := (l' - l) * h) hr0 (hD l hl) hcfg hw hw'
        (by rw [p3_tr0 (hD l' hl')]; ring)
        (fun i => by
          have hq := p3_part (hD l hl).α_pos i
          exact (p3_trA hd d1 d2 d3 d4 (e1 l') dA1 hq (hD l' hl')).trans
            (p3_trA hd d1 d2 d3 d4 (e1 l) dA1 hq (hD l hl)).symm)
        (fun j => by
          have hq := p3_part (hD l hl).β_pos j
          exact (p3_trB hd d1 d2 d3 d4 (e2 l') dB1 hq (hD l' hl')).trans
            (p3_trB hd d1 d2 d3 d4 (e2 l) dB1 hq (hD l hl)).symm)
        hI
      rwa [hpt] at h1
    · intro hl1
      have hs1 : s 0 - l * (s 0 - σ) < s 0 := by have := mul_pos hl hsσ; linarith
      have ht1 : t 0 - l * (t 0 - τ) < t 0 := by have := mul_pos hl htτ; linarith
      exact hC r hr l ⟨hl, hl1⟩ h ⟨hh0, hhC⟩ (x r) (y r) (a r) (b r) (H.cfg r hr0) Complex.I hI
        (H.pt r hr0) (x' r) (y' r) (a' r) (b' r) hcfg Complex.I hI hpt _ _
        (H.ξ_mem r hr0 _ hs1) (H.υ_mem r hr0 _ ht1) (H.ξ_eq r hr0 _ hs1)
        (by have := H.υ_eq r hr0 _ ht1; rwa [F1_eq] at this)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hN0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  set L : ℝ := ((M + 1 : ℕ) : ℝ) with hL
  have hlp : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ) / L := fun k => div_pos (by positivity) hN0
  choose w o ho0 ho1 hw hinc hcl using fun k : ℕ => key (((k + 1 : ℕ) : ℝ) / L) (hlp k)
  have hr2 : 0 < r ^ 2 := by positivity
  -- end point
  have hvw : v X₀ = w M X₀ := by
    have h1 : ((M + 1 : ℕ) : ℝ) / L = 1 := div_self hN0.ne'
    have h2 := hw M
    rw [h1] at h2
    have e3 : S1 1 = Fin.cons σ s := by simp only [S1]; congr 1; ring
    have e4 : T1 1 = Fin.cons τ t := by simp only [T1]; congr 1; ring
    rw [e3, e4, one_mul] at h2
    have h3 := bd_stab (e := 0) p3_open p3_bdd hr2 hv h2 (fun X _ => by simp) hX₀
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h3)
  -- first step
  have hfirst : |w 0 X₀ - u X₀| ≤ h / L := by
    refine bd_stab p3_open p3_bdd hr2 (hw 0) hu ?_ hX₀
    have h1 : ((0 + 1 : ℕ) : ℝ) / L * h = h / L := by simp; ring
    have h2 := trc_cut (c := c) hd d1 d2 d3 d4 (e1 (((0 + 1 : ℕ) : ℝ) / L)) (e2 (((0 + 1 : ℕ) : ℝ) / L))
      (mul_nonneg (hlp 0).le hh0.le)
    intro X hX
    have h3 := h2 X hX
    rw [← h1]
    exact h3
  have hstep : ∀ i j : ℕ, w j X₀ - w i X₀ ≤ ((j : ℝ) - i) * (h / L) * o i := by
    intro i j
    have h1 := hinc i _ (hlp j) (w j) (hw j)
    refine h1.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  let S : ℕ → ℝ := fun k => if k = 0 then u X₀ else w (k - 1) X₀
  let om : ℕ → ℝ := fun k => o (k - 1)
  have hsum := fl_sum (S := S) (om := om) (e := h / L) (by positivity) (fun k => ho0 _) (fun k => ho1 _)
    (by simpa [S] using hfirst) M (by
      intro k hk _
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have h1 := hstep i (i + 1)
      have h2 := hstep (i + 1) i
      simp only [S, om, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, Nat.add_eq_zero_iff,
        one_ne_zero, and_false]
      push_cast at h1 h2
      constructor
      · nlinarith
      · nlinarith) M le_rfl
  have hS1 : S (M + 1) = v X₀ := by simp [S, hvw]
  have hS0 : S 0 = u X₀ := by simp [S]
  rw [hS1, hS0] at hsum
  simp only [om, Nat.add_sub_cancel] at hsum
  -- replacing the arcs
  have hrep : |h / L * ∑ j ∈ Finset.range (M + 1), o j - h / L * ∑ j ∈ Finset.range (M + 1),
      om0 (ξ r (s 0 - ((j + 1 : ℕ) : ℝ) / L * (s 0 - σ)))
        (υ r (t 0 - ((j + 1 : ℕ) : ℝ) / L * (t 0 - τ)))| ≤ max C 0 * h ^ (4 / 3 : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < h / L)]
    have h1 : ∀ j ∈ Finset.range (M + 1), |o j - om0 (ξ r (s 0 - ((j + 1 : ℕ) : ℝ) / L * (s 0 - σ)))
        (υ r (t 0 - ((j + 1 : ℕ) : ℝ) / L * (t 0 - τ)))| ≤ max C 0 * h ^ (1 / 3 : ℝ) := by
      intro j hj
      have h2 : ((j + 1 : ℕ) : ℝ) / L ≤ 1 := by
        rw [div_le_one hN0, hL]; exact_mod_cast Finset.mem_range.mp hj
      exact (hcl j h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hL] at h2
    have h3 : h ^ (4 / 3 : ℝ) = h * h ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hh0.le (by norm_num)]; norm_num
    calc h / L * _ ≤ h / L * (L * (max C 0 * h ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = max C 0 * h ^ (4 / 3 : ℝ) := by rw [h3]; field_simp
  rw [abs_le] at hsum hrep ⊢
  have e5 : 2 * h / L = 2 * (h / L) := by ring
  rw [e5]
  constructor <;> linarith [hsum.1, hsum.2, hrep.1, hrep.2]


/-! ### The flip from the overlap and the averaged corner increments -/

/-- the base trace with a cut corner of slopes `σ`, `τ` and height `h` -/
noncomputable abbrev p4_tr {n m : ℕ} (α s : Fin (n + 1) → ℝ) (β t : Fin (m + 1) → ℝ)
    (c σ τ h : ℝ) : Plane → ℝ :=
  trc (c + h) (cut α (h / (s 0 - σ))) (Fin.cons σ s : Fin (n + 2) → ℝ)
    (cut β (h / (t 0 - τ))) (Fin.cons τ t : Fin (m + 2) → ℝ)

theorem p4_count {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) {N : ℕ} (hN : 2 / κ ≤ N) (q : ℕ → ℝ)
    (hq0 : ∀ j < N, 0 ≤ q j) (hq : ∀ j < N, 1 - κ ≤ ((j + 1 : ℕ) : ℝ) / N → κ ≤ q j) :
    κ ^ 2 / 2 * N ≤ ∑ j ∈ Finset.range N, q j := by
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have h2 : 2 ≤ N * κ := by rwa [div_le_iff₀ h0] at hN
  set M := ⌊κ * N⌋₊ with hM
  have hM1 : (M : ℝ) ≤ κ * N := Nat.floor_le (by positivity)
  have hM2 : κ * N < M + 1 := Nat.lt_floor_add_one _
  have hMN : M ≤ N := by
    have : (M : ℝ) ≤ N := hM1.trans (by nlinarith)
    exact_mod_cast this
  have h3 : ∑ j ∈ Finset.Ico (N - M) N, q j ≤ ∑ j ∈ Finset.range N, q j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j hj _ => ?_)
    · rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2
    · exact hq0 j (Finset.mem_range.mp hj)
  have h4 : ∑ _j ∈ Finset.Ico (N - M) N, κ ≤ ∑ j ∈ Finset.Ico (N - M) N, q j := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    refine hq j hj.2 ?_
    rw [le_div_iff₀ hNp]
    have h5 : N ≤ j + M := by omega
    have h6 : (N : ℝ) ≤ j + M := by exact_mod_cast h5
    push_cast
    nlinarith
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h4
  have h7 : N - (N - M) = M := by omega
  rw [h7] at h4
  nlinarith

theorem p4_tail {n : ℕ} {α s : Fin (n + 1) → ℝ} {d σ : ℝ} (hd : 0 ≤ d) (Λ : ℝ) :
    ∑ i with (Fin.cons σ s : Fin (n + 2) → ℝ) i < -Λ, cut α d i ≤ ∑ i with s i < -Λ, α i + d := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, cut]
  have h1 : (if σ < -Λ then d else 0) ≤ d := by split_ifs <;> linarith
  have h2 : ∑ i, (if s i < -Λ then (if i = 0 then α 0 - d else α i) else 0) ≤
      ∑ i, if s i < -Λ then α i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h3 h4
    · subst h4; linarith
    · exact le_rfl
    · exact le_rfl
  linarith

theorem p4_slope {n : ℕ} {s : Fin (n + 1) → ℝ} (hs : StrictMono s) {σ : ℝ} (hσ : σ < s 0)
    (i : Fin (n + 2)) : (Fin.cons σ s : Fin (n + 2) → ℝ) i ≤ s (Fin.last n) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact hσ.le.trans (hs.monotone (Fin.le_last 0))
  · simp only [Fin.cons_succ]; exact hs.monotone (Fin.le_last i)

/-- the averaged corner increments of the four cut data -/
theorem p4_low {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} {X₀ : Plane}
    {x : ℝ → Fin (n + 1) → ℝ} {y : ℝ → Fin (m + 1) → ℝ} {a b : ℝ → ℝ} {ξ υ : ℝ → ℝ → ℝ}
    (H : Nrm α s β t X₀ x y a b ξ υ) (c : ℝ) :
    ∃ s₁ s₂ t₁ t₂ r₀ κ C h₀ : ℝ, (s₁ < s 0 ∧ s₂ < s 0 ∧ t₁ < t 0 ∧ t₂ < t 0) ∧
      r₀ ∈ Icc (11 / 10 : ℝ) (12 / 10) ∧ 0 < κ ∧ 0 ≤ C ∧ 0 < h₀ ∧
      ∀ h ∈ Ioo 0 h₀, ∀ r ∈ Icc (1 : ℝ) (7 / 5), ∀ v₁ v₂ v₃ v₄ : Plane → ℝ,
        solves Tri (fun _ => 1) (p4_tr α s β t c s₁ t₁ h) v₁ (r ^ 2) →
        solves Tri (fun _ => 1) (p4_tr α s β t c s₁ t₂ h) v₂ (r ^ 2) →
        solves Tri (fun _ => 1) (p4_tr α s β t c s₂ t₁ h) v₃ (r ^ 2) →
        solves Tri (fun _ => 1) (p4_tr α s β t c s₂ t₂ h) v₄ (r ^ 2) →
        (r₀ < r → |v₁ X₀ - v₂ X₀ - v₃ X₀ + v₄ X₀| ≤ C * h ^ (4 / 3 : ℝ)) ∧
        (r < r₀ → h * ((κ * (r₀ - r)) ^ 2 / 2) - C * h ^ (4 / 3 : ℝ) ≤
          v₁ X₀ - v₂ X₀ - v₃ X₀ + v₄ X₀) := by
  obtain ⟨s₁, s₂, t₁, t₂, r₀, κ, hs₁, hs₂, ht₁, ht₂, hr₀, hκ, hκ1, hov⟩ := overlap H
  obtain ⟨C₁, h₁, hC₁, hh₁, S₁⟩ := corner_sum H c hs₁ ht₁
  obtain ⟨C₂, h₂, hC₂, hh₂, S₂⟩ := corner_sum H c hs₁ ht₂
  obtain ⟨C₃, h₃, hC₃, hh₃, S₃⟩ := corner_sum H c hs₂ ht₁
  obtain ⟨C₄, h₄, hC₄, hh₄, S₄⟩ := corner_sum H c hs₂ ht₂
  refine ⟨s₁, s₂, t₁, t₂, r₀, κ, C₁ + C₂ + C₃ + C₄ + 1, min (min h₁ h₂) (min h₃ h₄),
    ⟨hs₁, hs₂, ht₁, ht₂⟩, hr₀, hκ, by positivity, by positivity, ?_⟩
  intro h hh r hr v₁ v₂ v₃ v₄ hv₁ hv₂ hv₃ hv₄
  have hhp : 0 < h := hh.1
  have hb := lt_min_iff.mp hh.2
  have hb1 := lt_min_iff.mp hb.1
  have hb2 := lt_min_iff.mp hb.2
  have hrp : 0 < r := by linarith [hr.1]
  obtain ⟨u, hu, -, -⟩ := solve_cfg hrp H.dat (H.cfg r hrp) c
  set P := h ^ (4 / 3 : ℝ) with hP
  have hPp : 0 < P := Real.rpow_pos_of_pos hhp _
  set D := v₁ X₀ - v₂ X₀ - v₃ X₀ + v₄ X₀ with hD
  let q : ℕ → ℕ → ℝ := fun N j =>
    om0 (ξ r (s 0 - ((j + 1 : ℕ) : ℝ) / N * (s 0 - s₁)))
        (υ r (t 0 - ((j + 1 : ℕ) : ℝ) / N * (t 0 - t₁))) -
      om0 (ξ r (s 0 - ((j + 1 : ℕ) : ℝ) / N * (s 0 - s₁)))
        (υ r (t 0 - ((j + 1 : ℕ) : ℝ) / N * (t 0 - t₂))) -
      om0 (ξ r (s 0 - ((j + 1 : ℕ) : ℝ) / N * (s 0 - s₂)))
        (υ r (t 0 - ((j + 1 : ℕ) : ℝ) / N * (t 0 - t₁))) +
      om0 (ξ r (s 0 - ((j + 1 : ℕ) : ℝ) / N * (s 0 - s₂)))
        (υ r (t 0 - ((j + 1 : ℕ) : ℝ) / N * (t 0 - t₂)))
  have hl : ∀ N j : ℕ, j < N → ((j + 1 : ℕ) : ℝ) / N ∈ Ioc (0 : ℝ) 1 := by
    intro N j hj
    have h1 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one h1]
    exact_mod_cast hj
  have hq : ∀ N j : ℕ, j < N → 0 ≤ q N j ∧ (r₀ < r → q N j = 0) ∧
      (r < r₀ → 1 - κ * (r₀ - r) ≤ ((j + 1 : ℕ) : ℝ) / N → κ * (r₀ - r) ≤ q N j) :=
    fun N j hj => hov r hr _ (hl N j hj) _ rfl
  have hmain : ∀ N : ℕ, 0 < N → 8 * h / P ≤ N →
      |D - h / N * ∑ j ∈ Finset.range N, q N j| ≤ (C₁ + C₂ + C₃ + C₄ + 1) * P := by
    intro N hN hNP
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have e1 := abs_le.mp (S₁ h ⟨hhp, hb1.1⟩ r hr u v₁ hu hv₁ N hN)
    have e2 := abs_le.mp (S₂ h ⟨hhp, hb1.2⟩ r hr u v₂ hu hv₂ N hN)
    have e3 := abs_le.mp (S₃ h ⟨hhp, hb2.1⟩ r hr u v₃ hu hv₃ N hN)
    have e4 := abs_le.mp (S₄ h ⟨hhp, hb2.2⟩ r hr u v₄ hu hv₄ N hN)
    have e5 : 4 * (2 * h / N) ≤ P := by
      rw [div_le_iff₀ hPp] at hNP
      have : 4 * (2 * h / N) = 8 * h / N := by ring
      rw [this, div_le_iff₀ hNp]
      linarith
    rw [← hP] at e1 e2 e3 e4
    simp only [q, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [mul_add, mul_sub, mul_sub]
    exact abs_le.mpr ⟨by linarith [e1.1, e2.2, e3.2, e4.1], by linarith [e1.2, e2.1, e3.1, e4.2]⟩
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (8 * h / P))
    have hN1 : 0 < N := by
      have : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN
      exact_mod_cast this
    have := hmain N hN1 ((le_max_right _ _).trans hN)
    rwa [Finset.sum_eq_zero fun j hj => (hq N j (Finset.mem_range.mp hj)).2.1 hlt, mul_zero,
      sub_zero] at this
  · have hδ : 0 < κ * (r₀ - r) := mul_pos hκ (by linarith)
    have hδ1 : κ * (r₀ - r) ≤ 1 := by nlinarith [hr₀.2, hr.1]
    obtain ⟨N, hN⟩ := exists_nat_ge (max (2 / (κ * (r₀ - r))) (max 1 (8 * h / P)))
    have hN1 : 0 < N := by
      have : (1 : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
      exact_mod_cast this
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have h5 := (abs_le.mp (hmain N hN1 (((le_max_right _ _).trans (le_max_right _ _)).trans hN))).1
    have h6 := p4_count hδ hδ1 ((le_max_left _ _).trans hN) (q N) (fun j hj => (hq N j hj).1)
      (fun j hj => (hq N j hj).2.2 hlt)
    have h7 : h * ((κ * (r₀ - r)) ^ 2 / 2) ≤ h / N * ∑ j ∈ Finset.range N, q N j := by
      have h8 := mul_le_mul_of_nonneg_left h6 (div_pos hhp hNp).le
      have h9 : h / N * ((κ * (r₀ - r)) ^ 2 / 2 * N) = h * ((κ * (r₀ - r)) ^ 2 / 2) := by
        field_simp
      linarith
    linarith

theorem p4_small (g : ℝ) {k : ℕ} (hk : k ≠ 0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), g * w ^ k < e := by
  have h1 : Tendsto (fun w : ℝ => g * w ^ k) (𝓝 0) (𝓝 (g * 0 ^ k)) :=
    ((continuous_id.pow k).const_mul g).tendsto 0
  rw [zero_pow hk, mul_zero] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds he)

/-- the eleventh difference sees the corner -/
theorem p4_arith {r₀ κ C K w : ℝ} (hr₀ : r₀ ∈ Icc (11 / 10 : ℝ) (12 / 10)) (hκ : 0 < κ)
    (hw : 0 < w) (hw1 : 1 * w ^ 3 < 1 / 25)
    (hw2 : 4 * K * w ^ 3 < κ ^ 2 / 144) (hw3 : 2048 * C * w ^ 2 < κ ^ 2 / 144)
    (F₁ F₂ F₃ F₄ : ℝ → ℝ)
    (hF₁ : |diff (w ^ 3) 11 F₁ (r₀ ^ 2 - w ^ 3 / 2)| ≤ K * (w ^ 3) ^ 11)
    (hF₂ : |diff (w ^ 3) 11 F₂ (r₀ ^ 2 - w ^ 3 / 2)| ≤ K * (w ^ 3) ^ 11)
    (hF₃ : |diff (w ^ 3) 11 F₃ (r₀ ^ 2 - w ^ 3 / 2)| ≤ K * (w ^ 3) ^ 11)
    (hF₄ : |diff (w ^ 3) 11 F₄ (r₀ ^ 2 - w ^ 3 / 2)| ≤ K * (w ^ 3) ^ 11)
    (hD : ∀ r ∈ Icc (1 : ℝ) (7 / 5),
      (r₀ < r → |F₁ (r ^ 2) - F₂ (r ^ 2) - F₃ (r ^ 2) + F₄ (r ^ 2)| ≤ C * w ^ 32) ∧
      (r < r₀ → w ^ 24 * ((κ * (r₀ - r)) ^ 2 / 2) - C * w ^ 32 ≤
        F₁ (r ^ 2) - F₂ (r ^ 2) - F₃ (r ^ 2) + F₄ (r ^ 2))) : False := by
  have hp : 0 < w ^ 3 := by positivity
  rw [one_mul] at hw1
  have hr1 := hr₀.1
  have hr2 := hr₀.2
  have hsq1 : 121 / 100 ≤ r₀ ^ 2 := by nlinarith
  have hsq2 : r₀ ^ 2 ≤ 144 / 100 := by nlinarith
  have hc := fl_diff_comb (w ^ 3) 11 F₁ F₂ F₃ F₄ (r₀ ^ 2 - w ^ 3 / 2)
  have hf := fl_diff_first (h := w ^ 3) 11 (fun q => F₁ q - F₂ q - F₃ q + F₄ q)
    (r₀ ^ 2 - w ^ 3 / 2) (C * w ^ 32) (by
      intro j hj1 hj2
      have a1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have a2 : (j : ℝ) ≤ 11 := by exact_mod_cast hj2
      have a3 : 1 * w ^ 3 ≤ j * w ^ 3 := mul_le_mul_of_nonneg_right a1 hp.le
      have a4 : j * w ^ 3 ≤ 11 * w ^ 3 := mul_le_mul_of_nonneg_right a2 hp.le
      have a5 : 0 ≤ r₀ ^ 2 - w ^ 3 / 2 + j * w ^ 3 := by linarith
      have a6 := (hD (Real.sqrt (r₀ ^ 2 - w ^ 3 / 2 + j * w ^ 3))
        ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩⟩).1
        (Real.lt_sqrt_of_sq_lt (by linarith))
      rw [Real.sq_sqrt a5] at a6
      exact a6)
  rw [hc] at hf
  have b0 : 0 ≤ r₀ ^ 2 - w ^ 3 / 2 := by linarith
  set r := Real.sqrt (r₀ ^ 2 - w ^ 3 / 2) with hr
  have b1 : r ^ 2 = r₀ ^ 2 - w ^ 3 / 2 := Real.sq_sqrt b0
  have b2 : 1 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have b3 : r < r₀ := by
    rw [hr, Real.sqrt_lt' (by linarith)]; linarith
  have b4 := (hD r ⟨b2, by linarith⟩).2 b3
  rw [b1] at b4
  have b5 : w ^ 3 / 6 ≤ r₀ - r := by nlinarith
  have b6 : (κ * (w ^ 3 / 6)) ^ 2 ≤ (κ * (r₀ - r)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left b5 hκ.le) 2
  have b7 : w ^ 24 * ((κ * (w ^ 3 / 6)) ^ 2 / 2) ≤ w ^ 24 * ((κ * (r₀ - r)) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b8 : w ^ 24 * ((κ * (w ^ 3 / 6)) ^ 2 / 2) = w ^ 30 * (κ ^ 2 / 72) := by ring
  generalize diff (w ^ 3) 11 F₁ (r₀ ^ 2 - w ^ 3 / 2) = d₁ at *
  generalize diff (w ^ 3) 11 F₂ (r₀ ^ 2 - w ^ 3 / 2) = d₂ at *
  generalize diff (w ^ 3) 11 F₃ (r₀ ^ 2 - w ^ 3 / 2) = d₃ at *
  generalize diff (w ^ 3) 11 F₄ (r₀ ^ 2 - w ^ 3 / 2) = d₄ at *
  have e1 := abs_le.mp hF₁
  have e2 := abs_le.mp hF₂
  have e3 := abs_le.mp hF₃
  have e4 := abs_le.mp hF₄
  have e5 := abs_le.mp hf
  have e6 : (-1 : ℝ) ^ 11 = -1 := by norm_num
  have e7 : (2 : ℝ) ^ 11 - 1 = 2047 := by norm_num
  simp only [e6, e7] at e5
  have e8 : w ^ 30 * (κ ^ 2 / 72) ≤ 4 * (K * (w ^ 3) ^ 11) + 2048 * (C * w ^ 32) := by
    linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
  have e9 : 4 * (K * (w ^ 3) ^ 11) + 2048 * (C * w ^ 32) =
      w ^ 30 * (4 * K * w ^ 3 + 2048 * C * w ^ 2) := by ring
  rw [e9] at e8
  have := le_of_mul_le_mul_left e8 (by positivity : 0 < w ^ 30)
  linarith

/-- T3c: arbitrarily small admissible changes make an 11-th difference as large as we like. -/
theorem flip {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} (hd : Dat α s β t) (c : ℝ)
    {X₀ : Plane} (hX₀ : X₀ ∈ Tri) {η : ℝ} (hη : 0 < η) (K : ℝ) :
    ∃ (α' s' : Fin (n + 2) → ℝ) (β' t' : Fin (m + 2) → ℝ) (c' : ℝ), Dat α' s' β' t' ∧
      (∀ X ∈ frontier Tri, |trc c' α' s' β' t' X - trc c α s β t X| ≤ η) ∧
      (∀ i, s' i ≤ s (Fin.last n)) ∧ (∀ j, t' j ≤ t (Fin.last m)) ∧
      (∀ Λ, ∑ i with s' i < -Λ, α' i ≤ ∑ i with s i < -Λ, α i + η) ∧
      (∀ Λ, ∑ j with t' j < -Λ, β' j ≤ ∑ j with t j < -Λ, β j + η) ∧
      ∀ v, Family Tri (fun _ => 1) (trc c' α' s' β' t') v → RoughAt X₀ 11 K v := by
  obtain ⟨x, y, a, b, ξ, υ, H⟩ := nrm_exists hd hX₀
  obtain ⟨s₁, s₂, t₁, t₂, r₀, κ, C, h₀, ⟨hs₁, hs₂, ht₁, ht₂⟩, hr₀, hκ, hC, hh₀, hlow⟩ := p4_low H c
  by_contra hno
  have key : ∀ h σ τ : ℝ, 0 < h → h < η → σ < s 0 → τ < t 0 → h / (s 0 - σ) < min (α 0) η →
      h / (t 0 - τ) < min (β 0) η →
      ∃ v, Family Tri (fun _ => 1) (p4_tr α s β t c σ τ h) v ∧ ¬ RoughAt X₀ 11 K v := by
    intro h σ τ hh hhη hσ hτ h1 h2
    by_contra hn
    push Not at hn
    have h1' := lt_min_iff.mp h1
    have h2' := lt_min_iff.mp h2
    have p1 : 0 < s 0 - σ := by linarith
    have p2 : 0 < t 0 - τ := by linarith
    have q1 : 0 < h / (s 0 - σ) := div_pos hh p1
    have q2 : 0 < h / (t 0 - τ) := div_pos hh p2
    refine hno ⟨_, _, _, _, _, dat_cut hd q1 h1'.1 q2 h2'.1 hσ hτ, fun X hX => ?_,
      p4_slope hd.s_mono hσ, p4_slope hd.t_mono hτ, fun Λ => ?_, fun Λ => ?_, hn⟩
    · exact (trc_cut hd q1 h1'.1 q2 h2'.1 (mul_div_cancel₀ h p1.ne') (mul_div_cancel₀ h p2.ne')
        hh.le X hX).trans hhη.le
    · exact (p4_tail q1.le Λ).trans (by linarith [h1'.2])
    · exact (p4_tail q2.le Λ).trans (by linarith [h2'.2])
  have hα := hd.α_pos 0
  have hβ := hd.β_pos 0
  have ev := (p4_small 1 (k := 24) (by norm_num) hη).and <|
    (p4_small (s 0 - s₁)⁻¹ (k := 24) (by norm_num) (lt_min hα hη)).and <|
    (p4_small (s 0 - s₂)⁻¹ (k := 24) (by norm_num) (lt_min hα hη)).and <|
    (p4_small (t 0 - t₁)⁻¹ (k := 24) (by norm_num) (lt_min hβ hη)).and <|
    (p4_small (t 0 - t₂)⁻¹ (k := 24) (by norm_num) (lt_min hβ hη)).and <|
    (p4_small 1 (k := 24) (by norm_num) hh₀).and <|
    (p4_small 1 (k := 3) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 25)).and <|
    (p4_small (4 * K) (k := 3) (by norm_num) (by positivity : 0 < κ ^ 2 / 144)).and <|
    (p4_small (2048 * C) (k := 2) (by norm_num) (by positivity : 0 < κ ^ 2 / 144)).and
      self_mem_nhdsWithin
  obtain ⟨w, w1, w2, w3, w4, w5, w6, w7, w8, w9, hw⟩ := ev.exists
  replace hw : 0 < w := hw
  rw [one_mul] at w1 w6
  rw [inv_mul_eq_div] at w2 w3 w4 w5
  have hh : 0 < w ^ 24 := by positivity
  obtain ⟨v₁, hv₁, hn₁⟩ := key (w ^ 24) s₁ t₁ hh w1 hs₁ ht₁ w2 w4
  obtain ⟨v₂, hv₂, hn₂⟩ := key (w ^ 24) s₁ t₂ hh w1 hs₁ ht₂ w2 w5
  obtain ⟨v₃, hv₃, hn₃⟩ := key (w ^ 24) s₂ t₁ hh w1 hs₂ ht₁ w3 w4
  obtain ⟨v₄, hv₄, hn₄⟩ := key (w ^ 24) s₂ t₂ hh w1 hs₂ ht₂ w3 w5
  have hp : 0 < w ^ 3 := by positivity
  have hsq1 : 121 / 100 ≤ r₀ ^ 2 := by nlinarith [hr₀.1]
  have hsq2 : r₀ ^ 2 ≤ 144 / 100 := by nlinarith [hr₀.1, hr₀.2]
  have hR : ∀ v : ℝ → Plane → ℝ, ¬ RoughAt X₀ 11 K v →
      |diff (w ^ 3) 11 (fun q => v q X₀) (r₀ ^ 2 - w ^ 3 / 2)| ≤ K * (w ^ 3) ^ 11 := by
    intro v hv
    by_contra hlt
    push Not at hlt
    exact hv ⟨r₀ ^ 2 - w ^ 3 / 2, w ^ 3, by linarith, hp, by push_cast; linarith, hlt⟩
  have hrp : (w ^ 24) ^ (4 / 3 : ℝ) = w ^ 32 := by
    rw [← Real.rpow_natCast w 24, ← Real.rpow_mul hw.le, ← Real.rpow_natCast w 32]
    norm_num
  refine p4_arith hr₀ hκ hw w7 w8 w9 _ _ _ _ (hR v₁ hn₁) (hR v₂ hn₂) (hR v₃ hn₃) (hR v₄ hn₄) ?_
  intro r hr
  have hr2 : 0 < r ^ 2 := by have := hr.1; positivity
  have := hlow (w ^ 24) ⟨hh, w6⟩ r hr _ _ _ _ (hv₁ _ hr2) (hv₂ _ hr2) (hv₃ _ hr2) (hv₄ _ hr2)
  rw [hrp] at this
  exact this


/-! ### Assembly -/

theorem t4_bounded : Bornology.IsBounded Tri := by
  refine (Metric.isBounded_Icc (0 : Plane) 1).subset fun X hX => ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact hX.1.le
    · exact hX.2.1.le
  · fin_cases i
    · show X 0 ≤ 1; linarith [hX.2.1, hX.2.2]
    · show X 1 ≤ 1; linarith [hX.1, hX.2.2]

theorem t4_convex : Convex ℝ Tri := by
  have h1 : Convex ℝ {X : Plane | 0 < X 0} :=
    convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have h2 : Convex ℝ {X : Plane | 0 < X 1} :=
    convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have h3 : Convex ℝ {X : Plane | X 0 + X 1 < 1} :=
    convex_halfSpace_lt (f := fun X : Plane => X 0 + X 1)
      ⟨fun x y => by simp only [Pi.add_apply]; ring, fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring⟩ 1
  exact h1.inter (h2.inter h3)

theorem t4_mem : (![1 / 3, 1 / 3] : Plane) ∈ Tri := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

theorem t4_family {n m : ℕ} {α s : Fin (n + 1) → ℝ} {β t : Fin (m + 1) → ℝ} (hd : Dat α s β t)
    (c : ℝ) : ∃ v, Family Tri (fun _ => 1) (trc c α s β t) v := by
  have h : ∀ τ : ℝ, ∃ u, 0 < τ → solves Tri (fun _ => 1) (trc c α s β t) u τ := fun τ => by
    by_cases hτ : 0 < τ
    · have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
      obtain ⟨x, y, a, b, h1, h2, h3⟩ := config_exists (div_pos hr Real.pi_pos)
        hd.α_pos hd.β_pos hd.α_sum hd.β_sum s t
      obtain ⟨u, hu, -⟩ := solve_cfg hr hd ⟨h1, h2, h3⟩ c
      rw [Real.sq_sqrt hτ.le] at hu
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose v hv using h
  exact ⟨v, hv⟩

theorem t4_rough_open {φ : Plane → ℝ} {x₀ : Plane} (hx₀ : x₀ ∈ Tri) {m : ℕ} {K : ℝ}
    {v : ℝ → Plane → ℝ} (hv : Family Tri (fun _ => 1) φ v) (hK : RoughAt x₀ m K v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ψ, (∀ x ∈ frontier Tri, |ψ x - φ x| ≤ δ) →
      ∀ w, Family Tri (fun _ => 1) ψ w → RoughAt x₀ m K w := by
  obtain ⟨t, h, ht, hh, hth, hK⟩ := hK
  refine ⟨(|diff h m (fun s => v s x₀) t| - K * h ^ m) / 2 ^ (m + 1),
    div_pos (by linarith) (by positivity), fun ψ hψ w hw => ⟨t, h, ht, hh, hth, ?_⟩⟩
  have h1 := diff_close hh m (fun s => w s x₀) (fun s => v s x₀) t
    (fun s h1 _ => bd_stab t4_open t4_bounded (by linarith) (hw s (by linarith))
      (hv s (by linarith)) hψ hx₀)
  have h2 := abs_sub_abs_le_abs_sub (diff h m (fun s => v s x₀) t) (diff h m (fun s => w s x₀) t)
  rw [abs_sub_comm] at h1
  have h3 : 2 ^ m * ((|diff h m (fun s => v s x₀) t| - K * h ^ m) / 2 ^ (m + 1)) =
      (|diff h m (fun s => v s x₀) t| - K * h ^ m) / 2 := by
    rw [pow_succ]; field_simp
  linarith

/-- a stage of the construction: data on the legs and a tolerance -/
structure Stage where
  n : ℕ
  m : ℕ
  α : Fin (n + 1) → ℝ
  s : Fin (n + 1) → ℝ
  β : Fin (m + 1) → ℝ
  t : Fin (m + 1) → ℝ
  c : ℝ
  θ : ℝ
  dat : Dat α s β t
  pos : 0 < θ

noncomputable def Stage.tr (S : Stage) : Plane → ℝ := trc S.c S.α S.s S.β S.t

theorem t4_step {X₀ : Plane} (hX₀ : X₀ ∈ Tri) (k : ℕ) (S : Stage) : ∃ S' : Stage,
    (∀ X ∈ frontier Tri, |S'.tr X - S.tr X| ≤ S.θ / 2) ∧ S'.θ ≤ S.θ / 2 ∧
    (∀ i, S'.s i ≤ S.s (Fin.last S.n)) ∧ (∀ j, S'.t j ≤ S.t (Fin.last S.m)) ∧
    (∀ Λ, ∑ i with S'.s i < -Λ, S'.α i ≤ ∑ i with S.s i < -Λ, S.α i + S.θ / 2) ∧
    (∀ Λ, ∑ j with S'.t j < -Λ, S'.β j ≤ ∑ j with S.t j < -Λ, S.β j + S.θ / 2) ∧
    ∀ ψ, (∀ X ∈ frontier Tri, |ψ X - S'.tr X| ≤ S'.θ) →
      ∀ w, Family Tri (fun _ => 1) ψ w → RoughAt X₀ 11 k w := by
  obtain ⟨α', s', β', t', c', hd', h1, h2, h3, h4, h5, h6⟩ :=
    flip S.dat S.c hX₀ (half_pos S.pos) k
  obtain ⟨v, hv⟩ := t4_family hd' c'
  obtain ⟨δ, hδ, hδ'⟩ := t4_rough_open hX₀ hv (h6 v hv)
  exact ⟨⟨S.n + 1, S.m + 1, α', s', β', t', c', min δ (S.θ / 2), hd', lt_min hδ (half_pos S.pos)⟩,
    h1, min_le_right _ _, h2, h3, h4, h5,
    fun ψ hψ => hδ' ψ fun X hX => (hψ X hX).trans (min_le_left _ _)⟩

/-- finitely many stages have a common lower bound for the slopes -/
theorem t4_lower (N : ℕ → ℕ) (s : ∀ n, Fin (N n + 1) → ℝ) (K : ℕ) :
    ∃ Λ : ℝ, ∀ k ≤ K, ∀ i, -Λ ≤ s k i := by
  have h1 : ∀ k, ∃ Λ : ℝ, ∀ i, -Λ ≤ s k i := fun k => by
    refine ⟨∑ i, |s k i|, fun i => ?_⟩
    have a := Finset.single_le_sum (f := fun i => |s k i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have b := neg_abs_le (s k i)
    linarith
  choose L hL using h1
  refine ⟨∑ k ∈ Finset.range (K + 1), |L k|, fun k hk i => ?_⟩
  have a := Finset.single_le_sum (f := fun k => |L k|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega : k < K + 1))
  have b := hL k i
  have c := le_abs_self (L k)
  linarith

/-- tails of the slope distribution stay uniformly small -/
theorem t4_tight (N : ℕ → ℕ) (α s : ∀ n, Fin (N n + 1) → ℝ) (θ : ℕ → ℝ)
    (hθ : ∀ n, 0 < θ n) (hθ' : ∀ n, θ (n + 1) ≤ θ n / 2) (hθ0 : Tendsto θ atTop (𝓝 0))
    (hT : ∀ n Λ, ∑ i with s (n + 1) i < -Λ, α (n + 1) i ≤ ∑ i with s n i < -Λ, α n i + θ n / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, ∀ n, ∑ i with s n i < -Λ, α n i ≤ ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := (hθ0.eventually (gt_mem_nhds hε)).exists
  obtain ⟨Λ, hΛ⟩ := t4_lower N s K
  have hz : ∀ k ≤ K, ∑ i with s k i < -Λ, α k i = 0 := fun k hk => by
    rw [Finset.filter_false_of_mem fun i _ => not_lt.mpr (hΛ k hk i)]; simp
  have hj : ∀ j, ∑ i with s (K + j) i < -Λ, α (K + j) i ≤ θ K - θ (K + j) := by
    intro j
    induction j with
    | zero => simp only [add_zero, sub_self]; exact (hz K le_rfl).le
    | succ j ih =>
      have a := hT (K + j) Λ
      have b := hθ' (K + j)
      rw [← add_assoc]
      linarith
  refine ⟨Λ, fun n => ?_⟩
  rcases le_total n K with h | h
  · rw [hz n h]; exact hε.le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    linarith [hj j, hθ (K + j)]

theorem t4_disproof : ¬ (type_of% @OMA.S_mo_315938.main) := by
  intro hmain
  let X₀ : Plane := ![1 / 3, 1 / 3]
  have hX₀ : X₀ ∈ Tri := t4_mem
  choose nx h1 h2 h3 h4 h5 h6 h7 using fun k S => t4_step hX₀ k S
  let S₀ : Stage := ⟨0, 0, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0, 0, 1,
    ⟨fun _ => one_pos, fun _ => one_pos, by simp, by simp,
      fun i j h => by have := i.2; have := j.2; have := Fin.lt_def.mp h; omega,
      fun i j h => by have := i.2; have := j.2; have := Fin.lt_def.mp h; omega⟩, one_pos⟩
  let S : ℕ → Stage := fun n => Nat.rec S₀ (fun k p => nx k p) n
  let f : ℕ → Plane → ℝ := fun n => (S n).tr
  let θ : ℕ → ℝ := fun n => (S n).θ
  have hθ : ∀ n, 0 < θ n := fun n => (S n).pos
  have e1 : ∀ n, ∀ x ∈ frontier Tri, |f (n + 1) x - f n x| ≤ θ n / 2 := fun n => h1 n (S n)
  have e2 : ∀ n, θ (n + 1) ≤ θ n / 2 := fun n => h2 n (S n)
  have e3 : ∀ n ψ, (∀ x ∈ frontier Tri, |ψ x - f (n + 1) x| ≤ θ (n + 1)) →
      ∀ w, Family Tri (fun _ => 1) ψ w → RoughAt X₀ 11 n w := fun n => h7 n (S n)
  have hs0 : ∀ n i, (S n).s i ≤ 0 := by
    intro n
    induction n with
    | zero => exact fun i => le_rfl
    | succ n ih => exact fun i => (h3 n (S n) i).trans (ih _)
  have ht0 : ∀ n i, (S n).t i ≤ 0 := by
    intro n
    induction n with
    | zero => exact fun i => le_rfl
    | succ n ih => exact fun i => (h4 n (S n) i).trans (ih _)
  have hstep : ∀ n k, ∀ x ∈ frontier Tri, |f (n + k) x - f n x| ≤ θ n - θ (n + k) := by
    intro n k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      have a := ih x hx
      have b := e1 (n + k) x hx
      have c := e2 (n + k)
      have : f (n + (k + 1)) x - f n x =
          (f (n + k + 1) x - f (n + k) x) + (f (n + k) x - f n x) := by rw [← add_assoc]; ring
      rw [this, ← add_assoc]
      exact (abs_add_le _ _).trans (by linarith)
  have hθ0 : Tendsto θ atTop (𝓝 0) := by
    have hb : ∀ n, θ n ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => exact le_of_eq (by simp [θ, S, S₀])
      | succ n ih => rw [pow_succ]; linarith [e2 n]
    exact squeeze_zero (fun n => (hθ n).le) hb
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlim : ∀ x ∈ frontier Tri, ∃ l, Tendsto (fun n => f n x) atTop (𝓝 l) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := (hθ0.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq]
    linarith [hstep N k x hx, hθ (N + k)]
  choose! F hF using hlim
  have hFn : ∀ n, ∀ x ∈ frontier Tri, |F x - f n x| ≤ θ n := by
    intro n x hx
    have hsh : Tendsto (fun k => f (n + k) x) atTop (𝓝 (F x)) :=
      (hF x hx).comp (tendsto_add_atTop_nat n |>.congr fun k => by rw [add_comm])
    exact le_of_tendsto ((hsh.sub_const _).abs)
      (Eventually.of_forall fun k => (hstep n k x hx).trans (by linarith [hθ (n + k)]))
  have hunif : TendstoUniformlyOn f F atTop (frontier Tri) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hθ0.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [Real.dist_eq]
    exact (hFn n x hx).trans_lt hn
  have hsT := t4_tight (fun n => (S n).n) (fun n => (S n).α) (fun n => (S n).s) θ hθ e2 hθ0
    (fun n => h5 n (S n))
  have htT := t4_tight (fun n => (S n).m) (fun n => (S n).β) (fun n => (S n).t) θ hθ e2 hθ0
    (fun n => h6 n (S n))
  have hex : ∀ τ : ℝ, ∃ u, 0 < τ → solves Tri (fun _ => 1) F u τ := fun τ => by
    by_cases hτ : 0 < τ
    · obtain ⟨u, hu⟩ := limit_exists (Real.sqrt_pos.mpr hτ) (fun n => (S n).n) (fun n => (S n).m)
        (fun n => (S n).α) (fun n => (S n).s) (fun n => (S n).β) (fun n => (S n).t)
        (fun n => (S n).c) (fun n => (S n).dat) hs0 ht0 hsT htT F hunif
      rw [Real.sq_sqrt hτ.le] at hu
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose v hv using hex
  have hFc : ContinuousOn F (frontier Tri) :=
    ((hv 1 one_pos).1.mono frontier_subset_closure).congr
      fun x hx => ((hv 1 one_pos).2.2.2.1 hx).symm
  have hRΩ : ∀ x ∈ closure Tri, ∀ y ∈ closure Tri, ∀ i, |x i - y i| ≤ 1 := by
    intro x hx y hy i
    obtain ⟨a1, a2, a3⟩ := t4_closure hx
    obtain ⟨b1, b2, b3⟩ := t4_closure hy
    fin_cases i
    · show |x 0 - y 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · show |x 1 - y 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsm := hmain Tri (fun _ => 1) F v t4_open ⟨X₀, hX₀⟩ t4_bounded t4_convex contDiffOn_const
    (fun _ _ => one_pos) hFc (premise t4_open t4_bounded one_pos hRΩ hv)
  have hline : ContDiffOn ℝ ∞ (fun t : ℝ => v t X₀) (Ioi 0) :=
    hsm.comp (f := fun t : ℝ => (t, X₀)) (contDiffOn_id.prodMk contDiffOn_const)
      fun t ht => ⟨ht, hX₀⟩
  obtain ⟨K, hK⟩ := diff_bound hline 11
  obtain ⟨n, hn⟩ := exists_nat_ge K
  obtain ⟨t, h, ht, hh, hth, hlt⟩ := e3 n F (hFn (n + 1)) v hv
  have h8 := hK t h ht hh hth
  have h9 : K * h ^ 11 ≤ n * h ^ 11 := by gcongr
  linarith

end MA

open OMA.S_mo_315938 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315938.main) := MA.t4_disproof
