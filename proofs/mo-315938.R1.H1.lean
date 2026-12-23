import OMAReductions.R_mo_315938_R1

/-!
# Proof of `mo-315938.R1.H1`

Comparison estimate for smooth convex solutions of the planar Monge–Ampère equation
`det D²u_t = t f` with fixed continuous Dirichlet boundary data `φ`:
scaling `v = (√s / √t) u_t` matches `det D²v = s f = det D²u_s` while shifting the boundary
values by `((√s - √t) / √t) φ`. The classical comparison principle (proved via quadratic
perturbation `± ε ‖x‖²` and the `2 × 2` symmetric positive-definite determinant inequality)
bounds `‖u_s - v‖_∞`, and the triangle inequality yields the Lipschitz-in-`√s` bound.
-/

-- Step mo-315938.R1.H1: hypothesis H1 of reduction mo-315938.R1
-- Credit: @ordinarybob

open OMA.S_mo_315938 Set Filter
open scoped ContDiff Topology

private lemma hasDerivAt_line (x₀ h : Plane) (r : ℝ) :
    HasDerivAt (fun t : ℝ => x₀ + t • h) h r := by
  have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) r :=
    (hasDerivAt_id r).smul_const h
  rw [one_smul] at h1
  exact h1.const_add x₀

private lemma tendsto_line_zero (x₀ h : Plane) :
    Tendsto (fun t : ℝ => x₀ + t • h) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
  have hc : Continuous (fun t : ℝ => x₀ + t • h) := by fun_prop
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto

private lemma second_deriv_nonpos_of_isLocalMax {γ : ℝ → ℝ} {d₂ : ℝ}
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

private lemma plane_decomp (h : Plane) :
    h = h 0 • Pi.single 0 1 + h 1 • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp

private lemma sndFDeriv_line {w : Plane → ℝ} {x₀ : Plane} (h : Plane)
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

private lemma sndFDeriv_eq_quad {w : Plane → ℝ} {x₀ : Plane} (h : Plane)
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

private lemma sndFDeriv_nonneg_of_convex {Ω : Set Plane} {a : Plane → ℝ} {x₀ : Plane}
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

private lemma det_strict_mono_2x2 {a00 a01 a11 p00 p01 p11 : ℝ}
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

private lemma comparison_le {Ω : Set Plane} {a b : Plane → ℝ} {K : ℝ}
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

private lemma hessian_const_mul {Ω : Set Plane} {u : Plane → ℝ} {c : ℝ} {x : Plane}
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

theorem OMA.solution : OMA.R_mo_315938_R1.H1 := by
  intro Ω f φ u ho hn hb hv hf hp hφ hu t ht
  have hcl_comp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hfr_comp : IsCompact (frontier Ω) :=
    hcl_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨Mφ, hMφ_nn, hMφ⟩ : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ y ∈ frontier Ω, |φ y| ≤ Mφ := by
    by_cases hne : (frontier Ω).Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := hfr_comp.exists_isMaxOn hne (continuous_abs.comp_continuousOn hφ)
      exact ⟨|φ y₀|, abs_nonneg _, fun y hy => hy₀ hy⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun y hy => by rw [hne] at hy; exact hy.elim⟩
  have hut := (hu t ht).1
  obtain ⟨Mt, hMt_nn, hMt⟩ : ∃ Mt : ℝ, 0 ≤ Mt ∧ ∀ x ∈ closure Ω, |u t x| ≤ Mt := by
    obtain ⟨x₀, _, hx₀⟩ :=
      hcl_comp.exists_isMaxOn (hn.mono subset_closure) (continuous_abs.comp_continuousOn hut.1)
    exact ⟨|u t x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  refine ⟨(Mφ + Mt) / Real.sqrt t, ?_⟩
  intro s hs x hx
  have hus := (hu s hs).1
  set r : ℝ := Real.sqrt s / Real.sqrt t
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hs) hrt_pos
  let v : Plane → ℝ := fun y => r * u t y
  have hv_cont : ContinuousOn v (closure Ω) := continuousOn_const.mul hut.1
  have hv_conv : ConvexOn ℝ Ω v := hut.2.1.smul hr_pos.le
  have hv_sm : ContDiffOn ℝ ∞ v Ω := contDiffOn_const.mul hut.2.2.1
  have hv_det : ∀ y ∈ Ω, (hessian v y).det = s * f y := by
    intro y hy
    rw [hessian_const_mul ho hy hut.2.2.1, Matrix.det_smul, Fintype.card_fin, hut.2.2.2.2 y hy]
    have hr2 : r ^ 2 = s / t := by
      dsimp [r]
      rw [div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
    rw [hr2]
    field_simp [ht.ne']
  have hdet_eq : ∀ y ∈ Ω, (hessian (u s) y).det = (hessian v y).det := by
    intro y hy
    rw [hus.2.2.2.2 y hy, hv_det y hy]
  have hdet_pos : ∀ y ∈ Ω, 0 < (hessian (u s) y).det := by
    intro y hy
    rw [hus.2.2.2.2 y hy]
    exact mul_pos hs (hp y hy)
  have hdiff_r : |1 - r| = |Real.sqrt s - Real.sqrt t| / Real.sqrt t := by
    have h1 : 1 - r = -(Real.sqrt s - Real.sqrt t) / Real.sqrt t := by
      dsimp [r]; field_simp [hrt_pos.ne']; ring
    rw [h1, abs_div, abs_neg, abs_of_pos hrt_pos]
  have hbdy_abs : ∀ y ∈ frontier Ω, |u s y - v y| ≤ (Mφ / Real.sqrt t) * |Real.sqrt s - Real.sqrt t| := by
    intro y hy
    have hsub : u s y - v y = (1 - r) * φ y := by
      dsimp [v]
      rw [hus.2.2.2.1 hy, hut.2.2.2.1 hy]
      ring
    rw [hsub, abs_mul, hdiff_r]
    calc |Real.sqrt s - Real.sqrt t| / Real.sqrt t * |φ y|
        ≤ |Real.sqrt s - Real.sqrt t| / Real.sqrt t * Mφ :=
          mul_le_mul_of_nonneg_left (hMφ y hy) (by positivity)
      _ = Mφ / Real.sqrt t * |Real.sqrt s - Real.sqrt t| := by ring
  have hle1 : u s x - v x ≤ (Mφ / Real.sqrt t) * |Real.sqrt s - Real.sqrt t| :=
    comparison_le ho hb hus.1 hv_cont hus.2.1 hus.2.2.1 hv_sm hdet_eq hdet_pos
      (fun y hy => (le_abs_self _).trans (hbdy_abs y hy)) x hx
  have hle2 : v x - u s x ≤ (Mφ / Real.sqrt t) * |Real.sqrt s - Real.sqrt t| :=
    comparison_le ho hb hv_cont hus.1 hv_conv hv_sm hus.2.2.1
      (fun y hy => (hdet_eq y hy).symm)
      (fun y hy => by rw [← hdet_eq y hy]; exact hdet_pos y hy)
      (fun y hy => by rw [← neg_sub]; exact (neg_le_abs _).trans (hbdy_abs y hy)) x hx
  have huv : |u s x - v x| ≤ (Mφ / Real.sqrt t) * |Real.sqrt s - Real.sqrt t| :=
    abs_le.mpr ⟨by linarith, hle1⟩
  have hvt : |v x - u t x| ≤ (Mt / Real.sqrt t) * |Real.sqrt s - Real.sqrt t| := by
    have hsub : v x - u t x = -(1 - r) * u t x := by dsimp [v]; ring
    rw [hsub, abs_mul, abs_neg, hdiff_r]
    calc |Real.sqrt s - Real.sqrt t| / Real.sqrt t * |u t x|
        ≤ |Real.sqrt s - Real.sqrt t| / Real.sqrt t * Mt :=
          mul_le_mul_of_nonneg_left (hMt x (subset_closure hx)) (by positivity)
      _ = Mt / Real.sqrt t * |Real.sqrt s - Real.sqrt t| := by ring
  rw [Real.dist_eq]
  calc |u s x - u t x|
      = |(u s x - v x) + (v x - u t x)| := by ring_nf
    _ ≤ |u s x - v x| + |v x - u t x| := abs_add_le _ _
    _ ≤ (Mφ / Real.sqrt t) * |Real.sqrt s - Real.sqrt t| +
        (Mt / Real.sqrt t) * |Real.sqrt s - Real.sqrt t| := add_le_add huv hvt
    _ = (Mφ + Mt) / Real.sqrt t * |Real.sqrt s - Real.sqrt t| := by ring
