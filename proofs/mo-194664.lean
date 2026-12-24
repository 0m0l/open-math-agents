import OMAStatements.S_mo_194664
import Mathlib

section W249A
open Set Filter MeasureTheory Topology
open scoped Laplacian ContDiff SchwartzMap ENNReal

namespace OMA.W249

open Classical in
noncomputable def mu (s r : ℝ) : ℝ :=
  1 + (if s ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0) +
    (if r ∈ Set.range ((↑) : ℚ → ℝ) then 2 else 0)

theorem mu_bounds (s r : ℝ) : 1 ≤ mu s r ∧ mu s r ≤ 4 := by
  unfold mu; split_ifs <;> norm_num

theorem mu_mem (s r : ℝ) : mu s r ∈ ({1, 2, 3, 4} : Set ℝ) := by
  unfold mu; split_ifs <;> norm_num

theorem mu_eq {s r s' r' : ℝ} (h : mu s r = mu s' r') :
    (s ∈ Set.range ((↑) : ℚ → ℝ) ↔ s' ∈ Set.range ((↑) : ℚ → ℝ)) ∧
    (r ∈ Set.range ((↑) : ℚ → ℝ) ↔ r' ∈ Set.range ((↑) : ℚ → ℝ)) := by
  unfold mu at h
  by_cases h1 : s ∈ Set.range ((↑) : ℚ → ℝ) <;> by_cases h2 : r ∈ Set.range ((↑) : ℚ → ℝ) <;>
  by_cases h3 : s' ∈ Set.range ((↑) : ℚ → ℝ) <;> by_cases h4 : r' ∈ Set.range ((↑) : ℚ → ℝ) <;>
  simp only [h1, h2, h3, h4, if_true, if_false] at h <;> norm_num at h <;> tauto

theorem rat_const {B : Set ℂ} (hB : IsPreconnected B) {f : ℂ → ℝ} (hf : ContinuousOn f B)
    (h : ∀ x ∈ B, ∀ y ∈ B, (f x ∈ Set.range ((↑) : ℚ → ℝ) ↔ f y ∈ Set.range ((↑) : ℚ → ℝ))) :
    ∀ x ∈ B, ∀ y ∈ B, f x = f y := by
  have key : ∀ x ∈ B, ∀ y ∈ B, f x < f y → False := by
    intro x hx y hy hlt
    have hI := (hB.image f hf).Icc_subset (mem_image_of_mem f hx) (mem_image_of_mem f hy)
    by_cases hq : f x ∈ Set.range ((↑) : ℚ → ℝ)
    · obtain ⟨z, hz, h1, h2⟩ := exists_irrational_btwn hlt
      obtain ⟨w, hw, hwz⟩ := hI ⟨h1.le, h2.le⟩
      have := (h x hx w hw).1 hq
      rw [hwz] at this
      exact hz this
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      obtain ⟨w, hw, hwz⟩ := hI ⟨h1.le, h2.le⟩
      exact hq ((h x hx w hw).2 ⟨q, hwz.symm⟩)
  intro x hx y hy
  rcases lt_trichotomy (f x) (f y) with h1 | h1 | h1
  · exact (key x hx y hy h1).elim
  · exact h1
  · exact (key y hy x hx h1).elim

end OMA.W249
end W249A

section W249B
open Set Filter MeasureTheory Topology
open scoped Laplacian ContDiff SchwartzMap ENNReal

namespace OMA.W249

theorem hasFDerivAt_dir {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (a x : ℂ) :
    HasFDerivAt (fun y => fderiv ℝ f y a) ((fderiv ℝ (fderiv ℝ f) x).flip a) x := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    hf.continuous_fderiv_apply (by norm_num) |> fun _ => (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have := (hd x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  simpa using this

theorem lap_eq {f : ℂ → ℝ} (x : ℂ) :
    Δ f x = fderiv ℝ (fderiv ℝ f) x 1 1 + fderiv ℝ (fderiv ℝ f) x Complex.I Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

theorem symm2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x a b : ℂ) :
    fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a :=
  (hf.contDiffAt.isSymmSndFDerivAt (by simp)) a b

theorem lap_cont {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h := hf.continuous_iteratedFDeriv (m := 2) le_rfl
  fun_prop

theorem dir_cont {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℂ) : Continuous (fun y => fderiv ℝ f y a) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- local constancy of the coefficient forces the second derivatives to vanish -/
theorem gadget (U V : ℂ → ℝ) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hdiv : ∀ x, fderiv ℝ U x 1 + fderiv ℝ V x Complex.I = 0)
    (LU LV : ℂ → ℝ) (hLU : Continuous LU) (hLV : Continuous LV)
    (hmU : ∀ x, LU x = mu (fderiv ℝ U x 1) ((1/2) * (fderiv ℝ U x Complex.I + fderiv ℝ V x 1)) * Δ U x)
    (hmV : ∀ x, LV x = mu (fderiv ℝ U x 1) ((1/2) * (fderiv ℝ U x Complex.I + fderiv ℝ V x 1)) * Δ V x) :
    ∀ x, Δ U x = 0 ∧ Δ V x = 0 := by
  set s : ℂ → ℝ := fun x => fderiv ℝ U x 1 with hs
  set r : ℂ → ℝ := fun x => (1/2) * (fderiv ℝ U x Complex.I + fderiv ℝ V x 1) with hr
  set M : ℂ → ℝ := fun x => mu (s x) (r x) with hM
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have scont : Continuous s := dir_cont hU1 1
  have rcont : Continuous r := by
    have := dir_cont hU1 Complex.I; have := dir_cont hV1 1; simp only [hr]; fun_prop
  -- local constancy near a point where some Laplacian is nonzero
  have loc : ∀ (L D : ℂ → ℝ), Continuous L → Continuous D → (∀ x, L x = M x * D x) →
      ∀ x0, D x0 ≠ 0 → ∃ ε > 0, ∀ x ∈ Metric.ball x0 ε, ∀ y ∈ Metric.ball x0 ε, M x = M y := by
    intro L D hL hD hLD x0 hx0
    have hopen : IsOpen {x | D x ≠ 0} := isOpen_ne_fun hD continuous_const
    obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.1 hopen x0 hx0
    refine ⟨ε, εpos, ?_⟩
    have hc : ContinuousOn M (Metric.ball x0 ε) := by
      have : ContinuousOn (fun x => L x / D x) (Metric.ball x0 ε) :=
        hL.continuousOn.div hD.continuousOn (fun x hx => hε hx)
      refine this.congr (fun x hx => ?_)
      have hx' : D x ≠ 0 := hε hx
      simp only [hLD x]; field_simp
    intro x hx y hy
    exact (convex_ball x0 ε).isPreconnected.constant_of_mapsTo (T := ({1, 2, 3, 4} : Set ℝ))
      (Set.toFinite _).isDiscrete hc
      (fun z _ => mu_mem _ _) hx hy
  intro x0
  by_contra hcon
  have hne : Δ U x0 ≠ 0 ∨ Δ V x0 ≠ 0 := by tauto
  obtain ⟨ε, εpos, hconst⟩ : ∃ ε > 0, ∀ x ∈ Metric.ball x0 ε, ∀ y ∈ Metric.ball x0 ε, M x = M y := by
    rcases hne with h | h
    · exact loc LU (Δ U) hLU (lap_cont hU) hmU x0 h
    · exact loc LV (Δ V) hLV (lap_cont hV) hmV x0 h
  have hpre := (convex_ball x0 ε).isPreconnected
  have sc := rat_const hpre scont.continuousOn (fun x hx y hy => (mu_eq (hconst x hx y hy)).1)
  have rc := rat_const hpre rcont.continuousOn (fun x hx y hy => (mu_eq (hconst x hx y hy)).2)
  have hball : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 εpos
  have hs0 : HasFDerivAt s (0 : ℂ →L[ℝ] ℝ) x0 := by
    apply (hasFDerivAt_const (s x0) x0).congr_of_eventuallyEq
    filter_upwards [hball] with x hx
    exact sc x hx x0 (Metric.mem_ball_self εpos)
  have hr0 : HasFDerivAt r (0 : ℂ →L[ℝ] ℝ) x0 := by
    apply (hasFDerivAt_const (r x0) x0).congr_of_eventuallyEq
    filter_upwards [hball] with x hx
    exact rc x hx x0 (Metric.mem_ball_self εpos)
  set DU := fderiv ℝ (fderiv ℝ U) x0
  set DV := fderiv ℝ (fderiv ℝ V) x0
  have e1 : ∀ w, DU w 1 = 0 := by
    intro w
    have := (hasFDerivAt_dir hU 1 x0).unique hs0
    simpa using congrArg (fun L => L w) this
  have e2 : ∀ w, (DU w Complex.I + DV w 1) = 0 := by
    intro w
    have h := ((hasFDerivAt_dir hU Complex.I x0).add (hasFDerivAt_dir hV 1 x0)).const_mul (1/2 : ℝ)
    have := h.unique hr0
    have h2 := congrArg (fun L => L w) this
    simp at h2
    linarith
  have e3 : ∀ w, DU w 1 + DV w Complex.I = 0 := by
    intro w
    have h := (hasFDerivAt_dir hU 1 x0).add (hasFDerivAt_dir hV Complex.I x0)
    have h0 : HasFDerivAt (fun y => fderiv ℝ U y 1 + fderiv ℝ V y Complex.I) (0 : ℂ →L[ℝ] ℝ) x0 := by
      have : (fun y => fderiv ℝ U y 1 + fderiv ℝ V y Complex.I) = fun _ => (0:ℝ) := funext hdiv
      rw [this]; exact hasFDerivAt_const 0 x0
    have := h.unique h0
    simpa using congrArg (fun L => L w) this
  have sU := symm2 hU x0
  have sV := symm2 hV x0
  apply hcon
  rw [lap_eq, lap_eq]
  have a1 := e1 1; have a2 := e1 Complex.I; have a3 := e2 1; have a4 := e2 Complex.I
  have a5 := e3 1; have a6 := e3 Complex.I
  have b1 := sU 1 Complex.I; have b2 := sV 1 Complex.I
  constructor <;> linarith

end OMA.W249
end W249B

section W249C
open Set Filter MeasureTheory Topology
open scoped Laplacian ContDiff SchwartzMap ENNReal

namespace OMA.W249

theorem ibp {F G : ℂ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (a : ℂ) : ∫ x, F x * fderiv ℝ G x a = - ∫ x, fderiv ℝ F x a * G x := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((dir_cont hF a).mul hG.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul (dir_cont hG a)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) a).mul_left
  · exact (hF.continuous.mul hG.continuous).integrable_of_hasCompactSupport hc.mul_left
  · intro x _; exact (hF.differentiable (by norm_num)) x
  · intro x _; exact (hG.differentiable (by norm_num)) x

theorem dir_c1 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (a : ℂ) : ContDiff ℝ 1 (fun y => fderiv ℝ f y a) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem lap_dir {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℂ) :
    Δ f x = fderiv ℝ (fun y => fderiv ℝ f y 1) x 1 +
      fderiv ℝ (fun y => fderiv ℝ f y Complex.I) x Complex.I := by
  rw [lap_eq, (hasFDerivAt_dir hf 1 x).fderiv, (hasFDerivAt_dir hf Complex.I x).fderiv]
  simp

theorem one_dir {U φ : ℂ → ℝ} (hU : ContDiff ℝ 2 U) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (a : ℂ) : ∫ x, U x * fderiv ℝ (fun y => fderiv ℝ φ y a) x a =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ U y a) x a * φ x := by
  rw [ibp (hU.of_le (by norm_num)) (dir_c1 hφ a) (hc.fderiv_apply (𝕜 := ℝ) a) a,
    ibp (dir_c1 hU a) (hφ.of_le (by norm_num)) hc a]
  simp

theorem pair_lap {U φ : ℂ → ℝ} (hU : ContDiff ℝ 2 U) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, U x * Δ φ x = ∫ x, Δ U x * φ x := by
  have hc1 : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ φ y 1) x 1) :=
    (hc.fderiv_apply (𝕜 := ℝ) 1).fderiv_apply (𝕜 := ℝ) 1
  have hcI : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ φ y Complex.I) x Complex.I) :=
    (hc.fderiv_apply (𝕜 := ℝ) Complex.I).fderiv_apply (𝕜 := ℝ) Complex.I
  have i1 : Integrable (fun x => U x * fderiv ℝ (fun y => fderiv ℝ φ y 1) x 1) :=
    (hU.continuous.mul (dir_cont (dir_c1 hφ 1) 1)).integrable_of_hasCompactSupport hc1.mul_left
  have iI : Integrable (fun x => U x * fderiv ℝ (fun y => fderiv ℝ φ y Complex.I) x Complex.I) :=
    (hU.continuous.mul (dir_cont (dir_c1 hφ Complex.I) Complex.I)).integrable_of_hasCompactSupport
      hcI.mul_left
  have j1 : Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ U y 1) x 1 * φ x) :=
    ((dir_cont (dir_c1 hU 1) 1).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have jI : Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ U y Complex.I) x Complex.I * φ x) :=
    ((dir_cont (dir_c1 hU Complex.I) Complex.I).mul hφ.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  simp_rw [lap_dir hφ, lap_dir hU, mul_add, add_mul]
  rw [integral_add i1 iI, integral_add j1 jI, one_dir hU hφ hc, one_dir hU hφ hc]

theorem self_lap {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, f x * Δ f x = - ∫ x, ((fderiv ℝ f x 1) ^ 2 + (fderiv ℝ f x Complex.I) ^ 2) := by
  have hc1 : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y 1) x 1) :=
    (hc.fderiv_apply (𝕜 := ℝ) 1).fderiv_apply (𝕜 := ℝ) 1
  have hcI : HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y Complex.I) x Complex.I) :=
    (hc.fderiv_apply (𝕜 := ℝ) Complex.I).fderiv_apply (𝕜 := ℝ) Complex.I
  have i1 : Integrable (fun x => f x * fderiv ℝ (fun y => fderiv ℝ f y 1) x 1) :=
    (hf.continuous.mul (dir_cont (dir_c1 hf 1) 1)).integrable_of_hasCompactSupport hc1.mul_left
  have iI : Integrable (fun x => f x * fderiv ℝ (fun y => fderiv ℝ f y Complex.I) x Complex.I) :=
    (hf.continuous.mul (dir_cont (dir_c1 hf Complex.I) Complex.I)).integrable_of_hasCompactSupport
      hcI.mul_left
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have j1 : Integrable (fun x => fderiv ℝ f x 1 * fderiv ℝ f x 1) :=
    ((dir_cont hf1 1).mul (dir_cont hf1 1)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) 1).mul_left
  have jI : Integrable (fun x => fderiv ℝ f x Complex.I * fderiv ℝ f x Complex.I) :=
    ((dir_cont hf1 Complex.I).mul (dir_cont hf1 Complex.I)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) Complex.I).mul_left
  simp_rw [lap_dir hf, mul_add, sq]
  rw [integral_add i1 iI, integral_add j1 jI,
    ibp hf1 (dir_c1 hf 1) (hc.fderiv_apply (𝕜 := ℝ) 1) 1,
    ibp hf1 (dir_c1 hf Complex.I) (hc.fderiv_apply (𝕜 := ℝ) Complex.I) Complex.I]
  ring

theorem zero_of_dirI {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (hd : ∀ x, fderiv ℝ h x Complex.I = 0) : ∀ x, h x = 0 := by
  intro x
  set k : ℝ → ℝ := fun τ => h (x + τ • Complex.I) with hk
  have hkd : ∀ τ, HasDerivAt k 0 τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => x + τ • Complex.I) Complex.I τ := by
      simpa using ((hasDerivAt_id τ).smul_const Complex.I).const_add x
    have h2 := ((hh.differentiable (by norm_num)) (x + τ • Complex.I)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [hd] at h2
    exact h2
  have kconst : ∀ τ, k τ = k 0 := fun τ =>
    is_const_of_deriv_eq_zero (fun τ => (hkd τ).differentiableAt) (fun τ => (hkd τ).deriv) τ 0
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set τ := ‖x‖ + |R| + 1
  have hout : x + τ • Complex.I ∉ tsupport h := by
    intro hm
    have := hR hm
    rw [Metric.mem_closedBall, dist_zero_right] at this
    have h3 : ‖τ • Complex.I‖ ≤ ‖x + τ • Complex.I‖ + ‖x‖ := by
      calc ‖τ • Complex.I‖ = ‖(x + τ • Complex.I) - x‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have h4 : ‖τ • Complex.I‖ = τ := by
      rw [norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := le_abs_self R
    linarith
  have hz : h (x + τ • Complex.I) = 0 := image_eq_zero_of_notMem_tsupport hout
  have := kconst τ
  simp only [hk, zero_smul, add_zero] at this
  rw [← this]; exact hz

end OMA.W249
end W249C

section W249D
open Set Filter MeasureTheory Topology
open scoped Laplacian ContDiff SchwartzMap ENNReal

namespace OMA.W249
open OMA.S_mo_194664

noncomputable def bump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def psi : ℂ → ℝ := fun z => bump z

theorem psi_smooth : ContDiff ℝ ∞ psi := bump.contDiff
theorem psi_cs : HasCompactSupport psi := bump.hasCompactSupport
theorem psi0 : psi 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

theorem smooth_dir {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℂ) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ h y a) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

noncomputable def f0 : ℂ → ℝ := fun z => fderiv ℝ psi z Complex.I
noncomputable def g0 : ℂ → ℝ := fun z => -fderiv ℝ psi z 1

theorem f0_smooth : ContDiff ℝ ∞ f0 := smooth_dir psi_smooth _
theorem g0_smooth : ContDiff ℝ ∞ g0 := (smooth_dir psi_smooth 1).neg
theorem f0_cs : HasCompactSupport f0 := psi_cs.fderiv_apply (𝕜 := ℝ) _
theorem g0_cs : HasCompactSupport g0 := (psi_cs.fderiv_apply (𝕜 := ℝ) 1).neg

theorem c2 {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ 2 h :=
  hh.of_le (WithTop.coe_le_coe.2 le_top)
theorem c1 {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ 1 h :=
  hh.of_le (WithTop.coe_le_coe.2 le_top)

theorem div0 : ∀ x, axisD 1 f0 x + axisD Complex.I g0 x = 0 := by
  intro x
  have h2 := c2 psi_smooth
  have e1 := (hasFDerivAt_dir h2 Complex.I x).fderiv
  have e2 : HasFDerivAt (fun z => -fderiv ℝ psi z 1) (-(fderiv ℝ (fderiv ℝ psi) x).flip 1) x :=
    (hasFDerivAt_dir h2 1 x).neg
  show fderiv ℝ (fun y => fderiv ℝ psi y Complex.I) x 1 +
    fderiv ℝ (fun z => -fderiv ℝ psi z 1) x Complex.I = 0
  rw [e1, e2.fderiv]
  simp [symm2 h2 x 1 Complex.I]

theorem bessel_rep {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ b, Bessel4Representative f b := by
  have hf' : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hc' : HasCompactSupport (fun x => (f x : ℂ)) := hc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  set S := hc'.toSchwartzMap hf'
  obtain ⟨b, hb⟩ := S.memSobolev (s := 4) (p := 2)
  refine ⟨b, S.toLp 2, ?_, ?_⟩
  · filter_upwards [S.coeFn_toLp 2 volume] with x hx
    rw [hx]; rfl
  · rw [Lp.toTemperedDistribution_toLp_eq]; exact hb

theorem lapf0_smooth : ContDiff ℝ ∞ (Δ f0) := by
  have : Δ f0 = fun x => fderiv ℝ (fun y => fderiv ℝ f0 y 1) x 1 +
      fderiv ℝ (fun y => fderiv ℝ f0 y Complex.I) x Complex.I := funext (lap_dir (c2 f0_smooth))
  rw [this]
  exact (smooth_dir (smooth_dir f0_smooth 1) 1).add (smooth_dir (smooth_dir f0_smooth _) _)

theorem lapf0_cs : HasCompactSupport (Δ f0) := by
  have : Δ f0 = fun x => fderiv ℝ (fun y => fderiv ℝ f0 y 1) x 1 +
      fderiv ℝ (fun y => fderiv ℝ f0 y Complex.I) x Complex.I := funext (lap_dir (c2 f0_smooth))
  rw [this]
  exact ((f0_cs.fderiv_apply (𝕜 := ℝ) 1).fderiv_apply (𝕜 := ℝ) 1).add
    ((f0_cs.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _)

theorem energy_pos : 0 < ∫ x, ((fderiv ℝ f0 x 1) ^ 2 + (fderiv ℝ f0 x Complex.I) ^ 2) := by
  have h1 : ContDiff ℝ 1 f0 := c1 f0_smooth
  by_contra hneg
  have hall : ∀ x, (fderiv ℝ f0 x 1) ^ 2 + (fderiv ℝ f0 x Complex.I) ^ 2 = 0 := by
    by_contra hex
    push Not at hex
    obtain ⟨x, hx⟩ := hex
    apply hneg
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
    · have := dir_cont h1 1; have := dir_cont h1 Complex.I; fun_prop
    · exact ((f0_cs.fderiv_apply (𝕜 := ℝ) 1).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).add
        ((f0_cs.fderiv_apply (𝕜 := ℝ) Complex.I).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
    · intro y; simp only [Pi.zero_apply]; positivity
    · exact hx
  have hI : ∀ x, fderiv ℝ f0 x Complex.I = 0 := by
    intro x; have := hall x; nlinarith [sq_nonneg (fderiv ℝ f0 x 1), sq_nonneg (fderiv ℝ f0 x Complex.I)]
  have hf0 := zero_of_dirI h1 f0_cs hI
  have hp := zero_of_dirI (c1 psi_smooth) psi_cs (fun x => hf0 x)
  have := hp 0
  rw [psi0] at this
  norm_num at this

theorem final_neg (T : ℝ) (hT : 0 < T) (u v p : ℝ → ℂ → ℝ) :
    ¬ ClassicalSolution mu T f0 g0 u v p := by
  intro hsol
  obtain ⟨b, hbc, hbrep⟩ := hsol.sobolevU
  have hG' : ContDiff ℝ ∞ (fun x => ((Δ f0 x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp lapf0_smooth
  have hGc : HasCompactSupport (fun x => ((Δ f0 x : ℝ) : ℂ)) :=
    lapf0_cs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  set G := hGc.toSchwartzMap hG'
  set F : ℝ → ℂ := fun t => (TemperedDistribution.besselPotential ℂ ℂ (-4)
    (Lp.toTemperedDistributionCLM ℂ volume 2 (b t))) G with hF
  have hFc : ContinuousOn F (Icc 0 T) :=
    (continuous_eval_const G).comp_continuousOn
      ((TemperedDistribution.besselPotential ℂ ℂ (-4)).continuous.comp_continuousOn
        ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp_continuousOn hbc))
  have hval : ∀ t ∈ Icc 0 T, F t = ((∫ x, Δ f0 x * u t x : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨raw, hae, hbp⟩ := hbrep t ht
    have h1 : TemperedDistribution.besselPotential ℂ ℂ (-4)
        (Lp.toTemperedDistributionCLM ℂ volume 2 (b t)) = (raw : 𝓢'(ℂ, ℂ)) :=
      (TemperedDistribution.besselPotential_neg_apply_eq_iff 4 _ _).2 hbp
    simp only [hF]
    rw [h1, Lp.toTemperedDistribution_apply, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
    simp [G]
  have hzero : ∀ t ∈ Ioo 0 T, F t = 0 := by
    intro t ht
    rw [hval t (Ioo_subset_Icc_self ht)]
    have hU := hsol.spatialU t ht
    have hV := hsol.spatialV t ht
    have hP : ContDiff ℝ 1 (p t) := hsol.spatialP t ht
    have hlap := gadget (u t) (v t) hU hV (hsol.divergence t ht)
      (fun x => materialDerivative u v u t x + axisD 1 (p t) x)
      (fun x => materialDerivative u v v t x + axisD Complex.I (p t) x)
      (by
        have := hsol.timeU t ht; have := hU.continuous; have := hV.continuous
        have := dir_cont (hU.of_le (by norm_num)) 1; have := dir_cont (hU.of_le (by norm_num)) Complex.I
        have := dir_cont hP 1
        simp only [materialDerivative, axisD]; fun_prop)
      (by
        have := hsol.timeV t ht; have := hU.continuous; have := hV.continuous
        have := dir_cont (hV.of_le (by norm_num)) 1; have := dir_cont (hV.of_le (by norm_num)) Complex.I
        have := dir_cont hP Complex.I
        simp only [materialDerivative, axisD]; fun_prop)
      (fun x => hsol.momentumU t ht x) (fun x => hsol.momentumV t ht x)
    have e : ∫ x, Δ f0 x * u t x = ∫ x, u t x * Δ f0 x := by
      congr 1; ext x; ring
    rw [e, pair_lap hU (c2 f0_smooth) f0_cs]
    simp [hlap]
  have h0 : F 0 = 0 := by
    have hcw : ContinuousWithinAt F (Ioo 0 T) 0 :=
      (hFc 0 ⟨le_rfl, hT.le⟩).mono Ioo_subset_Icc_self
    have ht : Tendsto F (𝓝[Ioo 0 T] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hzero t ht).symm)
    have : (𝓝[Ioo 0 T] (0:ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hT
    exact tendsto_nhds_unique hcw ht
  rw [hval 0 ⟨le_rfl, hT.le⟩, hsol.traceU] at h0
  have e : ∫ x, Δ f0 x * f0 x = ∫ x, f0 x * Δ f0 x := by
    congr 1; ext x; ring
  rw [e, self_lap (c2 f0_smooth) f0_cs] at h0
  have := energy_pos
  norm_cast at h0
  linarith

theorem sol : ∃ (μ : ℝ → ℝ → ℝ) (f₀ g₀ : ℂ → ℝ),
      (∀ s r, 1 ≤ μ s r ∧ μ s r ≤ 4) ∧
      (∀ s r (ξ η : Fin 2 → ℝ),
        (ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) ≤
          ∑ i, ∑ j, ∑ k, ∑ l, viscosityTensor μ s r i j k l * ξ k * ξ l * η i * η j) ∧
      ContDiff ℝ ∞ f₀ ∧ ContDiff ℝ ∞ g₀ ∧ HasCompactSupport f₀ ∧ HasCompactSupport g₀ ∧
      (∃ b, Bessel4Representative f₀ b) ∧ (∃ b, Bessel4Representative g₀ b) ∧
      (∀ x, axisD 1 f₀ x + axisD Complex.I g₀ x = 0) ∧
      (∀ T > 0, ∀ u v p, ¬ ClassicalSolution μ T f₀ g₀ u v p) := by
  refine ⟨mu, f0, g0, mu_bounds, ?_, f0_smooth, g0_smooth, f0_cs, g0_cs, bessel_rep f0_smooth f0_cs,
    bessel_rep g0_smooth g0_cs, div0, fun T hT u v p => final_neg T hT u v p⟩
  intro s r ξ η
  simp only [viscosityTensor, Fin.sum_univ_two, Fin.isValue]
  simp
  have h := mu_bounds s r
  have hp : 0 ≤ (ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.1 hp]

end OMA.W249
end W249D

open Set Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_194664.main := OMA.W249.sol
