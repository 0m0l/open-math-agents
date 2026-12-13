import OMAReductions.R_arxiv_2210_13935_R1
import Mathlib

-- Proof of arxiv-2210.13935.R1.H1: universal minimal-speed lower bound for finite-r gene drive waves
-- Credit: @dr-jun

namespace OMA.P_arxiv_2210_13935_R1_H1

open OMA.S_arxiv_2210_13935
open Filter Topology Set

/-- If a positive `C^2` function `u` decays to `0` at `+∞` and eventually satisfies the linear
differential inequality `u'' + v u' + α u ≤ 0` with `α > 0`, then `2 √α ≤ v`. -/
private theorem speed_ge_two_sqrt_of_sublinear_decay
    {u : ℝ → ℝ} {v α : ℝ}
    (hC2 : ContDiff ℝ 2 u)
    (hpos : ∀ z : ℝ, 0 < u z)
    (hα : 0 < α)
    (htop : Tendsto u atTop (nhds 0))
    (hZ : ∃ Z₀ : ℝ, ∀ z ≥ Z₀, deriv (deriv u) z + v * deriv u z + α * u z ≤ 0) :
    2 * Real.sqrt α ≤ v := by
  rcases hZ with ⟨Z₀, hZ₀⟩
  have hC1_trip := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hC2
  have hu_diff : Differentiable ℝ u := hC1_trip.1
  have hdu_diff : Differentiable ℝ (deriv u) := hC1_trip.2.2.differentiable (by decide)
  set w : ℝ → ℝ := fun z => deriv u z / u z
  have hw_deriv : ∀ z : ℝ, HasDerivAt w (deriv (deriv u) z / u z - (w z) ^ 2) z := by
    intro z
    have h1 : HasDerivAt (deriv u) (deriv (deriv u) z) z := (hdu_diff z).hasDerivAt
    have h2 : HasDerivAt u (deriv u z) z := (hu_diff z).hasDerivAt
    have hne : u z ≠ 0 := ne_of_gt (hpos z)
    have hq := h1.div h2 hne
    have heq : (deriv (deriv u) z * u z - deriv u z * deriv u z) / (u z) ^ 2 =
        deriv (deriv u) z / u z - (w z) ^ 2 := by
      dsimp only [w]
      field_simp [hne]
    rw [heq] at hq
    exact hq
  have hw_diff : Differentiable ℝ w := fun z => (hw_deriv z).differentiableAt
  have hw_cont : Continuous w := hw_diff.continuous
  have hw_ineq : ∀ z ≥ Z₀, deriv w z ≤ -((w z) ^ 2 + v * w z + α) := by
    intro z hz
    rw [(hw_deriv z).deriv]
    have hne : 0 < u z := hpos z
    have hineq : deriv (deriv u) z ≤ -v * deriv u z - α * u z := by linarith [hZ₀ z hz]
    have hdiv : deriv (deriv u) z / u z ≤ (-v * deriv u z - α * u z) / u z :=
      div_le_div_of_nonneg_right hineq (le_of_lt hne)
    have hsimp : (-v * deriv u z - α * u z) / u z = -v * w z - α := by
      dsimp only [w]
      field_simp [ne_of_gt hne]
    linarith
  by_contra hlt
  push Not at hlt
  by_cases hdisc : v ^ 2 < 4 * α
  · have hδ2_pos : 0 < α - v ^ 2 / 4 := by linarith
    set δ : ℝ := Real.sqrt (α - v ^ 2 / 4)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hδ2_pos
    have hδ_sq : δ ^ 2 = α - v ^ 2 / 4 := Real.sq_sqrt (le_of_lt hδ2_pos)
    set g : ℝ → ℝ := fun z => Real.arctan ((w z + v / 2) / δ) + δ * z
    have hg_deriv : ∀ z : ℝ, HasDerivAt g
        ((1 + ((w z + v / 2) / δ) ^ 2)⁻¹ * (deriv w z / δ) + δ) z := by
      intro z
      have h1 : HasDerivAt (fun x => (w x + v / 2) / δ) (deriv w z / δ) z := by
        simpa using ((hw_diff z).hasDerivAt.add_const (v / 2)).div_const δ
      have h2 := (Real.hasDerivAt_arctan ((w z + v / 2) / δ)).comp z h1
      have h2' : HasDerivAt (fun x => Real.arctan ((w x + v / 2) / δ))
          ((1 + ((w z + v / 2) / δ) ^ 2)⁻¹ * (deriv w z / δ)) z := by
        simpa [Function.comp_def, one_div] using h2
      have h3 : HasDerivAt (fun x => δ * x) δ z := by
        simpa using (hasDerivAt_id z).const_mul δ
      exact h2'.add h3
    have hg_diff : Differentiable ℝ g := fun z => (hg_deriv z).differentiableAt
    have hg_anti : AntitoneOn g (Ici Z₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici Z₀) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn
      intro z hz
      rw [interior_Ici] at hz
      rw [(hg_deriv z).deriv]
      have hle := hw_ineq z (le_of_lt hz)
      have hquad : (w z) ^ 2 + v * w z + α = (w z + v / 2) ^ 2 + δ ^ 2 := by nlinarith
      have hrew : (1 + ((w z + v / 2) / δ) ^ 2)⁻¹ * (deriv w z / δ) + δ =
          δ * (deriv w z + ((w z + v / 2) ^ 2 + δ ^ 2)) /
            ((w z + v / 2) ^ 2 + δ ^ 2) := by
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        have hq_ne : (w z + v / 2) ^ 2 + δ ^ 2 ≠ 0 := by positivity
        field_simp [hδ_ne, hq_ne]
        ring
      rw [hrew]
      apply div_nonpos_of_nonpos_of_nonneg
      · have : deriv w z + ((w z + v / 2) ^ 2 + δ ^ 2) ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδ_pos) this
      · positivity
    set Z₁ : ℝ := Z₀ + Real.pi / δ + 1
    have hZ₁_ge : Z₀ ≤ Z₁ := by
      have : 0 < Real.pi / δ := div_pos Real.pi_pos hδ_pos
      linarith
    have hcomp := hg_anti self_mem_Ici hZ₁_ge hZ₁_ge
    dsimp only [g] at hcomp
    have hlo : -(Real.pi / 2) < Real.arctan ((w Z₁ + v / 2) / δ) := Real.neg_pi_div_two_lt_arctan _
    have hhi : Real.arctan ((w Z₀ + v / 2) / δ) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hdiff_gt : -Real.pi <
        Real.arctan ((w Z₁ + v / 2) / δ) - Real.arctan ((w Z₀ + v / 2) / δ) := by linarith
    have hstep : δ * (Z₁ - Z₀) = Real.pi + δ := by
      simp only [Z₁]
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
      field_simp [hδ_ne]
      ring
    linarith
  · push Not at hdisc
    have hv_neg : v < 0 := by
      by_contra hnonneg
      push Not at hnonneg
      have h1 : v ^ 2 < (2 * Real.sqrt α) ^ 2 := by nlinarith
      have h2 : (2 * Real.sqrt α) ^ 2 = 4 * α := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hα)]
        norm_num
      linarith
    have hd_nonneg : 0 ≤ v ^ 2 - 4 * α := by linarith
    set D : ℝ := Real.sqrt (v ^ 2 - 4 * α)
    have hD_sq : D ^ 2 = v ^ 2 - 4 * α := Real.sq_sqrt hd_nonneg
    have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
    have hD_lt : D < -v := by
      have hsq : D ^ 2 < (-v) ^ 2 := by nlinarith
      nlinarith
    set r₁ : ℝ := (-v - D) / 2
    set r₂ : ℝ := (-v + D) / 2
    have hr₁_pos : 0 < r₁ := by simp only [r₁]; linarith
    have hr₁_le_r₂ : r₁ ≤ r₂ := by simp only [r₁, r₂]; linarith
    have hfactor : ∀ x : ℝ, x ^ 2 + v * x + α = (x - r₁) * (x - r₂) := by
      intro x
      simp only [r₁, r₂]
      nlinarith
    by_cases hall : ∀ z ≥ Z₀, r₁ / 2 ≤ w z
    · have hL_deriv : ∀ z : ℝ, HasDerivAt (fun x => Real.log (u x)) (w z) z := by
        intro z
        have h1 := (Real.hasDerivAt_log (ne_of_gt (hpos z))).comp z (hu_diff z).hasDerivAt
        have heq : (u z)⁻¹ * deriv u z = w z := by
          dsimp only [w]
          rw [div_eq_mul_inv, mul_comm]
        rw [heq] at h1
        exact h1
      have hL_diff : Differentiable ℝ (fun x => Real.log (u x)) :=
        fun z => (hL_deriv z).differentiableAt
      have hL_mono : MonotoneOn (fun x => Real.log (u x)) (Ici Z₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici Z₀) hL_diff.continuous.continuousOn
          hL_diff.differentiableOn
        intro z hz
        rw [interior_Ici] at hz
        rw [(hL_deriv z).deriv]
        have := hall z (le_of_lt hz)
        linarith
      have hbound : ∀ z ≥ Z₀, u Z₀ ≤ u z := by
        intro z hz
        have hlog := hL_mono self_mem_Ici hz hz
        exact (Real.log_le_log_iff (hpos Z₀) (hpos z)).mp hlog
      have hev : ∀ᶠ z in atTop, u z < u Z₀ :=
        htop.eventually (gt_mem_nhds (hpos Z₀))
      rcases (hev.and (eventually_ge_atTop Z₀)).exists with ⟨z, hlt_u, hz_ge⟩
      linarith [hbound z hz_ge]
    · push Not at hall
      rcases hall with ⟨z₁, hz₁_ge, hwz₁⟩
      have hstay : ∀ z ≥ z₁, w z < r₁ / 2 := by
        by_contra hnot
        push Not at hnot
        set S : Set ℝ := {z : ℝ | z₁ ≤ z ∧ r₁ / 2 ≤ w z}
        have hS_ne : S.Nonempty := hnot
        have hS_bdd : BddBelow S := ⟨z₁, fun z hz => hz.1⟩
        have hS_closed : IsClosed S :=
          isClosed_Ici.inter (isClosed_le continuous_const hw_cont)
        set zstar : ℝ := sInf S
        have hzstar_mem : zstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have hw_anti : AntitoneOn w (Icc z₁ zstar) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc z₁ zstar)
            hw_cont.continuousOn hw_diff.differentiableOn
          intro z hz
          rw [interior_Icc] at hz
          have hz_lt_half : w z < r₁ / 2 := by
            by_contra hge
            push Not at hge
            have hz_mem : z ∈ S := ⟨le_of_lt hz.1, hge⟩
            have := csInf_le hS_bdd hz_mem
            linarith [hz.2]
          have hle := hw_ineq z (le_trans hz₁_ge (le_of_lt hz.1))
          rw [hfactor] at hle
          have h1 : w z - r₁ < 0 := by linarith
          have h2 : w z - r₂ < 0 := by linarith
          nlinarith
        have hle_end := hw_anti (left_mem_Icc.mpr hzstar_mem.1) (right_mem_Icc.mpr hzstar_mem.1)
          hzstar_mem.1
        linarith [hzstar_mem.2]
      set φ : ℝ → ℝ := fun z => (r₁ - w z)⁻¹ + z
      have hφ_deriv : ∀ z ≥ z₁, HasDerivAt φ (deriv w z / (r₁ - w z) ^ 2 + 1) z := by
        intro z hz
        have hden : r₁ - w z ≠ 0 := ne_of_gt (by linarith [hstay z hz])
        have h1 : HasDerivAt (fun x => r₁ - w x) (0 - deriv w z) z :=
          (hasDerivAt_const z r₁).sub (hw_diff z).hasDerivAt
        have h2 := h1.inv hden
        have h3 : HasDerivAt (fun x => x) 1 z := hasDerivAt_id z
        have hadd := h2.add h3
        have heq : -(0 - deriv w z) / (r₁ - w z) ^ 2 + 1 = deriv w z / (r₁ - w z) ^ 2 + 1 := by
          ring
        rw [heq] at hadd
        exact hadd
      have hφ_cont : ContinuousOn φ (Ici z₁) := by
        have hsub_cont : Continuous (fun x => r₁ - w x) := continuous_const.sub hw_cont
        refine ContinuousOn.add ?_ continuous_id.continuousOn
        apply ContinuousOn.inv₀ hsub_cont.continuousOn
        intro z hz
        exact ne_of_gt (by linarith [hstay z hz])
      have hφ_diff : DifferentiableOn ℝ φ (interior (Ici z₁)) := by
        intro z hz
        rw [interior_Ici] at hz
        exact (hφ_deriv z (le_of_lt hz)).differentiableAt.differentiableWithinAt
      have hφ_anti : AntitoneOn φ (Ici z₁) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici z₁) hφ_cont hφ_diff
        intro z hz
        rw [interior_Ici] at hz
        rw [(hφ_deriv z (le_of_lt hz)).deriv]
        have hpos1 : 0 < r₁ - w z := by linarith [hstay z (le_of_lt hz)]
        have hle := hw_ineq z (le_trans hz₁_ge (le_of_lt hz))
        rw [hfactor] at hle
        have hprod : (r₁ - w z) ^ 2 ≤ (w z - r₁) * (w z - r₂) := by nlinarith
        have hsq_pos : 0 < (r₁ - w z) ^ 2 := sq_pos_of_pos hpos1
        have hdiv : deriv w z / (r₁ - w z) ^ 2 ≤ -1 := by
          rw [div_le_iff₀ hsq_pos]
          linarith
        linarith
      have hφ_pos : 0 < (r₁ - w z₁)⁻¹ := inv_pos.mpr (by linarith)
      set z₂ : ℝ := z₁ + (r₁ - w z₁)⁻¹ + 1
      have hz₂_ge : z₁ ≤ z₂ := by linarith
      have hcomp := hφ_anti self_mem_Ici hz₂_ge hz₂_ge
      dsimp only [φ] at hcomp
      have hpos₂ : 0 < (r₁ - w z₂)⁻¹ := inv_pos.mpr (by linarith [hstay z₂ hz₂_ge])
      linarith

private theorem pulledSpeed_le_of_isDensityWave
    (timing : Timing) {r c s h v : ℝ} {nD nW : ℝ → ℝ}
    (hlin : 0 < linearGrowth timing c s h)
    (hw : IsDensityWave timing r c s h v nD nW) :
    pulledSpeed timing c s h ≤ v := by
  rcases hw with ⟨hC2D, _, hpos, _, _, hodeD, _, _, _, htopD, htopW⟩
  set α := linearGrowth timing c s h
  have hsub : ∀ α' : ℝ, 0 < α' → α' < α → 2 * Real.sqrt α' ≤ v := by
    intro α' hα'0 hα'lt
    set g : ℝ → ℝ := fun z =>
      ((r * (1 - (nD z + nW z)) + 1) / (nD z + nW z)) *
        (aD timing c s h * nD z + bD timing c s h * nW z) - 1
    have hg_top : Tendsto g atTop (nhds α) := by
      have hsum : Tendsto (fun z => nD z + nW z) atTop (nhds (0 + 1)) := htopD.add htopW
      have hsum1 : Tendsto (fun z => nD z + nW z) atTop (nhds 1) := by simpa using hsum
      have hnum : Tendsto (fun z => r * (1 - (nD z + nW z)) + 1) atTop
          (nhds (r * (1 - 1) + 1)) :=
        ((tendsto_const_nhds.sub hsum1).const_mul r).add tendsto_const_nhds
      have hnum1 : Tendsto (fun z => r * (1 - (nD z + nW z)) + 1) atTop (nhds 1) := by
        simpa using hnum
      have hdiv : Tendsto (fun z => (r * (1 - (nD z + nW z)) + 1) / (nD z + nW z)) atTop
          (nhds (1 / 1)) := hnum1.div hsum1 (by norm_num)
      have hlin_comb : Tendsto (fun z => aD timing c s h * nD z + bD timing c s h * nW z) atTop
          (nhds (aD timing c s h * 0 + bD timing c s h * 1)) :=
        (htopD.const_mul _).add (htopW.const_mul _)
      have hprod := (hdiv.mul hlin_comb).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [g, α, linearGrowth] using hprod
    have hev : ∀ᶠ z in atTop, α' < g z := hg_top.eventually (lt_mem_nhds hα'lt)
    rcases eventually_atTop.mp hev with ⟨Z₀, hZ₀⟩
    apply speed_ge_two_sqrt_of_sublinear_decay hC2D (fun z => (hpos z).1) hα'0 htopD
    refine ⟨Z₀, fun z hz => ?_⟩
    have hode := hodeD z
    have hgz : α' ≤ g z := le_of_lt (hZ₀ z hz)
    have hreact : reactD timing r c s h (nD z) (nW z) = nD z * g z := rfl
    rw [hreact] at hode
    have hmul : α' * nD z ≤ nD z * g z := by nlinarith [(hpos z).1]
    linarith
  unfold pulledSpeed
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousAt (fun x : ℝ => 2 * Real.sqrt x) α :=
    continuous_const.mul Real.continuous_sqrt |>.continuousAt
  have hnhds : ∀ᶠ x in nhds α, v < 2 * Real.sqrt x :=
    hcont.eventually (lt_mem_nhds hlt)
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  set α' : ℝ := α - min (α / 2) (ε / 2)
  have hα'0 : 0 < α' := by
    have : min (α / 2) (ε / 2) ≤ α / 2 := min_le_left _ _
    linarith
  have hα'lt : α' < α := by
    have : 0 < min (α / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hdist : dist α' α < ε := by
    rw [Real.dist_eq]
    have h1 : 0 < min (α / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    have h2 : min (α / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
    have habs : |α' - α| = min (α / 2) (ε / 2) := by
      rw [abs_of_neg (by linarith)]
      ring
    linarith
  have hgt := hball hdist
  have hle := hsub α' hα'0 hα'lt
  linarith

theorem main : OMA.R_arxiv_2210_13935_R1.H1 := by
  intro timing r c s h v nD nW hlin _ hw
  exact pulledSpeed_le_of_isDensityWave timing hlin hw

end OMA.P_arxiv_2210_13935_R1_H1

theorem OMA.solution : OMA.R_arxiv_2210_13935_R1.H1 :=
  OMA.P_arxiv_2210_13935_R1_H1.main
