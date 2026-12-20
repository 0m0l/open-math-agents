-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_357696
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Mo357696

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory Topology Real InnerProductSpace

abbrev Plane := OMA.S_mo_357696.Plane

/-! ### Part 1: Baby Rouche via the Cauchy mean value property -/

private lemma exists_zero_of_norm_sub_lt_monomial
    {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 1 ≤ m) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ))
    (hdom : ∀ w : ℂ, ‖w‖ = ρ → ‖f w - a₀ * w ^ m‖ < ‖a₀ * w ^ m‖) :
    ∃ w ∈ Metric.ball (0 : ℂ) ρ, f w = 0 := by
  by_contra hno
  push Not at hno
  have hne : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, f w ≠ 0 := by
    intro w hw hfw
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
    · exact hno w (mem_ball_zero_iff.mpr hlt) hfw
    · have hlt := hdom w heq
      rw [hfw, zero_sub, norm_neg] at hlt
      exact lt_irrefl _ hlt
  let q : ℂ → ℂ := fun w => a₀ * w ^ m / f w
  have hq_diff : DifferentiableOn ℂ q (Metric.closedBall (0 : ℂ) ρ) := by
    have hnum : DifferentiableOn ℂ (fun w : ℂ => a₀ * w ^ m) (Metric.closedBall (0 : ℂ) ρ) :=
      (differentiableOn_const a₀).mul (differentiableOn_id.pow m)
    exact hnum.div hf hne
  have hq_cont : ContinuousOn q (Metric.closedBall (0 : ℂ) ρ) := hq_diff.continuousOn
  have hci : (∮ z in C(0, ρ), (z - 0)⁻¹ • q z) = (2 * Real.pi * Complex.I : ℂ) • q 0 :=
    hq_diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hρ)
  have hq0 : q 0 = 0 := by
    simp [q, zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))]
  rw [hq0, smul_zero] at hci
  have hci_eq :
      (∮ z in C(0, ρ), (z - 0)⁻¹ • q z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), q (circleMap 0 ρ θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm_ne : circleMap 0 ρ θ ≠ 0 := by
      intro h0
      have hnorm : ‖circleMap 0 ρ θ‖ = ρ := by simp [abs_of_pos hρ]
      rw [h0, norm_zero] at hnorm
      linarith
    simp only [sub_zero, smul_eq_mul, deriv_circleMap]
    field_simp [hcm_ne]
  rw [hci_eq] at hci
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), q (circleMap 0 ρ θ) = 0 := by
    rcases mul_eq_zero.mp hci with hI | hzero
    · exact absurd hI Complex.I_ne_zero
    · exact hzero
  have hmap_cont : Continuous (fun θ : ℝ => q (circleMap 0 ρ θ)) :=
    hq_cont.comp_continuous (continuous_circleMap 0 ρ) fun θ => by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hρ]
  have hre_cont : Continuous (fun θ : ℝ => (q (circleMap 0 ρ θ)).re) :=
    Complex.continuous_re.comp hmap_cont
  have hre_pos : ∀ θ : ℝ, 0 < (q (circleMap 0 ρ θ)).re := by
    intro θ
    set w := circleMap 0 ρ θ
    have hw : ‖w‖ = ρ := by simp [w, abs_of_pos hρ]
    have hmon_ne : a₀ * w ^ m ≠ 0 := by
      refine mul_ne_zero ha₀ (pow_ne_zero m ?_)
      intro hw0
      rw [hw0, norm_zero] at hw
      linarith
    set ζ := f w / (a₀ * w ^ m)
    have hζ_sub : ‖ζ - 1‖ < 1 := by
      have h1 : ζ - 1 = (f w - a₀ * w ^ m) / (a₀ * w ^ m) := by
        simp only [ζ]
        rw [sub_div, div_self hmon_ne]
      rw [h1, norm_div, div_lt_one (norm_pos_iff.mpr hmon_ne)]
      exact hdom w hw
    have hζ_re : 0 < ζ.re := by
      have hre_le : 1 - ζ.re ≤ ‖ζ - 1‖ := by
        calc 1 - ζ.re ≤ |1 - ζ.re| := le_abs_self _
          _ = |(ζ - 1).re| := by rw [Complex.sub_re, Complex.one_re, abs_sub_comm]
          _ ≤ ‖ζ - 1‖ := Complex.abs_re_le_norm (ζ - 1)
      linarith
    have hζ_ne : ζ ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hζ_re
      exact lt_irrefl 0 hζ_re
    have hq_inv : q w = ζ⁻¹ := by
      simp [q, ζ]
    rw [hq_inv, Complex.inv_re]
    exact div_pos hζ_re (Complex.normSq_pos.mpr hζ_ne)
  have hint_re_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (q (circleMap 0 ρ θ)).re :=
    intervalIntegral.integral_pos Real.two_pi_pos hre_cont.continuousOn
      (fun θ _ => (hre_pos θ).le) ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, hre_pos 0⟩
  have hre_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), q (circleMap 0 ρ θ)).re =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (q (circleMap 0 ρ θ)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm
      (hmap_cont.intervalIntegrable 0 (2 * Real.pi))).symm
  rw [hint_zero, Complex.zero_re] at hre_int
  linarith

/-! ### Part 2: Orthonormal frame on Plane -/

private def perpVec (e₁ : Plane) : Plane :=
  WithLp.toLp 2 ![-(starRingEnd ℂ (e₁.ofLp 1)), starRingEnd ℂ (e₁.ofLp 0)]

private lemma norm_sq_plane (z : Plane) :
    ‖z‖ ^ 2 = ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]

private lemma perpVec_norm (e₁ : Plane) (he₁ : ‖e₁‖ = 1) : ‖perpVec e₁‖ = 1 := by
  have hsq : ‖perpVec e₁‖ ^ 2 = 1 := by
    rw [norm_sq_plane]
    have h1 := norm_sq_plane e₁
    rw [he₁, one_pow] at h1
    simp only [perpVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_neg, Complex.norm_conj]
    linarith
  nlinarith [norm_nonneg (perpVec e₁)]

private lemma inner_e1_perp (e₁ : Plane) : ⟪e₁, perpVec e₁⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, perpVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply]
  ring

private lemma inner_perp_e1 (e₁ : Plane) : ⟪perpVec e₁, e₁⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_e1_perp, map_zero]

private lemma inner_e1_self (e₁ : Plane) (he₁ : ‖e₁‖ = 1) : ⟪e₁, e₁⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, he₁]
  simp

private lemma inner_perp_self (e₁ : Plane) (he₁ : ‖e₁‖ = 1) :
    ⟪perpVec e₁, perpVec e₁⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, perpVec_norm e₁ he₁]
  simp

private lemma plane_decomp (e₁ : Plane) (he₁ : ‖e₁‖ = 1) (z : Plane) :
    ⟪e₁, z⟫_ℂ • e₁ + ⟪perpVec e₁, z⟫_ℂ • perpVec e₁ = z := by
  have hsum : e₁.ofLp 0 * (starRingEnd ℂ) (e₁.ofLp 0) +
      e₁.ofLp 1 * (starRingEnd ℂ) (e₁.ofLp 1) = 1 := by
    have h1 := norm_sq_plane e₁
    rw [he₁, one_pow] at h1
    have h2 : ((‖e₁.ofLp 0‖ ^ 2 : ℝ) : ℂ) + ((‖e₁.ofLp 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast h1.symm
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using h2
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, perpVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, map_neg, Complex.conj_conj]
    linear_combination (z.ofLp 0) * hsum
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, perpVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, map_neg, Complex.conj_conj]
    linear_combination (z.ofLp 1) * hsum

/-! ### Part 3: Multilinear perturbation estimate and leading term of F 0 -/

private lemma norm_multilinear_diag_add_sub_le {m : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin m => Plane) ℂ) (x y : Plane) :
    ‖M (fun _ => x + y) - M (fun _ => x)‖ ≤
      (m : ℝ) * ‖M‖ * (‖x‖ + ‖y‖) ^ (m - 1) * ‖y‖ := by
  let g : ℕ → Fin m → Plane := fun j i => if i.val < j then x + y else x
  have htel : M (fun _ => x + y) - M (fun _ => x) =
      ∑ j ∈ Finset.range m, (M (g (j + 1)) - M (g j)) := by
    rw [Finset.sum_range_sub (fun j => M (g j)) m]
    have hg0 : g 0 = fun _ => x := by ext i; simp [g]
    have hgm : g m = fun _ => x + y := by ext i; simp [g, i.isLt]
    rw [hg0, hgm]
  rw [htel]
  calc ‖∑ j ∈ Finset.range m, (M (g (j + 1)) - M (g j))‖
      ≤ ∑ j ∈ Finset.range m, ‖M (g (j + 1)) - M (g j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range m, ‖M‖ * (‖x‖ + ‖y‖) ^ (m - 1) * ‖y‖ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        let j' : Fin m := ⟨j, hjm⟩
        have hupd1 : g (j + 1) = Function.update (g j) j' (x + y) := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp [g, j']
          · have hne : i.val ≠ j := fun h => hi (Fin.ext h)
            simp only [Function.update_of_ne hi, g]
            have : (i.val < j + 1) ↔ (i.val < j) := by omega
            simp [this]
        have hupd0 : Function.update (g j) j' x = g j := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp [g, j']
          · simp [Function.update_of_ne hi]
        have hdiff : M (g (j + 1)) - M (g j) = M (Function.update (g j) j' y) := by
          have h1 : M (g (j + 1)) =
              M (Function.update (g j) j' x) + M (Function.update (g j) j' y) := by
            rw [hupd1, M.map_update_add]
          rw [h1, hupd0, add_sub_cancel_left]
        rw [hdiff]
        calc ‖M (Function.update (g j) j' y)‖
            ≤ ‖M‖ * ∏ i : Fin m, ‖Function.update (g j) j' y i‖ := M.le_opNorm _
          _ = ‖M‖ * (‖y‖ * ∏ i ∈ Finset.univ.erase j', ‖g j i‖) := by
              congr 1
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j')]
              simp only [Function.update_self]
              congr 1
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          _ ≤ ‖M‖ * (‖y‖ * ∏ _i ∈ Finset.univ.erase j', (‖x‖ + ‖y‖)) := by
              gcongr with i _
              dsimp only [g]
              split_ifs
              · exact norm_add_le x y
              · linarith [norm_nonneg y]
          _ = ‖M‖ * (‖x‖ + ‖y‖) ^ (m - 1) * ‖y‖ := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j'),
                Finset.card_univ, Fintype.card_fin]
              ring
    _ = (m : ℝ) * ‖M‖ * (‖x‖ + ‖y‖) ^ (m - 1) * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma power_series_tail_bound
    {f₀ : Plane → ℂ} {p : FormalMultilinearSeries ℂ Plane ℂ} {r_p : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f₀ p 0 r_p)
    {m : ℕ} (hm_min : ∀ n < m, ∀ z : Plane, p n (fun _ => z) = 0)
    {r₁ : ℝ≥0} (hr₁_pos : 0 < (r₁ : ℝ)) (hr₁_lt : (r₁ : ℝ≥0∞) < r_p)
    {C_p : ℝ} (hCp_pos : 0 < C_p) (hCp : ∀ n : ℕ, ‖p n‖ * (r₁ : ℝ) ^ n ≤ C_p)
    {z : Plane} (hz : ‖z‖ ≤ (r₁ : ℝ) / 2) :
    ‖f₀ z - p m (fun _ => z)‖ ≤ (2 * C_p / (r₁ : ℝ) ^ (m + 1)) * ‖z‖ ^ (m + 1) := by
  have hz_lt_r1 : ‖z‖ < (r₁ : ℝ) := by linarith
  have hze : z ∈ Metric.eball (0 : Plane) r_p := by
    rw [mem_eball_zero_iff]
    calc ‖z‖ₑ < ENNReal.ofReal (r₁ : ℝ) := by
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hz_lt_r1
      _ = (r₁ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ < r_p := hr₁_lt
  have hsum : HasSum (fun n => p n (fun _ => z)) (f₀ z) := by
    simpa only [zero_add] using hp.hasSum hze
  have hsplit : f₀ z = (∑ n ∈ Finset.range (m + 1), p n (fun _ => z)) +
      ∑' k : ℕ, p (k + (m + 1)) (fun _ => z) := by
    rw [← hsum.tsum_eq]
    exact (hsum.summable.sum_add_tsum_nat_add (m + 1)).symm
  have hpart : ∑ n ∈ Finset.range (m + 1), p n (fun _ => z) = p m (fun _ => z) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn => hm_min n (Finset.mem_range.mp hn) z),
      zero_add]
  have hsub : f₀ z - p m (fun _ => z) = ∑' k : ℕ, p (k + (m + 1)) (fun _ => z) := by
    rw [hsplit, hpart, add_sub_cancel_left]
  rw [hsub]
  have hgeom : Summable (fun k : ℕ => C_p * (‖z‖ / (r₁ : ℝ)) ^ (m + 1) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ k : ℕ,
      ‖p (k + (m + 1)) (fun _ => z)‖ ≤ C_p * (‖z‖ / (r₁ : ℝ)) ^ (m + 1) * (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 : ‖p (k + (m + 1)) (fun _ => z)‖ ≤ ‖p (k + (m + 1))‖ * ‖z‖ ^ (k + (m + 1)) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p (k + (m + 1))).le_opNorm (fun _ => z)
    have h2 : ‖p (k + (m + 1))‖ ≤ C_p / (r₁ : ℝ) ^ (k + (m + 1)) :=
      (le_div_iff₀ (pow_pos hr₁_pos _)).mpr (hCp (k + (m + 1)))
    have h3 : ‖z‖ / (r₁ : ℝ) ≤ 1 / 2 := (div_le_iff₀ hr₁_pos).mpr (by linarith)
    have h4 : 0 ≤ ‖z‖ / (r₁ : ℝ) := div_nonneg (norm_nonneg z) hr₁_pos.le
    calc ‖p (k + (m + 1)) (fun _ => z)‖
        ≤ ‖p (k + (m + 1))‖ * ‖z‖ ^ (k + (m + 1)) := h1
      _ ≤ (C_p / (r₁ : ℝ) ^ (k + (m + 1))) * ‖z‖ ^ (k + (m + 1)) :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg z) _)
      _ = C_p * (‖z‖ / (r₁ : ℝ)) ^ (m + 1) * (‖z‖ / (r₁ : ℝ)) ^ k := by
          rw [pow_add, pow_add, div_pow, div_pow]; ring
      _ ≤ C_p * (‖z‖ / (r₁ : ℝ)) ^ (m + 1) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 k)
            (mul_nonneg hCp_pos.le (pow_nonneg h4 _))
  have hsum_shift : Summable (fun k : ℕ => ‖p (k + (m + 1)) (fun _ => z)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖∑' k : ℕ, p (k + (m + 1)) (fun _ => z)‖
      ≤ ∑' k : ℕ, ‖p (k + (m + 1)) (fun _ => z)‖ := norm_tsum_le_tsum_norm hsum_shift
    _ ≤ ∑' k : ℕ, C_p * (‖z‖ / (r₁ : ℝ)) ^ (m + 1) * (1 / 2 : ℝ) ^ k :=
        hsum_shift.tsum_le_tsum hterm hgeom
    _ = C_p * (‖z‖ / (r₁ : ℝ)) ^ (m + 1) * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (2 * C_p / (r₁ : ℝ) ^ (m + 1)) * ‖z‖ ^ (m + 1) := by
        rw [div_pow]
        ring

private lemma exists_leading_term
    {R : ℝ} (hR : 0 < R) {f₀ : Plane → ℂ}
    (hanal : AnalyticOnNhd ℂ f₀ (Metric.ball (0 : Plane) R))
    (hf0 : f₀ 0 = 0) (hdf0 : fderiv ℂ f₀ 0 = 0)
    (hiso : ∀ z ∈ Metric.ball (0 : Plane) R, f₀ z = 0 → fderiv ℂ f₀ z = 0 → z = 0) :
    ∃ (m : ℕ) (e₁ : Plane) (a₀ : ℂ) (K u₀ : ℝ),
      2 ≤ m ∧ ‖e₁‖ = 1 ∧ a₀ ≠ 0 ∧ 1 ≤ K ∧ 0 < u₀ ∧ (K + 1) * u₀ < R / 4 ∧
      ∀ (u w : ℂ), 0 < ‖u‖ → ‖u‖ ≤ u₀ → ‖w‖ = K * ‖u‖ →
        ‖f₀ (w • e₁ + u • perpVec e₁) - a₀ * w ^ m‖ ≤ (1 / 2) * ‖a₀ * w ^ m‖ := by
  obtain ⟨p, r_p, hp⟩ := hanal 0 (Metric.mem_ball_self hR)
  have hne_all : ∃ n : ℕ, ∃ v : Plane, p n (fun _ => v) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hr_pos : 0 < min r_p (ENNReal.ofReal R) := lt_min hp.r_pos (ENNReal.ofReal_pos.mpr hR)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr_pos
    have hρ₀_real_pos : (0 : ℝ) < (ρ₀ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hρ₀_pos)
    have hρ₀_lt_rp : (ρ₀ : ℝ≥0∞) < r_p := lt_of_lt_of_le hρ₀_lt (min_le_left _ _)
    have hρ₀_lt_R : (ρ₀ : ℝ) < R := by
      have h1 : (ρ₀ : ℝ≥0∞) < ENNReal.ofReal R := lt_of_lt_of_le hρ₀_lt (min_le_right _ _)
      rw [← ENNReal.ofReal_coe_nnreal] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp h1
    have hf0_ball : ∀ z ∈ Metric.ball (0 : Plane) (ρ₀ : ℝ), f₀ z = 0 := by
      intro z hz
      have hze : z ∈ Metric.eball (0 : Plane) r_p := by
        rw [mem_eball_zero_iff]
        calc ‖z‖ₑ < ENNReal.ofReal (ρ₀ : ℝ) := by
              rw [← ofReal_norm]
              exact (ENNReal.ofReal_lt_ofReal_iff hρ₀_real_pos).mpr (mem_ball_zero_iff.mp hz)
          _ = (ρ₀ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
          _ < r_p := hρ₀_lt_rp
      have hsum := hp.hasSum hze
      simp only [zero_add, hall] at hsum
      exact hsum.unique hasSum_zero
    let e0 : Plane := WithLp.toLp 2 ![(1 : ℂ), 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [e0]
      nlinarith [norm_nonneg e0]
    let z₀ : Plane := ((ρ₀ : ℝ) / 2 : ℂ) • e0
    have hz₀_norm : ‖z₀‖ = (ρ₀ : ℝ) / 2 := by
      simp [z₀, norm_smul, he0]
    have hz₀_ball_ρ : z₀ ∈ Metric.ball (0 : Plane) (ρ₀ : ℝ) := by
      rw [mem_ball_zero_iff, hz₀_norm]; linarith
    have hz₀_ball_R : z₀ ∈ Metric.ball (0 : Plane) R := by
      rw [mem_ball_zero_iff, hz₀_norm]; linarith
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz₀_norm
      linarith
    have hev : f₀ =ᶠ[𝓝 z₀] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz₀_ball_ρ) hf0_ball
    have hdf : fderiv ℂ f₀ z₀ = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : ℂ)
    exact hz₀_ne (hiso z₀ hz₀_ball_R (hf0_ball z₀ hz₀_ball_ρ) hdf)
  obtain ⟨m, hm_spec, hm_min⟩ :
      ∃ m : ℕ, (∃ v : Plane, p m (fun _ => v) ≠ 0) ∧
        ∀ n < m, ∀ v : Plane, p n (fun _ => v) = 0 := by
    classical
    refine ⟨Nat.find hne_all, Nat.find_spec hne_all, fun n hn v => ?_⟩
    by_contra hne
    exact Nat.find_min hne_all hn ⟨v, hne⟩
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    rcases hm_spec with ⟨v, hv⟩
    rw [hm0] at hv
    have h0eq : p 0 (fun _ => v) = f₀ 0 := by
      have hsub : (fun _ : Fin 0 => v) = (fun _ : Fin 0 => (0 : Plane)) :=
        Subsingleton.elim _ _
      rw [hsub, hp.coeff_zero]
    exact hv (h0eq.trans hf0)
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    rcases hm_spec with ⟨v, hv⟩
    rw [hm1] at hv
    have h1eq : p 1 (fun _ => v) = fderiv ℂ f₀ 0 v := by
      rw [hp.hasFPowerSeriesAt.fderiv_eq]
      rfl
    rw [hdf0, zero_apply] at h1eq
    exact hv h1eq
  have hm_ge : 2 ≤ m := by omega
  rcases hm_spec with ⟨v, hv⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    subst hv0
    have : p m (fun _ => (0 : Plane)) = 0 := by
      have hsmul := (p m).map_smul_univ (fun _ : Fin m => (0 : ℂ)) (fun _ : Fin m => (0 : Plane))
      simp only [zero_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        zero_pow (by omega : m ≠ 0)] at hsmul
      exact hsmul
    exact hv this
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let e₁ : Plane := ((‖v‖ : ℂ)⁻¹) • v
  have he₁ : ‖e₁‖ = 1 := by
    simp [e₁, norm_smul, inv_mul_cancel₀ hnv_pos.ne']
  let a₀ : ℂ := p m (fun _ => e₁)
  have ha₀ : a₀ ≠ 0 := by
    have hscale : a₀ = ((‖v‖ : ℂ)⁻¹) ^ m * p m (fun _ => v) := by
      simpa only [a₀, e₁, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        (p m).map_smul_univ (fun _ : Fin m => ((‖v‖ : ℂ)⁻¹)) (fun _ : Fin m => v)
    rw [hscale]
    exact mul_ne_zero (pow_ne_zero m (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnv_pos.ne'))) hv
  have hr_pos : 0 < min r_p (ENNReal.ofReal R) := lt_min hp.r_pos (ENNReal.ofReal_pos.mpr hR)
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr_pos
  have hr₁_real_pos : (0 : ℝ) < (r₁ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₁_pos)
  have hr₁_lt_rp : (r₁ : ℝ≥0∞) < r_p := lt_of_lt_of_le hr₁_lt (min_le_left _ _)
  have hr₁_lt_rad : (r₁ : ℝ≥0∞) < p.radius := lt_of_lt_of_le hr₁_lt_rp hp.r_le
  obtain ⟨C_p, hCp_pos, hCp⟩ := p.norm_mul_pow_le_of_lt_radius hr₁_lt_rad
  let C_rem : ℝ := 2 * C_p / (r₁ : ℝ) ^ (m + 1)
  have hCrem_pos : 0 < C_rem := by positivity
  let K : ℝ := max 1 (4 * (m : ℝ) * ‖p m‖ * (2 : ℝ) ^ (m - 1) / ‖a₀‖ + 1)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hK_large : 4 * (m : ℝ) * ‖p m‖ * (2 : ℝ) ^ (m - 1) / ‖a₀‖ ≤ K := by
    have := le_max_right (1 : ℝ) (4 * (m : ℝ) * ‖p m‖ * (2 : ℝ) ^ (m - 1) / ‖a₀‖ + 1)
    linarith
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  let u₀ : ℝ :=
    min (min ((r₁ : ℝ) / (2 * (K + 1))) (R / (8 * (K + 1))))
      ((1 / 4) * ‖a₀‖ * K ^ m / (C_rem * (K + 1) ^ (m + 1)))
  have hu₀_pos : 0 < u₀ := by
    refine lt_min (lt_min ?_ ?_) ?_ <;> positivity
  have hu₀_r1 : (K + 1) * u₀ ≤ (r₁ : ℝ) / 2 := by
    have h1 : u₀ ≤ (r₁ : ℝ) / (2 * (K + 1)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (K + 1) * u₀ ≤ (K + 1) * ((r₁ : ℝ) / (2 * (K + 1))) := by gcongr
    have hK1 : K + 1 ≠ 0 := by linarith
    calc (K + 1) * u₀ ≤ (K + 1) * ((r₁ : ℝ) / (2 * (K + 1))) := h2
      _ = (r₁ : ℝ) / 2 := by field_simp [hK1]
  have hu₀_R : (K + 1) * u₀ < R / 4 := by
    have h1 : u₀ ≤ R / (8 * (K + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : (K + 1) * u₀ ≤ (K + 1) * (R / (8 * (K + 1))) := by gcongr
    have hK1 : K + 1 ≠ 0 := by linarith
    have h3 : (K + 1) * (R / (8 * (K + 1))) = R / 8 := by field_simp [hK1]
    linarith
  have hu₀_rem : C_rem * (K + 1) ^ (m + 1) * u₀ ≤ (1 / 4) * ‖a₀‖ * K ^ m := by
    have h1 : u₀ ≤ (1 / 4) * ‖a₀‖ * K ^ m / (C_rem * (K + 1) ^ (m + 1)) := min_le_right _ _
    have hden : 0 < C_rem * (K + 1) ^ (m + 1) := by positivity
    exact (le_div_iff₀' hden).mp h1
  refine ⟨m, e₁, a₀, K, u₀, hm_ge, he₁, ha₀, hK_ge1, hu₀_pos, hu₀_R, ?_⟩
  intro u w hu_pos hu_le hw_eq
  have hpe : ‖perpVec e₁‖ = 1 := perpVec_norm e₁ he₁
  have hz_norm : ‖w • e₁ + u • perpVec e₁‖ ≤ (K + 1) * ‖u‖ := by
    calc ‖w • e₁ + u • perpVec e₁‖
        ≤ ‖w • e₁‖ + ‖u • perpVec e₁‖ := norm_add_le _ _
      _ = ‖w‖ * ‖e₁‖ + ‖u‖ * ‖perpVec e₁‖ := by rw [norm_smul w e₁, norm_smul u (perpVec e₁)]
      _ = (K + 1) * ‖u‖ := by rw [he₁, hpe, hw_eq]; ring
  have hz_r1 : ‖w • e₁ + u • perpVec e₁‖ ≤ (r₁ : ℝ) / 2 :=
    le_trans hz_norm (le_trans (by gcongr) hu₀_r1)
  have hpm_scale : p m (fun _ => w • e₁) = a₀ * w ^ m := by
    simpa only [a₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm] using (p m).map_smul_univ (fun _ : Fin m => w) (fun _ : Fin m => e₁)
  have hnorm_mon : ‖a₀ * w ^ m‖ = ‖a₀‖ * K ^ m * ‖u‖ ^ m := by
    rw [norm_mul, norm_pow, hw_eq, mul_pow]
    ring
  have hterm1 : ‖p m (fun _ => w • e₁ + u • perpVec e₁) - a₀ * w ^ m‖ ≤
      (1 / 4) * ‖a₀ * w ^ m‖ := by
    rw [hnorm_mon, ← hpm_scale]
    have hml := norm_multilinear_diag_add_sub_le (p m) (w • e₁) (u • perpVec e₁)
    have hx_y : ‖w • e₁‖ + ‖u • perpVec e₁‖ = (K + 1) * ‖u‖ := by
      rw [norm_smul w e₁, norm_smul u (perpVec e₁), he₁, hpe, hw_eq]; ring
    have hy : ‖u • perpVec e₁‖ = ‖u‖ := by rw [norm_smul u (perpVec e₁), hpe, mul_one]
    rw [hx_y, hy] at hml
    have hK1_le : K + 1 ≤ 2 * K := by linarith
    have hpow_m : (K : ℝ) ^ (m - 1) * K = K ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hpow_u : ‖u‖ ^ (m - 1) * ‖u‖ = ‖u‖ ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hmul_le : 4 * (m : ℝ) * ‖p m‖ * (2 : ℝ) ^ (m - 1) ≤ K * ‖a₀‖ :=
      (div_le_iff₀ ha₀_pos).mp hK_large
    calc ‖p m (fun _ => w • e₁ + u • perpVec e₁) - p m (fun _ => w • e₁)‖
        ≤ (m : ℝ) * ‖p m‖ * ((K + 1) * ‖u‖) ^ (m - 1) * ‖u‖ := hml
      _ ≤ (m : ℝ) * ‖p m‖ * ((2 * K) * ‖u‖) ^ (m - 1) * ‖u‖ := by gcongr
      _ = ((m : ℝ) * ‖p m‖ * (2 : ℝ) ^ (m - 1)) * K ^ (m - 1) * (‖u‖ ^ (m - 1) * ‖u‖) := by
          rw [mul_pow, mul_pow]; ring
      _ = ((m : ℝ) * ‖p m‖ * (2 : ℝ) ^ (m - 1)) * K ^ (m - 1) * ‖u‖ ^ m := by rw [hpow_u]
      _ ≤ ((1 / 4) * ‖a₀‖ * K) * K ^ (m - 1) * ‖u‖ ^ m := by
          have : (m : ℝ) * ‖p m‖ * (2 : ℝ) ^ (m - 1) ≤ (1 / 4) * ‖a₀‖ * K := by linarith
          gcongr
      _ = (1 / 4) * (‖a₀‖ * (K ^ (m - 1) * K) * ‖u‖ ^ m) := by ring
      _ = (1 / 4) * (‖a₀‖ * K ^ m * ‖u‖ ^ m) := by rw [hpow_m]
  have hterm2 : ‖f₀ (w • e₁ + u • perpVec e₁) - p m (fun _ => w • e₁ + u • perpVec e₁)‖ ≤
      (1 / 4) * ‖a₀ * w ^ m‖ := by
    rw [hnorm_mon]
    have htb := power_series_tail_bound hp hm_min hr₁_real_pos hr₁_lt_rp hCp_pos hCp hz_r1
    calc ‖f₀ (w • e₁ + u • perpVec e₁) - p m (fun _ => w • e₁ + u • perpVec e₁)‖
        ≤ C_rem * ‖w • e₁ + u • perpVec e₁‖ ^ (m + 1) := htb
      _ ≤ C_rem * ((K + 1) * ‖u‖) ^ (m + 1) := by gcongr
      _ = (C_rem * (K + 1) ^ (m + 1) * ‖u‖) * ‖u‖ ^ m := by rw [mul_pow, pow_succ]; ring
      _ ≤ (C_rem * (K + 1) ^ (m + 1) * u₀) * ‖u‖ ^ m := by gcongr
      _ ≤ ((1 / 4) * ‖a₀‖ * K ^ m) * ‖u‖ ^ m := by gcongr
      _ = (1 / 4) * (‖a₀‖ * K ^ m * ‖u‖ ^ m) := by ring
  calc ‖f₀ (w • e₁ + u • perpVec e₁) - a₀ * w ^ m‖
      = ‖(f₀ (w • e₁ + u • perpVec e₁) - p m (fun _ => w • e₁ + u • perpVec e₁)) +
          (p m (fun _ => w • e₁ + u • perpVec e₁) - a₀ * w ^ m)‖ := by ring_nf
    _ ≤ ‖f₀ (w • e₁ + u • perpVec e₁) - p m (fun _ => w • e₁ + u • perpVec e₁)‖ +
        ‖p m (fun _ => w • e₁ + u • perpVec e₁) - a₀ * w ^ m‖ := norm_add_le _ _
    _ ≤ (1 / 4) * ‖a₀ * w ^ m‖ + (1 / 4) * ‖a₀ * w ^ m‖ := add_le_add hterm2 hterm1
    _ = (1 / 2) * ‖a₀ * w ^ m‖ := by ring

/-! ### Part 4: Lipschitz bound for fderiv ℂ (F 0) and Cauchy estimate for fderiv ℂ (F t - F 0) -/

private lemma norm_fderiv_F0_le
    {R : ℝ} (hR : 0 < R) {f₀ : Plane → ℂ}
    (hanal : AnalyticOnNhd ℂ f₀ (Metric.ball (0 : Plane) R))
    (hdf0 : fderiv ℂ f₀ 0 = 0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ z ∈ Metric.closedBall (0 : Plane) (R / 4),
      ‖fderiv ℂ f₀ z‖ ≤ C₁ * ‖z‖ := by
  have hdf_anal : AnalyticOnNhd ℂ (fderiv ℂ f₀) (Metric.ball (0 : Plane) R) :=
    hanal.fderiv_of_isOpen Metric.isOpen_ball
  have hddf_anal : AnalyticOnNhd ℂ (fderiv ℂ (fderiv ℂ f₀)) (Metric.ball (0 : Plane) R) :=
    hdf_anal.fderiv_of_isOpen Metric.isOpen_ball
  have hsub : Metric.closedBall (0 : Plane) (R / 4) ⊆ Metric.ball (0 : Plane) R :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : Plane) (R / 4)).exists_bound_of_continuousOn
      (f := fderiv ℂ (fderiv ℂ f₀)) (hddf_anal.continuousOn.mono hsub)
  let C₁ : ℝ := max M 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨C₁, hC₁_pos, fun z hz => ?_⟩
  have hmvt := (convex_closedBall (0 : Plane) (R / 4)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hdf_anal w (hsub hw)).differentiableAt)
    (fun w hw => le_trans (hM w hw) (le_max_left M 1))
    (Metric.mem_closedBall_self (by linarith)) hz
  simpa only [hdf0, sub_zero] using hmvt

private lemma cauchy_fderiv_bound
    {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) {g : Plane → ℂ}
    (hanal : AnalyticOnNhd ℂ g (Metric.ball (0 : Plane) R))
    (hbound : ∀ w ∈ Metric.closedBall (0 : Plane) (R / 2), ‖g w‖ ≤ η) :
    ∀ z ∈ Metric.closedBall (0 : Plane) (R / 4), ‖fderiv ℂ g z‖ ≤ (4 / R) * η := by
  intro z hz
  have hr_pos : 0 < R / 4 := by linarith
  refine ContinuousLinearMap.opNorm_le_bound (fderiv ℂ g z) (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : Plane := ((‖v‖ : ℂ)⁻¹) • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
  let h : ℂ → ℂ := fun ζ => g (z + ζ • u)
  have hdiff : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) (R / 4)) := by
    intro ζ hζ
    have hmem : z + ζ • u ∈ Metric.ball (0 : Plane) R := by
      rw [mem_ball_zero_iff]
      calc ‖z + ζ • u‖ ≤ ‖z‖ + ‖ζ • u‖ := norm_add_le _ _
        _ = ‖z‖ + ‖ζ‖ * ‖u‖ := by rw [norm_smul]
        _ ≤ R / 4 + R / 4 * 1 := by
            rw [hu]
            gcongr
            · exact mem_closedBall_zero_iff.mp hz
            · exact mem_closedBall_zero_iff.mp hζ
        _ < R := by linarith
    have hg_at : DifferentiableAt ℂ g (z + ζ • u) := (hanal _ hmem).differentiableAt
    have hlin : DifferentiableAt ℂ (fun ζ' : ℂ => z + ζ' • u) ζ :=
      (differentiableAt_const z).add (differentiableAt_id.smul_const u)
    exact (hg_at.comp ζ hlin).differentiableWithinAt
  have hderiv0 : deriv h 0 = fderiv ℂ g z u := by
    have hz_ball : z ∈ Metric.ball (0 : Plane) R :=
      Metric.closedBall_subset_ball (by linarith) hz
    have hg_at : HasFDerivAt g (fderiv ℂ g z) (z + (0 : ℂ) • u) := by
      simpa only [zero_smul, add_zero] using (hanal z hz_ball).differentiableAt.hasFDerivAt
    have hlin := ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const u).const_add z
    have hcomp := hg_at.comp (0 : ℂ) hlin
    simpa [h, Function.comp_def] using hcomp.hasDerivAt.deriv
  have hci := hdiff.deriv_eq_smul_circleIntegral hr_pos
  have hderiv_eq : deriv h 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R / 4), (1 / (ζ - 0) ^ 2) • h ζ := by
    rw [hci, smul_smul, inv_mul_cancel₀, one_smul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) (R / 4),
      ‖(1 / (ζ - 0) ^ 2) • h ζ‖ ≤ (R / 4)⁻¹ ^ 2 * η := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R / 4 := mem_sphere_zero_iff_norm.mp hζ
    have hmem : z + ζ • u ∈ Metric.closedBall (0 : Plane) (R / 2) := by
      rw [mem_closedBall_zero_iff]
      calc ‖z + ζ • u‖ ≤ ‖z‖ + ‖ζ‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ R / 4 + R / 4 * 1 := by
            rw [hζ_norm, hu]
            gcongr
            exact mem_closedBall_zero_iff.mp hz
        _ = R / 2 := by ring
    simp only [sub_zero, one_div, smul_eq_mul, norm_mul, norm_inv, norm_pow, hζ_norm, inv_pow]
    gcongr
    exact hbound (z + ζ • u) hmem
  have hdu_le : ‖fderiv ℂ g z u‖ ≤ (4 / R) * η := by
    rw [← hderiv0, hderiv_eq]
    calc ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R / 4), (1 / (ζ - 0) ^ 2) • h ζ‖
        ≤ (R / 4) * ((R / 4)⁻¹ ^ 2 * η) :=
          circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr_pos.le hsphere
      _ = (4 / R) * η := by field_simp [hR.ne']
  have hv_eq : v = (‖v‖ : ℂ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnv.ne')]
  have hgv : fderiv ℂ g z v = (‖v‖ : ℂ) • fderiv ℂ g z u := by
    conv_lhs => rw [hv_eq]
    exact map_smul (fderiv ℂ g z) (‖v‖ : ℂ) u
  calc ‖fderiv ℂ g z v‖ = ‖(‖v‖ : ℂ) • fderiv ℂ g z u‖ := by rw [hgv]
    _ = ‖v‖ * ‖fderiv ℂ g z u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnv]
    _ ≤ ‖v‖ * ((4 / R) * η) := by gcongr
    _ = (4 / R) * η * ‖v‖ := by ring

private lemma eventually_uniform_close
    {R : ℝ} (hR : 0 < R) {F : ℝ → Plane → ℂ}
    (hcont : ContinuousOn (fun q : ℝ × Plane => F q.1 q.2)
      (Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R))
    (hanal : ∀ t ∈ Ico (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (Metric.ball (0 : Plane) R))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) δ,
      (∀ w ∈ Metric.closedBall (0 : Plane) (R / 2), ‖F t w - F 0 w‖ ≤ η) ∧
      (∀ z ∈ Metric.closedBall (0 : Plane) (R / 4),
        ‖fderiv ℂ (F t) z - fderiv ℂ (F 0) z‖ ≤ (4 / R) * η) := by
  let Kset : Set (ℝ × Plane) := Icc (0 : ℝ) (1 / 2) ×ˢ Metric.closedBall (0 : Plane) (R / 2)
  have hKsub : Kset ⊆ Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R :=
    Set.prod_mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      (Metric.closedBall_subset_ball (by linarith))
  have hKcomp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 (R / 2))
  have huc : UniformContinuousOn (fun q : ℝ × Plane => F q.1 q.2) Kset :=
    hKcomp.uniformContinuousOn_of_continuous (hcont.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc η hη
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hδ₀_pos (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  refine ⟨δ, hδ_mem, fun t ht => ?_⟩
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, lt_trans ht.2 hδ_mem.2⟩
  have ht_half : t ≤ 1 / 2 := le_trans ht.2.le (min_le_right _ _)
  have ht_δ₀ : t < δ₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have hval : ∀ w ∈ Metric.closedBall (0 : Plane) (R / 2), ‖F t w - F 0 w‖ ≤ η := by
    intro w hw
    have hq1 : (t, w) ∈ Kset := ⟨⟨ht.1.le, ht_half⟩, hw⟩
    have hq2 : (0, w) ∈ Kset := ⟨⟨le_rfl, by norm_num⟩, hw⟩
    have hdist : dist (t, w) (0, w) < δ₀ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact max_lt ht_δ₀ hδ₀_pos
    have hlt := hδ₀ (t, w) hq1 (0, w) hq2 hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  refine ⟨hval, fun z hz => ?_⟩
  have hsub_anal : AnalyticOnNhd ℂ (fun w => F t w - F 0 w) (Metric.ball (0 : Plane) R) :=
    (hanal t ht_Ico).sub (hanal 0 ⟨le_rfl, zero_lt_one⟩)
  have hcb := cauchy_fderiv_bound hR hη.le hsub_anal hval z hz
  have hz_ball : z ∈ Metric.ball (0 : Plane) R := Metric.closedBall_subset_ball (by linarith) hz
  have hfd_sub : fderiv ℂ (fun w => F t w - F 0 w) z = fderiv ℂ (F t) z - fderiv ℂ (F 0) z :=
    fderiv_sub ((hanal t ht_Ico z hz_ball).differentiableAt)
      ((hanal 0 ⟨le_rfl, zero_lt_one⟩ z hz_ball).differentiableAt)
  rwa [hfd_sub] at hcb

/-! ### Part 5: Dyadic shell lower bound for the Gelfand-Leray integral -/

private lemma measurableSet_ball_inter_zero
    [MeasurableSpace Plane] [BorelSpace Plane]
    {R : ℝ} {f : Plane → ℂ} (hcont : ContinuousOn f (Metric.ball (0 : Plane) R)) :
    MeasurableSet {z ∈ Metric.ball (0 : Plane) R | f z = 0} := by
  have hclosed : IsClosed (Subtype.val ⁻¹' {z ∈ Metric.ball (0 : Plane) R | f z = 0} :
      Set (Metric.ball (0 : Plane) R)) := by
    have heq : (Subtype.val ⁻¹' {z ∈ Metric.ball (0 : Plane) R | f z = 0} :
        Set (Metric.ball (0 : Plane) R)) =
        (fun z : Metric.ball (0 : Plane) R => f z.1) ⁻¹' {(0 : ℂ)} := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_right hz]
    rw [heq]
    exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
  rcases isClosed_induced_iff.mp hclosed with ⟨C, hC_closed, hC_eq⟩
  have hset_eq : {z ∈ Metric.ball (0 : Plane) R | f z = 0} = Metric.ball (0 : Plane) R ∩ C := by
    ext z
    constructor
    · rintro ⟨hz, hfz⟩
      have hmem : (⟨z, hz⟩ : Metric.ball (0 : Plane) R) ∈ Subtype.val ⁻¹' C := by
        rw [hC_eq]; exact ⟨hz, hfz⟩
      exact ⟨hz, hmem⟩
    · rintro ⟨hz, hzC⟩
      have hmem : (⟨z, hz⟩ : Metric.ball (0 : Plane) R) ∈
          Subtype.val ⁻¹' {z ∈ Metric.ball (0 : Plane) R | f z = 0} := by
        rw [← hC_eq]; exact hzC
      exact hmem
  rw [hset_eq]
  exact Metric.isOpen_ball.measurableSet.inter hC_closed.measurableSet

private lemma gelFandLerayArea_dyadic_lower_bound
    [MeasurableSpace Plane] [BorelSpace Plane]
    {R : ℝ} (hR : 0 < R) {F : ℝ → Plane → ℂ}
    (hcont : ContinuousOn (fun q : ℝ × Plane => F q.1 q.2)
      (Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R))
    (hanal : ∀ t ∈ Ico (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (Metric.ball (0 : Plane) R))
    (hF0 : F 0 0 = 0) (hDF0 : fderiv ℂ (F 0) 0 = 0)
    (hiso : ∀ z ∈ Metric.ball (0 : Plane) R, F 0 z = 0 → fderiv ℂ (F 0) z = 0 → z = 0) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ N : ℕ, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) δ,
      (N : ℝ≥0∞) * c₀ ≤
        ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ z in {z ∈ Metric.ball (0 : Plane) R | F t z = 0},
            (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
  obtain ⟨m, e₁, a₀, K, u₀, hm_ge, he₁, ha₀, hK_ge1, hu₀_pos, hu₀_R, hlead⟩ :=
    exists_leading_term hR (hanal 0 ⟨le_rfl, zero_lt_one⟩) hF0 hDF0 hiso
  obtain ⟨C₁, hC₁_pos, hDF0_le⟩ :=
    norm_fderiv_F0_le hR (hanal 0 ⟨le_rfl, zero_lt_one⟩) hDF0
  let e₂ : Plane := perpVec e₁
  have he₂ : ‖e₂‖ = 1 := perpVec_norm e₁ he₁
  let π₁ : Plane → ℂ := fun z => ⟪e₁, z⟫_ℂ
  let π₂ : Plane → ℂ := fun z => ⟪e₂, z⟫_ℂ
  have hπ₁_cont : Continuous π₁ := continuous_const.inner continuous_id
  have hπ₂_cont : Continuous π₂ := continuous_const.inner continuous_id
  let proj : Plane → ℝ × ℝ := fun z => ((π₂ z).re, (π₂ z).im)
  have hproj_lip : LipschitzWith 1 proj := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simp only [NNReal.coe_one, one_mul, proj, Prod.dist_eq, Real.dist_eq]
    have hsub : π₂ z₁ - π₂ z₂ = ⟪e₂, z₁ - z₂⟫_ℂ := by simp [π₂, inner_sub_right]
    have hnorm : ‖π₂ z₁ - π₂ z₂‖ ≤ dist z₁ z₂ := by
      rw [hsub, dist_eq_norm]
      calc ‖⟪e₂, z₁ - z₂⟫_ℂ‖ ≤ ‖e₂‖ * ‖z₁ - z₂‖ := norm_inner_le_norm _ _
        _ = ‖z₁ - z₂‖ := by rw [he₂, one_mul]
    exact max_le
      (by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans hnorm)
      (by
        rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans hnorm)
  let C₂ : ℝ := C₁ * (K + 1) + C₁
  have hC₂_pos : 0 < C₂ := by positivity
  let c₀ : ℝ≥0∞ :=
    ENNReal.ofReal (Real.pi / 4) *
      ((ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4))
  have hc₀_pos : 0 < c₀ := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (div_pos Real.pi_pos (by norm_num))).ne' ?_
    refine (ENNReal.mul_pos ?_ (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < 1 / 4 by norm_num)).ne').ne'
    exact (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'
  refine ⟨c₀, hc₀_pos, fun N => ?_⟩
  let r_min : ℝ := u₀ / (2 : ℝ) ^ N
  have hr_min_pos : 0 < r_min := by positivity
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let η : ℝ := min ((1 / 8) * ‖a₀‖ * (K * r_min) ^ m) (C₁ * r_min * (R / 4))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt : η < (1 / 4) * ‖a₀‖ * (K * r_min) ^ m := by
    have h1 : η ≤ (1 / 8) * ‖a₀‖ * (K * r_min) ^ m := min_le_left _ _
    have hpos : 0 < ‖a₀‖ * (K * r_min) ^ m := by positivity
    linarith
  have hη_deriv : (4 / R) * η ≤ C₁ * r_min := by
    have h1 : η ≤ C₁ * r_min * (R / 4) := min_le_right _ _
    calc (4 / R) * η ≤ (4 / R) * (C₁ * r_min * (R / 4)) := by gcongr
      _ = C₁ * r_min := by field_simp [hR.ne']
  obtain ⟨δ, hδ_mem, hδ⟩ := eventually_uniform_close hR hcont hanal hη_pos
  refine ⟨δ, hδ_mem, fun t ht => ?_⟩
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, lt_trans ht.2 hδ_mem.2⟩
  obtain ⟨hval_t, hder_t⟩ := hδ t ht
  let r : ℕ → ℝ := fun k => u₀ / (2 : ℝ) ^ (k + 1)
  let S : ℕ → Set Plane := fun k =>
    {z ∈ Metric.ball (0 : Plane) R | F t z = 0} ∩
      {z : Plane | r k ≤ ‖π₂ z‖ ∧ ‖π₂ z‖ < 2 * r k ∧ ‖π₁ z‖ < K * ‖π₂ z‖}
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := by
    intro k
    refine (measurableSet_ball_inter_zero (hanal t ht_Ico).continuousOn).inter ?_
    have h1 : MeasurableSet {z : Plane | r k ≤ ‖π₂ z‖} :=
      isClosed_Ici.preimage hπ₂_cont.norm |>.measurableSet
    have h2 : MeasurableSet {z : Plane | ‖π₂ z‖ < 2 * r k} :=
      isOpen_Iio.preimage hπ₂_cont.norm |>.measurableSet
    have h3 : MeasurableSet {z : Plane | ‖π₁ z‖ < K * ‖π₂ z‖} :=
      (isOpen_lt hπ₁_cont.norm (continuous_const.mul hπ₂_cont.norm)).measurableSet
    exact h1.inter (h2.inter h3)
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) S := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have hrle : 2 * r k₂ ≤ r k₁ := by
        simp only [r, pow_succ]
        rw [show 2 * (u₀ / ((2 : ℝ) ^ k₂ * 2)) = u₀ / (2 : ℝ) ^ k₂ by ring]
        exact div_le_div_of_nonneg_left hu₀_pos.le (by positivity) hpow
      linarith [hz₁.2.1, hz₂.2.2.1]
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      have hrle : 2 * r k₁ ≤ r k₂ := by
        simp only [r, pow_succ]
        rw [show 2 * (u₀ / ((2 : ℝ) ^ k₁ * 2)) = u₀ / (2 : ℝ) ^ k₁ by ring]
        exact div_le_div_of_nonneg_left hu₀_pos.le (by positivity) hpow
      linarith [hz₂.2.1, hz₁.2.2.1]
  have hS_sub : (⋃ k ∈ Finset.range N, S k) ⊆ {z ∈ Metric.ball (0 : Plane) R | F t z = 0} := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨k, _, hzk⟩
    exact hzk.1
  have hshell_bound : ∀ k ∈ Finset.range N,
      (ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4) ≤
        ∫⁻ z in S k, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hrk_pos : 0 < r k := by positivity
    have hr_min_le : r_min ≤ r k := by
      simp only [r_min, r]
      exact div_le_div_of_nonneg_left hu₀_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk_lt))
    have h2rk_le : 2 * r k ≤ u₀ := by
      simp only [r, pow_succ]
      rw [show 2 * (u₀ / ((2 : ℝ) ^ k * 2)) = u₀ / (2 : ℝ) ^ k by ring]
      exact div_le_self hu₀_pos.le (one_le_pow₀ (by norm_num))
    have hpt : ∀ z ∈ S k,
        (ENNReal.ofReal (4 * C₂ ^ 2 * (r k) ^ 2))⁻¹ ≤
          (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ := by
      intro z hz
      have hdecomp : π₁ z • e₁ + π₂ z • e₂ = z := plane_decomp e₁ he₁ z
      have hz_norm : ‖z‖ ≤ (K + 1) * ‖π₂ z‖ := by
        calc ‖z‖ = ‖π₁ z • e₁ + π₂ z • e₂‖ := by rw [hdecomp]
          _ ≤ ‖π₁ z • e₁‖ + ‖π₂ z • e₂‖ := norm_add_le _ _
          _ = ‖π₁ z‖ + ‖π₂ z‖ := by rw [norm_smul, norm_smul, he₁, he₂, mul_one, mul_one]
          _ ≤ K * ‖π₂ z‖ + ‖π₂ z‖ := by linarith [hz.2.2.2]
          _ = (K + 1) * ‖π₂ z‖ := by ring
      have hz_cb : z ∈ Metric.closedBall (0 : Plane) (R / 4) := by
        rw [mem_closedBall_zero_iff]
        calc ‖z‖ ≤ (K + 1) * ‖π₂ z‖ := hz_norm
          _ ≤ (K + 1) * (2 * r k) := by gcongr; exact hz.2.2.1.le
          _ ≤ (K + 1) * u₀ := by gcongr
          _ ≤ R / 4 := hu₀_R.le
      have hfd_le : ‖fderiv ℂ (F t) z‖ ≤ 2 * C₂ * r k := by
        calc ‖fderiv ℂ (F t) z‖
            = ‖(fderiv ℂ (F t) z - fderiv ℂ (F 0) z) + fderiv ℂ (F 0) z‖ := by abel_nf
          _ ≤ ‖fderiv ℂ (F t) z - fderiv ℂ (F 0) z‖ + ‖fderiv ℂ (F 0) z‖ := norm_add_le _ _
          _ ≤ (4 / R) * η + C₁ * ‖z‖ := add_le_add (hder_t z hz_cb) (hDF0_le z hz_cb)
          _ ≤ C₁ * r_min + C₁ * ((K + 1) * ‖π₂ z‖) := by gcongr
          _ ≤ C₁ * ‖π₂ z‖ + C₁ * ((K + 1) * ‖π₂ z‖) := by
              gcongr; exact le_trans hr_min_le hz.2.1
          _ = C₂ * ‖π₂ z‖ := by simp only [C₂]; ring
          _ ≤ C₂ * (2 * r k) := by gcongr; exact hz.2.2.1.le
          _ = 2 * C₂ * r k := by ring
      have hsq_le : ‖fderiv ℂ (F t) z‖ ^ 2 ≤ 4 * C₂ ^ 2 * (r k) ^ 2 := by
        calc ‖fderiv ℂ (F t) z‖ ^ 2 ≤ (2 * C₂ * r k) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hfd_le 2
          _ = 4 * C₂ ^ 2 * (r k) ^ 2 := by ring
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hsq_le)
    have hrect_sub :
        Ioo (r k) ((3 / 2) * r k) ×ˢ Ioo (0 : ℝ) ((1 / 2) * r k) ⊆ proj '' S k := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      let u : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hu_re : u.re = x := by simp [u]
      have hu_im : u.im = y := by simp [u]
      have hu_ge : r k ≤ ‖u‖ := by
        calc r k ≤ x := hx1.le
          _ ≤ |x| := le_abs_self x
          _ = |u.re| := by rw [hu_re]
          _ ≤ ‖u‖ := Complex.abs_re_le_norm u
      have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hrk_pos hu_ge
      have hu_lt : ‖u‖ < 2 * r k := by
        have hsq : ‖u‖ ^ 2 < (2 * r k) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu_re, hu_im]
          nlinarith
        nlinarith [norm_nonneg u]
      have hu_le_u0 : ‖u‖ ≤ u₀ := le_trans hu_lt.le h2rk_le
      let ρ : ℝ := K * ‖u‖
      have hρ_pos : 0 < ρ := by positivity
      let ft_slice : ℂ → ℂ := fun w => F t (w • e₁ + u • e₂)
      have hft_diff : DifferentiableOn ℂ ft_slice (Metric.closedBall (0 : ℂ) ρ) := by
        intro w hw
        have hmem : w • e₁ + u • e₂ ∈ Metric.ball (0 : Plane) R := by
          rw [mem_ball_zero_iff]
          calc ‖w • e₁ + u • e₂‖
              ≤ ‖w‖ * ‖e₁‖ + ‖u‖ * ‖e₂‖ := (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
            _ ≤ ρ * 1 + ‖u‖ * 1 := by
                rw [he₁, he₂]
                gcongr
                exact mem_closedBall_zero_iff.mp hw
            _ = (K + 1) * ‖u‖ := by simp only [ρ]; ring
            _ ≤ (K + 1) * u₀ := by gcongr
            _ < R := by linarith
        have hFt_at : DifferentiableAt ℂ (F t) (w • e₁ + u • e₂) :=
          (hanal t ht_Ico _ hmem).differentiableAt
        have hlin : DifferentiableAt ℂ (fun w' : ℂ => w' • e₁ + u • e₂) w :=
          (differentiableAt_id.smul_const e₁).add (differentiableAt_const (u • e₂))
        exact (hFt_at.comp w hlin).differentiableWithinAt
      have hdom : ∀ w : ℂ, ‖w‖ = ρ → ‖ft_slice w - a₀ * w ^ m‖ < ‖a₀ * w ^ m‖ := by
        intro w hw
        have hmem_cb : w • e₁ + u • e₂ ∈ Metric.closedBall (0 : Plane) (R / 2) := by
          rw [mem_closedBall_zero_iff]
          calc ‖w • e₁ + u • e₂‖
              ≤ ‖w‖ * ‖e₁‖ + ‖u‖ * ‖e₂‖ := (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
            _ = (K + 1) * ‖u‖ := by rw [he₁, he₂, hw]; simp only [ρ]; ring
            _ ≤ (K + 1) * u₀ := by gcongr
            _ ≤ R / 2 := by linarith
        have hnorm_mon : ‖a₀ * w ^ m‖ = ‖a₀‖ * (K * ‖u‖) ^ m := by
          rw [norm_mul, norm_pow, hw]
        have hmon_ge : ‖a₀‖ * (K * r_min) ^ m ≤ ‖a₀ * w ^ m‖ := by
          rw [hnorm_mon]
          gcongr
          exact le_trans hr_min_le hu_ge
        have hmon_pos : 0 < ‖a₀ * w ^ m‖ := by
          rw [hnorm_mon]; positivity
        calc ‖ft_slice w - a₀ * w ^ m‖
            = ‖(F t (w • e₁ + u • e₂) - F 0 (w • e₁ + u • e₂)) +
                (F 0 (w • e₁ + u • e₂) - a₀ * w ^ m)‖ := by simp only [ft_slice]; ring_nf
          _ ≤ ‖F t (w • e₁ + u • e₂) - F 0 (w • e₁ + u • e₂)‖ +
              ‖F 0 (w • e₁ + u • e₂) - a₀ * w ^ m‖ := norm_add_le _ _
          _ ≤ η + (1 / 2) * ‖a₀ * w ^ m‖ :=
              add_le_add (hval_t _ hmem_cb) (hlead u w hu_pos hu_le_u0 hw)
          _ < (1 / 4) * ‖a₀‖ * (K * r_min) ^ m + (1 / 2) * ‖a₀ * w ^ m‖ := by linarith
          _ ≤ (1 / 4) * ‖a₀ * w ^ m‖ + (1 / 2) * ‖a₀ * w ^ m‖ := by linarith
          _ < ‖a₀ * w ^ m‖ := by linarith
      obtain ⟨w, hw_ball, hfw⟩ :=
        exists_zero_of_norm_sub_lt_monomial hρ_pos (by omega : 1 ≤ m) ha₀ hft_diff hdom
      have hw_lt : ‖w‖ < K * ‖u‖ := mem_ball_zero_iff.mp hw_ball
      let z : Plane := w • e₁ + u • e₂
      have hπ₁_z : π₁ z = w := by
        simp only [π₁, z, e₂, inner_add_right, inner_smul_right, inner_e1_self e₁ he₁,
          inner_e1_perp e₁, mul_one, mul_zero, add_zero]
      have hπ₂_z : π₂ z = u := by
        simp only [π₂, z, e₂, inner_add_right, inner_smul_right, inner_perp_e1 e₁,
          inner_perp_self e₁ he₁, mul_zero, mul_one, zero_add]
      have hz_ball : z ∈ Metric.ball (0 : Plane) R := by
        rw [mem_ball_zero_iff]
        calc ‖z‖ ≤ ‖w‖ * ‖e₁‖ + ‖u‖ * ‖e₂‖ := (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
          _ < K * ‖u‖ * 1 + ‖u‖ * 1 := by rw [he₁, he₂]; linarith
          _ = (K + 1) * ‖u‖ := by ring
          _ ≤ (K + 1) * u₀ := by gcongr
          _ < R := by linarith
      refine ⟨z, ⟨⟨hz_ball, hfw⟩, ?_, ?_, ?_⟩, ?_⟩
      · rwa [hπ₂_z]
      · rwa [hπ₂_z]
      · rwa [hπ₁_z, hπ₂_z]
      · simp [proj, hπ₂_z, hu_re, hu_im]
    have hmeas_S : ENNReal.ofReal ((1 / 4) * (r k) ^ 2) ≤ μH[2] (S k) := by
      have hvol : ENNReal.ofReal ((1 / 4) * (r k) ^ 2) =
          volume (Ioo (r k) ((3 / 2) * r k) ×ˢ Ioo (0 : ℝ) ((1 / 2) * r k)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1
        ring
      calc ENNReal.ofReal ((1 / 4) * (r k) ^ 2)
          = volume (Ioo (r k) ((3 / 2) * r k) ×ˢ Ioo (0 : ℝ) ((1 / 2) * r k)) := hvol
        _ = (μH[2] : Measure (ℝ × ℝ))
              (Ioo (r k) ((3 / 2) * r k) ×ˢ Ioo (0 : ℝ) ((1 / 2) * r k)) := by
            rw [hausdorffMeasure_prod_real]
        _ ≤ μH[2] (proj '' S k) := measure_mono hrect_sub
        _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * μH[2] (S k) :=
            hproj_lip.hausdorffMeasure_image_le (by norm_num) (S k)
        _ = μH[2] (S k) := by simp
    have hmul_cancel :
        (ENNReal.ofReal (4 * C₂ ^ 2 * (r k) ^ 2))⁻¹ * ENNReal.ofReal ((1 / 4) * (r k) ^ 2) =
          (ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4) := by
      have hr2_pos : 0 < (r k) ^ 2 := sq_pos_of_pos hrk_pos
      have hr2_ne0 : ENNReal.ofReal ((r k) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hr2_pos).ne'
      have hr2_top : ENNReal.ofReal ((r k) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h1 : ENNReal.ofReal (4 * C₂ ^ 2 * (r k) ^ 2) =
          ENNReal.ofReal (4 * C₂ ^ 2) * ENNReal.ofReal ((r k) ^ 2) :=
        ENNReal.ofReal_mul (by positivity)
      have h2 : ENNReal.ofReal ((1 / 4) * (r k) ^ 2) =
          ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((r k) ^ 2) :=
        ENNReal.ofReal_mul (by norm_num)
      rw [h1, h2, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      calc ((ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * (ENNReal.ofReal ((r k) ^ 2))⁻¹) *
              (ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((r k) ^ 2))
          = (ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4) *
              ((ENNReal.ofReal ((r k) ^ 2))⁻¹ * ENNReal.ofReal ((r k) ^ 2)) := by ring
        _ = (ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4) := by
            rw [ENNReal.inv_mul_cancel hr2_ne0 hr2_top, mul_one]
    calc (ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4)
        = (ENNReal.ofReal (4 * C₂ ^ 2 * (r k) ^ 2))⁻¹ * ENNReal.ofReal ((1 / 4) * (r k) ^ 2) :=
          hmul_cancel.symm
      _ ≤ (ENNReal.ofReal (4 * C₂ ^ 2 * (r k) ^ 2))⁻¹ * μH[2] (S k) := by gcongr
      _ = ∫⁻ _ in S k, (ENNReal.ofReal (4 * C₂ ^ 2 * (r k) ^ 2))⁻¹ ∂μH[2] := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in S k, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] :=
          setLIntegral_mono' (hS_meas k) hpt
  calc (N : ℝ≥0∞) * c₀
      = ENNReal.ofReal (Real.pi / 4) *
          ∑ _k ∈ Finset.range N, ((ENNReal.ofReal (4 * C₂ ^ 2))⁻¹ * ENNReal.ofReal (1 / 4)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [c₀]
        ring
    _ ≤ ENNReal.ofReal (Real.pi / 4) *
          ∑ k ∈ Finset.range N,
            ∫⁻ z in S k, (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
        gcongr with k hk
        exact hshell_bound k hk
    _ = ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ z in ⋃ k ∈ Finset.range N, S k,
            (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
        rw [lintegral_biUnion_finset hS_disj (fun k _ => hS_meas k)]
    _ ≤ ENNReal.ofReal (Real.pi / 4) *
          ∫⁻ z in {z ∈ Metric.ball (0 : Plane) R | F t z = 0},
            (ENNReal.ofReal (‖fderiv ℂ (F t) z‖ ^ 2))⁻¹ ∂μH[2] := by
        gcongr

private theorem main_proof :
    ∀ (R : ℝ), 0 < R → ∀ F : ℝ → Plane → ℂ,
      ContinuousOn (fun q : ℝ × Plane => F q.1 q.2)
        (Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R) →
      (∀ t ∈ Ico (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (Metric.ball (0 : Plane) R)) →
      F 0 0 = 0 → fderiv ℂ (F 0) 0 = 0 →
      (∀ z ∈ Metric.ball (0 : Plane) R, F 0 z = 0 → fderiv ℂ (F 0) z = 0 → z = 0) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : Plane) R,
        F t z = 0 → fderiv ℂ (F t) z ≠ 0) →
      Tendsto (fun t => OMA.S_mo_357696.gelFandLerayArea R (F t))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ⊤) := by
  intro R hR F hcont hanal hF0 hDF0 hiso _hreg
  let _ : MeasurableSpace Plane := borel Plane
  have _ : BorelSpace Plane := ⟨rfl⟩
  obtain ⟨c₀, hc₀_pos, hbound⟩ :=
    gelFandLerayArea_dyadic_lower_bound hR hcont hanal hF0 hDF0 hiso
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (M : ℝ≥0∞) < (N : ℝ≥0∞) * c₀ := by
    by_cases htop : c₀ = ⊤
    · refine ⟨1, ?_⟩
      rw [htop, Nat.cast_one, one_mul]
      exact ENNReal.coe_lt_top
    · lift c₀ to ℝ≥0 using htop
      have hc₀_pos' : (0 : ℝ≥0) < c₀ := ENNReal.coe_pos.mp hc₀_pos
      obtain ⟨N, hN⟩ := exists_nat_gt (M / c₀)
      refine ⟨N, ?_⟩
      have h1 : M < (N : ℝ≥0) * c₀ := (div_lt_iff₀ hc₀_pos').mp hN
      exact_mod_cast h1
  obtain ⟨δ, hδ_mem, hδ⟩ := hbound N
  have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) := Ioo_mem_nhdsGT hδ_mem.1
  filter_upwards [hmem] with t ht
  exact lt_of_lt_of_le hN (by
    simpa only [OMA.S_mo_357696.gelFandLerayArea] using hδ t ht)

end Mo357696

theorem OMA.solution : type_of% @OMA.S_mo_357696.main :=
  Mo357696.main_proof
