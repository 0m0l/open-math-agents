import OMAStatements.S_mo_476413
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Data.Nat.Choose.Cast

open scoped BigOperators Topology NNReal ENNReal
open Filter Set Metric Polynomial FormalMultilinearSeries

namespace OMA.S_mo_476413

private def halfPlane : Set ℂ := {s | 1 < s.re}

private lemma open_halfPlane : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma center_mem_halfPlane : (2 : ℂ) ∈ halfPlane := by
  norm_num [halfPlane]

private lemma abscissa_le_one {a : ℕ → ℂ} (ha : ∀ n ≥ 1, ‖a n‖ ≤ 1) :
    LSeries.abscissaOfAbsConv a ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n hn ↦ ha n (by omega)⟩

private lemma analytic_lSeries {a : ℕ → ℂ} (ha : ∀ n ≥ 1, ‖a n‖ ≤ 1) :
    AnalyticOnNhd ℂ (LSeries a) halfPlane := by
  intro s hs
  have h : (1 : EReal) < (s.re : EReal) := by
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
    exact hs
  exact LSeries_analyticOnNhd a s ((abscissa_le_one ha).trans_lt h)

private lemma deriv_eval_iterate (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k p.eval = (Polynomial.derivative^[k] p).eval := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have h : deriv p.eval = p.derivative.eval := funext fun _ ↦ p.deriv
    rw [h, ih]

private noncomputable def evalShift (p : Polynomial ℂ) (s : ℂ) : ℂ := p.eval (s - 2)

private lemma evalShift_analytic (p : Polynomial ℂ) (s : ℂ) :
    AnalyticAt ℂ (evalShift p) s := by
  have h : Differentiable ℂ (evalShift p) := by
    intro z
    exact (p.differentiableAt (x := z - 2)).comp z (by fun_prop :
      DifferentiableAt ℂ (fun w : ℂ ↦ w - 2) z)
  exact h.analyticAt s

private lemma deriv_evalShift (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (evalShift p) 2 = (k.factorial : ℂ) * p.coeff k := by
  have h := congrFun (iteratedDeriv_comp_sub_const k (fun z : ℂ ↦ p.eval z) (2 : ℂ)) (2 : ℂ)
  change iteratedDeriv k (evalShift p) 2 = _ at h
  rw [h, sub_self, deriv_eval_iterate]
  change (Polynomial.derivative^[k] p).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

private lemma taylor_product {a : ℕ → ℂ} (ha : ∀ n ≥ 1, ‖a n‖ ≤ 1)
    (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun s ↦ evalShift p s * LSeries a s) 2 / (k.factorial : ℂ) =
      weightedCoeff a p k := by
  have hs : LSeries.abscissaOfAbsConv a < (Complex.re (2 : ℂ) : EReal) :=
    (abscissa_le_one ha).trans_lt (by rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num)
  rw [iteratedDeriv_fun_mul (evalShift_analytic p 2).contDiffAt
    ((analytic_lSeries ha) _ center_mem_halfPlane).contDiffAt, Finset.sum_div, weightedCoeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa using Finset.mem_range.mp hj
  have nz (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [deriv_evalShift, LSeries_iteratedDeriv _ hs, moment, Nat.cast_choose ℂ hjk]
  field_simp [nz]

private lemma has_taylor_product {a : ℕ → ℂ} (ha : ∀ n ≥ 1, ‖a n‖ ≤ 1)
    (p : Polynomial ℂ) :
    HasFPowerSeriesAt (fun s ↦ evalShift p s * LSeries a s)
      (ofScalars ℂ (weightedCoeff a p)) 2 := by
  have h : AnalyticAt ℂ (fun s ↦ evalShift p s * LSeries a s) 2 :=
    (evalShift_analytic p _).mul (analytic_lSeries ha _ center_mem_halfPlane)
  simpa only [taylor_product ha p] using h.hasFPowerSeriesAt

private def disk (N : ℕ) : Set ℂ := ball 2 ((N : ℝ) + 1)

private lemma disk_center (N : ℕ) : (2 : ℂ) ∈ disk N :=
  mem_ball_self (by positivity)

private lemma disk_mono {M N : ℕ} (h : M ≤ N) : disk M ⊆ disk N :=
  ball_subset_ball (by gcongr)

private lemma disk_cover (s : ℂ) : ∃ N, s ∈ disk N := by
  refine ⟨⌈dist s (2 : ℂ)⌉₊, ?_⟩
  change dist s (2 : ℂ) < (⌈dist s (2 : ℂ)⌉₊ : ℝ) + 1
  exact (Nat.le_ceil _).trans_lt (lt_add_of_pos_right _ zero_lt_one)

private lemma powerSeries_of_summable {b : ℕ → ℂ} (N : ℕ)
    (hb : Summable (fun k ↦ ‖b k‖ * ((N : ℝ) + 1) ^ k)) :
    ∃ H : ℂ → ℂ, HasFPowerSeriesOnBall H (ofScalars ℂ b) 2
      (↑((N : ℝ≥0) + 1) : ℝ≥0∞) := by
  let r : ℝ≥0 := (N : ℝ≥0) + 1
  have hr : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr (by dsimp [r]; positivity)
  have hle : (r : ℝ≥0∞) ≤ (ofScalars ℂ b).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [r, ofScalars_norm] using hb
  refine ⟨fun s ↦ (ofScalars ℂ b).sum (s - 2), ?_⟩
  have hs := (((ofScalars ℂ b).hasFPowerSeriesOnBall (hr.trans_le hle)).mono hr hle).comp_sub (2 : ℂ)
  rw [zero_add] at hs
  exact hs

private lemma local_numerator {a : ℕ → ℂ} (ha : ∀ n ≥ 1, ‖a n‖ ≤ 1)
    (N : ℕ) (p : Polynomial ℂ)
    (hp : Summable (fun k ↦ ‖weightedCoeff a p k‖ * ((N : ℝ) + 1) ^ k)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (disk N) ∧
      H =ᶠ[𝓝 (2 : ℂ)] (fun s ↦ evalShift p s * LSeries a s) := by
  obtain ⟨H, hH⟩ := powerSeries_of_summable N hp
  have ht := has_taylor_product ha p
  refine ⟨H, ?_, ?_⟩
  · have he : eball (2 : ℂ) (↑((N : ℝ≥0) + 1) : ℝ≥0∞) = disk N := by
      rw [Metric.eball_coe]
      simp [disk]
    exact he ▸ hH.analyticOnNhd
  · filter_upwards [hH.hasFPowerSeriesAt.eventually_hasSum_sub, ht.eventually_hasSum_sub]
      with z h₁ h₂ using h₁.unique h₂

private lemma cancel_poles {F : ℂ → ℂ} (hF : Meromorphic F)
    (hcenter : AnalyticAt ℂ F 2) (R : ℝ≥0) :
    ∃ p : Polynomial ℂ, ∃ H : ℂ → ℂ, p.coeff 0 ≠ 0 ∧
      AnalyticOnNhd ℂ H (closedBall 2 R) ∧
      H =ᶠ[𝓝 (2 : ℂ)] (fun s ↦ evalShift p s * F s) := by
  classical
  let U := closedBall (2 : ℂ) (R : ℝ)
  have hc : (2 : ℂ) ∈ U := mem_closedBall_self R.coe_nonneg
  let d := (MeromorphicOn.divisor F U)⁻
  have hd : (Function.support (d : ℂ → ℤ)).Finite :=
    d.finiteSupport (isCompact_closedBall _ _)
  let p : Polynomial ℂ := ∏ u ∈ hd.toFinset, (X - C (u - 2)) ^ (d u).toNat
  have hq : evalShift p = ∏ᶠ u, (· - u) ^ d u := by
    rw [Function.FactorizedRational.finprod_eq_fun hd]
    ext1 s
    dsimp only [evalShift, p]
    rw [Polynomial.eval_prod, finprod_eq_prod_of_mulSupport_subset (s := hd.toFinset)]
    · apply Finset.prod_congr rfl
      intro u _
      rw [eval_pow, eval_sub, eval_X, eval_C, ← zpow_natCast,
        Int.toNat_of_nonneg (show 0 ≤ d u from negPart_nonneg _)]
      congr 1
      ring
    · intro u hu
      apply hd.mem_toFinset.mpr
      intro hzero
      exact hu (by simp [hzero])
  have hdc : d 2 = 0 := by
    have h := hcenter.meromorphicOrderAt_nonneg
    simpa [d, hF.meromorphicOn.divisor_apply hc] using h
  have hpc : p.coeff 0 ≠ 0 := by
    have h := Function.FactorizedRational.ne_zero hdc
    rw [← hq] at h
    simpa [evalShift, Polynomial.coeff_zero_eq_eval_zero] using h
  let G := fun s ↦ evalShift p s * F s
  have hG : Meromorphic G := fun s ↦ (evalShift_analytic p s).meromorphicAt.mul (hF s)
  let H := toMeromorphicNFOn G U
  have hH := meromorphicNFOn_toMeromorphicNFOn G U
  have hH_analytic : AnalyticOnNhd ℂ H U := by
    intro s hs
    apply (hH hs).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hG.meromorphicOn hs]
    change 0 ≤ meromorphicOrderAt (evalShift p * F) s
    rw [meromorphicOrderAt_mul (evalShift_analytic p s).meromorphicAt (hF s), hq,
      Function.FactorizedRational.meromorphicOrderAt_eq _ hd]
    cases ho : meromorphicOrderAt F s with
    | top => simp
    | coe m =>
      have hd' : d s = m⁻ := by simp [d, hF.meromorphicOn.divisor_apply hs, ho]
      rw [hd', ← WithTop.coe_add]
      have hneg : -m ≤ m⁻ := by rw [negPart_def]; exact le_sup_left
      exact_mod_cast (show 0 ≤ m⁻ + m from by omega)
  refine ⟨p, H, hpc, hH_analytic, ?_⟩
  have hGa : AnalyticAt ℂ G 2 := (evalShift_analytic p _).mul hcenter
  exact ((hH hc).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hGa.meromorphicNFAt).mp
    (hG.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE hc)

private lemma necessity {a : ℕ → ℂ} (ha : ∀ n ≥ 1, ‖a n‖ ≤ 1)
    {F : ℂ → ℂ} (hF : Meromorphic F) (hEq : ∀ s : ℂ, 1 < s.re → F s = LSeries a s)
    (N : ℕ) : ∃ p : Polynomial ℂ, p.coeff 0 ≠ 0 ∧
      Summable (fun k : ℕ ↦ ‖weightedCoeff a p k‖ * ((N : ℝ) + 1) ^ k) := by
  let R : ℝ≥0 := (N : ℝ≥0) + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hrel : F =ᶠ[𝓝 (2 : ℂ)] LSeries a := by
    filter_upwards [open_halfPlane.mem_nhds center_mem_halfPlane] with z hz
    exact hEq z hz
  have hcenter := ((analytic_lSeries ha) _ center_mem_halfPlane).congr hrel.symm
  obtain ⟨p, H, hp, hH, hLoc⟩ := cancel_poles hF hcenter R
  have hNear : H =ᶠ[𝓝 (2 : ℂ)] (fun s ↦ evalShift p s * LSeries a s) := by
    filter_upwards [hLoc, hrel] with z h₁ h₂ using h₁.trans (congrArg (evalShift p z * ·) h₂)
  have hSeries := hH.differentiableOn.hasFPowerSeriesOnBall hR
  have hTaylor := has_taylor_product ha p
  have hCoeff := hSeries.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hTaylor hNear
  have hlt : (↑((N : ℝ≥0) + 1) : ℝ≥0∞) < (R : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr (by dsimp [R]; norm_num)
  rw [hCoeff] at hSeries
  have hSum := (ofScalars ℂ (weightedCoeff a p)).summable_norm_mul_pow (hlt.trans_le hSeries.r_le)
  refine ⟨p, hp, ?_⟩
  simpa [ofScalars_norm] using hSum

private lemma evalShift_eventually_ne {p : Polynomial ℂ} (hp : p.coeff 0 ≠ 0) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, evalShift p s ≠ 0 := by
  have h : AnalyticOnNhd ℂ (evalShift p) univ := fun s _ ↦ evalShift_analytic p s
  rcases h.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h₀ | hn
  · exact (hp (by simpa [evalShift, Polynomial.coeff_zero_eq_eval_zero] using h₀ (mem_univ (2 : ℂ)))).elim
  · have hc : {s | evalShift p s ≠ 0} ∈ codiscreteWithin (univ : Set ℂ) := hn
    change {s | evalShift p s ≠ 0} ∈ 𝓝[≠] z
    simpa using mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hc z (mem_univ z)

private lemma sufficient {a : ℕ → ℂ} (ha : ∀ n ≥ 1, ‖a n‖ ≤ 1)
    (h : ∀ N : ℕ, ∃ p : Polynomial ℂ, p.coeff 0 ≠ 0 ∧
      Summable (fun k : ℕ ↦ ‖weightedCoeff a p k‖ * ((N : ℝ) + 1) ^ k)) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ s : ℂ, 1 < s.re → F s = LSeries a s := by
  classical
  choose p hp hSum using h
  choose H hH hNear using fun N ↦ local_numerator ha N (p N) (hSum N)
  let G (N : ℕ) (s : ℂ) := H N s / evalShift (p N) s
  have hG (N : ℕ) : MeromorphicOn (G N) (disk N) :=
    fun s hs ↦ (hH N s hs).meromorphicAt.div (evalShift_analytic (p N) s).meromorphicAt
  let f (N : ℕ) := toMeromorphicNFOn (G N) (disk N)
  have hf (N : ℕ) : MeromorphicNFOn (f N) (disk N) := meromorphicNFOn_toMeromorphicNFOn _ _
  have hCompat {M N : ℕ} (hMN : M ≤ N) : EqOn (f M) (f N) (disk M) := by
    have hSub := disk_mono hMN
    have hCross : EqOn
        (fun s ↦ H M s * evalShift (p N) s)
        (fun s ↦ H N s * evalShift (p M) s) (disk M) := by
      apply ((hH M).mul (fun s _ ↦ evalShift_analytic (p N) s)).eqOn_of_preconnected_of_eventuallyEq
        (((hH N).mono hSub).mul (fun s _ ↦ evalShift_analytic (p M) s))
        ((convex_ball (2 : ℂ) _).isPreconnected) (disk_center M)
      filter_upwards [hNear M, hNear N] with s hs ht
      simp only [hs, ht]
      ring
    intro z hz
    apply Filter.EventuallyEq.eq_of_nhds
    apply ((hf M hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hf N (hSub hz))).mp
    refine ((hG M).toMeromorphicNFOn_eq_self_on_nhdsNE hz).trans
      (?_ : G M =ᶠ[𝓝[≠] z] G N) |>.trans
      ((hG N).toMeromorphicNFOn_eq_self_on_nhdsNE (hSub hz)).symm
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),
      evalShift_eventually_ne (hp M) z, evalShift_eventually_ne (hp N) z] with s hs h₁ h₂
    exact (div_eq_div_iff h₁ h₂).2 (hCross hs)
  have hHalf (N : ℕ) : EqOn (f N) (LSeries a) (disk N ∩ halfPlane) := by
    have hCross : EqOn (H N) (fun s ↦ evalShift (p N) s * LSeries a s)
        (disk N ∩ halfPlane) := by
      apply ((hH N).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
        (AnalyticOnNhd.mul (fun s _ ↦ evalShift_analytic (p N) s)
          ((analytic_lSeries ha).mono inter_subset_right))
        ((convex_ball (2 : ℂ) _).inter (convex_halfSpace_re_gt 1)).isPreconnected
        ⟨disk_center N, center_mem_halfPlane⟩ (hNear N)
    intro z hz
    apply Filter.EventuallyEq.eq_of_nhds
    apply ((hf N hz.1).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (analytic_lSeries ha z hz.2).meromorphicNFAt).mp
    refine ((hG N).toMeromorphicNFOn_eq_self_on_nhdsNE hz.1).trans ?_
    have hop : IsOpen (disk N ∩ halfPlane) := isOpen_ball.inter open_halfPlane
    filter_upwards [nhdsWithin_le_nhds (hop.mem_nhds hz), evalShift_eventually_ne (hp N) z]
      with s hs hn
    exact (div_eq_iff hn).2 ((hCross hs).trans (mul_comm _ _))
  choose idx hidx using disk_cover
  let F (z : ℂ) := f (idx z) z
  have hDisk (N : ℕ) : EqOn F (f N) (disk N) := by
    intro z hz
    rcases le_total (idx z) N with hle | hle
    · exact hCompat hle (hidx z)
    · exact (hCompat hle hz).symm
  refine ⟨F, fun z ↦ ?_, fun z hz ↦ hHalf (idx z) ⟨hidx z, hz⟩⟩
  refine (MeromorphicAt.meromorphicAt_congr (f := F) (g := f (idx z)) ?_).mpr
    ((hf (idx z) (hidx z)).meromorphicAt)
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hidx z))] with s hs
  exact hDisk (idx z) hs

end OMA.S_mo_476413

open OMA.S_mo_476413 in
theorem OMA.solution : type_of% @OMA.S_mo_476413.main := by
  intro a ha
  constructor
  · rintro ⟨F, hF, hEq⟩ N
    exact necessity ha hF hEq N
  · exact sufficient ha
