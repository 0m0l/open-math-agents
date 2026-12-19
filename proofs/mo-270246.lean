import OMAStatements.S_mo_270246
import Mathlib

open OMA.S_mo_270246
open Set Filter
open scoped ContDiff Topology BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270246.main) := by
  intro h
  obtain ⟨N, r, hr, Φ, hpos, hderiv⟩ := h 0 (fun j => j 0) (contDiff_apply ℝ ℝ 0)
  let a : ℝ := r / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : -a < a := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha.le⟩
  have hxlt {x : ℝ} (hx : x ∈ Icc (-a) a) : |x| < r :=
    (abs_le.mpr hx).trans_lt (by dsimp [a]; linarith)
  let b : ContDiffBump (0 : ℝ) := ⟨a / 4, a / 2, by positivity, by linarith⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff

  -- Shrinking the amplitude keeps every constrained derivative inside the cylinder.
  let S (x : ℝ) := ∑ i ∈ Finset.range N, |iteratedDeriv i (b : ℝ → ℝ) x|
  have hS : Continuous S := by
    exact continuous_finsetSum _ fun i _ =>
      (hb.continuous_iteratedDeriv i (WithTop.coe_le_coe.mpr le_top)).abs
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hzero⟩ hS.continuousOn
  have hM : 0 < S m + 1 := by
    have : 0 ≤ S m := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let c : ℝ := r / (S m + 1)
  have hc : 0 < c := div_pos hr hM
  let u (x : ℝ) : ℝ := c * b x
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul hb
  have hu_inside {x : ℝ} (hx : x ∈ Icc (-a) a) : inside N r x (jet u x) := by
    refine ⟨hxlt hx, fun i hi => ?_⟩
    have hbound : |iteratedDeriv i (b : ℝ → ℝ) x| ≤ S m :=
      (Finset.single_le_sum (f := fun j => |iteratedDeriv j (b : ℝ → ℝ) x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)).trans (hm hx)
    have hlt : c * |iteratedDeriv i (b : ℝ → ℝ) x| < c * (S m + 1) := by
      gcongr
      linarith
    simpa [jet, u, abs_mul, abs_of_pos hc, c, div_mul_cancel₀ _ hM.ne'] using hlt
  have h0_inside {x : ℝ} (hx : x ∈ Icc (-a) a) :
      inside N r x (jet (fun _ => 0) x) :=
    ⟨hxlt hx, by simp [jet, hr]⟩

  -- The bump vanishes on a neighborhood of each endpoint, so its entire jet vanishes there.
  have hend {x : ℝ} (hx : |x| = a) : jet u x = jet (fun _ => 0) x := by
    have hopen : IsOpen {y : ℝ | a / 2 < |y|} := isOpen_lt continuous_const continuous_abs
    have hmem : x ∈ {y : ℝ | a / 2 < |y|} := by
      change a / 2 < |x|
      rw [hx]
      linarith
    have heq : u =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hby : b y = 0 := b.zero_of_le_dist (by
        change a / 2 ≤ dist y 0
        rw [Real.dist_eq, sub_zero]
        exact (show a / 2 < |y| from hy).le)
      simp [u, hby]
    funext i
    exact heq.iteratedDeriv_eq i

  have hlog {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) {x : ℝ}
      (hx : inside N r x (jet v x)) :
      HasDerivAt (fun t => Real.log (Φ t (jet v t))) (v x) x := by
    have hp := (hpos x (jet v x) hx).ne'
    simpa only [Fin.val_zero, jet, iteratedDeriv_zero, mul_div_cancel_right₀ _ hp] using
      (hderiv v hv x hx).log hp
  let F (t : ℝ) := Real.log (Φ t (jet u t)) - Real.log (Φ t (jet (fun _ => 0) t))
  have hF (x : ℝ) (hx : x ∈ uIcc (-a) a) : HasDerivAt F (u x) x := by
    rw [uIcc_of_le hab.le] at hx
    simpa only [F, Pi.sub_def, sub_zero] using
      (hlog hu (hu_inside hx)).sub (hlog contDiff_const (h0_inside hx))
  have hFa : F (-a) = 0 := by simp [F, hend ((abs_neg a).trans (abs_of_pos ha))]
  have hFb : F a = 0 := by simp [F, hend (abs_of_pos ha)]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hu.continuous.intervalIntegrable (-a) a)
  have hpositive : 0 < ∫ x in -a..a, u x := by
    refine intervalIntegral.integral_pos hab hu.continuous.continuousOn
      (fun x _ => mul_nonneg hc.le b.nonneg) ⟨0, hzero, mul_pos hc ?_⟩
    exact b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)
  rw [hint, hFa, hFb, sub_zero] at hpositive
  exact (lt_irrefl 0) hpositive
