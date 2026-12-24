import OMAStatements.S_arxiv_2605_10506
import Mathlib

/-!
Proof of Lemma `lemm:sobolev-ie` from arxiv:2605.10506.

All four anisotropic Sobolev inequalities are proved with exact constant `1` from the 1D
interpolation bound `φ(a)² ≤ ∫ |φ(t)| |φ'(t)| dt` for `φ ∈ C_c¹(ℝ)` (obtained by adding the FTC
identities on `(-R, a)` and `(a, R)`), together with Fubini's theorem, Cauchy-Schwarz (via
quadratic discriminant), weighted AM-GM (for Hölder's inequality), and coordinate-swap symmetry.
-/

open MeasureTheory Set

section Helpers

private noncomputable abbrev pd := OMA.S_arxiv_2605_10506.pderiv
private noncomputable abbrev l2 := OMA.S_arxiv_2605_10506.l2Norm
private abbrev e3 := OMA.S_arxiv_2605_10506.basis3

private lemma contDiff_pd {n : WithTop ℕ∞} {i : Fin 3} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (pd i F) :=
  (hF.fderiv_right le_rfl).clm_apply contDiff_const

private lemma hcs_pd {i : Fin 3} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : HasCompactSupport F) : HasCompactSupport (pd i F) :=
  (hF.fderiv ℝ).mono fun p hp h0 =>
    hp (by change fderiv ℝ F p (e3 i) = 0; simp [h0])

private lemma cd2_pd {i : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 2 (pd i F) := contDiff_pd (n := 2) hF

private lemma cd1_pd {i : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (pd i F) := contDiff_pd (n := 1) hF

private lemma cont_pd {i : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (pd i F) := (contDiff_pd (n := 0) hF).continuous

private lemma cont_pd2 {i j : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (pd i (pd j F)) := cont_pd (cd1_pd hF)

private lemma cont_pd3 {i j k : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    Continuous (pd i (pd j (pd k F))) := cont_pd2 (cd2_pd hF)

private lemma hcs_pd2 {i j : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport (pd i (pd j F)) := hcs_pd (hcs_pd hF)

private lemma hcs_pd3 {i j k : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport (pd i (pd j (pd k F))) := hcs_pd (hcs_pd2 hF)

private lemma int_sq_of_cs {α : Type*} [TopologicalSpace α] [T2Space α] [MeasureSpace α]
    [OpensMeasurableSpace α] [IsLocallyFiniteMeasure (volume : Measure α)]
    {F : α → ℝ} (hc : Continuous F) (hs : HasCompactSupport F) :
    Integrable (fun x => F x ^ 2) :=
  (hc.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hs.isCompact fun _ hx =>
      subset_tsupport F fun h0 => hx (by simp [h0]))

private lemma int_abs_mul_of_cs {α : Type*} [TopologicalSpace α] [T2Space α] [MeasureSpace α]
    [OpensMeasurableSpace α] [IsLocallyFiniteMeasure (volume : Measure α)]
    {F G : α → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) (hGc : Continuous G) :
    Integrable (fun x => |F x| * |G x|) :=
  (hFc.abs.mul hGc.abs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hFs.isCompact fun _ hx =>
      subset_tsupport F fun h0 => hx (by simp [h0]))

private lemma pd_comm {i j : Fin 3} {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    pd i (pd j F) = pd j (pd i F) := by
  ext p
  have hsym := (hF.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num) p
  have hL : pd i (pd j F) p = fderiv ℝ (fderiv ℝ F) p (e3 i) (e3 j) := by
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (e3 j) p)).fderiv
    change fderiv ℝ (fun q => fderiv ℝ F q (e3 j)) p (e3 i) = _
    rw [this]; simp
  have hR : pd j (pd i F) p = fderiv ℝ (fderiv ℝ F) p (e3 j) (e3 i) := by
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (e3 i) p)).fderiv
    change fderiv ℝ (fun q => fderiv ℝ F q (e3 i)) p (e3 j) = _
    rw [this]; simp
  rw [hL, hR]
  exact hsym.eq _ _

private lemma hasDerivAt_d0 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y z : ℝ) :
    HasDerivAt (fun t => F (t, y, z)) (pd 0 F (x, y, z)) x := by
  have hd := (hF.differentiable (by norm_num) (x, y, z)).hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ => (t, y, z)) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x z))
  exact hd.comp_hasDerivAt x hp

private lemma hasDerivAt_d1 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y z : ℝ) :
    HasDerivAt (fun t => F (x, t, z)) (pd 1 F (x, y, z)) y := by
  have hd := (hF.differentiable (by norm_num) (x, y, z)).hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ => (x, t, z)) (0, 1, 0) y :=
    (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
  exact hd.comp_hasDerivAt y hp

private lemma hasDerivAt_d2 {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y z : ℝ) :
    HasDerivAt (fun t => F (x, y, t)) (pd 2 F (x, y, z)) z := by
  have hd := (hF.differentiable (by norm_num) (x, y, z)).hasFDerivAt
  have hp : HasDerivAt (fun t : ℝ => (x, y, t)) (0, 0, 1) z :=
    (hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
  exact hd.comp_hasDerivAt z hp

/-- 1D interpolation bound: `φ(a)² ≤ ∫ |φ(t)| |φ'(t)| dt` for `φ ∈ C_c¹(ℝ)`. -/
private lemma sq_le_int_abs_mul_deriv {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt φ (φ' t) t) (hcont' : Continuous φ')
    (hsupp : HasCompactSupport φ) (a : ℝ) :
    φ a ^ 2 ≤ ∫ t : ℝ, |φ t| * |φ' t| := by
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ |a| + 1
  have hR_pos : 0 < R := by linarith [abs_nonneg a, le_max_right R₀ |a|]
  have hnegR : φ (-R) = 0 := by
    by_contra hne
    have hmem : -R ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos] at hmem
    linarith [le_max_left R₀ |a|]
  have hposR : φ R = 0 := by
    by_contra hne
    have hmem : R ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hR_pos] at hmem
    linarith [le_max_left R₀ |a|]
  have ha_le : a ≤ R := by linarith [le_abs_self a, le_max_right R₀ |a|]
  have hnegR_le : -R ≤ a := by linarith [neg_abs_le a, le_max_right R₀ |a|]
  have hsq_deriv : ∀ t, HasDerivAt (fun s => φ s ^ 2) (2 * φ t * φ' t) t := fun t =>
    ((hderiv t).mul (hderiv t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)
      |>.congr_deriv (by ring)
  have hcp : Continuous (fun t => 2 * φ t * φ' t) := (continuous_const.mul hcont).mul hcont'
  have hca : Continuous (fun t => |φ t| * |φ' t|) := hcont.abs.mul hcont'.abs
  have hint_a : Integrable (fun t => |φ t| * |φ' t|) := int_abs_mul_of_cs (α := ℝ) hcont hsupp hcont'
  have hleft : φ a ^ 2 = ∫ t in (-R)..a, 2 * φ t * φ' t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
      (hcp.intervalIntegrable (-R) a)
    rw [hnegR] at this; linarith
  have hright : φ a ^ 2 = -∫ t in a..R, 2 * φ t * φ' t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
      (hcp.intervalIntegrable a R)
    rw [hposR] at this; linarith
  have hbleft : φ a ^ 2 ≤ ∫ t in (-R)..a, 2 * (|φ t| * |φ' t|) := by
    calc φ a ^ 2 = ∫ t in (-R)..a, 2 * φ t * φ' t := hleft
      _ ≤ ∫ t in (-R)..a, 2 * (|φ t| * |φ' t|) :=
          intervalIntegral.integral_mono_on hnegR_le (hcp.intervalIntegrable _ _)
            ((continuous_const.mul hca).intervalIntegrable _ _) fun t _ => by
              simpa [abs_mul, mul_assoc] using le_abs_self (2 * φ t * φ' t)
  have hbright : φ a ^ 2 ≤ ∫ t in a..R, 2 * (|φ t| * |φ' t|) := by
    calc φ a ^ 2 = ∫ t in a..R, -(2 * φ t * φ' t) := by rw [intervalIntegral.integral_neg, hright]
      _ ≤ ∫ t in a..R, 2 * (|φ t| * |φ' t|) :=
          intervalIntegral.integral_mono_on ha_le (hcp.neg.intervalIntegrable _ _)
            ((continuous_const.mul hca).intervalIntegrable _ _) fun t _ => by
              simpa [abs_mul, mul_assoc] using neg_le_abs (2 * φ t * φ' t)
  have h2ca : Continuous (fun t => 2 * (|φ t| * |φ' t|)) := continuous_const.mul hca
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h2ca.intervalIntegrable (-R) a)
    (h2ca.intervalIntegrable a R)
  simp only [intervalIntegral.integral_const_mul] at hsplit hbleft hbright
  have hle_full : ∫ t in (-R)..R, |φ t| * |φ' t| ≤ ∫ t : ℝ, |φ t| * |φ' t| := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint_a (Filter.Eventually.of_forall fun _ => by positivity)
  linarith

/-- Elementary Cauchy-Schwarz inequality via quadratic discriminant. -/
private lemma int_abs_mul_le_cs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : Integrable (fun x => u x ^ 2) μ) (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => |u x| * |v x|) μ) :
    ∫ x, |u x| * |v x| ∂μ ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, |u x| * |v x| ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => by positivity
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * |u x| - |v x|) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * |u x| - |v x|) ^ 2) =
        fun x => (t ^ 2 * u x ^ 2 - 2 * t * (|u x| * |v x|)) + v x ^ 2 := by
      ext x
      have := sq_abs (u x)
      have := sq_abs (v x)
      nlinarith
    have h1 := integral_add (f := fun x => t ^ 2 * u x ^ 2 - 2 * t * (|u x| * |v x|))
      (g := fun x => v x ^ 2) ((hu.const_mul _).sub (huv.const_mul _)) hv
    have h2 := integral_sub (f := fun x => t ^ 2 * u x ^ 2)
      (g := fun x => 2 * t * (|u x| * |v x|)) (hu.const_mul _) (huv.const_mul _)
    rw [hexp, h1, h2, integral_const_mul, integral_const_mul] at h0
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hgt
      have hBpos : 0 < B := by rw [hA0, zero_mul] at hgt; nlinarith
      have := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at this
      have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp; ring
      rw [hsimp] at this
      have : B ^ 2 / A ≤ C := by linarith
      rwa [div_le_iff₀ hApos, mul_comm] at this
  calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

private lemma int_sqrt_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (huv : Integrable (fun x => Real.sqrt (u x) * Real.sqrt (v x)) μ) :
    ∫ x, Real.sqrt (u x) * Real.sqrt (v x) ∂μ ≤
      Real.sqrt (∫ x, u x ∂μ) * Real.sqrt (∫ x, v x ∂μ) := by
  have := int_abs_mul_le_cs (u := fun x => Real.sqrt (u x)) (v := fun x => Real.sqrt (v x))
    (by simpa [Real.sq_sqrt (hu_nn _)] using hu)
    (by simpa [Real.sq_sqrt (hv_nn _)] using hv)
    (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using huv)
  simpa [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hu_nn _), Real.sq_sqrt (hv_nn _)]
    using this

private lemma int_sqrt_mul_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun x => Real.sqrt (u x) * Real.sqrt (v x)) μ := by
  refine (hu.add hv).mono'
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hv.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  have := sq_nonneg (Real.sqrt (u x) - Real.sqrt (v x))
  nlinarith [Real.sq_sqrt (hu_nn x), Real.sq_sqrt (hv_nn x)]

/-- Elementary Hölder inequality via weighted AM-GM. -/
private lemma int_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu : Integrable u μ) (hv : Integrable v μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Integrable (fun x => u x ^ θ * v x ^ (1 - θ)) μ ∧
      ∫ x, u x ^ θ * v x ^ (1 - θ) ∂μ ≤ (∫ x, u x ∂μ) ^ θ * (∫ x, v x ∂μ) ^ (1 - θ) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hpt : ∀ x, u x ^ θ * v x ^ (1 - θ) ≤ θ * u x + (1 - θ) * v x := fun x =>
    Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ (hu_nn x) (hv_nn x) (by ring)
  have hmeas : AEStronglyMeasurable (fun x => u x ^ θ * v x ^ (1 - θ)) μ :=
    (((continuous_id.rpow_const fun _ => Or.inr hθ0).comp_aestronglyMeasurable
        hu.aestronglyMeasurable).mul
      ((continuous_id.rpow_const fun _ => Or.inr h1θ).comp_aestronglyMeasurable
        hv.aestronglyMeasurable))
  have hint : Integrable (fun x => u x ^ θ * v x ^ (1 - θ)) μ :=
    ((hu.const_mul θ).add (hv.const_mul (1 - θ))).mono' hmeas
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hu_nn x) θ)
          (Real.rpow_nonneg (hv_nn x) (1 - θ)))]
        exact hpt x)
  refine ⟨hint, ?_⟩
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · simp
  have h1θ_pos : 0 < 1 - θ := by linarith
  set Iu := ∫ x, u x ∂μ
  set Iv := ∫ x, v x ∂μ
  have hIu_nn : 0 ≤ Iu := integral_nonneg hu_nn
  have hIv_nn : 0 ≤ Iv := integral_nonneg hv_nn
  by_cases hIu0 : Iu = 0
  · have hu_ae : u =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hu_nn hu).mp hIu0
    have hprod_ae : (fun x => u x ^ θ * v x ^ (1 - θ)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hu_ae] with x hx
      simp [hx, Real.zero_rpow hθ_pos.ne']
    rw [integral_congr_ae hprod_ae, integral_zero, hIu0, Real.zero_rpow hθ_pos.ne', zero_mul]
  by_cases hIv0 : Iv = 0
  · have hv_ae : v =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hv_nn hv).mp hIv0
    have hprod_ae : (fun x => u x ^ θ * v x ^ (1 - θ)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hv_ae] with x hx
      simp [hx, Real.zero_rpow h1θ_pos.ne']
    rw [integral_congr_ae hprod_ae, integral_zero, hIv0, Real.zero_rpow h1θ_pos.ne', mul_zero]
  have hIu_pos : 0 < Iu := lt_of_le_of_ne hIu_nn (Ne.symm hIu0)
  have hIv_pos : 0 < Iv := lt_of_le_of_ne hIv_nn (Ne.symm hIv0)
  have hnorm : ∫ x, (u x / Iu) ^ θ * (v x / Iv) ^ (1 - θ) ∂μ ≤ 1 := by
    have hle := integral_mono
      (by
        have heq : (fun x => (u x / Iu) ^ θ * (v x / Iv) ^ (1 - θ)) =
            fun x => (Iu ^ θ * Iv ^ (1 - θ))⁻¹ * (u x ^ θ * v x ^ (1 - θ)) := by
          ext x
          rw [Real.div_rpow (hu_nn x) hIu_nn, Real.div_rpow (hv_nn x) hIv_nn]
          ring
        rw [heq]; exact hint.const_mul _)
      (((hu.div_const Iu).const_mul θ).add ((hv.div_const Iv).const_mul (1 - θ)))
      fun x => Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ
        (div_nonneg (hu_nn x) hIu_nn) (div_nonneg (hv_nn x) hIv_nn) (by ring)
    have hrhs : ∫ x, (θ * (u x / Iu) + (1 - θ) * (v x / Iv)) ∂μ = 1 := by
      rw [integral_add (f := fun x => θ * (u x / Iu)) (g := fun x => (1 - θ) * (v x / Iv))
            ((hu.div_const Iu).const_mul θ) ((hv.div_const Iv).const_mul (1 - θ)),
        integral_const_mul, integral_const_mul, integral_div, integral_div,
        div_self hIu_pos.ne', div_self hIv_pos.ne']
      ring
    dsimp only [Pi.add_apply] at hle
    linarith
  have heq : ∫ x, (u x / Iu) ^ θ * (v x / Iv) ^ (1 - θ) ∂μ =
      (∫ x, u x ^ θ * v x ^ (1 - θ) ∂μ) / (Iu ^ θ * Iv ^ (1 - θ)) := by
    have hfun : (fun x => (u x / Iu) ^ θ * (v x / Iv) ^ (1 - θ)) =
        fun x => (u x ^ θ * v x ^ (1 - θ)) / (Iu ^ θ * Iv ^ (1 - θ)) := by
      ext x
      rw [Real.div_rpow (hu_nn x) hIu_nn, Real.div_rpow (hv_nn x) hIv_nn]
      ring
    rw [hfun, integral_div]
  rw [heq, div_le_one (by positivity)] at hnorm
  exact hnorm

private lemma l2_nn (F : ℝ × ℝ × ℝ → ℝ) : 0 ≤ l2 F := Real.sqrt_nonneg _

private lemma l2_sq (F : ℝ × ℝ × ℝ → ℝ) : l2 F ^ 2 = ∫ p : ℝ × ℝ × ℝ, F p ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private lemma int_abs_mul_le_l2 {F G : ℝ × ℝ × ℝ → ℝ}
    (hFc : Continuous F) (hFs : HasCompactSupport F)
    (hGc : Continuous G) (hGs : HasCompactSupport G) :
    ∫ p : ℝ × ℝ × ℝ, |F p| * |G p| ≤ l2 F * l2 G :=
  int_abs_mul_le_cs (int_sq_of_cs hFc hFs) (int_sq_of_cs hGc hGs) (int_abs_mul_of_cs hFc hFs hGc)

private lemma hcs_slice_z {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) (z : ℝ) :
    HasCompactSupport (fun q : ℝ × ℝ => F (q.1, q.2, z)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hF.isCompact.image continuous_fst).prod (hF.isCompact.image continuous_snd.fst))
    fun q hq => ⟨⟨(q.1, q.2, z), subset_tsupport F hq, rfl⟩,
                 ⟨(q.1, q.2, z), subset_tsupport F hq, rfl⟩⟩

private lemma hcs_slice_x {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) (x : ℝ) :
    HasCompactSupport (fun q : ℝ × ℝ => F (x, q.1, q.2)) :=
  HasCompactSupport.of_support_subset_isCompact
    (hF.isCompact.image continuous_snd)
    fun q hq => ⟨(x, q.1, q.2), subset_tsupport F hq, rfl⟩

private lemma hcs_slice_y {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) (y : ℝ) :
    HasCompactSupport (fun q : ℝ × ℝ => F (q.1, y, q.2)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hF.isCompact.image continuous_fst).prod (hF.isCompact.image continuous_snd.snd))
    fun q hq => ⟨⟨(q.1, y, q.2), subset_tsupport F hq, rfl⟩,
                 ⟨(q.1, y, q.2), subset_tsupport F hq, rfl⟩⟩

private lemma hcs_line_0 {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) (y z : ℝ) :
    HasCompactSupport (fun t : ℝ => F (t, y, z)) :=
  HasCompactSupport.of_support_subset_isCompact
    (hF.isCompact.image continuous_fst)
    fun t ht => ⟨(t, y, z), subset_tsupport F ht, rfl⟩

private lemma hcs_line_1 {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) (x z : ℝ) :
    HasCompactSupport (fun t : ℝ => F (x, t, z)) :=
  HasCompactSupport.of_support_subset_isCompact
    (hF.isCompact.image continuous_snd.fst)
    fun t ht => ⟨(x, t, z), subset_tsupport F ht, rfl⟩

private lemma hcs_line_2 {F : ℝ × ℝ × ℝ → ℝ} (hF : HasCompactSupport F) (x y : ℝ) :
    HasCompactSupport (fun t : ℝ => F (x, y, t)) :=
  HasCompactSupport.of_support_subset_isCompact
    (hF.isCompact.image continuous_snd.snd)
    fun t ht => ⟨(x, y, t), subset_tsupport F ht, rfl⟩

private lemma reassoc_mp : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
    volume volume := MeasureTheory.measurePreserving_prodAssoc volume volume volume

private lemma int_prod_vol {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    {F : α × β → ℝ} (hF : Integrable F) :
    ∫ p : α × β, F p = ∫ a : α, ∫ b : β, F (a, b) :=
  integral_prod F hF

private lemma int_prod_symm_vol {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    {F : α × β → ℝ} (hF : Integrable F) :
    ∫ p : α × β, F p = ∫ b : β, ∫ a : α, F (a, b) :=
  integral_prod_symm F hF

private lemma int_reassoc {F : ℝ × ℝ × ℝ → ℝ} (hF : Integrable F) :
    ∫ p : ℝ × ℝ × ℝ, F p = ∫ z : ℝ, ∫ q : ℝ × ℝ, F (q.1, q.2, z) := by
  have h1 : ∫ x : (ℝ × ℝ) × ℝ, F (MeasurableEquiv.prodAssoc x) = ∫ p : ℝ × ℝ × ℝ, F p :=
    reassoc_mp.integral_comp' F
  exact h1.symm.trans (int_prod_symm_vol (F := fun x : (ℝ × ℝ) × ℝ => F (x.1.1, x.1.2, x.2))
    (reassoc_mp.integrable_comp_of_integrable hF))

private lemma int_reassoc_xy {F : ℝ × ℝ × ℝ → ℝ} (hF : Integrable F) :
    ∫ p : ℝ × ℝ × ℝ, F p = ∫ q : ℝ × ℝ, ∫ z : ℝ, F (q.1, q.2, z) := by
  have h1 : ∫ x : (ℝ × ℝ) × ℝ, F (MeasurableEquiv.prodAssoc x) = ∫ p : ℝ × ℝ × ℝ, F p :=
    reassoc_mp.integral_comp' F
  exact h1.symm.trans (int_prod_vol (F := fun x : (ℝ × ℝ) × ℝ => F (x.1.1, x.1.2, x.2))
    (reassoc_mp.integrable_comp_of_integrable hF))

private lemma int_z_prod {F : ℝ × ℝ × ℝ → ℝ} (hF : Integrable F) :
    Integrable (fun z : ℝ => ∫ q : ℝ × ℝ, F (q.1, q.2, z)) :=
  (reassoc_mp.integrable_comp_of_integrable hF).integral_prod_right

private lemma int_xy_prod {F : ℝ × ℝ × ℝ → ℝ} (hF : Integrable F) :
    Integrable (fun q : ℝ × ℝ => ∫ z : ℝ, F (q.1, q.2, z)) :=
  (reassoc_mp.integrable_comp_of_integrable hF).integral_prod_left

private lemma slice2d_sq_le {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hs : HasCompactSupport F)
    (x y z : ℝ) :
    F (x, y, z) ^ 2 ≤
      Real.sqrt (∫ q : ℝ × ℝ, |F (q.1, q.2, z)| * |pd 1 F (q.1, q.2, z)|) *
        Real.sqrt (∫ q : ℝ × ℝ, |pd 0 F (q.1, q.2, z)| * |pd 0 (pd 1 F) (q.1, q.2, z)|) := by
  have hf1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have h1 := sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d0 hf1 t y z)
    ((cont_pd (i := 0) hf1).comp (continuous_id.prodMk continuous_const)) (hcs_line_0 hs y z) x
  have hstep : ∀ a : ℝ, |F (a, y, z)| * |pd 0 F (a, y, z)| ≤
      Real.sqrt (∫ b : ℝ, |F (a, b, z)| * |pd 1 F (a, b, z)|) *
        Real.sqrt (∫ b : ℝ, |pd 0 F (a, b, z)| * |pd 0 (pd 1 F) (a, b, z)|) := by
    intro a
    have ha := sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d1 hf1 a t z)
      ((cont_pd (i := 1) hf1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (hcs_line_1 hs a z) y
    have hcomm : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pd_comm hF
    have hb := sq_le_int_abs_mul_deriv
      (fun t => by have := hasDerivAt_d1 (cd1_pd (i := 0) hF) a t z; rwa [hcomm] at this)
      ((cont_pd2 (i := 0) (j := 1) hF).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (hcs_line_1 (hcs_pd (i := 0) hs) a z) y
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ha
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb
  have hc0 : Continuous (fun q : ℝ × ℝ => F (q.1, q.2, z)) :=
    hF.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hc1 : Continuous (fun q : ℝ × ℝ => pd 1 F (q.1, q.2, z)) :=
    (cont_pd (i := 1) hf1).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hc2 : Continuous (fun q : ℝ × ℝ => pd 0 F (q.1, q.2, z)) :=
    (cont_pd (i := 0) hf1).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hc12 : Continuous (fun q : ℝ × ℝ => pd 0 (pd 1 F) (q.1, q.2, z)) :=
    (cont_pd2 (i := 0) (j := 1) hF).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hint_01 := int_abs_mul_of_cs hc0 (hcs_slice_z hs z) hc1
  have hint_02 := int_abs_mul_of_cs hc2 (hcs_slice_z (hcs_pd (i := 0) hs) z) hc12
  have hu := hint_01.integral_prod_left
  have hv := hint_02.integral_prod_left
  have hsqrt := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => integral_nonneg fun _ => by positivity) hu hv
  have hprod : Integrable (fun a : ℝ => |F (a, y, z)| * |pd 0 F (a, y, z)|) :=
    int_abs_mul_of_cs
      (F := fun a : ℝ => F (a, y, z)) (G := fun a : ℝ => pd 0 F (a, y, z))
      (hF.continuous.comp (continuous_id.prodMk continuous_const))
      (hcs_line_0 hs y z)
      ((cont_pd (i := 0) hf1).comp (continuous_id.prodMk continuous_const))
  calc F (x, y, z) ^ 2
      ≤ ∫ a : ℝ, |F (a, y, z)| * |pd 0 F (a, y, z)| := h1
    _ ≤ ∫ a : ℝ, Real.sqrt (∫ b : ℝ, |F (a, b, z)| * |pd 1 F (a, b, z)|) *
          Real.sqrt (∫ b : ℝ, |pd 0 F (a, b, z)| * |pd 0 (pd 1 F) (a, b, z)|) :=
        integral_mono hprod hsqrt hstep
    _ ≤ Real.sqrt (∫ a : ℝ, ∫ b : ℝ, |F (a, b, z)| * |pd 1 F (a, b, z)|) *
          Real.sqrt (∫ a : ℝ, ∫ b : ℝ, |pd 0 F (a, b, z)| * |pd 0 (pd 1 F) (a, b, z)|) :=
        int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
          (fun _ => integral_nonneg fun _ => by positivity) hu hv hsqrt
    _ = Real.sqrt (∫ q : ℝ × ℝ, |F (q.1, q.2, z)| * |pd 1 F (q.1, q.2, z)|) *
          Real.sqrt (∫ q : ℝ × ℝ, |pd 0 F (q.1, q.2, z)| * |pd 0 (pd 1 F) (q.1, q.2, z)|) := by
        rw [← int_prod_vol (F := fun q : ℝ × ℝ => |F (q.1, q.2, z)| * |pd 1 F (q.1, q.2, z)|) hint_01,
            ← int_prod_vol (F := fun q : ℝ × ℝ => |pd 0 F (q.1, q.2, z)| * |pd 0 (pd 1 F) (q.1, q.2, z)|) hint_02]

private lemma part1_proof (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f) (hs : HasCompactSupport f)
    (p : ℝ × ℝ × ℝ) :
    |f p| ≤
      l2 f ^ (1 / 8 : ℝ) *
      l2 (pd 0 f) ^ (1 / 8 : ℝ) *
      l2 (pd 1 f) ^ (1 / 8 : ℝ) *
      l2 (pd 0 (pd 1 f)) ^ (1 / 8 : ℝ) *
      l2 (pd 2 f) ^ (1 / 8 : ℝ) *
      l2 (pd 0 (pd 2 f)) ^ (1 / 8 : ℝ) *
      l2 (pd 1 (pd 2 f)) ^ (1 / 8 : ℝ) *
      l2 (pd 0 (pd 1 (pd 2 f))) ^ (1 / 8 : ℝ) := by
  rcases p with ⟨x, y, z⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have h1z := sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d2 hf1 x y t)
    ((cont_pd (i := 2) hf1).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (hcs_line_2 hs x y) z
  let A (t : ℝ) : ℝ := ∫ q : ℝ × ℝ, |f (q.1, q.2, t)| * |pd 1 f (q.1, q.2, t)|
  let B (t : ℝ) : ℝ := ∫ q : ℝ × ℝ, |pd 0 f (q.1, q.2, t)| * |pd 0 (pd 1 f) (q.1, q.2, t)|
  let C (t : ℝ) : ℝ := ∫ q : ℝ × ℝ, |pd 2 f (q.1, q.2, t)| * |pd 1 (pd 2 f) (q.1, q.2, t)|
  let D (t : ℝ) : ℝ := ∫ q : ℝ × ℝ, |pd 0 (pd 2 f) (q.1, q.2, t)| * |pd 0 (pd 1 (pd 2 f)) (q.1, q.2, t)|
  have hiA := int_abs_mul_of_cs hf.continuous hs (cont_pd (i := 1) hf1)
  have hiB := int_abs_mul_of_cs (cont_pd (i := 0) hf1) (hcs_pd hs) (cont_pd2 (i := 0) (j := 1) hf2)
  have hiC := int_abs_mul_of_cs (cont_pd (i := 2) hf1) (hcs_pd hs) (cont_pd2 (i := 1) (j := 2) hf2)
  have hiD := int_abs_mul_of_cs (cont_pd2 (i := 0) (j := 2) hf2) (hcs_pd2 hs)
    (cont_pd3 (i := 0) (j := 1) (k := 2) hf)
  have hAi : Integrable A := int_z_prod hiA
  have hBi : Integrable B := int_z_prod hiB
  have hCi : Integrable C := int_z_prod hiC
  have hDi : Integrable D := int_z_prod hiD
  have hAB_i := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => integral_nonneg fun _ => by positivity) hAi hBi
  have hCD_i := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => integral_nonneg fun _ => by positivity) hCi hDi
  have hABCD_i := int_sqrt_mul_int (fun _ => by positivity) (fun _ => by positivity) hAB_i hCD_i
  have hpt : ∀ t : ℝ, |f (x, y, t)| * |pd 2 f (x, y, t)| ≤
      Real.sqrt (Real.sqrt (A t) * Real.sqrt (B t)) *
        Real.sqrt (Real.sqrt (C t) * Real.sqrt (D t)) := fun t => by
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (slice2d_sq_le hf2 hs x y t)
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (slice2d_sq_le (cd2_pd (i := 2) hf) (hcs_pd (i := 2) hs) x y t)
  have hline_i : Integrable (fun t : ℝ => |f (x, y, t)| * |pd 2 f (x, y, t)|) :=
    int_abs_mul_of_cs
      (F := fun t : ℝ => f (x, y, t)) (G := fun t : ℝ => pd 2 f (x, y, t))
      (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (hcs_line_2 hs x y)
      ((cont_pd (i := 2) hf1).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hsq : f (x, y, z) ^ 2 ≤
      Real.sqrt (Real.sqrt (∫ t, A t) * Real.sqrt (∫ t, B t)) *
        Real.sqrt (Real.sqrt (∫ t, C t) * Real.sqrt (∫ t, D t)) :=
    calc f (x, y, z) ^ 2
        ≤ ∫ t, |f (x, y, t)| * |pd 2 f (x, y, t)| := h1z
      _ ≤ ∫ t, Real.sqrt (Real.sqrt (A t) * Real.sqrt (B t)) *
            Real.sqrt (Real.sqrt (C t) * Real.sqrt (D t)) := integral_mono hline_i hABCD_i hpt
      _ ≤ Real.sqrt (∫ t, Real.sqrt (A t) * Real.sqrt (B t)) *
            Real.sqrt (∫ t, Real.sqrt (C t) * Real.sqrt (D t)) :=
          int_sqrt_mul_le (fun _ => by positivity) (fun _ => by positivity) hAB_i hCD_i hABCD_i
      _ ≤ Real.sqrt (Real.sqrt (∫ t, A t) * Real.sqrt (∫ t, B t)) *
            Real.sqrt (Real.sqrt (∫ t, C t) * Real.sqrt (∫ t, D t)) :=
          mul_le_mul
            (Real.sqrt_le_sqrt (int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
              (fun _ => integral_nonneg fun _ => by positivity) hAi hBi hAB_i))
            (Real.sqrt_le_sqrt (int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
              (fun _ => integral_nonneg fun _ => by positivity) hCi hDi hCD_i))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hA_bd : ∫ t, A t ≤ l2 f * l2 (pd 1 f) := by
    rw [← int_reassoc hiA]
    exact int_abs_mul_le_l2 hf.continuous hs (cont_pd (i := 1) hf1) (hcs_pd hs)
  have hB_bd : ∫ t, B t ≤ l2 (pd 0 f) * l2 (pd 0 (pd 1 f)) := by
    rw [← int_reassoc hiB]
    exact int_abs_mul_le_l2 (cont_pd (i := 0) hf1) (hcs_pd hs) (cont_pd2 (i := 0) (j := 1) hf2) (hcs_pd2 hs)
  have hC_bd : ∫ t, C t ≤ l2 (pd 2 f) * l2 (pd 1 (pd 2 f)) := by
    rw [← int_reassoc hiC]
    exact int_abs_mul_le_l2 (cont_pd (i := 2) hf1) (hcs_pd hs) (cont_pd2 (i := 1) (j := 2) hf2) (hcs_pd2 hs)
  have hD_bd : ∫ t, D t ≤ l2 (pd 0 (pd 2 f)) * l2 (pd 0 (pd 1 (pd 2 f))) := by
    rw [← int_reassoc hiD]
    exact int_abs_mul_le_l2 (cont_pd2 (i := 0) (j := 2) hf2) (hcs_pd2 hs)
      (cont_pd3 (i := 0) (j := 1) (k := 2) hf) (hcs_pd3 hs)
  have habs := Real.sqrt_le_sqrt (le_trans hsq (mul_le_mul
    (Real.sqrt_le_sqrt (mul_le_mul (Real.sqrt_le_sqrt hA_bd) (Real.sqrt_le_sqrt hB_bd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (Real.sqrt_le_sqrt (mul_le_mul (Real.sqrt_le_sqrt hC_bd) (Real.sqrt_le_sqrt hD_bd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [Real.sqrt_sq_eq_abs] at habs
  have hconv : ∀ u : ℝ, 0 ≤ u → Real.sqrt (Real.sqrt (Real.sqrt u)) = u ^ (1 / 8 : ℝ) := by
    intro u hu
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hu, ← Real.rpow_mul hu]
    norm_num
  have h3 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.sqrt (Real.sqrt (Real.sqrt (a * b))) = a ^ (1 / 8 : ℝ) * b ^ (1 / 8 : ℝ) := by
    intro a b ha hb
    rw [Real.sqrt_mul ha b, Real.sqrt_mul (Real.sqrt_nonneg _) _,
      Real.sqrt_mul (Real.sqrt_nonneg _) _, hconv a ha, hconv b hb]
  have h4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.sqrt (Real.sqrt (Real.sqrt a * Real.sqrt b)) =
        Real.sqrt (Real.sqrt (Real.sqrt a)) * Real.sqrt (Real.sqrt (Real.sqrt b)) := by
    intro a b _ _
    rw [Real.sqrt_mul (Real.sqrt_nonneg _) _, Real.sqrt_mul (Real.sqrt_nonneg _) _]
  rw [Real.sqrt_mul (Real.sqrt_nonneg _) _,
    h4 _ _ (mul_nonneg (l2_nn _) (l2_nn _)) (mul_nonneg (l2_nn _) (l2_nn _)),
    h4 _ _ (mul_nonneg (l2_nn _) (l2_nn _)) (mul_nonneg (l2_nn _) (l2_nn _)),
    h3 _ _ (l2_nn _) (l2_nn _), h3 _ _ (l2_nn _) (l2_nn _),
    h3 _ _ (l2_nn _) (l2_nn _), h3 _ _ (l2_nn _) (l2_nn _)] at habs
  linarith

private lemma part2_201 (f g h : ℝ × ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) (hsf : HasCompactSupport f)
    (hg : ContDiff ℝ 3 g) (hsg : HasCompactSupport g)
    (hh : ContDiff ℝ 3 h) (hsh : HasCompactSupport h) :
    ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| ≤
      l2 f *
      l2 g ^ (1 / 2 : ℝ) * l2 (pd 2 g) ^ (1 / 2 : ℝ) *
      l2 h ^ (1 / 4 : ℝ) * l2 (pd 0 h) ^ (1 / 4 : ℝ) *
      l2 (pd 1 h) ^ (1 / 4 : ℝ) * l2 (pd 0 (pd 1 h)) ^ (1 / 4 : ℝ) := by
  have heq : (fun p => |f p * g p * h p|) = fun p => |f p| * |g p * h p| := by
    ext p; rw [mul_assoc, abs_mul]
  rw [heq]
  have hcs1 : ∫ p : ℝ × ℝ × ℝ, |f p| * |g p * h p| ≤ l2 f * l2 (fun p => g p * h p) :=
    int_abs_mul_le_l2 hf.continuous hsf (hg.continuous.mul hh.continuous) hsg.mul_right
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  let M2 (q : ℝ × ℝ) : ℝ := ∫ t : ℝ, |g (q.1, q.2, t)| * |pd 2 g (q.1, q.2, t)|
  let A (z : ℝ) : ℝ := ∫ q : ℝ × ℝ, |h (q.1, q.2, z)| * |pd 1 h (q.1, q.2, z)|
  let B (z : ℝ) : ℝ := ∫ q : ℝ × ℝ, |pd 0 h (q.1, q.2, z)| * |pd 0 (pd 1 h) (q.1, q.2, z)|
  have hint_g := int_abs_mul_of_cs hg.continuous hsg (cont_pd (i := 2) hg1)
  have hint_h01 := int_abs_mul_of_cs hh.continuous hsh (cont_pd (i := 1) hh1)
  have hint_h001 := int_abs_mul_of_cs (cont_pd (i := 0) hh1) (hcs_pd hsh)
    (cont_pd2 (i := 0) (j := 1) hh2)
  have hM2_i : Integrable M2 := int_xy_prod hint_g
  have hA_i : Integrable A := int_z_prod hint_h01
  have hB_i : Integrable B := int_z_prod hint_h001
  have hAB_i := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => integral_nonneg fun _ => by positivity) hA_i hB_i
  have hgh2_i : Integrable (fun p : ℝ × ℝ × ℝ => (g p * h p) ^ 2) :=
    int_sq_of_cs (hg.continuous.mul hh.continuous) hsg.mul_right
  have hgh2_bd : ∫ p : ℝ × ℝ × ℝ, (g p * h p) ^ 2 ≤
      (l2 g * l2 (pd 2 g)) *
        Real.sqrt (l2 h * l2 (pd 1 h)) * Real.sqrt (l2 (pd 0 h) * l2 (pd 0 (pd 1 h))) := by
    rw [int_reassoc hgh2_i]
    have hinner : ∀ z : ℝ, ∫ q : ℝ × ℝ, (g (q.1, q.2, z) * h (q.1, q.2, z)) ^ 2 ≤
        (Real.sqrt (A z) * Real.sqrt (B z)) * ∫ q : ℝ × ℝ, M2 q := fun z => by
      rw [← integral_const_mul]
      refine integral_mono
        (int_sq_of_cs
          ((hg.continuous.mul hh.continuous).comp
            (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
          (hcs_slice_z hsg.mul_right z))
        (hM2_i.const_mul _) fun q => ?_
      have hg_bd := sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d2 hg1 q.1 q.2 t)
        ((cont_pd (i := 2) hg1).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (hcs_line_2 hsg q.1 q.2) z
      have hh_bd := slice2d_sq_le hh2 hsh q.1 q.2 z
      rw [mul_pow]
      calc g (q.1, q.2, z) ^ 2 * h (q.1, q.2, z) ^ 2
          ≤ M2 q * (Real.sqrt (A z) * Real.sqrt (B z)) :=
            mul_le_mul hg_bd hh_bd (sq_nonneg _) (integral_nonneg fun _ => by positivity)
        _ = (Real.sqrt (A z) * Real.sqrt (B z)) * M2 q := mul_comm _ _
    calc ∫ z : ℝ, ∫ q : ℝ × ℝ, (g (q.1, q.2, z) * h (q.1, q.2, z)) ^ 2
        ≤ ∫ z : ℝ, (Real.sqrt (A z) * Real.sqrt (B z)) * ∫ q : ℝ × ℝ, M2 q :=
          integral_mono (int_z_prod hgh2_i) (hAB_i.mul_const _) hinner
      _ = (∫ z : ℝ, Real.sqrt (A z) * Real.sqrt (B z)) * ∫ q : ℝ × ℝ, M2 q :=
          integral_mul_const _ _
      _ ≤ (Real.sqrt (∫ z, A z) * Real.sqrt (∫ z, B z)) * (l2 g * l2 (pd 2 g)) :=
          mul_le_mul
            (int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
              (fun _ => integral_nonneg fun _ => by positivity) hA_i hB_i hAB_i)
            (by rw [← int_reassoc_xy hint_g]; exact int_abs_mul_le_l2 hg.continuous hsg (cont_pd (i := 2) hg1) (hcs_pd hsg))
            (integral_nonneg fun _ => integral_nonneg fun _ => by positivity) (by positivity)
      _ ≤ (Real.sqrt (l2 h * l2 (pd 1 h)) * Real.sqrt (l2 (pd 0 h) * l2 (pd 0 (pd 1 h)))) *
            (l2 g * l2 (pd 2 g)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul
              (Real.sqrt_le_sqrt (by
                dsimp only [A]
                rw [← int_reassoc hint_h01]
                exact int_abs_mul_le_l2 hh.continuous hsh (cont_pd (i := 1) hh1) (hcs_pd hsh)))
              (Real.sqrt_le_sqrt (by
                dsimp only [B]
                rw [← int_reassoc hint_h001]
                exact int_abs_mul_le_l2 (cont_pd (i := 0) hh1) (hcs_pd hsh)
                  (cont_pd2 (i := 0) (j := 1) hh2) (hcs_pd2 hsh)))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (l2_nn _) (l2_nn _))
      _ = _ := by ring
  calc ∫ p : ℝ × ℝ × ℝ, |f p| * |g p * h p|
      ≤ l2 f * l2 (fun p => g p * h p) := hcs1
    _ ≤ l2 f * Real.sqrt ((l2 g * l2 (pd 2 g)) *
          Real.sqrt (l2 h * l2 (pd 1 h)) * Real.sqrt (l2 (pd 0 h) * l2 (pd 0 (pd 1 h)))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgh2_bd) (l2_nn f)
    _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (l2_nn _) (l2_nn _)) (Real.sqrt_nonneg _)),
            Real.sqrt_mul (mul_nonneg (l2_nn _) (l2_nn _)),
            Real.sqrt_mul (l2_nn _),
            Real.sqrt_mul (l2_nn _),
            Real.sqrt_mul (l2_nn _)]
        simp only [Real.sqrt_eq_rpow,
          Real.mul_rpow (Real.rpow_nonneg (l2_nn _) _) (Real.rpow_nonneg (l2_nn _) _),
          ← Real.rpow_mul (l2_nn _)]
        norm_num
        ring

private def swap02 : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := fun p => (p.2.2, p.2.1, p.1)
    invFun := fun p => (p.2.2, p.2.1, p.1)
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
    map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => rfl
    map_smul' := fun _ ⟨_, _, _⟩ => rfl
    continuous_toFun := continuous_snd.snd.prodMk (continuous_snd.fst.prodMk continuous_fst)
    continuous_invFun := continuous_snd.snd.prodMk (continuous_snd.fst.prodMk continuous_fst) }

private def swap12 : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := fun p => (p.1, p.2.2, p.2.1)
    invFun := fun p => (p.1, p.2.2, p.2.1)
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
    map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => rfl
    map_smul' := fun _ ⟨_, _, _⟩ => rfl
    continuous_toFun := continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)
    continuous_invFun := continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst) }

private lemma mp_swap12 : MeasurePreserving swap12 volume volume :=
  (MeasurePreserving.id volume).prod Measure.measurePreserving_swap

private lemma mp_swap01 : MeasurePreserving (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2)) volume volume :=
  reassoc_mp.comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp reassoc_mp.symm)

private lemma mp_swap02 : MeasurePreserving swap02 volume volume := by
  have heq : (swap02 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =
      (fun p => (p.2.1, p.1, p.2.2)) ∘ swap12 ∘ (fun p => (p.2.1, p.1, p.2.2)) := by
    ext ⟨x, y, z⟩ <;> rfl
  rw [heq]
  exact mp_swap01.comp (mp_swap12.comp mp_swap01)

private lemma l2_comp_cle {F : ℝ × ℝ × ℝ → ℝ} (T : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ))
    (hT : MeasurePreserving T volume volume) : l2 (F ∘ T) = l2 F := by
  simp only [l2, OMA.S_arxiv_2605_10506.l2Norm, Function.comp_apply]
  congr 1
  exact hT.integral_comp T.toHomeomorph.measurableEmbedding (fun p => F p ^ 2)

private lemma pd_comp_swap02 (i : Fin 3) {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    pd i (F ∘ swap02) = (pd (Equiv.swap 0 2 i) F) ∘ swap02 := by
  ext p
  have hd := (hF.differentiable (by norm_num) (swap02 p)).hasFDerivAt
  have hc := (hd.comp p swap02.hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ swap02) p (e3 i) = fderiv ℝ F (swap02 p) (e3 (Equiv.swap 0 2 i))
  rw [hc]; fin_cases i <;> simp [e3, OMA.S_arxiv_2605_10506.basis3, swap02, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]

private lemma pd_comp_swap12 (i : Fin 3) {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    pd i (F ∘ swap12) = (pd (Equiv.swap 1 2 i) F) ∘ swap12 := by
  ext p
  have hd := (hF.differentiable (by norm_num) (swap12 p)).hasFDerivAt
  have hc := (hd.comp p swap12.hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ swap12) p (e3 i) = fderiv ℝ F (swap12 p) (e3 (Equiv.swap 1 2 i))
  rw [hc]; fin_cases i <;> simp [e3, OMA.S_arxiv_2605_10506.basis3, swap12, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]

private lemma part2_proof (f g h : ℝ × ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) (hsf : HasCompactSupport f)
    (hg : ContDiff ℝ 3 g) (hsg : HasCompactSupport g)
    (hh : ContDiff ℝ 3 h) (hsh : HasCompactSupport h)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| ≤
      l2 f *
      l2 g ^ (1 / 2 : ℝ) * l2 (pd i g) ^ (1 / 2 : ℝ) *
      l2 h ^ (1 / 4 : ℝ) * l2 (pd j h) ^ (1 / 4 : ℝ) *
      l2 (pd k h) ^ (1 / 4 : ℝ) * l2 (pd j (pd k h)) ^ (1 / 4 : ℝ) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hsw02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hsw02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hsw02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hsw12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hsw12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hsw12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have h012 : ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| ≤
      l2 f * l2 g ^ (1 / 2 : ℝ) * l2 (pd 0 g) ^ (1 / 2 : ℝ) *
      l2 h ^ (1 / 4 : ℝ) * l2 (pd 2 h) ^ (1 / 4 : ℝ) *
      l2 (pd 1 h) ^ (1 / 4 : ℝ) * l2 (pd 2 (pd 1 h)) ^ (1 / 4 : ℝ) := by
    have := part2_201 (f ∘ swap02) (g ∘ swap02) (h ∘ swap02)
      (hf.comp swap02.contDiff) (hsf.comp_isClosedEmbedding swap02.toHomeomorph.isClosedEmbedding)
      (hg.comp swap02.contDiff) (hsg.comp_isClosedEmbedding swap02.toHomeomorph.isClosedEmbedding)
      (hh.comp swap02.contDiff) (hsh.comp_isClosedEmbedding swap02.toHomeomorph.isClosedEmbedding)
    have hint_eq : ∫ p : ℝ × ℝ × ℝ, |(f ∘ swap02) p * (g ∘ swap02) p * (h ∘ swap02) p| =
        ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| :=
      mp_swap02.integral_comp swap02.toHomeomorph.measurableEmbedding (fun p => |f p * g p * h p|)
    rw [hint_eq] at this
    rw [pd_comp_swap02 2 hg1, pd_comp_swap02 0 hh1, pd_comp_swap02 1 hh1] at this
    rw [hsw02_0, hsw02_1, hsw02_2, pd_comp_swap02 0 (cd1_pd (i := 1) hh2), hsw02_0] at this
    simp only [l2_comp_cle swap02 mp_swap02] at this
    exact this
  have h102 : ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| ≤
      l2 f * l2 g ^ (1 / 2 : ℝ) * l2 (pd 1 g) ^ (1 / 2 : ℝ) *
      l2 h ^ (1 / 4 : ℝ) * l2 (pd 0 h) ^ (1 / 4 : ℝ) *
      l2 (pd 2 h) ^ (1 / 4 : ℝ) * l2 (pd 0 (pd 2 h)) ^ (1 / 4 : ℝ) := by
    have := part2_201 (f ∘ swap12) (g ∘ swap12) (h ∘ swap12)
      (hf.comp swap12.contDiff) (hsf.comp_isClosedEmbedding swap12.toHomeomorph.isClosedEmbedding)
      (hg.comp swap12.contDiff) (hsg.comp_isClosedEmbedding swap12.toHomeomorph.isClosedEmbedding)
      (hh.comp swap12.contDiff) (hsh.comp_isClosedEmbedding swap12.toHomeomorph.isClosedEmbedding)
    have hint_eq : ∫ p : ℝ × ℝ × ℝ, |(f ∘ swap12) p * (g ∘ swap12) p * (h ∘ swap12) p| =
        ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| :=
      mp_swap12.integral_comp swap12.toHomeomorph.measurableEmbedding (fun p => |f p * g p * h p|)
    rw [hint_eq] at this
    rw [pd_comp_swap12 2 hg1, pd_comp_swap12 0 hh1, pd_comp_swap12 1 hh1] at this
    rw [hsw12_0, hsw12_1, hsw12_2, pd_comp_swap12 0 (cd1_pd (i := 2) hh2), hsw12_0] at this
    simp only [l2_comp_cle swap12 mp_swap12] at this
    exact this
  have h201 := part2_201 f g h hf hsf hg hsg hh hsh
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hjk hik ⊢
  all_goals first
    | contradiction
    | exact h012
    | exact h102
    | exact h201
    | (rw [pd_comm (i := 1) (j := 2) hh2]; linarith [h012])
    | (rw [pd_comm (i := 2) (j := 0) hh2]; linarith [h102])
    | (rw [pd_comm (i := 1) (j := 0) hh2]; linarith [h201])

private lemma part3_proof (f g h : ℝ × ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) (hsf : HasCompactSupport f)
    (hg : ContDiff ℝ 3 g) (hsg : HasCompactSupport g)
    (hh : ContDiff ℝ 3 h) (hsh : HasCompactSupport h) :
    ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| ≤
      l2 f ^ (1 / 2 : ℝ) * l2 (pd 0 f) ^ (1 / 2 : ℝ) *
      l2 g ^ (1 / 2 : ℝ) * l2 (pd 1 g) ^ (1 / 2 : ℝ) *
      l2 h ^ (1 / 2 : ℝ) * l2 (pd 2 h) ^ (1 / 2 : ℝ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  let M0 (y z : ℝ) : ℝ := ∫ t : ℝ, |f (t, y, z)| * |pd 0 f (t, y, z)|
  let M1 (x z : ℝ) : ℝ := ∫ t : ℝ, |g (x, t, z)| * |pd 1 g (x, t, z)|
  let M2 (x y : ℝ) : ℝ := ∫ t : ℝ, |h (x, y, t)| * |pd 2 h (x, y, t)|
  have hint_f : Integrable (fun p : ℝ × ℝ × ℝ => |f p| * |pd 0 f p|) :=
    int_abs_mul_of_cs hf.continuous hsf (cont_pd (i := 0) hf1)
  have hint_g : Integrable (fun p : ℝ × ℝ × ℝ => |g p| * |pd 1 g p|) :=
    int_abs_mul_of_cs hg.continuous hsg (cont_pd (i := 1) hg1)
  have hint_h : Integrable (fun p : ℝ × ℝ × ℝ => |h p| * |pd 2 h p|) :=
    int_abs_mul_of_cs hh.continuous hsh (cont_pd (i := 2) hh1)
  have hint_fgh : Integrable (fun p : ℝ × ℝ × ℝ => |f p * g p * h p|) :=
    ((hf.continuous.mul hg.continuous).mul hh.continuous).abs.integrable_of_hasCompactSupport
      (hsf.mul_right.mul_right).abs
  have hM0_y : ∀ y, Integrable (fun z => M0 y z) := fun y =>
    (int_abs_mul_of_cs
      (F := fun q : ℝ × ℝ => f (q.1, y, q.2)) (G := fun q : ℝ × ℝ => pd 0 f (q.1, y, q.2))
      (hf.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      (hcs_slice_y hsf y)
      ((cont_pd (i := 0) hf1).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).integral_prod_right
  have hM1_x : ∀ x, Integrable (fun z => M1 x z) := fun x =>
    (int_abs_mul_of_cs
      (F := fun q : ℝ × ℝ => g (x, q.1, q.2)) (G := fun q : ℝ × ℝ => pd 1 g (x, q.1, q.2))
      (hg.continuous.comp (continuous_const.prodMk continuous_id))
      (hcs_slice_x hsg x)
      ((cont_pd (i := 1) hg1).comp (continuous_const.prodMk continuous_id))).integral_prod_right
  have hM2_x : ∀ x, Integrable (fun y => M2 x y) := fun x =>
    (int_abs_mul_of_cs
      (F := fun q : ℝ × ℝ => h (x, q.1, q.2)) (G := fun q : ℝ × ℝ => pd 2 h (x, q.1, q.2))
      (hh.continuous.comp (continuous_const.prodMk continuous_id))
      (hcs_slice_x hsh x)
      ((cont_pd (i := 2) hh1).comp (continuous_const.prodMk continuous_id))).integral_prod_left
  have hS0_y : Integrable (fun y => ∫ z, M0 y z) := hint_f.integral_prod_right.integral_prod_left
  have hS1_eq : (fun x => ∫ z, M1 x z) =
      fun x => ∫ q : ℝ × ℝ, |g (x, q.1, q.2)| * |pd 1 g (x, q.1, q.2)| := by
    ext x
    exact (int_prod_symm_vol (F := fun q : ℝ × ℝ => |g (x, q.1, q.2)| * |pd 1 g (x, q.1, q.2)|)
      (int_abs_mul_of_cs
        (F := fun q : ℝ × ℝ => g (x, q.1, q.2)) (G := fun q : ℝ × ℝ => pd 1 g (x, q.1, q.2))
        (hg.continuous.comp (continuous_const.prodMk continuous_id))
        (hcs_slice_x hsg x)
        ((cont_pd (i := 1) hg1).comp (continuous_const.prodMk continuous_id)))).symm
  have hS1_i : Integrable (fun x => ∫ z, M1 x z) := by
    rw [hS1_eq]
    exact hint_g.integral_prod_left
  have hS2_i : Integrable (fun x => ∫ y, M2 x y) := (int_xy_prod hint_h).integral_prod_left
  have hstep1 : ∀ x y : ℝ, ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)| ≤
      Real.sqrt (M2 x y) * (Real.sqrt (∫ z, M0 y z) * Real.sqrt (∫ z, M1 x z)) := by
    intro x y
    have hsqrt_i := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
      (fun _ => integral_nonneg fun _ => by positivity) (hM0_y y) (hM1_x x)
    have hli : Integrable (fun z : ℝ => |f (x, y, z) * g (x, y, z) * h (x, y, z)|) :=
      (((hf.continuous.mul hg.continuous).mul hh.continuous).abs.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        ((hcs_line_2 hsf x y).mul_right.mul_right).abs
    calc ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)|
        ≤ ∫ z : ℝ, Real.sqrt (M2 x y) * (Real.sqrt (M0 y z) * Real.sqrt (M1 x z)) := by
          refine integral_mono hli (hsqrt_i.const_mul _) fun z => ?_
          have h0 : |f (x, y, z)| ≤ Real.sqrt (M0 y z) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d0 hf1 t y z)
              ((cont_pd (i := 0) hf1).comp (continuous_id.prodMk continuous_const)) (hcs_line_0 hsf y z) x)
          have h1 : |g (x, y, z)| ≤ Real.sqrt (M1 x z) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d1 hg1 x t z)
              ((cont_pd (i := 1) hg1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
              (hcs_line_1 hsg x z) y)
          have h2 : |h (x, y, z)| ≤ Real.sqrt (M2 x y) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d2 hh1 x y t)
              ((cont_pd (i := 2) hh1).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
              (hcs_line_2 hsh x y) z)
          rw [abs_mul, abs_mul]
          calc |f (x, y, z)| * |g (x, y, z)| * |h (x, y, z)|
              ≤ Real.sqrt (M0 y z) * Real.sqrt (M1 x z) * Real.sqrt (M2 x y) := by
                gcongr
            _ = _ := by ring
      _ = Real.sqrt (M2 x y) * ∫ z : ℝ, Real.sqrt (M0 y z) * Real.sqrt (M1 x z) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (M2 x y) * (Real.sqrt (∫ z, M0 y z) * Real.sqrt (∫ z, M1 x z)) :=
          mul_le_mul_of_nonneg_left
            (int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
              (fun _ => integral_nonneg fun _ => by positivity) (hM0_y y) (hM1_x x) hsqrt_i)
            (Real.sqrt_nonneg _)
  have hstep2 : ∀ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)| ≤
      Real.sqrt (∫ y, ∫ z, M0 y z) * (Real.sqrt (∫ z, M1 x z) * Real.sqrt (∫ y, M2 x y)) := by
    intro x
    have hsqrt_i := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
      (fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity) (hM2_x x) hS0_y
    have hli : Integrable (fun y : ℝ => ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)|) :=
      (((hf.continuous.mul hg.continuous).mul hh.continuous).abs.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (hcs_slice_x (hsf.mul_right.mul_right) x).abs |>.integral_prod_left
    calc ∫ y : ℝ, ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)|
        ≤ ∫ y : ℝ, Real.sqrt (∫ z, M1 x z) * (Real.sqrt (M2 x y) * Real.sqrt (∫ z, M0 y z)) :=
          integral_mono hli (hsqrt_i.const_mul _) fun y => by linarith [hstep1 x y]
      _ = Real.sqrt (∫ z, M1 x z) * ∫ y : ℝ, Real.sqrt (M2 x y) * Real.sqrt (∫ z, M0 y z) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt (∫ z, M1 x z) * (Real.sqrt (∫ y, M2 x y) * Real.sqrt (∫ y, ∫ z, M0 y z)) :=
          mul_le_mul_of_nonneg_left
            (int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
              (fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
              (hM2_x x) hS0_y hsqrt_i) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hsqrt_x := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => integral_nonneg fun _ => by positivity) hS1_i hS2_i
  have h0_bd : ∫ y, ∫ z, M0 y z ≤ l2 f * l2 (pd 0 f) := by
    have h0eq : ∫ y, ∫ z, M0 y z = ∫ p : ℝ × ℝ × ℝ, |f p| * |pd 0 f p| := by
      rw [← int_prod_vol (F := fun q : ℝ × ℝ => M0 q.1 q.2) hint_f.integral_prod_right]
      exact (int_prod_symm_vol (F := fun p : ℝ × ℝ × ℝ => |f p| * |pd 0 f p|) hint_f).symm
    rw [h0eq]; exact int_abs_mul_le_l2 hf.continuous hsf (cont_pd (i := 0) hf1) (hcs_pd hsf)
  have h1_bd : ∫ x, ∫ z, M1 x z ≤ l2 g * l2 (pd 1 g) := by
    have h1eq : ∫ x, ∫ z, M1 x z = ∫ p : ℝ × ℝ × ℝ, |g p| * |pd 1 g p| := by
      rw [hS1_eq]
      exact (int_prod_vol (F := fun p : ℝ × ℝ × ℝ => |g p| * |pd 1 g p|) hint_g).symm
    rw [h1eq]; exact int_abs_mul_le_l2 hg.continuous hsg (cont_pd (i := 1) hg1) (hcs_pd hsg)
  have h2_bd : ∫ x, ∫ y, M2 x y ≤ l2 h * l2 (pd 2 h) := by
    have h2eq : ∫ x, ∫ y, M2 x y = ∫ p : ℝ × ℝ × ℝ, |h p| * |pd 2 h p| := by
      rw [← int_prod_vol (F := fun q : ℝ × ℝ => M2 q.1 q.2) (int_xy_prod hint_h)]
      exact (int_reassoc_xy hint_h).symm
    rw [h2eq]; exact int_abs_mul_le_l2 hh.continuous hsh (cont_pd (i := 2) hh1) (hcs_pd hsh)
  have hfgh_slice_eq : ∀ x : ℝ,
      ∫ q : ℝ × ℝ, |f (x, q.1, q.2) * g (x, q.1, q.2) * h (x, q.1, q.2)| =
        ∫ y : ℝ, ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)| := fun x =>
    int_prod_vol (F := fun q : ℝ × ℝ => |f (x, q.1, q.2) * g (x, q.1, q.2) * h (x, q.1, q.2)|)
      ((((hf.continuous.mul hg.continuous).mul hh.continuous).abs.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (hcs_slice_x (hsf.mul_right.mul_right) x).abs)
  have hfgh_x_int : Integrable (fun x : ℝ => ∫ y : ℝ, ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)|) :=
    hint_fgh.integral_prod_left.congr (Filter.Eventually.of_forall hfgh_slice_eq)
  calc ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p|
      = ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, |f (x, y, z) * g (x, y, z) * h (x, y, z)| := by
        rw [int_prod_vol (F := fun p : ℝ × ℝ × ℝ => |f p * g p * h p|) hint_fgh]
        exact integral_congr_ae (Filter.Eventually.of_forall hfgh_slice_eq)
    _ ≤ ∫ x : ℝ, Real.sqrt (∫ y, ∫ z, M0 y z) *
          (Real.sqrt (∫ z, M1 x z) * Real.sqrt (∫ y, M2 x y)) :=
        integral_mono hfgh_x_int (hsqrt_x.const_mul _) hstep2
    _ = Real.sqrt (∫ y, ∫ z, M0 y z) * ∫ x : ℝ, Real.sqrt (∫ z, M1 x z) * Real.sqrt (∫ y, M2 x y) :=
        integral_const_mul _ _
    _ ≤ Real.sqrt (∫ y, ∫ z, M0 y z) *
          (Real.sqrt (∫ x, ∫ z, M1 x z) * Real.sqrt (∫ x, ∫ y, M2 x y)) :=
        mul_le_mul_of_nonneg_left
          (int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
            (fun _ => integral_nonneg fun _ => by positivity) hS1_i hS2_i hsqrt_x)
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (l2 f * l2 (pd 0 f)) *
          (Real.sqrt (l2 g * l2 (pd 1 g)) * Real.sqrt (l2 h * l2 (pd 2 h))) := by gcongr
    _ = _ := by
        simp only [Real.sqrt_mul (l2_nn _), Real.sqrt_eq_rpow]
        ring

private lemma bddAbove_abs_of_hcs {φ : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    BddAbove (range fun z : ℝ => |φ z|) := by
  obtain ⟨C, hC⟩ := (hs.isCompact.image hc.abs).bddAbove
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hz : z ∈ tsupport φ
  · exact le_trans (hC ⟨z, hz, rfl⟩) (le_max_left C 0)
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [h0]

private lemma part4_proof (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f) (hs : HasCompactSupport f)
    (s : ℝ) (hs_lo : (1 / 2 : ℝ) ≤ s) (hs_hi : s ≤ 1) :
    (∫ q : ℝ × ℝ, (⨆ z : ℝ, |f (q.1, q.2, z)|) ^ (2 / s)) ^ (s / 2) ≤
      (l2 f * l2 (pd 1 f) + l2 (pd 0 f) * l2 (pd 0 (pd 1 f))) ^ ((1 - s) / 2) *
      l2 f ^ ((2 * s - 1) / 2) *
      l2 (pd 2 f) ^ (1 / 2 : ℝ) := by
  have hs_pos : 0 < s := by linarith
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  let S (q : ℝ × ℝ) : ℝ := ⨆ z : ℝ, |f (q.1, q.2, z)|
  let A2 (q : ℝ × ℝ) : ℝ := ∫ z : ℝ, f (q.1, q.2, z) ^ 2
  let B2 (q : ℝ × ℝ) : ℝ := ∫ z : ℝ, pd 2 f (q.1, q.2, z) ^ 2
  let U : ℝ := l2 f * l2 (pd 1 f) + l2 (pd 0 f) * l2 (pd 0 (pd 1 f))
  have hU_nn : 0 ≤ U := add_nonneg (mul_nonneg (l2_nn _) (l2_nn _)) (mul_nonneg (l2_nn _) (l2_nn _))
  have hA2_nn : ∀ q, 0 ≤ A2 q := fun q => integral_nonneg fun _ => sq_nonneg _
  have hB2_nn : ∀ q, 0 ≤ B2 q := fun q => integral_nonneg fun _ => sq_nonneg _
  have hS_nn : ∀ q, 0 ≤ S q := fun q => by
    have hc : Continuous (fun z : ℝ => f (q.1, q.2, z)) :=
      hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact le_trans (abs_nonneg (f (q.1, q.2, 0)))
      (le_ciSup (bddAbove_abs_of_hcs hc (hcs_line_2 hs q.1 q.2)) 0)
  have hS_eq_rat : ∀ q, S q = ⨆ r : ℚ, |f (q.1, q.2, (r : ℝ))| := fun q => by
    have hc0 : Continuous (fun z : ℝ => f (q.1, q.2, z)) :=
      hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hc : Continuous (fun z : ℝ => |f (q.1, q.2, z)|) := hc0.abs
    have hbdd : BddAbove (range fun z : ℝ => |f (q.1, q.2, z)|) :=
      bddAbove_abs_of_hcs hc0 (hcs_line_2 hs q.1 q.2)
    have hbddQ : BddAbove (range fun r : ℚ => |f (q.1, q.2, (r : ℝ))|) :=
      hbdd.mono (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)
    refine le_antisymm ?_ (ciSup_le fun r => le_ciSup hbdd (r : ℝ))
    refine ciSup_le fun z => le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : z - δ < z + δ)
    have hdist : dist (r : ℝ) z < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hclose := hδ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hr_le : |f (q.1, q.2, (r : ℝ))| ≤ ⨆ r' : ℚ, |f (q.1, q.2, (r' : ℝ))| :=
      le_ciSup hbddQ r
    linarith
  have hS_meas : Measurable S := by
    have heq : S = fun q => ⨆ r : ℚ, |f (q.1, q.2, (r : ℝ))| := funext hS_eq_rat
    rw [heq]
    exact Measurable.iSup fun r =>
      (hf.continuous.abs.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).measurable
  have hA2_i : Integrable A2 := int_xy_prod (int_sq_of_cs hf.continuous hs)
  have hB2_i : Integrable B2 := int_xy_prod (int_sq_of_cs (cont_pd (i := 2) hf1) (hcs_pd hs))
  have hA2_int : ∫ q, A2 q = l2 f ^ 2 := by
    rw [← int_reassoc_xy (int_sq_of_cs hf.continuous hs), l2_sq]
  have hB2_int : ∫ q, B2 q = l2 (pd 2 f) ^ 2 := by
    rw [← int_reassoc_xy (int_sq_of_cs (cont_pd (i := 2) hf1) (hcs_pd hs)), l2_sq]
  have hA2_bd : ∀ q, A2 q ≤ U := fun q => by
    let I01 (z : ℝ) : ℝ := ∫ q' : ℝ × ℝ, |f (q'.1, q'.2, z)| * |pd 1 f (q'.1, q'.2, z)|
    let I001 (z : ℝ) : ℝ := ∫ q' : ℝ × ℝ, |pd 0 f (q'.1, q'.2, z)| * |pd 0 (pd 1 f) (q'.1, q'.2, z)|
    have hi01 := int_abs_mul_of_cs hf.continuous hs (cont_pd (i := 1) hf1)
    have hi001 := int_abs_mul_of_cs (cont_pd (i := 0) hf1) (hcs_pd hs)
      (cont_pd2 (i := 0) (j := 1) hf2)
    have hI01_i : Integrable I01 := int_z_prod hi01
    have hI001_i : Integrable I001 := int_z_prod hi001
    have hsq_i := int_sqrt_mul_int (fun _ => integral_nonneg fun _ => by positivity)
      (fun _ => integral_nonneg fun _ => by positivity) hI01_i hI001_i
    have hf_line : Integrable (fun z : ℝ => f (q.1, q.2, z) ^ 2) :=
      int_sq_of_cs
        (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (hcs_line_2 hs q.1 q.2)
    have h1 := calc A2 q
        ≤ ∫ z : ℝ, Real.sqrt (I01 z) * Real.sqrt (I001 z) :=
          integral_mono hf_line hsq_i fun z => slice2d_sq_le hf2 hs q.1 q.2 z
      _ ≤ Real.sqrt (∫ z, I01 z) * Real.sqrt (∫ z, I001 z) :=
          int_sqrt_mul_le (fun _ => integral_nonneg fun _ => by positivity)
            (fun _ => integral_nonneg fun _ => by positivity) hI01_i hI001_i hsq_i
      _ ≤ Real.sqrt (l2 f * l2 (pd 1 f)) * Real.sqrt (l2 (pd 0 f) * l2 (pd 0 (pd 1 f))) := by
          gcongr
          · rw [← int_reassoc hi01]
            exact int_abs_mul_le_l2 hf.continuous hs (cont_pd (i := 1) hf1) (hcs_pd hs)
          · rw [← int_reassoc hi001]
            exact int_abs_mul_le_l2 (cont_pd (i := 0) hf1) (hcs_pd hs)
              (cont_pd2 (i := 0) (j := 1) hf2) (hcs_pd2 hs)
    have ha : 0 ≤ l2 f * l2 (pd 1 f) := mul_nonneg (l2_nn _) (l2_nn _)
    have hb : 0 ≤ l2 (pd 0 f) * l2 (pd 0 (pd 1 f)) := mul_nonneg (l2_nn _) (l2_nn _)
    have hdiff := sq_nonneg (Real.sqrt (l2 f * l2 (pd 1 f)) - Real.sqrt (l2 (pd 0 f) * l2 (pd 0 (pd 1 f))))
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hS_pt : ∀ q, S q ≤ A2 q ^ (1 / 4 : ℝ) * B2 q ^ (1 / 4 : ℝ) := fun q => by
    refine ciSup_le fun z => ?_
    have h1 := sq_le_int_abs_mul_deriv (fun t => hasDerivAt_d2 hf1 q.1 q.2 t)
      ((cont_pd (i := 2) hf1).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      (hcs_line_2 hs q.1 q.2) z
    have h2 : ∫ t : ℝ, |f (q.1, q.2, t)| * |pd 2 f (q.1, q.2, t)| ≤ Real.sqrt (A2 q) * Real.sqrt (B2 q) :=
      int_abs_mul_le_cs (u := fun t : ℝ => f (q.1, q.2, t)) (v := fun t : ℝ => pd 2 f (q.1, q.2, t))
        (int_sq_of_cs (F := fun t : ℝ => f (q.1, q.2, t))
          (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          (hcs_line_2 hs q.1 q.2))
        (int_sq_of_cs (F := fun t : ℝ => pd 2 f (q.1, q.2, t))
          ((cont_pd (i := 2) hf1).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          (hcs_line_2 (hcs_pd (i := 2) hs) q.1 q.2))
        (int_abs_mul_of_cs (F := fun t : ℝ => f (q.1, q.2, t)) (G := fun t : ℝ => pd 2 f (q.1, q.2, t))
          (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          (hcs_line_2 hs q.1 q.2)
          ((cont_pd (i := 2) hf1).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
    have habs := Real.sqrt_le_sqrt (le_trans h1 h2)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hA2_nn q), ← Real.rpow_mul (hB2_nn q)] at habs
    norm_num at habs
    exact habs
  let θ : ℝ := (2 * s - 1) / (2 * s)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1θ : 1 - θ = 1 / (2 * s) := by
    dsimp [θ]; field_simp; ring
  have hexp_split : (1 - s) / s + θ = 1 / (2 * s) := by
    dsimp [θ]; field_simp; ring
  have hpt_pow : ∀ q, S q ^ (2 / s) ≤ U ^ ((1 - s) / s) * (A2 q ^ θ * B2 q ^ (1 - θ)) := fun q => by
    have h2s : 0 ≤ 2 / s := by positivity
    have h1s_s : 0 ≤ (1 - s) / s := div_nonneg (by linarith) hs_pos.le
    calc S q ^ (2 / s)
        ≤ (A2 q ^ (1 / 4 : ℝ) * B2 q ^ (1 / 4 : ℝ)) ^ (2 / s) :=
          Real.rpow_le_rpow (hS_nn q) (hS_pt q) h2s
      _ = A2 q ^ (1 / (2 * s)) * B2 q ^ (1 / (2 * s)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (hA2_nn q), ← Real.rpow_mul (hB2_nn q)]
          congr 2 <;> (field_simp; ring)
      _ = (A2 q ^ ((1 - s) / s) * A2 q ^ θ) * B2 q ^ (1 - θ) := by
          rw [show A2 q ^ (1 / (2 * s)) = A2 q ^ ((1 - s) / s) * A2 q ^ θ by
                rw [← hexp_split, Real.rpow_add' (hA2_nn q) (by rw [hexp_split]; positivity)],
              ← h1θ]
      _ ≤ (U ^ ((1 - s) / s) * A2 q ^ θ) * B2 q ^ (1 - θ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hA2_nn q) (hA2_bd q) h1s_s)
              (Real.rpow_nonneg (hA2_nn q) θ))
            (Real.rpow_nonneg (hB2_nn q) (1 - θ))
      _ = U ^ ((1 - s) / s) * (A2 q ^ θ * B2 q ^ (1 - θ)) := by ring
  obtain ⟨hH_int, hH_le⟩ := int_rpow_mul_rpow_le hA2_nn hB2_nn hA2_i hB2_i hθ0 hθ1
  have hS_pow_i : Integrable (fun q => S q ^ (2 / s)) :=
    (hH_int.const_mul (U ^ ((1 - s) / s))).mono'
      ((continuous_id.rpow_const fun _ => Or.inr (by positivity : 0 ≤ 2 / s)).measurable.comp hS_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn q) _)]
        exact hpt_pow q)
  have hint_le : ∫ q, S q ^ (2 / s) ≤
      U ^ ((1 - s) / s) * ((l2 f ^ 2) ^ θ * (l2 (pd 2 f) ^ 2) ^ (1 - θ)) := by
    calc ∫ q, S q ^ (2 / s)
        ≤ ∫ q, U ^ ((1 - s) / s) * (A2 q ^ θ * B2 q ^ (1 - θ)) :=
          integral_mono hS_pow_i (hH_int.const_mul _) hpt_pow
      _ = U ^ ((1 - s) / s) * ∫ q, A2 q ^ θ * B2 q ^ (1 - θ) := integral_const_mul _ _
      _ ≤ U ^ ((1 - s) / s) * ((∫ q, A2 q) ^ θ * (∫ q, B2 q) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hH_le (by positivity)
      _ = _ := by rw [hA2_int, hB2_int]
  have hfinal := Real.rpow_le_rpow
    (integral_nonneg fun q => Real.rpow_nonneg (hS_nn q) _) hint_le (by positivity : 0 ≤ s / 2)
  have hpow2 : ∀ (x a : ℝ), 0 ≤ x → ((x ^ 2) ^ a) ^ (s / 2) = x ^ (a * s) := fun x a hx => by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, ← Real.rpow_mul hx]
    congr 1; push_cast; ring
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hU_nn,
    hpow2 (l2 f) θ (l2_nn _),
    hpow2 (l2 (pd 2 f)) (1 - θ) (l2_nn _)] at hfinal
  have he1 : (1 - s) / s * (s / 2) = (1 - s) / 2 := by field_simp
  have he2 : θ * s = (2 * s - 1) / 2 := by dsimp [θ]; field_simp
  have he3 : (1 - θ) * s = 1 / 2 := by rw [h1θ]; field_simp
  rw [he1, he2, he3] at hfinal
  linarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_10506.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
