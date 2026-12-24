import OMAReductions.R_arxiv_2102_02606_R1
import Mathlib

open OMA.S_arxiv_2102_02606 MeasureTheory Filter
open scoped ENNReal Topology

private theorem siteMoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N : ℕ} (S : Finset (Fin N)) (f : ℝ → ℝ) :
    (∫ ω : Fin N → ℝ, ∏ i ∈ S, f (ω i) ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x ∂μ) ^ S.card := by
  let g : (i : Fin N) → ℝ → ℝ := fun i x => if i ∈ S then f x else 1
  have e : ∀ ω : Fin N → ℝ, (∏ i ∈ S, f (ω i)) = ∏ i, g i (ω i) := by
    intro ω
    simp [g]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod g]
  have eg : ∀ i, (∫ x, g i x ∂μ) = if i ∈ S then ∫ x, f x ∂μ else 1 := by
    intro i
    by_cases h : i ∈ S <;> simp [g,h]
  simp_rw [eg]
  rw [← Finset.prod_filter]
  simp

private theorem goodSites {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) (N : ℕ) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin N => μ), ∀ i, ω i ∈ Set.Icc α (1-α) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hs

private theorem ratePos {α p : ℝ} (ha : 0 < α) (hp : p ∈ Set.Icc α (1 - α)) :
    0 < rateRatio p :=
  div_pos (by linarith [hp.2]) (ha.trans_le hp.1)

private theorem momentGap {μ : Measure ℝ} [IsProbabilityMeasure μ] {α q : ℝ}
    (ha : 0 < α) (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α))
    (hd : (∫ p, Real.log (rateRatio p) ∂μ) < 0)
    (hq : 0 < q) (hm : (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1) :
    (∫ p, Real.rpow (rateRatio p) (q/2) ∂μ) ∈ Set.Ioo 0 1 := by
  let f := fun p => Real.rpow (rateRatio p) (q/2)
  have he : ∀ᵐ p ∂μ, (f p)^2 = Real.rpow (rateRatio p) q := by
    filter_upwards [hs] with p hp
    change (rateRatio p ^ (q/2))^2 = rateRatio p ^ q
    rw [sq, ← Real.rpow_add (ratePos ha hp), add_halves]
  have hi : (∫ p, (f p)^2 ∂μ) = 1 := (integral_congr_ae he).trans hm
  have hi2 : Integrable (fun p => (f p)^2) μ :=
    Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero)
  have hif : Integrable f μ := by
    apply (hi2.add (integrable_const (1:ℝ))).mono'
    · unfold f rateRatio
      change AEStronglyMeasurable (fun p : ℝ => ((1-p)/p) ^ (q/2)) μ
      exact (((measurable_const.sub measurable_id).div measurable_id).pow measurable_const).aestronglyMeasurable
    filter_upwards [hs] with p hp
    change ‖f p‖ ≤ (f p)^2 + 1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (f p - 1), sq_nonneg (f p + 1)]
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hs] with p hp
    exact Real.rpow_nonneg (ratePos ha hp).le _
  constructor
  · apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
    intro h
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hif).mp h.symm
    have hh : (∫ p, (f p)^2 ∂μ) = 0 := by
      rw [← integral_zero ℝ ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [hz] with p hp
      change f p = 0 at hp
      simp [hp]
    linarith
  let g := fun p => (f p)^2 + 1 - 2 * f p
  have hig : Integrable g μ := (hi2.add (integrable_const 1)).sub (hif.const_mul 2)
  have hg : 0 ≤ᵐ[μ] g := Eventually.of_forall fun p => by
    change 0 ≤ (f p)^2 + 1 - 2 * f p
    nlinarith [sq_nonneg (f p - 1)]
  have eg : (∫ p, g p ∂μ) = 1 + 1 - 2 * ∫ p, f p ∂μ := by
    unfold g
    have hp : Integrable (fun p => (f p)^2 + 1) μ := hi2.add (integrable_const 1)
    rw [integral_sub hp (hif.const_mul 2),
      integral_add hi2 (integrable_const 1), integral_const_mul, hi]
    simp
  have hgpos : 0 < ∫ p, g p ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hg)
    intro heq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hg hig).mp heq.symm
    have hzlog : (fun p => Real.log (rateRatio p)) =ᵐ[μ] (fun _ => (0:ℝ)) := by
      filter_upwards [hz,hs] with p hp hsp
      change (f p)^2 + 1 - 2 * f p = 0 at hp
      have hf : (rateRatio p) ^ (q/2) = 1 := show f p = 1 by nlinarith
      have hl := Real.log_rpow (ratePos ha hsp) (q/2)
      rw [hf,Real.log_one] at hl
      exact (mul_eq_zero.mp hl.symm).resolve_left (by positivity)
    rw [integral_congr_ae hzlog, integral_zero] at hd
    exact lt_irrefl _ hd
  change (∫ p, f p ∂μ) < 1
  linarith

private theorem drops {c : ℝ} (hc : c ∈ Set.Ioo 0 1) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Real.log N ^ 2 ≤ (n:ℝ) →
      (N:ℝ)^A * c^n ≤ ((N:ℝ)^3)⁻¹ := by
  have hc0 := hc.1
  have hneg := Real.log_neg hc.1 hc.2
  filter_upwards [eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop ((A+3)/(-Real.log c)))] with N hN hL n hn
  change (A+3)/(-Real.log c) ≤ Real.log N at hL
  have hw := (div_le_iff₀ (neg_pos.mpr hneg)).mp hL
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Real.log_inv, Real.log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hw hl.le, mul_le_mul_of_nonpos_right hn hneg.le]

theorem OMA.solution : OMA.R_arxiv_2102_02606_R1.H2 := by
  intro μ α q hμ ha hs hd hq hm A _
  let f := fun p => Real.rpow (rateRatio p) (q/2)
  let c := ∫ p, f p ∂μ
  have hc : c ∈ Set.Ioo 0 1 := momentGap ha hs hd hq hm
  have hlim := ENNReal.tendsto_ofReal
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, drops hc A] with N hn hdrop
  let ν := Measure.pi (fun _ : Fin N => μ)
  let F := fun (x y : Fin N) (ω : Fin N → ℝ) =>
    (N:ℝ)^A * ∏ i ∈ Finset.Ico x y, f (ω i)
  let bad := fun x y : Fin N => {ω | Real.log N ^ 2 ≤ ((y.val - x.val : ℕ):ℝ) ∧ 1 < F x y ω}
  have bound : ∀ x y, ν.real (bad x y) ≤ ((N:ℝ)^3)⁻¹ := by
    intro x y
    by_cases h : Real.log N ^ 2 ≤ ((y.val - x.val : ℕ):ℝ)
    · have hpos : 0 ≤ᵐ[ν] F x y := by
        filter_upwards [goodSites hs N] with ω hw
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
          Real.rpow_nonneg (ratePos ha (hw i)).le _)
      have hi : (∫ ω, F x y ω ∂ν) = (N:ℝ)^A * c^(y.val-x.val) := by
        unfold F ν
        rw [integral_const_mul, siteMoment (Finset.Ico x y) f, Fin.card_Ico]
      have hfi : Integrable (F x y) ν :=
        Integrable.of_integral_ne_zero (hi.trans_ne (by have := hc.1; positivity))
      have ht := mul_meas_ge_le_integral_of_nonneg hpos hfi 1
      rw [one_mul,hi] at ht
      refine le_trans (measureReal_mono ?_) (ht.trans (hdrop _ h))
      exact fun ω hw => show 1 ≤ F x y ω from hw.2.le
    · have hempty : bad x y = ∅ := by ext; simp [bad,h]
      rw [hempty,measureReal_empty]
      positivity
  refine le_trans (b := ν (⋃ x, ⋃ y, bad x y)) ?_ ?_
  · apply measure_mono_ae
    filter_upwards [goodSites hs N] with ω hw
    intro hnot
    apply Set.mem_iUnion₂.mpr
    by_contra! hno
    apply hnot
    exact ⟨hw,fun x y hxy => le_of_not_gt fun hgt => hno x y ⟨hxy,hgt⟩⟩
  change _ ≤ ENNReal.ofReal (N:ℝ)⁻¹
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ x, ν.real (⋃ y, bad x y) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _x : Fin N, ∑ _y : Fin N, ((N:ℝ)^3)⁻¹ := Finset.sum_le_sum fun x _ =>
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun y _ => bound x y)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have : (N:ℝ) ≠ 0 := by positivity
      field_simp
