import OMAStatements.S_mo_339246
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_339246

open MeasureTheory Filter

private lemma hasDerivAt_abs_rpow_div (p r : ℝ) (hp : 1 < p) :
    HasDerivAt (fun z : ℝ => (1 / (p + 1)) * |z| ^ (p + 1)) (r * |r| ^ (p - 1)) r := by
  have hp1 : p + 1 ≠ 0 := by linarith
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun z : ℝ => (1 / (p + 1)) * |z| ^ (p + 1)) =ᶠ[nhds r]
        fun z : ℝ => (1 / (p + 1)) * (-z) ^ (p + 1) := by
      filter_upwards [Iio_mem_nhds hr] with z hz
      rw [abs_of_neg hz]
    have hneg : HasDerivAt (fun z : ℝ => -z) (-1) r := (hasDerivAt_id r).neg
    have hpow : HasDerivAt (fun z : ℝ => (-z) ^ (p + 1)) ((p + 1) * (-r) ^ (p + 1 - 1) * (-1)) r := by
      have h1 := Real.hasDerivAt_rpow_const (p := p + 1) (x := -r) (Or.inl (by linarith))
      simpa [Function.comp_def] using h1.comp r hneg
    have hmul := hpow.const_mul (1 / (p + 1))
    have hval : (1 / (p + 1)) * ((p + 1) * (-r) ^ (p + 1 - 1) * (-1)) = r * |r| ^ (p - 1) := by
      rw [abs_of_neg hr]
      have hexp : (-r) ^ (p + 1 - 1) = (-r) * (-r) ^ (p - 1) := by
        have hpos : 0 < -r := by linarith
        rw [show p + 1 - 1 = 1 + (p - 1) by ring, Real.rpow_add hpos, Real.rpow_one]
      rw [hexp]
      field_simp [hp1]
    rw [hval] at hmul
    exact hmul.congr_of_eventuallyEq hev
  · rw [zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => (1 / (p + 1)) * |t| ^ p) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun t : ℝ => (1 / (p + 1)) * |t| ^ p) :=
        continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by linarith)))
      have h0 : (1 / (p + 1)) * |(0 : ℝ)| ^ p = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]
      have := (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
      rwa [h0] at this
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have habs_pos : 0 < |t| := abs_pos.mpr ht0
    simp only [smul_eq_mul, zero_add, abs_zero, Real.zero_rpow (by linarith : p + 1 ≠ 0),
      mul_zero, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
    have h1 : |1 / (p + 1)| = 1 / (p + 1) := abs_of_pos (by positivity)
    have h2 : |(|t| ^ (p + 1))| = |t| ^ (p + 1) := abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)
    rw [h1, h2]
    have hexp : |t| ^ (p + 1) = |t| * |t| ^ p := by
      rw [show p + 1 = 1 + p by ring, Real.rpow_add habs_pos, Real.rpow_one]
    rw [hexp]
    have habs_ne : |t| ≠ 0 := ne_of_gt habs_pos
    have heq : |t|⁻¹ * (1 / (p + 1) * (|t| * |t| ^ p)) = 1 / (p + 1) * |t| ^ p := by
      field_simp [habs_ne, hp1]
    rw [abs_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p + 1)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ |t| * |t| ^ p), heq]
  · have hev : (fun z : ℝ => (1 / (p + 1)) * |z| ^ (p + 1)) =ᶠ[nhds r]
        fun z : ℝ => (1 / (p + 1)) * z ^ (p + 1) := by
      filter_upwards [Ioi_mem_nhds hr] with z hz
      rw [abs_of_pos hz]
    have hpow := Real.hasDerivAt_rpow_const (p := p + 1) (x := r) (Or.inl (ne_of_gt hr))
    have hmul := hpow.const_mul (1 / (p + 1))
    have hval : (1 / (p + 1)) * ((p + 1) * r ^ (p + 1 - 1)) = r * |r| ^ (p - 1) := by
      rw [abs_of_pos hr]
      have hexp : r ^ (p + 1 - 1) = r * r ^ (p - 1) := by
        rw [show p + 1 - 1 = 1 + (p - 1) by ring, Real.rpow_add hr, Real.rpow_one]
      rw [hexp]
      field_simp [hp1]
    rw [hval] at hmul
    exact hmul.congr_of_eventuallyEq hev

private lemma continuousOn_primitive_Icc {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, g s) (Set.Icc 0 T) := by
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.uIcc 0 T := by rw [Set.uIcc_of_le (le_of_lt hT)]
  have hint : IntegrableOn g (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le (le_of_lt hT)]
    exact hg.1.congr_set_ae Ioc_ae_eq_Icc.symm
  exact (intervalIntegral.continuousOn_primitive_interval hint).mono hsub

end OMA.P_mo_339246

theorem OMA.solution : type_of% @OMA.S_mo_339246.main := by
  open MeasureTheory in
  intro T L p u u_t u_x u_xx u_tx hT hL hp
    hcu hcut hcux hcuxx hcutx hdu_t hdu_x hdu_xx hdu_tx hdu_tx2 hbc hpde
  dsimp only
  set J : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, u_x t x ^ 2) -
    (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1))
  set I : ℝ → ℝ := fun t =>
    (∫ x in (0 : ℝ)..L, u_x t x ^ 2) - (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1))
  have hp1 : p + 1 ≠ 0 := by linarith
  -- Part 1: Algebraic identity
  have hI_eq : ∀ t ∈ Set.Icc 0 T,
      I t = 2 * J t - ((p - 1) / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)) := by
    intro t _
    simp only [I, J]
    field_simp [hp1]
    ring
  -- Helper: spatial IBP for each s ∈ [0, T]
  have hibp : ∀ s ∈ Set.Icc 0 T,
      ∫ x in (0 : ℝ)..L, u_x s x * u_tx s x = -(∫ x in (0 : ℝ)..L, u_xx s x * u_t s x) := by
    intro s hs
    have hderiv : ∀ x ∈ Set.uIcc 0 L,
        HasDerivAt (fun y => u_x s y * u_t s y) (u_xx s x * u_t s x + u_x s x * u_tx s x) x := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hL)] at hx
      exact (hdu_xx s hs x hx).mul (hdu_tx2 s hs x hx)
    have hcont_x : ContinuousOn (fun x => u_xx s x * u_t s x + u_x s x * u_tx s x) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le (le_of_lt hL)]
      have hmap : ContinuousOn (fun x : ℝ => (s, x)) (Set.Icc 0 L) :=
        continuousOn_const.prodMk continuousOn_id
      have h1 := hcuxx.comp hmap (fun x hx => ⟨hs, hx⟩)
      have h2 := hcut.comp hmap (fun x hx => ⟨hs, hx⟩)
      have h3 := hcux.comp hmap (fun x hx => ⟨hs, hx⟩)
      have h4 := hcutx.comp hmap (fun x hx => ⟨hs, hx⟩)
      exact (h1.mul h2).add (h3.mul h4)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_x.intervalIntegrable
    rw [(hbc s hs).1, (hbc s hs).2, mul_zero, mul_zero, sub_self] at hftc
    have hmap : ContinuousOn (fun x : ℝ => (s, x)) (Set.Icc 0 L) :=
      continuousOn_const.prodMk continuousOn_id
    have h12 : IntervalIntegrable (fun x => u_xx s x * u_t s x) volume 0 L := by
      have hc : ContinuousOn (fun x => u_xx s x * u_t s x) (Set.uIcc 0 L) := by
        rw [Set.uIcc_of_le (le_of_lt hL)]
        exact (hcuxx.comp hmap (fun x hx => ⟨hs, hx⟩)).mul (hcut.comp hmap (fun x hx => ⟨hs, hx⟩))
      exact hc.intervalIntegrable
    have h34 : IntervalIntegrable (fun x => u_x s x * u_tx s x) volume 0 L := by
      have hc : ContinuousOn (fun x => u_x s x * u_tx s x) (Set.uIcc 0 L) := by
        rw [Set.uIcc_of_le (le_of_lt hL)]
        exact (hcux.comp hmap (fun x hx => ⟨hs, hx⟩)).mul (hcutx.comp hmap (fun x hx => ⟨hs, hx⟩))
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_add h12 h34] at hftc
    linarith
  -- Helper: Integrability of continuous functions on [0, t] × [0, L]
  have hrect_int : ∀ (t : ℝ), t ∈ Set.Icc 0 T →
      ∀ (F : ℝ → ℝ → ℝ), ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.Icc 0 L) →
      IntegrableOn (Function.uncurry F) (Set.uIoc 0 t ×ˢ Set.uIoc 0 L) := by
    intro t ht F hF
    have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) L) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub : Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) L ⊆ Set.Icc 0 T ×ˢ Set.Icc 0 L := by
      rw [Set.uIoc_of_le ht.1, Set.uIoc_of_le (le_of_lt hL)]
      exact Set.prod_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
        Set.Ioc_subset_Icc_self
    exact (hF.integrableOn_compact hcomp).mono_set hsub
  -- Fundamental time-evolution identities for both integrals via FTC + Fubini
  have hux_evol : ∀ t ∈ Set.Icc 0 T,
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, u_x t x ^ 2) -
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, u_x 0 x ^ 2) =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u_x s x * u_tx s x := by
    intro t ht
    have hpt : ∀ x ∈ Set.Icc 0 L,
        (1 / 2 : ℝ) * u_x t x ^ 2 - (1 / 2 : ℝ) * u_x 0 x ^ 2 =
        ∫ s in (0 : ℝ)..t, u_x s x * u_tx s x := by
      intro x hx
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun τ => (1 / 2 : ℝ) * u_x τ x ^ 2) (u_x s x * u_tx s x) s := by
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hd := ((hdu_tx s hsT x hx).pow 2).const_mul (1 / 2 : ℝ)
        have hring : (2 : ℝ)⁻¹ * (2 * u_x s x * u_tx s x) = u_x s x * u_tx s x := by ring
        simpa [hring] using hd
      have hcont_s : ContinuousOn (fun s => u_x s x * u_tx s x) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        have hmap : ContinuousOn (fun s : ℝ => (s, x)) (Set.Icc 0 t) :=
          continuousOn_id.prodMk continuousOn_const
        have hmem : ∀ s ∈ Set.Icc 0 t, (s, x) ∈ Set.Icc 0 T ×ˢ Set.Icc 0 L :=
          fun s hs => ⟨⟨hs.1, le_trans hs.2 ht.2⟩, hx⟩
        exact (hcux.comp hmap hmem).mul (hcutx.comp hmap hmem)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_s.intervalIntegrable).symm
    have hint_t : IntervalIntegrable (fun x => (1 / 2 : ℝ) * u_x t x ^ 2) volume 0 L := by
      have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc 0 L) :=
        continuousOn_const.prodMk continuousOn_id
      have hc : ContinuousOn (fun x => (1 / 2 : ℝ) * u_x t x ^ 2) (Set.uIcc 0 L) := by
        rw [Set.uIcc_of_le (le_of_lt hL)]
        exact continuousOn_const.mul ((hcux.comp hmap (fun x hx => ⟨ht, hx⟩)).pow 2)
      exact hc.intervalIntegrable
    have hint_0 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * u_x 0 x ^ 2) volume 0 L := by
      have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_of_lt hT⟩
      have hmap : ContinuousOn (fun x : ℝ => ((0 : ℝ), x)) (Set.Icc 0 L) :=
        continuousOn_const.prodMk continuousOn_id
      have hc : ContinuousOn (fun x => (1 / 2 : ℝ) * u_x 0 x ^ 2) (Set.uIcc 0 L) := by
        rw [Set.uIcc_of_le (le_of_lt hL)]
        exact continuousOn_const.mul ((hcux.comp hmap (fun x hx => ⟨h0T, hx⟩)).pow 2)
      exact hc.intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_t hint_0]
    have hcongr : ∫ x in (0 : ℝ)..L, ((1 / 2 : ℝ) * u_x t x ^ 2 - (1 / 2 : ℝ) * u_x 0 x ^ 2) =
        ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, u_x s x * u_tx s x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hL)] at hx
      exact hpt x hx
    rw [hcongr]
    exact (intervalIntegral_intervalIntegral_swap
      (hrect_int t ht (fun s x => u_x s x * u_tx s x) (hcux.mul hcutx))).symm
  have hpot_evol : ∀ t ∈ Set.Icc 0 T,
      (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)) -
        (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u 0 x| ^ (p + 1)) =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x := by
    intro t ht
    have hc_nonlin : ContinuousOn (Function.uncurry (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x))
        (Set.Icc 0 T ×ˢ Set.Icc 0 L) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ => |u q.1 q.2| ^ (p - 1)) (Set.Icc 0 T ×ˢ Set.Icc 0 L) :=
        hcu.abs.rpow_const (fun _ _ => Or.inr (by linarith))
      exact (hcu.mul h1).mul hcut
    have hpt : ∀ x ∈ Set.Icc 0 L,
        (1 / (p + 1)) * |u t x| ^ (p + 1) - (1 / (p + 1)) * |u 0 x| ^ (p + 1) =
        ∫ s in (0 : ℝ)..t, u s x * |u s x| ^ (p - 1) * u_t s x := by
      intro x hx
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun τ => (1 / (p + 1)) * |u τ x| ^ (p + 1))
            (u s x * |u s x| ^ (p - 1) * u_t s x) s := by
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hcomp := (OMA.P_mo_339246.hasDerivAt_abs_rpow_div p (u s x) hp).comp s (hdu_t s hsT x hx)
        simpa [Function.comp_def] using hcomp
      have hcont_s : ContinuousOn (fun s => u s x * |u s x| ^ (p - 1) * u_t s x) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        have hmap : ContinuousOn (fun s : ℝ => (s, x)) (Set.Icc 0 t) :=
          continuousOn_id.prodMk continuousOn_const
        exact hc_nonlin.comp hmap (fun s hs => ⟨⟨hs.1, le_trans hs.2 ht.2⟩, hx⟩)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_s.intervalIntegrable).symm
    have hint_t : IntervalIntegrable (fun x => (1 / (p + 1)) * |u t x| ^ (p + 1)) volume 0 L := by
      have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc 0 L) :=
        continuousOn_const.prodMk continuousOn_id
      have hc : ContinuousOn (fun x => (1 / (p + 1)) * |u t x| ^ (p + 1)) (Set.uIcc 0 L) := by
        rw [Set.uIcc_of_le (le_of_lt hL)]
        exact continuousOn_const.mul
          ((hcu.comp hmap (fun x hx => ⟨ht, hx⟩)).abs.rpow_const (fun _ _ => Or.inr (by linarith)))
      exact hc.intervalIntegrable
    have hint_0 : IntervalIntegrable (fun x => (1 / (p + 1)) * |u 0 x| ^ (p + 1)) volume 0 L := by
      have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_of_lt hT⟩
      have hmap : ContinuousOn (fun x : ℝ => ((0 : ℝ), x)) (Set.Icc 0 L) :=
        continuousOn_const.prodMk continuousOn_id
      have hc : ContinuousOn (fun x => (1 / (p + 1)) * |u 0 x| ^ (p + 1)) (Set.uIcc 0 L) := by
        rw [Set.uIcc_of_le (le_of_lt hL)]
        exact continuousOn_const.mul
          ((hcu.comp hmap (fun x hx => ⟨h0T, hx⟩)).abs.rpow_const (fun _ _ => Or.inr (by linarith)))
      exact hc.intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_t hint_0]
    have hcongr : ∫ x in (0 : ℝ)..L,
          ((1 / (p + 1)) * |u t x| ^ (p + 1) - (1 / (p + 1)) * |u 0 x| ^ (p + 1)) =
        ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, u s x * |u s x| ^ (p - 1) * u_t s x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hL)] at hx
      exact hpt x hx
    rw [hcongr]
    exact (intervalIntegral_intervalIntegral_swap
      (hrect_int t ht (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x) hc_nonlin)).symm
  -- Part 2: Energy dissipation law
  have hJ_diss : ∀ t ∈ Set.Icc 0 T,
      J t = J 0 - ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u_t s x ^ 2 := by
    intro t ht
    have hsub : J t - J 0 =
        (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u_x s x * u_tx s x) -
        (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x) := by
      have h1 := hux_evol t ht
      have h2 := hpot_evol t ht
      simp only [J]
      linarith
    have houter1 : IntervalIntegrable (fun s => ∫ x in (0 : ℝ)..L, u_x s x * u_tx s x) volume 0 t := by
      rw [intervalIntegrable_iff]
      have h := hrect_int t ht (fun s x => u_x s x * u_tx s x) (hcux.mul hcutx)
      have h1 : Integrable (Function.uncurry (fun s x => u_x s x * u_tx s x))
          ((volume.restrict (Set.uIoc 0 t)).prod (volume.restrict (Set.uIoc 0 L))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h2 := h1.integral_prod_left
      have h3 : (fun s => ∫ x in (0 : ℝ)..L, u_x s x * u_tx s x) =
          (fun s => ∫ x, u_x s x * u_tx s x ∂volume.restrict (Set.uIoc 0 L)) := by
        ext s; rw [intervalIntegral.integral_of_le (le_of_lt hL), Set.uIoc_of_le (le_of_lt hL)]
      rwa [h3]
    have hc_nonlin : ContinuousOn (Function.uncurry (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x))
        (Set.Icc 0 T ×ˢ Set.Icc 0 L) :=
      (hcu.mul (hcu.abs.rpow_const (fun _ _ => Or.inr (by linarith)))).mul hcut
    have houter2 : IntervalIntegrable
        (fun s => ∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x) volume 0 t := by
      rw [intervalIntegrable_iff]
      have h := hrect_int t ht (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x) hc_nonlin
      have h1 : Integrable (Function.uncurry (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x))
          ((volume.restrict (Set.uIoc 0 t)).prod (volume.restrict (Set.uIoc 0 L))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h2 := h1.integral_prod_left
      have h3 : (fun s => ∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x) =
          (fun s => ∫ x, u s x * |u s x| ^ (p - 1) * u_t s x ∂volume.restrict (Set.uIoc 0 L)) := by
        ext s; rw [intervalIntegral.integral_of_le (le_of_lt hL), Set.uIoc_of_le (le_of_lt hL)]
      rwa [h3]
    rw [← intervalIntegral.integral_sub houter1 houter2] at hsub
    have hcongr : ∫ s in (0 : ℝ)..t,
          ((∫ x in (0 : ℝ)..L, u_x s x * u_tx s x) -
            (∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x)) =
        ∫ s in (0 : ℝ)..t, -(∫ x in (0 : ℝ)..L, u_t s x ^ 2) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
      dsimp only
      rw [hibp s hsT]
      have hmap : ContinuousOn (fun x : ℝ => (s, x)) (Set.Icc 0 L) :=
        continuousOn_const.prodMk continuousOn_id
      have hint_xx : IntervalIntegrable (fun x => u_xx s x * u_t s x) volume 0 L := by
        have hc : ContinuousOn (fun x => u_xx s x * u_t s x) (Set.uIcc 0 L) := by
          rw [Set.uIcc_of_le (le_of_lt hL)]
          exact (hcuxx.comp hmap (fun x hx => ⟨hsT, hx⟩)).mul (hcut.comp hmap (fun x hx => ⟨hsT, hx⟩))
        exact hc.intervalIntegrable
      have hint_nl : IntervalIntegrable (fun x => u s x * |u s x| ^ (p - 1) * u_t s x) volume 0 L := by
        have hc : ContinuousOn (fun x => u s x * |u s x| ^ (p - 1) * u_t s x) (Set.uIcc 0 L) := by
          rw [Set.uIcc_of_le (le_of_lt hL)]
          exact hc_nonlin.comp hmap (fun x hx => ⟨hsT, hx⟩)
        exact hc.intervalIntegrable
      have hsum : (∫ x in (0 : ℝ)..L, u_xx s x * u_t s x) +
            (∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x) =
          ∫ x in (0 : ℝ)..L, u_t s x ^ 2 := by
        rw [← intervalIntegral.integral_add hint_xx hint_nl]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt hL)] at hx
        have hpe := hpde s hsT x hx
        dsimp only
        rw [← hpe]
        ring
      linarith
    rw [hcongr, intervalIntegral.integral_neg] at hsub
    linarith
  -- Part 3 & 4: Continuity of J and I on [0, T]
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := ⟨le_of_lt hT, le_rfl⟩
  have hJ_cont : ContinuousOn J (Set.Icc 0 T) := by
    have hout : IntervalIntegrable (fun s => ∫ x in (0 : ℝ)..L, u_t s x ^ 2) volume 0 T := by
      rw [intervalIntegrable_iff]
      have hc2 : ContinuousOn (Function.uncurry (fun s x => u_t s x ^ 2)) (Set.Icc 0 T ×ˢ Set.Icc 0 L) :=
        hcut.pow 2
      have h := hrect_int T hT_mem (fun s x => u_t s x ^ 2) hc2
      have h1 : Integrable (Function.uncurry (fun s x => u_t s x ^ 2))
          ((volume.restrict (Set.uIoc 0 T)).prod (volume.restrict (Set.uIoc 0 L))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h2 := h1.integral_prod_left
      have h3 : (fun s => ∫ x in (0 : ℝ)..L, u_t s x ^ 2) =
          (fun s => ∫ x, u_t s x ^ 2 ∂volume.restrict (Set.uIoc 0 L)) := by
        ext s; rw [intervalIntegral.integral_of_le (le_of_lt hL), Set.uIoc_of_le (le_of_lt hL)]
      rwa [h3]
    have hc : ContinuousOn (fun t => J 0 - ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u_t s x ^ 2)
        (Set.Icc 0 T) :=
      continuousOn_const.sub (OMA.P_mo_339246.continuousOn_primitive_Icc hT hout)
    exact hc.congr (fun t ht => hJ_diss t ht)
  have hpot_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)) (Set.Icc 0 T) := by
    have hc_nonlin : ContinuousOn (Function.uncurry (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x))
        (Set.Icc 0 T ×ˢ Set.Icc 0 L) :=
      (hcu.mul (hcu.abs.rpow_const (fun _ _ => Or.inr (by linarith)))).mul hcut
    have hout : IntervalIntegrable
        (fun s => ∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x) volume 0 T := by
      rw [intervalIntegrable_iff]
      have h := hrect_int T hT_mem (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x) hc_nonlin
      have h1 : Integrable (Function.uncurry (fun s x => u s x * |u s x| ^ (p - 1) * u_t s x))
          ((volume.restrict (Set.uIoc 0 T)).prod (volume.restrict (Set.uIoc 0 L))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h2 := h1.integral_prod_left
      have h3 : (fun s => ∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x) =
          (fun s => ∫ x, u s x * |u s x| ^ (p - 1) * u_t s x ∂volume.restrict (Set.uIoc 0 L)) := by
        ext s; rw [intervalIntegral.integral_of_le (le_of_lt hL), Set.uIoc_of_le (le_of_lt hL)]
      rwa [h3]
    have hc : ContinuousOn
        (fun t => (∫ x in (0 : ℝ)..L, |u 0 x| ^ (p + 1)) +
          (p + 1) * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, u s x * |u s x| ^ (p - 1) * u_t s x)
        (Set.Icc 0 T) :=
      continuousOn_const.add (continuousOn_const.mul (OMA.P_mo_339246.continuousOn_primitive_Icc hT hout))
    refine hc.congr (fun t ht => ?_)
    have hpe := hpot_evol t ht
    have hmul := congr_arg (fun z => (p + 1) * z) hpe
    have hsimp : (p + 1) *
        ((1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)) -
          (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u 0 x| ^ (p + 1))) =
        (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)) - (∫ x in (0 : ℝ)..L, |u 0 x| ^ (p + 1)) := by
      field_simp [hp1]
    linarith
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hc : ContinuousOn
        (fun t => 2 * J t - ((p - 1) / (p + 1)) * (∫ x in (0 : ℝ)..L, |u t x| ^ (p + 1)))
        (Set.Icc 0 T) :=
      (continuousOn_const.mul hJ_cont).sub (continuousOn_const.mul hpot_cont)
    exact hc.congr (fun t ht => hI_eq t ht)
  exact ⟨hI_eq, hJ_diss, hJ_cont, hI_cont⟩
