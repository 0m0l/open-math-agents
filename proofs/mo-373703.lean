import OMAStatements.S_mo_373703
import Mathlib

open Real MeasureTheory OMA.S_mo_373703

private lemma poincare_1d_dirichlet (g : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) (hL0 : g L = 0) :
    (∫ x in (0 : ℝ)..L, (g x) ^ 2) ≤ (L ^ 2 / 8) * ∫ x in (0 : ℝ)..L, (deriv g x) ^ 2 := by
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hcs_int : ∀ a b : ℝ, a ≤ b →
      (∫ s in a..b, deriv g s) ^ 2 ≤ (b - a) * ∫ s in a..b, (deriv g s) ^ 2 := by
    intro a b hab
    have hquad : ∀ r : ℝ,
        0 ≤ (∫ s in a..b, (deriv g s) ^ 2) - 2 * r * (∫ s in a..b, deriv g s) + r ^ 2 * (b - a) := by
      intro r
      have hnn : 0 ≤ ∫ s in a..b, (deriv g s - r) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
      have hexp : ∫ s in a..b, (deriv g s - r) ^ 2 =
          (∫ s in a..b, (deriv g s) ^ 2) - 2 * r * (∫ s in a..b, deriv g s) + r ^ 2 * (b - a) := by
        have h1 : (fun s => (deriv g s - r) ^ 2) =
            fun s => (deriv g s) ^ 2 + (-(2 * r) * deriv g s + r ^ 2) := by ext s; ring
        rw [h1,
          intervalIntegral.integral_add (f := fun s => (deriv g s) ^ 2)
            (g := fun s => -(2 * r) * deriv g s + r ^ 2)
            ((hgc.pow 2).intervalIntegrable a b)
            (((hgc.const_mul _).add continuous_const).intervalIntegrable a b),
          intervalIntegral.integral_add (f := fun s => -(2 * r) * deriv g s)
            (g := fun _ => r ^ 2)
            ((hgc.const_mul _).intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith
    by_cases hba : b - a = 0
    · have : a = b := by linarith
      subst this; simp
    · have hbp : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
      have h := hquad ((∫ s in a..b, deriv g s) / (b - a))
      have hsimp : (∫ s in a..b, (deriv g s) ^ 2) -
          2 * ((∫ s in a..b, deriv g s) / (b - a)) * (∫ s in a..b, deriv g s) +
          ((∫ s in a..b, deriv g s) / (b - a)) ^ 2 * (b - a) =
          (∫ s in a..b, (deriv g s) ^ 2) - (∫ s in a..b, deriv g s) ^ 2 / (b - a) := by
        field_simp [hbp.ne']; ring
      rw [hsimp] at h
      have hle : (∫ s in a..b, deriv g s) ^ 2 / (b - a) ≤ ∫ s in a..b, (deriv g s) ^ 2 := by linarith
      rwa [div_le_iff₀ hbp, mul_comm] at hle
  have hleft_pt : ∀ x ∈ Set.Icc (0 : ℝ) (L / 2),
      (g x) ^ 2 ≤ x * ∫ s in (0 : ℝ)..(L / 2), (deriv g s) ^ 2 := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hgd s).hasDerivAt) (hgc.intervalIntegrable 0 x)
    rw [h0, sub_zero] at hftc
    calc (g x) ^ 2 = (∫ s in (0 : ℝ)..x, deriv g s) ^ 2 := by rw [hftc]
      _ ≤ (x - 0) * ∫ s in (0 : ℝ)..x, (deriv g s) ^ 2 := hcs_int 0 x hx.1
      _ ≤ x * ∫ s in (0 : ℝ)..(L / 2), (deriv g s) ^ 2 := by
          rw [sub_zero]
          refine mul_le_mul_of_nonneg_left ?_ hx.1
          have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun s => (deriv g s) ^ 2)
            ((hgc.pow 2).intervalIntegrable 0 x) ((hgc.pow 2).intervalIntegrable x (L / 2))
          have hnn : 0 ≤ ∫ s in x..(L / 2), (deriv g s) ^ 2 :=
            intervalIntegral.integral_nonneg hx.2 fun s _ => sq_nonneg (deriv g s)
          linarith
  have hright_pt : ∀ x ∈ Set.Icc (L / 2) L,
      (g x) ^ 2 ≤ (L - x) * ∫ s in (L / 2)..L, (deriv g s) ^ 2 := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hgd s).hasDerivAt) (hgc.intervalIntegrable x L)
    rw [hL0, zero_sub] at hftc
    calc (g x) ^ 2 = (∫ s in x..L, deriv g s) ^ 2 := by rw [hftc]; ring
      _ ≤ (L - x) * ∫ s in x..L, (deriv g s) ^ 2 := hcs_int x L hx.2
      _ ≤ (L - x) * ∫ s in (L / 2)..L, (deriv g s) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hx.2)
          have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (f := fun s => (deriv g s) ^ 2)
            ((hgc.pow 2).intervalIntegrable (L / 2) x) ((hgc.pow 2).intervalIntegrable x L)
          have hnn : 0 ≤ ∫ s in (L / 2)..x, (deriv g s) ^ 2 :=
            intervalIntegral.integral_nonneg hx.1 fun s _ => sq_nonneg (deriv g s)
          linarith
  have hI1 : ∫ x in (0 : ℝ)..(L / 2), (g x) ^ 2 ≤
      (L ^ 2 / 8) * ∫ s in (0 : ℝ)..(L / 2), (deriv g s) ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (a := 0) (b := L / 2) (f := fun x => (g x) ^ 2)
      (g := fun x => x * ∫ s in (0 : ℝ)..(L / 2), (deriv g s) ^ 2)
      (by linarith)
      ((hg.continuous.pow 2).intervalIntegrable 0 (L / 2))
      ((continuous_id.mul_const _).intervalIntegrable 0 (L / 2)) hleft_pt
    have hev : ∫ x in (0 : ℝ)..(L / 2), x * (∫ s in (0 : ℝ)..(L / 2), (deriv g s) ^ 2) =
        (L ^ 2 / 8) * ∫ s in (0 : ℝ)..(L / 2), (deriv g s) ^ 2 := by
      rw [intervalIntegral.integral_mul_const]
      have hid : ∫ x in (0 : ℝ)..(L / 2), x = (L / 2) ^ 2 / 2 := by
        simp [integral_id]
      rw [hid]; ring
    linarith
  have hI2 : ∫ x in (L / 2)..L, (g x) ^ 2 ≤
      (L ^ 2 / 8) * ∫ s in (L / 2)..L, (deriv g s) ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (a := L / 2) (b := L) (f := fun x => (g x) ^ 2)
      (g := fun x => (L - x) * ∫ s in (L / 2)..L, (deriv g s) ^ 2)
      (by linarith)
      ((hg.continuous.pow 2).intervalIntegrable (L / 2) L)
      (((continuous_const.sub continuous_id).mul_const _).intervalIntegrable (L / 2) L) hright_pt
    have hev : ∫ x in (L / 2)..L, (L - x) * (∫ s in (L / 2)..L, (deriv g s) ^ 2) =
        (L ^ 2 / 8) * ∫ s in (L / 2)..L, (deriv g s) ^ 2 := by
      rw [intervalIntegral.integral_mul_const]
      have hsub : ∫ x in (L / 2)..L, (L - x) = L ^ 2 / 8 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x => L * x - x ^ 2 / 2) (f' := fun x => L - x)
          (fun x _ =>
            (((hasDerivAt_id x).const_mul L).fun_sub
              ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num))
          ((continuous_const.sub continuous_id).intervalIntegrable (L / 2) L)
        linarith
      rw [hsub]
    linarith
  have hspg := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun x => (g x) ^ 2)
    ((hg.continuous.pow 2).intervalIntegrable 0 (L / 2))
    ((hg.continuous.pow 2).intervalIntegrable (L / 2) L)
  have hspd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := fun x => (deriv g x) ^ 2)
    ((hgc.pow 2).intervalIntegrable 0 (L / 2))
    ((hgc.pow 2).intervalIntegrable (L / 2) L)
  rw [← hspg, ← hspd]; linarith

private lemma heatEnergy_hasDerivAt (w V : ℝ → ℝ → ℝ) (L T t : ℝ)
    (hL : 0 < L) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hw : ContDiff ℝ 2 (Function.uncurry w))
    (hpde : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L,
      deriv (fun r => w r x) s -
        deriv (fun z => deriv (fun r => w s r) z) x + V s x * w s x = 0)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) T, w s 0 = 0 ∧ w s L = 0)
    (hV : Continuous (Function.uncurry V)) :
    HasDerivAt (heatEnergy w L)
      (-(∫ x in (0 : ℝ)..L, (deriv (fun z => w t z) x) ^ 2) -
        ∫ x in (0 : ℝ)..L, V t x * (w t x) ^ 2) t := by
  let W : ℝ × ℝ → ℝ := Function.uncurry w
  have hW1 : ContDiff ℝ 1 W := hw.of_le (by norm_num)
  have hwt_eq : ∀ s x, deriv (fun r => w r x) s = fderiv ℝ W (s, x) (1, 0) := fun s x => by
    have h := (hW1.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    exact (show HasDerivAt (fun r => w r x) (fderiv ℝ W (s, x) (1, 0)) s from h).deriv
  have hwt_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ W p (1, 0)) :=
    (hW1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hderiv_pt : ∀ s x, HasDerivAt (fun r => (w r x) ^ 2) (2 * w s x * fderiv ℝ W (s, x) (1, 0)) s := by
    intro s x
    have h1 : HasDerivAt (fun r => w r x) (fderiv ℝ W (s, x) (1, 0)) s := by
      have hg : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      exact ((hW1.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s hg)
    exact (h1.pow 2).congr_deriv (by ring)
  let F' : ℝ × ℝ → ℝ := fun p => 2 * W p * fderiv ℝ W p (1, 0)
  have hF'_cont : Continuous F' := (continuous_const.mul hW1.continuous).mul hwt_cont
  have hK : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => (w s x) ^ 2) (F' := fun s x => F' (s, x))
    (bound := fun _ => max M 0)
    (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s =>
      ((hW1.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
    (((hW1.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable 0 L)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s hs => by
      have hs_mem : s ∈ Set.Icc (t - 1) (t + 1) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; constructor <;> linarith
      have hx_mem : x ∈ Set.Icc 0 L := by
        rw [Set.uIoc_of_le hL.le] at hx; exact ⟨hx.1.le, hx.2⟩
      exact le_trans (hM (s, x) ⟨hs_mem, hx_mem⟩) (le_max_left _ _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ s _ => hderiv_pt s x)).2
  have hhalf := hleib.const_mul (1 / 2 : ℝ)
  have hwt_slice : ContDiff ℝ 2 (fun x => w t x) := hw.comp (contDiff_const.prodMk contDiff_id)
  have hwt1 : ContDiff ℝ 1 (fun x => w t x) := hwt_slice.of_le (by norm_num)
  have hwx_d : Differentiable ℝ (deriv (fun x => w t x)) :=
    (contDiff_succ_iff_deriv.mp hwt_slice).2.2.differentiable one_ne_zero
  have hwx_c : Continuous (deriv (fun x => w t x)) := hwt1.continuous_deriv le_rfl
  have hwxx_c : Continuous (deriv (deriv (fun x => w t x))) :=
    (contDiff_succ_iff_deriv.mp hwt_slice).2.2.continuous_deriv le_rfl
  have hibp : ∫ x in (0 : ℝ)..L, w t x * deriv (deriv (fun x => w t x)) x =
      -(∫ x in (0 : ℝ)..L, (deriv (fun x => w t x) x) ^ 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => w t x * deriv (fun z => w t z) x)
      (f' := fun x => (deriv (fun z => w t z) x) ^ 2 + w t x * deriv (fun z => deriv (fun r => w t r) z) x)
      (fun x _ =>
        (((hwt1.differentiable one_ne_zero x).hasDerivAt).fun_mul (hwx_d x).hasDerivAt).congr_deriv (by ring))
      (((hwx_c.pow 2).add (hwt_slice.continuous.mul hwxx_c)).intervalIntegrable 0 L)
    rw [(hbd t ht).1, (hbd t ht).2] at hftc
    simp only [zero_mul, sub_self] at hftc
    have hadd := intervalIntegral.integral_add (μ := volume)
      (f := fun x => (deriv (fun z => w t z) x) ^ 2)
      (g := fun x => w t x * deriv (deriv (fun z => w t z)) x)
      ((hwx_c.pow 2).intervalIntegrable 0 L)
      ((hwt_slice.continuous.mul hwxx_c).intervalIntegrable 0 L)
    linarith
  have hrew : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, F' (t, x) =
      -(∫ x in (0 : ℝ)..L, (deriv (fun z => w t z) x) ^ 2) -
        ∫ x in (0 : ℝ)..L, V t x * (w t x) ^ 2 := by
    have hpt : Set.EqOn (fun x => F' (t, x))
        (fun x => 2 * (w t x * deriv (fun z => deriv (fun r => w t r) z) x) - 2 * (V t x * (w t x) ^ 2))
        (Set.uIcc 0 L) := by
      intro x hx
      rw [Set.uIcc_of_le hL.le] at hx
      dsimp only [F', W]
      rw [← hwt_eq t x]
      change 2 * w t x * deriv (fun r => w r x) t =
        2 * (w t x * deriv (fun z => deriv (fun r => w t r) z) x) - 2 * (V t x * (w t x) ^ 2)
      have hp : deriv (fun r => w r x) t = deriv (fun z => deriv (fun r => w t r) z) x - V t x * w t x := by linarith [hpde t ht x hx]
      rw [hp]; ring
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_sub
        (f := fun x => 2 * (w t x * deriv (fun z => deriv (fun r => w t r) z) x))
        (g := fun x => 2 * (V t x * (w t x) ^ 2))
        (((hwt_slice.continuous.mul hwxx_c).const_mul 2).intervalIntegrable 0 L)
        ((((hV.comp (continuous_const.prodMk continuous_id)).mul (hwt_slice.continuous.pow 2)).const_mul 2).intervalIntegrable 0 L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp]
    ring
  rw [hrew] at hhalf
  exact hhalf

theorem OMA.solution : type_of% @OMA.S_mo_373703.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Energy identity, Grönwall bound, and uniqueness
    intro w V L T M hL hT hM hw hV hpde hbd hVlow
    have hE_d : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => Real.exp (-(2 * M * s)) * heatEnergy w L s)
          (Real.exp (-(2 * M * t)) *
            (-(∫ x in (0 : ℝ)..L, (deriv (fun z => w t z) x) ^ 2) -
              (∫ x in (0 : ℝ)..L, V t x * (w t x) ^ 2) -
              2 * M * heatEnergy w L t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => Real.exp (-(2 * M * s)))
          (Real.exp (-(2 * M * t)) * (-(2 * M))) t :=
        ((((hasDerivAt_id t).const_mul (2 * M)).neg).exp).congr_deriv (by simp only [id_eq, Pi.neg_apply]; ring)
      exact (h1.fun_mul (heatEnergy_hasDerivAt w V L T t hL ht hw hpde hbd hV)).congr_deriv (by ring)
    have hanti : AntitoneOn (fun s => Real.exp (-(2 * M * s)) * heatEnergy w L s) (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht => (hE_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hE_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' : t ∈ Set.Icc 0 T := interior_subset ht
          rw [(hE_d t ht').deriv]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
          have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, (deriv (fun z => w t z) x) ^ 2 :=
            intervalIntegral.integral_nonneg hL.le fun x _ => sq_nonneg _
          have h2 : -M * (∫ x in (0 : ℝ)..L, (w t x) ^ 2) ≤
              ∫ x in (0 : ℝ)..L, V t x * (w t x) ^ 2 := by
            have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => -M * (w t x) ^ 2) (g := fun x => V t x * (w t x) ^ 2) hL.le
              ((((hw.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)).pow 2).const_mul (-M)).intervalIntegrable 0 L)
              (((hV.comp (continuous_const.prodMk continuous_id)).mul
                ((hw.continuous.comp (continuous_const.prodMk continuous_id)).pow 2)).intervalIntegrable 0 L)
              (fun x hx => mul_le_mul_of_nonneg_right (hVlow t ht' x hx) (sq_nonneg _))
            rwa [intervalIntegral.integral_const_mul] at hm
          unfold heatEnergy; linarith)
    have hgron : ∀ t ∈ Set.Icc (0 : ℝ) T,
        heatEnergy w L t ≤ Real.exp (2 * M * t) * heatEnergy w L 0 := by
      intro t ht
      have hle := hanti ⟨le_rfl, hT.le⟩ ht ht.1
      simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hle
      have := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (2 * M * t))
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
      exact this
    refine ⟨hgron, ?_⟩
    intro h0 t ht x hx
    have hE0 : heatEnergy w L 0 = 0 := by
      unfold heatEnergy
      have : Set.EqOn (fun y => (w 0 y) ^ 2) 0 (Set.uIcc 0 L) := fun y hy => by
        rw [Set.uIcc_of_le hL.le] at hy; simp [h0 y hy]
      simp [intervalIntegral.integral_congr this]
    have hEt : heatEnergy w L t = 0 :=
      le_antisymm (by have := hgron t ht; rwa [hE0, mul_zero] at this)
        (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun y _ => sq_nonneg _))
    have hint0 : ∫ y in (0 : ℝ)..L, (w t y) ^ 2 = 0 := by unfold heatEnergy at hEt; linarith
    have hgc : Continuous (fun y => (w t y) ^ 2) :=
      (hw.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
    by_contra hne
    have hpos : 0 < (w t x) ^ 2 := sq_pos_of_ne_zero hne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hgc.continuousAt.eventually (lt_mem_nhds (by linarith : (w t x) ^ 2 / 2 < (w t x) ^ 2)))
    let a := max 0 (x - δ / 2)
    let b := min L (x + δ / 2)
    have hab : a < b := by
      dsimp only [a, b]; simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨hL, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    have hge : (b - a) * ((w t x) ^ 2 / 2) ≤ ∫ y in a..b, (w t y) ^ 2 := by
      have := intervalIntegral.integral_mono_on (μ := volume) hab.le
        (continuous_const.intervalIntegrable a b) (hgc.intervalIntegrable a b)
        (fun y hy => by
          have hd : dist y x < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [le_trans (le_max_right 0 (x - δ / 2)) hy.1,
                                       le_trans hy.2 (min_le_right L (x + δ / 2))]
          exact (hball hd).le)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using this
    have hsp : ∫ y in (0 : ℝ)..L, (w t y) ^ 2 =
        (∫ y in (0 : ℝ)..a, (w t y) ^ 2) + (∫ y in a..b, (w t y) ^ 2) + (∫ y in b..L, (w t y) ^ 2) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable 0 a) (hgc.intervalIntegrable a b),
        intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable 0 b) (hgc.intervalIntegrable b L)]
    have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..a, (w t y) ^ 2 := intervalIntegral.integral_nonneg (le_max_left 0 (x - δ / 2)) fun y _ => sq_nonneg (w t y)
    have hnn3 : 0 ≤ ∫ y in b..L, (w t y) ^ 2 := intervalIntegral.integral_nonneg (min_le_left L (x + δ / 2)) fun y _ => sq_nonneg (w t y)
    linarith [hnn1, hnn3,
              mul_pos (sub_pos.mpr hab) (by linarith : 0 < (w t x) ^ 2 / 2)]
  · -- (2a) Elementary 1D Dirichlet Poincaré inequality
    exact poincare_1d_dirichlet
  · -- (2b) Exponential decay for V ≥ 0
    intro w V L T hL hT hw hV hpde hbd hVnn
    set α : ℝ := 16 / L ^ 2
    have hE_d : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => Real.exp (α * s) * heatEnergy w L s)
          (Real.exp (α * t) *
            (-(∫ x in (0 : ℝ)..L, (deriv (fun z => w t z) x) ^ 2) -
              (∫ x in (0 : ℝ)..L, V t x * (w t x) ^ 2) +
              α * heatEnergy w L t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * t) * α) t :=
        (((hasDerivAt_id t).const_mul α).exp).congr_deriv (by simp only [id_eq]; ring)
      exact (h1.fun_mul (heatEnergy_hasDerivAt w V L T t hL ht hw hpde hbd hV)).congr_deriv (by ring)
    have hanti : AntitoneOn (fun s => Real.exp (α * s) * heatEnergy w L s) (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht => (hE_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hE_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' : t ∈ Set.Icc 0 T := interior_subset ht
          rw [(hE_d t ht').deriv]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
          have hpoinc := poincare_1d_dirichlet (fun x => w t x) L hL
            ((hw.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num))
            (hbd t ht').1 (hbd t ht').2
          have hVint : 0 ≤ ∫ x in (0 : ℝ)..L, V t x * (w t x) ^ 2 :=
            intervalIntegral.integral_nonneg hL.le fun x hx =>
              mul_nonneg (hVnn t ht' x hx) (sq_nonneg _)
          have hαE : α * heatEnergy w L t ≤ ∫ x in (0 : ℝ)..L, (deriv (fun z => w t z) x) ^ 2 := by
            unfold heatEnergy; dsimp only [α]
            have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
            have hmul := mul_le_mul_of_nonneg_left hpoinc (by positivity : 0 ≤ 8 / L ^ 2)
            have hrw1 : 8 / L ^ 2 * (L ^ 2 / 8 * ∫ x in (0 : ℝ)..L, deriv (fun z => w t z) x ^ 2) =
                ∫ x in (0 : ℝ)..L, deriv (fun z => w t z) x ^ 2 := by field_simp [hL2.ne']
            have hrw2 : α * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (w t x) ^ 2) =
                8 / L ^ 2 * ∫ x in (0 : ℝ)..L, (w t x) ^ 2 := by dsimp only [α]; ring
            linarith
          linarith)
    intro t ht
    have hle := hanti ⟨le_rfl, hT.le⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-(α * t)))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    have heq_a : -(α * t) = -(16 * t / L ^ 2) := by dsimp only [α]; ring
    rwa [heq_a] at this
  · -- (3) Duhamel modal ODE and parabolic H¹-gain estimate
    intro lam T c hlam hT hc
    have hrew : ∀ t : ℝ, duhamel lam c t =
        Real.exp (-(lam * t)) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * c s := by
      intro t
      unfold duhamel
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hd : ∀ t : ℝ, HasDerivAt (duhamel lam c) (c t - lam * duhamel lam c t) t := by
      intro t
      have heq : duhamel lam c = fun r =>
          Real.exp (-(lam * r)) * ∫ s in (0 : ℝ)..r, Real.exp (lam * s) * c s := funext hrew
      rw [heq]
      have h1 : HasDerivAt (fun r => Real.exp (-(lam * r))) (Real.exp (-(lam * t)) * (-lam)) t :=
        ((((hasDerivAt_id t).const_mul lam).neg).exp).congr_deriv (by simp only [id_eq, Pi.neg_apply]; ring)
      have hg_cont : Continuous (fun s => Real.exp (lam * s) * c s) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
      have h2 := intervalIntegral.integral_hasDerivAt_right (f := fun s => Real.exp (lam * s) * c s)
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (nhds t)) hg_cont.continuousAt
      refine (h1.fun_mul h2).congr_deriv ?_
      have hcancel : Real.exp (-(lam * t)) * (Real.exp (lam * t) * c t) = c t := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      dsimp only; linarith
    refine ⟨by simp [duhamel], hd, ?_⟩
    have hv_cont : Continuous (duhamel lam c) := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (duhamel lam c t) ^ 2)
      (f' := fun t => 2 * duhamel lam c t * (c t - lam * duhamel lam c t))
      (fun t _ => ((hd t).pow 2).congr_deriv (by ring))
      (((continuous_const.mul hv_cont).mul (hc.sub (continuous_const.mul hv_cont))).intervalIntegrable 0 T)
    simp only [show duhamel lam c 0 = 0 by simp [duhamel], ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero] at hftc
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
        2 * duhamel lam c t * (c t - lam * duhamel lam c t) ≤
        (1 / lam) * (c t) ^ 2 - lam * (duhamel lam c t) ^ 2 := by
      intro t _
      have hsq : 0 ≤ (lam * duhamel lam c t - c t) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq hlam.le
      have : (lam * duhamel lam c t - c t) ^ 2 / lam =
          lam * (duhamel lam c t) ^ 2 - 2 * duhamel lam c t * c t + (1 / lam) * (c t) ^ 2 := by
        field_simp [hlam.ne']; ring
      linarith
    have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => 2 * duhamel lam c t * (c t - lam * duhamel lam c t)) (g := fun t => (1 / lam) * (c t) ^ 2 - lam * (duhamel lam c t) ^ 2) hT.le
      (((continuous_const.mul hv_cont).mul (hc.sub (continuous_const.mul hv_cont))).intervalIntegrable 0 T)
      ((((hc.pow 2).const_mul (1 / lam)).sub ((hv_cont.pow 2).const_mul lam)).intervalIntegrable 0 T)
      hpt
    rw [intervalIntegral.integral_sub (f := fun t => (1 / lam) * (c t) ^ 2) (g := fun t => lam * (duhamel lam c t) ^ 2)
        (((hc.pow 2).const_mul (1 / lam)).intervalIntegrable 0 T)
        (((hv_cont.pow 2).const_mul lam).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    linarith
  · -- (4) Explicit exponential lateral-boundary mode solution
    intro c L hc hL
    dsimp only
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hsinh_ne : Real.sinh (Real.sqrt c * L) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos hsc hL)).ne'
    refine ⟨fun t => ⟨by simp [mul_div_cancel_right₀ _ hsinh_ne], by simp⟩, fun t x => ?_⟩
    have hdt : HasDerivAt
        (fun s => Real.exp (c * s) * Real.sinh (Real.sqrt c * (L - x)) / Real.sinh (Real.sqrt c * L))
        (c * Real.exp (c * t) * Real.sinh (Real.sqrt c * (L - x)) / Real.sinh (Real.sqrt c * L)) t := by
      have he : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t :=
        (((hasDerivAt_id t).const_mul c).exp).congr_deriv (by simp only [id_eq]; ring)
      exact ((he.mul_const _).div_const _).congr_deriv (by ring)
    have hdx : ∀ y : ℝ, HasDerivAt
        (fun r => Real.exp (c * t) * Real.sinh (Real.sqrt c * (L - r)) / Real.sinh (Real.sqrt c * L))
        (-Real.sqrt c * Real.exp (c * t) * Real.cosh (Real.sqrt c * (L - y)) /
          Real.sinh (Real.sqrt c * L)) y := by
      intro y
      have hl : HasDerivAt (fun r => Real.sqrt c * (L - r)) (-Real.sqrt c) y :=
        (((hasDerivAt_id y).const_sub L).const_mul (Real.sqrt c)).congr_deriv (by ring)
      exact ((hl.sinh.const_mul (Real.exp (c * t))).div_const (Real.sinh (Real.sqrt c * L))).congr_deriv (by ring)
    have heq_dx : (fun z => deriv
        (fun r => Real.exp (c * t) * Real.sinh (Real.sqrt c * (L - r)) / Real.sinh (Real.sqrt c * L)) z) =
        fun z => -Real.sqrt c * Real.exp (c * t) * Real.cosh (Real.sqrt c * (L - z)) /
          Real.sinh (Real.sqrt c * L) := funext fun z => (hdx z).deriv
    have hdxx : HasDerivAt
        (fun z => -Real.sqrt c * Real.exp (c * t) * Real.cosh (Real.sqrt c * (L - z)) /
          Real.sinh (Real.sqrt c * L))
        (c * Real.exp (c * t) * Real.sinh (Real.sqrt c * (L - x)) / Real.sinh (Real.sqrt c * L)) x := by
      have hl : HasDerivAt (fun z => Real.sqrt c * (L - z)) (-Real.sqrt c) x :=
        (((hasDerivAt_id x).const_sub L).const_mul (Real.sqrt c)).congr_deriv (by ring)
      refine ((hl.cosh.const_mul (-Real.sqrt c * Real.exp (c * t))).div_const
        (Real.sinh (Real.sqrt c * L))).congr_deriv ?_
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hnum : -Real.sqrt c * Real.exp (c * t) * (Real.sinh (Real.sqrt c * (L - x)) * -Real.sqrt c) =
          Real.sqrt c ^ 2 * Real.exp (c * t) * Real.sinh (Real.sqrt c * (L - x)) := by ring
      rw [hnum, hsq]
    rw [hdt.deriv, heq_dx, hdxx.deriv, sub_self]
