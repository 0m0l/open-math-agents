import OMAStatements.S_mo_245767
import Mathlib

open Filter MeasureTheory OMA.S_mo_245767

private lemma deriv2_log_sum_sq (a x : ℝ) (hp : 0 < x ^ 2 + a) :
    deriv (deriv (fun s : ℝ => Real.log (s ^ 2 + a))) x =
    2 * (a - x ^ 2) / (x ^ 2 + a) ^ 2 := by
  have hd1 : ∀ s : ℝ, 0 < s ^ 2 + a →
      deriv (fun u : ℝ => Real.log (u ^ 2 + a)) s = 2 * s / (s ^ 2 + a) := by
    intro s hs
    have hq : HasDerivAt (fun u : ℝ => u ^ 2 + a) (2 * s) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).pow 2).add_const a
    exact (hq.log hs.ne').deriv
  have hev : deriv (fun u : ℝ => Real.log (u ^ 2 + a)) =ᶠ[nhds x] fun s => 2 * s / (s ^ 2 + a) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)).mem_nhds hp) hd1
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 + a) (2 * x) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).pow 2).add_const a
  rw [(h1.div h2 hp.ne' |>.congr_of_eventuallyEq hev).deriv]
  field_simp [hp.ne']; ring

private lemma deriv2_log_neg_log_sum_sq (a x : ℝ) (h0 : 0 < x ^ 2 + a) (h1 : x ^ 2 + a < 1) :
    deriv (deriv (fun s : ℝ => Real.log (-Real.log (s ^ 2 + a)))) x =
    (2 * (x ^ 2 - a) * (-Real.log (x ^ 2 + a)) - 4 * x ^ 2) /
      ((x ^ 2 + a) ^ 2 * (-Real.log (x ^ 2 + a)) ^ 2) := by
  have hd1 : ∀ s : ℝ, 0 < s ^ 2 + a → s ^ 2 + a < 1 →
      deriv (fun u : ℝ => Real.log (-Real.log (u ^ 2 + a))) s =
      -2 * s / ((s ^ 2 + a) * (-Real.log (s ^ 2 + a))) := by
    intro s hs0 hs1
    have hnl : 0 < -Real.log (s ^ 2 + a) := neg_pos.mpr (Real.log_neg hs0 hs1)
    have hq : HasDerivAt (fun u : ℝ => u ^ 2 + a) (2 * s) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).pow 2).add_const a
    have hl := (hq.log hs0.ne').neg.log hnl.ne'
    have hld : deriv (fun u : ℝ => Real.log (-Real.log (u ^ 2 + a))) s =
        -(2 * s / (s ^ 2 + a)) / (-Real.log (s ^ 2 + a)) := hl.deriv
    rw [hld]; field_simp [hs0.ne', hnl.ne']
  have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + a ∧ s ^ 2 + a < 1} :=
    (isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)).inter
      (isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const)
  have hev : deriv (fun u : ℝ => Real.log (-Real.log (u ^ 2 + a))) =ᶠ[nhds x]
      fun s => -2 * s / ((s ^ 2 + a) * (-Real.log (s ^ 2 + a))) :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨h0, h1⟩) fun s hs => hd1 s hs.1 hs.2
  have hnl : 0 < -Real.log (x ^ 2 + a) := neg_pos.mpr (Real.log_neg h0 h1)
  have hl_ne : Real.log (x ^ 2 + a) ≠ 0 := by linarith
  have hnum : HasDerivAt (fun s : ℝ => -2 * s) (-2) x := by simpa using (hasDerivAt_id' x).const_mul (-2)
  have hq : HasDerivAt (fun s : ℝ => s ^ 2 + a) (2 * x) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).pow 2).add_const a
  have hnl_d : HasDerivAt (fun s : ℝ => -Real.log (s ^ 2 + a)) (-(2 * x / (x ^ 2 + a))) x :=
    (hq.log h0.ne').neg
  have hden : HasDerivAt (fun s : ℝ => (s ^ 2 + a) * (-Real.log (s ^ 2 + a)))
      (2 * x * (-Real.log (x ^ 2 + a)) + (x ^ 2 + a) * (-(2 * x / (x ^ 2 + a)))) x :=
    hq.mul hnl_d
  have hqd := (hnum.div hden (mul_pos h0 hnl).ne').congr_of_eventuallyEq hev
  rw [hqd.deriv]
  field_simp [h0.ne', hnl.ne', hl_ne]; ring

private lemma lap2_log_r2 (p : ℝ × ℝ) (h0 : 0 < p.1 ^ 2 + p.2 ^ 2) :
    lap2 (fun q => Real.log (q.1 ^ 2 + q.2 ^ 2)) p = 0 := by
  rw [lap2,
    deriv2_log_sum_sq (p.2 ^ 2) p.1 h0,
    show (fun y : ℝ => Real.log (p.1 ^ 2 + y ^ 2)) = fun y => Real.log (y ^ 2 + p.1 ^ 2) by ext y; ring_nf,
    deriv2_log_sum_sq (p.1 ^ 2) p.2 (by linarith),
    add_comm (p.2 ^ 2) (p.1 ^ 2)]
  field_simp [h0.ne']; ring

private lemma lap2_log_neg_log_r2 (p : ℝ × ℝ) (h0 : 0 < p.1 ^ 2 + p.2 ^ 2) (h1 : p.1 ^ 2 + p.2 ^ 2 < 1) :
    lap2 (fun q => Real.log (-Real.log (q.1 ^ 2 + q.2 ^ 2))) p =
    -4 / ((p.1 ^ 2 + p.2 ^ 2) * (-Real.log (p.1 ^ 2 + p.2 ^ 2)) ^ 2) := by
  have hnl : 0 < -Real.log (p.1 ^ 2 + p.2 ^ 2) := neg_pos.mpr (Real.log_neg h0 h1)
  rw [lap2,
    deriv2_log_neg_log_sum_sq (p.2 ^ 2) p.1 h0 h1,
    show (fun y : ℝ => Real.log (-Real.log (p.1 ^ 2 + y ^ 2))) = fun y => Real.log (-Real.log (y ^ 2 + p.1 ^ 2)) by
      ext y; ring_nf,
    deriv2_log_neg_log_sum_sq (p.1 ^ 2) p.2 (by linarith) (by linarith)]
  have hcomm : p.2 ^ 2 + p.1 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := add_comm _ _
  rw [hcomm]
  field_simp [h0.ne', hnl.ne']; ring

private lemma lap2_add_congr (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    lap2 (fun q => f q + g q) p = lap2 f p + lap2 g p := by
  have h2 : ∀ (u v : ℝ → ℝ) (x : ℝ), ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 v x →
      deriv (deriv (fun s => u s + v s)) x = deriv (deriv u) x + deriv (deriv v) x := by
    intro u v x hu hv
    have hev_u : ∀ᶠ s in nhds x, DifferentiableAt ℝ u s :=
      (hu.eventually (by simp)).mono fun s hs => (hs.differentiableAt (by norm_num))
    have hev_v : ∀ᶠ s in nhds x, DifferentiableAt ℝ v s :=
      (hv.eventually (by simp)).mono fun s hs => (hs.differentiableAt (by norm_num))
    have hev : deriv (fun s => u s + v s) =ᶠ[nhds x] fun s => deriv u s + deriv v s :=
      (hev_u.and hev_v).mono fun s ⟨hsu, hsv⟩ => deriv_add hsu hsv
    rw [hev.deriv_eq]
    have hdu : DifferentiableAt ℝ (deriv u) x :=
      (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdv : DifferentiableAt ℝ (deriv v) x :=
      (hv.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact deriv_add hdu hdv
  have hfx : ContDiffAt ℝ 2 (fun x => f (x, p.2)) p.1 :=
    hf.comp p.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hgx : ContDiffAt ℝ 2 (fun x => g (x, p.2)) p.1 :=
    hg.comp p.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hfy : ContDiffAt ℝ 2 (fun y => f (p.1, y)) p.2 :=
    hf.comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hgy : ContDiffAt ℝ 2 (fun y => g (p.1, y)) p.2 :=
    hg.comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  simp only [lap2, h2 _ _ p.1 hfx hgx, h2 _ _ p.2 hfy hgy]; ring

private lemma lap2_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lap2 (fun q => c * f q) p = c * lap2 f p := by
  simp only [lap2]
  have hx : deriv (fun x => c * f (x, p.2)) = fun x => c * deriv (fun u => f (u, p.2)) x := by
    ext x; exact deriv_const_mul_field c
  have hy : deriv (fun y => c * f (p.1, y)) = fun y => c * deriv (fun u => f (p.1, u)) y := by
    ext y; exact deriv_const_mul_field c
  rw [hx, hy, deriv_const_mul_field c, deriv_const_mul_field c]; ring

private lemma lap2_congr_nhds (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hev : f =ᶠ[nhds p] g) :
    lap2 f p = lap2 g p := by
  have hx : deriv (fun x => f (x, p.2)) =ᶠ[nhds p.1] deriv (fun x => g (x, p.2)) := by
    have hcont : Continuous (fun x : ℝ => (x, p.2)) := by fun_prop
    have hev1 : ∀ᶠ x in nhds p.1, f =ᶠ[nhds (x, p.2)] g :=
      hcont.continuousAt.tendsto.eventually (hev.eventually_nhds)
    exact hev1.mono fun x hx =>
      Filter.EventuallyEq.deriv_eq (hcont.continuousAt.tendsto.eventually hx)
  have hy : deriv (fun y => f (p.1, y)) =ᶠ[nhds p.2] deriv (fun y => g (p.1, y)) := by
    have hcont : Continuous (fun y : ℝ => (p.1, y)) := by fun_prop
    have hev1 : ∀ᶠ y in nhds p.2, f =ᶠ[nhds (p.1, y)] g :=
      hcont.continuousAt.tendsto.eventually (hev.eventually_nhds)
    exact hev1.mono fun y hy =>
      Filter.EventuallyEq.deriv_eq (hcont.continuousAt.tendsto.eventually hy)
  rw [lap2, lap2, hx.deriv_eq, hy.deriv_eq]

theorem OMA.solution : type_of% @OMA.S_mo_245767.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Model Poincare-growth Hermitian metric curvature & K = -2/m
    intro ℓ m p hm h0 h1
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1} :=
      (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
    have hnl : 0 < -Real.log (p.1 ^ 2 + p.2 ^ 2) := neg_pos.mpr (Real.log_neg h0 h1)
    have hl_ne : Real.log (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := by linarith
    have hsqrt_log : ∀ q : ℝ × ℝ, 0 < q.1 ^ 2 + q.2 ^ 2 →
        -Real.log (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) = (1 / 2 : ℝ) * (-Real.log (q.1 ^ 2 + q.2 ^ 2)) := by
      intro q hq; rw [Real.log_sqrt hq.le]; ring
    have hr2_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.log (q.1 ^ 2 + q.2 ^ 2)) p :=
      (by fun_prop : ContDiff ℝ 2 fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2).contDiffAt.log h0.ne'
    have hll_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.log (-Real.log (q.1 ^ 2 + q.2 ^ 2))) p :=
      hr2_cd.neg.log hnl.ne'
    have hlap_wt : lap2 (fun q => Real.log (poincWt ℓ m q)) p =
        -m / ((p.1 ^ 2 + p.2 ^ 2) * (-Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ^ 2) := by
      have hev : (fun q => Real.log (poincWt ℓ m q)) =ᶠ[nhds p]
          fun q => (m * Real.log (1 / 2 : ℝ)) +
            (ℓ * Real.log (q.1 ^ 2 + q.2 ^ 2) + m * Real.log (-Real.log (q.1 ^ 2 + q.2 ^ 2))) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨h0, h1⟩) fun q ⟨hq0, hq1⟩ => ?_
        have hnlq : 0 < -Real.log (q.1 ^ 2 + q.2 ^ 2) := neg_pos.mpr (Real.log_neg hq0 hq1)
        simp only [poincWt, hsqrt_log q hq0]
        rw [Real.log_mul (Real.rpow_pos_of_pos hq0 ℓ).ne' (Real.rpow_pos_of_pos (mul_pos (by norm_num) hnlq) m).ne',
          Real.log_rpow hq0, Real.log_rpow (mul_pos (by norm_num) hnlq),
          Real.log_mul (by norm_num) hnlq.ne']
        ring
      rw [lap2_congr_nhds _ _ p hev,
        lap2_add_congr _ _ p contDiffAt_const ((contDiffAt_const.mul hr2_cd).add (contDiffAt_const.mul hll_cd)),
        show lap2 (fun _ => m * Real.log (1 / 2 : ℝ)) p = 0 by simp [lap2, deriv_const], zero_add,
        lap2_add_congr _ _ p (contDiffAt_const.mul hr2_cd) (contDiffAt_const.mul hll_cd),
        lap2_const_mul, lap2_const_mul, lap2_log_r2 p h0, lap2_log_neg_log_r2 p h0 h1,
        hsqrt_log p h0]
      field_simp [h0.ne', hnl.ne', hl_ne]; ring
    have hom_eq : -(1 / 4 : ℝ) * lap2 (fun q => Real.log (poincWt ℓ m q)) p = poincOmega m p := by
      rw [hlap_wt, poincOmega]
      have hsr_ne : Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ≠ 0 := by
        have := hsqrt_log p h0; linarith
      field_simp [h0.ne', hsr_ne]
    have hom_pos : 0 < poincOmega m p := by
      rw [poincOmega, hsqrt_log p h0]; positivity
    have hlap_om : lap2 (fun q => Real.log (poincOmega m q)) p =
        8 / ((p.1 ^ 2 + p.2 ^ 2) * (-Real.log (p.1 ^ 2 + p.2 ^ 2)) ^ 2) := by
      have hev : (fun q => Real.log (poincOmega m q)) =ᶠ[nhds p]
          fun q => Real.log m +
            ((-1 : ℝ) * Real.log (q.1 ^ 2 + q.2 ^ 2) + (-2 : ℝ) * Real.log (-Real.log (q.1 ^ 2 + q.2 ^ 2))) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨h0, h1⟩) fun q ⟨hq0, hq1⟩ => ?_
        have hnlq : 0 < -Real.log (q.1 ^ 2 + q.2 ^ 2) := neg_pos.mpr (Real.log_neg hq0 hq1)
        simp only [poincOmega, hsqrt_log q hq0]
        rw [show 4 * (q.1 ^ 2 + q.2 ^ 2) * ((1 / 2 : ℝ) * -Real.log (q.1 ^ 2 + q.2 ^ 2)) ^ 2 =
            (q.1 ^ 2 + q.2 ^ 2) * (-Real.log (q.1 ^ 2 + q.2 ^ 2)) ^ 2 by ring,
          Real.log_div hm.ne' (mul_pos hq0 (sq_pos_of_pos hnlq)).ne',
          Real.log_mul hq0.ne' (sq_pos_of_pos hnlq).ne', Real.log_pow]
        ring
      rw [lap2_congr_nhds _ _ p hev,
        lap2_add_congr _ _ p contDiffAt_const ((contDiffAt_const.mul hr2_cd).add (contDiffAt_const.mul hll_cd)),
        show lap2 (fun _ => Real.log m) p = 0 by simp [lap2, deriv_const], zero_add,
        lap2_add_congr _ _ p (contDiffAt_const.mul hr2_cd) (contDiffAt_const.mul hll_cd),
        lap2_const_mul, lap2_const_mul, lap2_log_r2 p h0, lap2_log_neg_log_r2 p h0 h1]
      field_simp [h0.ne', hnl.ne', hl_ne]; ring
    have hK : -(1 / (4 * poincOmega m p)) * lap2 (fun q => Real.log (poincOmega m q)) p = -2 / m := by
      rw [hlap_om, poincOmega, hsqrt_log p h0]
      field_simp [hm.ne', h0.ne', hnl.ne', hl_ne]; ring
    exact ⟨lap2_log_r2 p h0, hlap_wt, hom_eq, hom_pos, hK⟩
  · -- (2) Exact cusp area integral
    intro ε R hε hεR hR
    have hd : ∀ r ∈ Set.uIcc ε R, HasDerivAt (fun s : ℝ => (-Real.log s)⁻¹) (1 / (r * (-Real.log r) ^ 2)) r := by
      intro r hr
      rw [Set.uIcc_of_le hεR] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hε hr.1
      have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR
      have hnl : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
      have h := ((Real.hasDerivAt_log hr0.ne').neg).inv hnl.ne'
      have hl_ne : Real.log r ≠ 0 := by linarith
      exact h.congr_deriv (by change -(-r⁻¹) / (-Real.log r) ^ 2 = _; field_simp [hr0.ne', hnl.ne', hl_ne])
    have hc : ContinuousOn (fun r : ℝ => 1 / (r * (-Real.log r) ^ 2)) (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      refine continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).neg.pow 2)) ?_
      · intro r hr; exact (lt_of_lt_of_le hε hr.1).ne'
      · intro r hr; exact (mul_pos (lt_of_lt_of_le hε hr.1)
          (sq_pos_of_pos (neg_pos.mpr (Real.log_neg (lt_of_lt_of_le hε hr.1) (lt_of_le_of_lt hr.2 hR))))).ne'
    simpa [one_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
  · -- (3) Finite cusp area limit as ε -> 0+
    intro R hR0 hR1
    have hlog_top : Tendsto (fun ε : ℝ => -Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hinv0 : Tendsto (fun ε : ℝ => 1 / (-Real.log ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hlim : Tendsto (fun ε : ℝ => 1 / (-Real.log R) - 1 / (-Real.log ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (-Real.log R))) := by
      simpa using tendsto_const_nhds.sub hinv0
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR0] with ε ⟨hε0, hεR⟩
    have hd : ∀ r ∈ Set.uIcc ε R, HasDerivAt (fun s : ℝ => (-Real.log s)⁻¹) (1 / (r * (-Real.log r) ^ 2)) r := by
      intro r hr; rw [Set.uIcc_of_le hεR.le] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
      have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR1
      have hnl : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
      have h := ((Real.hasDerivAt_log hr0.ne').neg).inv hnl.ne'
      have hl_ne : Real.log r ≠ 0 := by linarith
      exact h.congr_deriv (by change -(-r⁻¹) / (-Real.log r) ^ 2 = _; field_simp [hr0.ne', hnl.ne', hl_ne])
    have hc : ContinuousOn (fun r : ℝ => 1 / (r * (-Real.log r) ^ 2)) (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR.le]
      refine continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).neg.pow 2)) ?_
      · intro r hr; exact (lt_of_lt_of_le hε0 hr.1).ne'
      · intro r hr; exact (mul_pos (lt_of_lt_of_le hε0 hr.1)
          (sq_pos_of_pos (neg_pos.mpr (Real.log_neg (lt_of_lt_of_le hε0 hr.1) (lt_of_le_of_lt hr.2 hR1))))).ne'
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    simpa [one_div] using hi.symm
  · -- (4) Poincare growth domination vs. algebraic poles
    intro α m hα
    have hlog_top : Tendsto (fun r : ℝ => -Real.log r) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine ⟨?_, ?_⟩
    · have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m α hα).comp hlog_top
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [Function.comp_apply]
      rw [show -α * -Real.log r = Real.log r * α by ring, ← Real.rpow_def_of_pos (Set.mem_Ioi.mp hr)]
      ring
    · intro hm
      exact (tendsto_rpow_atTop hm).comp hlog_top
  · -- (5) Kawamata fiber-integral model properties
    intro n k w f g c hk hw
    have hsum_nn : 0 ≤ ∑ j : Fin n, w j * ‖f j‖ ^ ((2 : ℝ) / k) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (norm_nonneg _) _)
    refine ⟨Real.rpow_nonneg hsum_nn k, ?_, ?_, ?_⟩
    · simp only [kawMod, norm_mul]
      have hterm : ∀ j : Fin n, w j * (‖c‖ * ‖f j‖) ^ ((2 : ℝ) / k) =
          ‖c‖ ^ ((2 : ℝ) / k) * (w j * ‖f j‖ ^ ((2 : ℝ) / k)) := fun j => by
        rw [Real.mul_rpow (norm_nonneg c) (norm_nonneg (f j))]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _) hsum_nn,
        ← Real.rpow_mul (norm_nonneg c), div_mul_cancel₀ _ hk.ne', Real.rpow_two]
    · intro hle
      exact Real.rpow_le_rpow hsum_nn
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hle j) (by positivity)) (hw j))
        hk.le
    · rintro ⟨j, hwj, hfj⟩
      exact Real.rpow_pos_of_pos
        (Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _))
          ⟨j, Finset.mem_univ j, mul_pos hwj (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfj) _)⟩) k
  · -- (6) Log-sum-exp convexity (discrete Berndtsson/Griffiths positivity)
    intro n w φ t hw ⟨j0, hw0⟩ hC2
    have hZ_pos : ∀ s : ℝ, 0 < ∑ j : Fin n, w j * Real.exp (φ j s) := fun s =>
      Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
        ⟨j0, Finset.mem_univ j0, mul_pos hw0 (Real.exp_pos _)⟩
    have hd1 : ∀ s : ℝ, HasDerivAt (logSumExp n w φ)
        ((∑ j : Fin n, w j * Real.exp (φ j s) * deriv (φ j) s) /
          (∑ j : Fin n, w j * Real.exp (φ j s))) s := by
      intro s
      have hsum : HasDerivAt (fun u => ∑ j : Fin n, w j * Real.exp (φ j u))
          (∑ j : Fin n, w j * Real.exp (φ j s) * deriv (φ j) s) s :=
        HasDerivAt.fun_sum fun j _ => by
          have hf := ((hC2 j).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := s)
          simpa [mul_assoc, mul_comm, mul_left_comm] using (hf.exp).const_mul (w j)
      exact hsum.log (hZ_pos s).ne'
    have hNd_at : ∀ s : ℝ, HasDerivAt (fun u => ∑ j : Fin n, w j * Real.exp (φ j u) * deriv (φ j) u)
        (∑ j : Fin n, (w j * Real.exp (φ j s) * deriv (φ j) s ^ 2 +
          w j * Real.exp (φ j s) * deriv (deriv (φ j)) s)) s := fun s =>
      HasDerivAt.fun_sum fun j _ => by
        have hf1 := ((hC2 j).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := s)
        have hf2 := ((hC2 j).differentiable_deriv_two).differentiableAt.hasDerivAt (x := s)
        exact ((hf1.exp.const_mul (w j)).mul hf2).congr_deriv (by ring)
    have hZd_at : ∀ s : ℝ, HasDerivAt (fun u => ∑ j : Fin n, w j * Real.exp (φ j u))
        (∑ j : Fin n, w j * Real.exp (φ j s) * deriv (φ j) s) s := fun s =>
      HasDerivAt.fun_sum fun j _ => by
        have hf := ((hC2 j).differentiable (by norm_num)).differentiableAt.hasDerivAt (x := s)
        simpa [mul_assoc, mul_comm, mul_left_comm] using (hf.exp).const_mul (w j)
    have hd2_ineq : ∀ s : ℝ,
        (∑ j : Fin n, w j * Real.exp (φ j s) * deriv (deriv (φ j)) s) /
          (∑ j : Fin n, w j * Real.exp (φ j s)) ≤ deriv (deriv (logSumExp n w φ)) s := by
      intro s
      set Z := ∑ j : Fin n, w j * Real.exp (φ j s)
      set N := ∑ j : Fin n, w j * Real.exp (φ j s) * deriv (φ j) s
      have hZp : 0 < Z := hZ_pos s
      have hd1_eq : deriv (logSumExp n w φ) = fun u =>
          (∑ j : Fin n, w j * Real.exp (φ j u) * deriv (φ j) u) /
            (∑ j : Fin n, w j * Real.exp (φ j u)) := funext fun u => (hd1 u).deriv
      have hqd : HasDerivAt (fun u => (∑ j : Fin n, w j * Real.exp (φ j u) * deriv (φ j) u) /
            (∑ j : Fin n, w j * Real.exp (φ j u)))
          (((∑ j : Fin n, (w j * Real.exp (φ j s) * deriv (φ j) s ^ 2 +
              w j * Real.exp (φ j s) * deriv (deriv (φ j)) s)) * Z - N * N) / Z ^ 2) s :=
        (hNd_at s).div (hZd_at s) hZp.ne'
      rw [hd1_eq, hqd.deriv, Finset.sum_add_distrib]
      have hvar : 0 ≤ Z * (∑ j : Fin n, w j * Real.exp (φ j s) * deriv (φ j) s ^ 2) - N ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin n => Real.sqrt (w j * Real.exp (φ j s)))
          (fun j : Fin n => Real.sqrt (w j * Real.exp (φ j s)) * deriv (φ j) s)
        have hL : (∑ j : Fin n, Real.sqrt (w j * Real.exp (φ j s)) *
              (Real.sqrt (w j * Real.exp (φ j s)) * deriv (φ j) s)) = N :=
          Finset.sum_congr rfl fun j _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hw j) (Real.exp_pos (φ j s)).le)]
        have hR1 : (∑ j : Fin n, Real.sqrt (w j * Real.exp (φ j s)) ^ 2) = Z :=
          Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (hw j) (Real.exp_pos _).le)
        have hR2 : (∑ j : Fin n, (Real.sqrt (w j * Real.exp (φ j s)) * deriv (φ j) s) ^ 2) =
            ∑ j : Fin n, w j * Real.exp (φ j s) * deriv (φ j) s ^ 2 :=
          Finset.sum_congr rfl fun j _ => by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (hw j) (Real.exp_pos _).le)]
        rw [hL, hR1, hR2] at hcs; linarith
      have : (∑ j : Fin n, w j * Real.exp (φ j s) * deriv (deriv (φ j)) s) / Z =
          ((∑ j : Fin n, w j * Real.exp (φ j s) * deriv (deriv (φ j)) s) * Z) / Z ^ 2 := by
        field_simp [hZp.ne']
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg Z)
    refine ⟨hd2_ineq t, ?_⟩
    intro hconv
    refine convexOn_of_deriv2_nonneg convex_univ
      (continuous_iff_continuousAt.mpr fun s => (hd1 s).continuousAt).continuousOn
      (fun s _ => (hd1 s).differentiableAt.differentiableWithinAt) ?_ ?_
    · intro s _
      have hd1_eq : deriv (logSumExp n w φ) = fun u =>
          (∑ j : Fin n, w j * Real.exp (φ j u) * deriv (φ j) u) /
            (∑ j : Fin n, w j * Real.exp (φ j u)) := funext fun u => (hd1 u).deriv
      rw [hd1_eq]
      exact ((hNd_at s).div (hZd_at s) (hZ_pos s).ne').differentiableAt.differentiableWithinAt
    · intro s _
      have hnn : 0 ≤ (∑ j : Fin n, w j * Real.exp (φ j s) * deriv (deriv (φ j)) s) /
          (∑ j : Fin n, w j * Real.exp (φ j s)) :=
        div_nonneg (Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hw j) (Real.exp_pos _).le) (hconv j s)) (hZ_pos s).le
      exact le_trans hnn (hd2_ineq s)
  · -- (7) Monotonicity of Kawamata norms in k via Jensen
    intro n k1 k2 w a hk1 hk12 hw hwsum ha
    set p := k2 / k1
    have hp1 : 1 ≤ p := (one_le_div hk1).mpr hk12
    have hj := (convexOn_rpow hp1).map_sum_le
      (t := Finset.univ) (w := w) (p := fun j => a j ^ ((2 : ℝ) / k2))
      (fun j _ => hw j) hwsum (fun j _ => Real.rpow_nonneg (ha j) _)
    simp only [smul_eq_mul] at hj
    have heq : ∀ j : Fin n, (a j ^ ((2 : ℝ) / k2)) ^ p = a j ^ ((2 : ℝ) / k1) := fun j => by
      rw [← Real.rpow_mul (ha j)]; congr 1; dsimp only [p]; field_simp [hk1.ne', (lt_of_lt_of_le hk1 hk12).ne']
    simp_rw [heq] at hj
    have hnn : 0 ≤ ∑ j : Fin n, w j * a j ^ ((2 : ℝ) / k2) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (ha j) _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn p) hj hk1.le
    rw [← Real.rpow_mul hnn] at hpow
    have hpk : p * k1 = k2 := div_mul_cancel₀ k2 hk1.ne'
    rwa [hpk] at hpow
