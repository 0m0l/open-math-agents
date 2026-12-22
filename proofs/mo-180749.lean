import OMAStatements.S_mo_180749

open OMA.S_mo_180749
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold

namespace OMA.P_mo_180749

/-! ### Part 1: 1D counterexample function `u`, its derivative `v`, and second derivative `w` -/

noncomputable def c0 : ℝ := Real.exp (-2)

lemma c0_pos : 0 < c0 := Real.exp_pos (-2)

lemma c0_lt_one : c0 < 1 := by
  unfold c0
  rw [Real.exp_lt_one_iff]
  norm_num

lemma neg_log_c0 : -Real.log c0 = 2 := by
  unfold c0
  rw [Real.log_exp]
  ring

lemma two_le_neg_log {t : ℝ} (ht0 : 0 < t) (htc : t ≤ c0) : 2 ≤ -Real.log t := by
  have h1 : Real.log t ≤ Real.log c0 := Real.log_le_log ht0 htc
  have h2 : Real.log c0 = -2 := by unfold c0; exact Real.log_exp (-2)
  linarith

lemma neg_log_pos {t : ℝ} (ht0 : 0 < t) (htc : t ≤ c0) : 0 < -Real.log t :=
  lt_of_lt_of_le (by norm_num) (two_le_neg_log ht0 htc)

noncomputable def u (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ c0 then t / (-Real.log t)
  else c0 / 2 + (3 / 4) * (t - c0)

noncomputable def v (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ c0 then 1 / (-Real.log t) + 1 / (-Real.log t) ^ 2
  else 3 / 4

noncomputable def w (t : ℝ) : ℝ :=
  if 0 < t ∧ t < c0 then
    1 / (t * (-Real.log t) ^ 2) + 2 / (t * (-Real.log t) ^ 3)
  else 0

lemma u_nonneg (t : ℝ) : 0 ≤ u t := by
  unfold u
  split_ifs with h1 h2
  · exact le_rfl
  · have ht0 : 0 < t := lt_of_not_ge h1
    exact div_nonneg ht0.le (neg_log_pos ht0 h2).le
  · have htc : c0 < t := lt_of_not_ge h2
    have hc := c0_pos
    linarith

lemma v_nonneg (t : ℝ) : 0 ≤ v t := by
  unfold v
  split_ifs with h1 h2
  · exact le_rfl
  · have ht0 : 0 < t := lt_of_not_ge h1
    have hL := neg_log_pos ht0 h2
    positivity
  · norm_num

lemma w_nonneg (t : ℝ) : 0 ≤ w t := by
  unfold w
  split_ifs with h
  · have hL := neg_log_pos h.1 h.2.le
    have ht0 := h.1
    positivity
  · exact le_rfl

lemma u_zero : u 0 = 0 := by simp [u]
lemma v_zero : v 0 = 0 := by simp [v]

lemma u_of_pos_le {t : ℝ} (ht0 : 0 < t) (htc : t ≤ c0) : u t = t / (-Real.log t) := by
  unfold u
  rw [if_neg (not_le.mpr ht0), if_pos htc]

lemma v_of_pos_le {t : ℝ} (ht0 : 0 < t) (htc : t ≤ c0) :
    v t = 1 / (-Real.log t) + 1 / (-Real.log t) ^ 2 := by
  unfold v
  rw [if_neg (not_le.mpr ht0), if_pos htc]

lemma w_of_pos_lt {t : ℝ} (ht0 : 0 < t) (htc : t < c0) :
    w t = 1 / (t * (-Real.log t) ^ 2) + 2 / (t * (-Real.log t) ^ 3) := by
  unfold w
  rw [if_pos ⟨ht0, htc⟩]

lemma u_c0 : u c0 = c0 / 2 := by
  rw [u_of_pos_le c0_pos le_rfl, neg_log_c0]

lemma v_c0 : v c0 = 3 / 4 := by
  rw [v_of_pos_le c0_pos le_rfl, neg_log_c0]
  norm_num

lemma tendsto_inv_neg_log_zero :
    Tendsto (fun t : ℝ => (-Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp h1
  exact tendsto_inv_atTop_zero.comp h2

lemma hasDerivAt_u_mid {t : ℝ} (ht0 : 0 < t) (htc : t ≤ c0) :
    HasDerivAt (fun x => x / (-Real.log x))
      (1 / (-Real.log t) + 1 / (-Real.log t) ^ 2) t := by
  have hL : -Real.log t ≠ 0 := (neg_log_pos ht0 htc).ne'
  have h1 : HasDerivAt (fun x => x) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun x => -Real.log x) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').neg
  have hd := h1.div h2 hL
  rw [show (1 * (-Real.log t) - t * (-t⁻¹)) / (-Real.log t) ^ 2 =
      1 / (-Real.log t) + 1 / (-Real.log t) ^ 2 by field_simp [ht0.ne', hL]; ring] at hd
  exact hd

lemma hasDerivAt_u (t : ℝ) : HasDerivAt u (v t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [show v t = 0 by simp [v, ht0.le]]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with x hx
    simp [u, (mem_Iio.mp hx).le]
  · rw [v_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hleft : Tendsto (fun h : ℝ => h⁻¹ • (u (0 + h) - u 0)) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp [u, (mem_Iio.mp hh).le]
    have hright : Tendsto (fun h : ℝ => h⁻¹ • (u (0 + h) - u 0)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_inv_neg_log_zero.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT c0_pos] with h hh
      rw [zero_add, u_zero, sub_zero, u_of_pos_le hh.1 hh.2.le, smul_eq_mul]
      have hh0 : h ≠ 0 := hh.1.ne'
      field_simp [hh0]
    have hcompl : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
      ext x; exact ne_iff_lt_or_gt
    rw [hcompl, nhdsWithin_union, tendsto_sup]
    exact ⟨hleft, hright⟩
  · rcases lt_trichotomy t c0 with htc | rfl | htc
    · rw [v_of_pos_le ht0 htc.le]
      refine (hasDerivAt_u_mid ht0 htc.le).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 htc] with x hx
      exact u_of_pos_le hx.1 hx.2.le
    · rw [v_c0]
      have hL : HasDerivWithinAt u (3 / 4) (Iic c0) c0 := by
        have hmid := (hasDerivAt_u_mid c0_pos le_rfl).hasDerivWithinAt (s := Iic c0)
        rw [neg_log_c0] at hmid
        have hval : (1 : ℝ) / 2 + 1 / 2 ^ 2 = 3 / 4 := by norm_num
        rw [hval] at hmid
        refine hmid.congr_of_eventuallyEq ?_ (by rw [u_c0, neg_log_c0])
        filter_upwards [Ioc_mem_nhdsLE c0_pos] with x hx
        exact u_of_pos_le hx.1 hx.2
      have hR : HasDerivWithinAt u (3 / 4) (Ici c0) c0 := by
        have hlin : HasDerivAt (fun x => c0 / 2 + (3 / 4) * (x - c0)) (3 / 4) c0 := by
          simpa using ((hasDerivAt_id c0).sub_const c0).const_mul (3 / 4 : ℝ) |>.const_add (c0 / 2)
        refine hlin.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [u_c0])
        filter_upwards [self_mem_nhdsWithin] with x hx
        rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxc
        · simp [u_c0]
        · unfold u
          rw [if_neg (not_le.mpr (c0_pos.trans hxc)), if_neg (not_le.mpr hxc)]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c0)]
      exact hL.union hR
    · rw [show v t = 3 / 4 by unfold v; rw [if_neg (not_le.mpr ht0), if_neg (not_le.mpr htc)]]
      have hlin : HasDerivAt (fun x => c0 / 2 + (3 / 4) * (x - c0)) (3 / 4) t := by
        simpa using ((hasDerivAt_id t).sub_const c0).const_mul (3 / 4 : ℝ) |>.const_add (c0 / 2)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds htc] with x hx
      unfold u
      rw [if_neg (not_le.mpr (c0_pos.trans hx)), if_neg (not_le.mpr hx)]

lemma continuous_u : Continuous u :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_u t).continuousAt

lemma continuous_v : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht0] with x hx
    simp [v, (mem_Iio.mp hx).le]
  · rw [ContinuousAt, v_zero]
    have hleft : Tendsto v (𝓝[≤] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [v, show x ≤ 0 from hx]
    have hright : Tendsto v (𝓝[>] 0) (𝓝 0) := by
      have hsum : Tendsto (fun x : ℝ => (-Real.log x)⁻¹ + ((-Real.log x)⁻¹) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_inv_neg_log_zero.add (tendsto_inv_neg_log_zero.pow 2)
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT c0_pos] with x hx
      rw [v_of_pos_le hx.1 hx.2.le]
      ring
    refine (tendsto_sup.mpr ⟨hleft, hright⟩).mono_left ?_
    rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ]
  · rcases lt_trichotomy t c0 with htc | rfl | htc
    · have hL : -Real.log t ≠ 0 := (neg_log_pos ht0 htc.le).ne'
      have hc : ContinuousAt (fun x => 1 / (-Real.log x) + 1 / (-Real.log x) ^ 2) t := by
        have hlog : ContinuousAt (fun x => -Real.log x) t := (Real.continuousAt_log ht0.ne').neg
        exact (continuousAt_const.div hlog hL).add (continuousAt_const.div (hlog.pow 2) (pow_ne_zero 2 hL))
      refine hc.congr ?_
      filter_upwards [Ioo_mem_nhds ht0 htc] with x hx
      exact (v_of_pos_le hx.1 hx.2.le).symm
    · rw [ContinuousAt, v_c0]
      have hleft : Tendsto v (𝓝[≤] c0) (𝓝 (3 / 4)) := by
        have hL : -Real.log c0 ≠ 0 := (neg_log_pos c0_pos le_rfl).ne'
        have hlog : ContinuousAt (fun x => -Real.log x) c0 := (Real.continuousAt_log c0_pos.ne').neg
        have hc : ContinuousAt (fun x => 1 / (-Real.log x) + 1 / (-Real.log x) ^ 2) c0 :=
          (continuousAt_const.div hlog hL).add (continuousAt_const.div (hlog.pow 2) (pow_ne_zero 2 hL))
        have hval : (1 : ℝ) / (-Real.log c0) + 1 / (-Real.log c0) ^ 2 = 3 / 4 := by
          rw [neg_log_c0]; norm_num
        rw [ContinuousAt, hval] at hc
        refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioc_mem_nhdsLE c0_pos] with x hx
        exact (v_of_pos_le hx.1 hx.2).symm
      have hright : Tendsto v (𝓝[>] c0) (𝓝 (3 / 4)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        unfold v
        rw [if_neg (not_le.mpr (c0_pos.trans hx)), if_neg (not_le.mpr hx)]
      refine (tendsto_sup.mpr ⟨hleft, hright⟩).mono_left ?_
      rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ]
    · refine (continuousAt_const (y := (3 / 4 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds htc] with x hx
      unfold v
      rw [if_neg (not_le.mpr (c0_pos.trans hx)), if_neg (not_le.mpr hx)]

lemma hasDerivAt_v_of_ne {t : ℝ} (ht0 : t ≠ 0) (htc : t ≠ c0) : HasDerivAt v (w t) t := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · rw [show w t = 0 by simp [w, not_lt.mpr hneg.le]]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with x hx
    simp [v, (mem_Iio.mp hx).le]
  · rcases lt_or_gt_of_ne htc with hlt | hgt
    · rw [w_of_pos_lt hpos hlt]
      have hL : -Real.log t ≠ 0 := (neg_log_pos hpos hlt.le).ne'
      have hlog : HasDerivAt (fun x => -Real.log x) (-t⁻¹) t := (Real.hasDerivAt_log hpos.ne').neg
      have h1 : HasDerivAt (fun x => 1 / (-Real.log x)) (1 / (t * (-Real.log t) ^ 2)) t := by
        have hd := (hasDerivAt_const t (1 : ℝ)).div hlog hL
        rw [show (0 * (-Real.log t) - 1 * (-t⁻¹)) / (-Real.log t) ^ 2 =
            1 / (t * (-Real.log t) ^ 2) by field_simp [hpos.ne', hL]; ring] at hd
        exact hd
      have h2 : HasDerivAt (fun x => 1 / (-Real.log x) ^ 2) (2 / (t * (-Real.log t) ^ 3)) t := by
        have hsq : HasDerivAt (fun x => (-Real.log x) ^ 2) (2 * (-Real.log t) * (-t⁻¹)) t := by
          have hm := hlog.mul hlog
          have hfun : ((fun x => -Real.log x) * fun x => -Real.log x) = fun x => (-Real.log x) ^ 2 := by
            ext x; dsimp; ring
          rw [hfun, show (-t⁻¹) * (-Real.log t) + (-Real.log t) * (-t⁻¹) =
              2 * (-Real.log t) * (-t⁻¹) by ring] at hm
          exact hm
        have hd := (hasDerivAt_const t (1 : ℝ)).div hsq (pow_ne_zero 2 hL)
        rw [show (0 * (-Real.log t) ^ 2 - 1 * (2 * (-Real.log t) * (-t⁻¹))) / ((-Real.log t) ^ 2) ^ 2 =
            2 / (t * (-Real.log t) ^ 3) by field_simp [hpos.ne', hL]; ring] at hd
        exact hd
      refine (h1.add h2).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hpos hlt] with x hx
      exact v_of_pos_le hx.1 hx.2.le
    · rw [show w t = 0 by simp [w, not_lt.mpr hgt.le]]
      refine (hasDerivAt_const t (3 / 4 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      unfold v
      rw [if_neg (not_le.mpr (c0_pos.trans hx)), if_neg (not_le.mpr hx)]

lemma continuousAt_w_of_ne {t : ℝ} (ht0 : t ≠ 0) (htc : t ≠ c0) : ContinuousAt w t := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hneg] with x hx
    simp [w, not_lt.mpr (mem_Iio.mp hx).le]
  · rcases lt_or_gt_of_ne htc with hlt | hgt
    · have hL : -Real.log t ≠ 0 := (neg_log_pos hpos hlt.le).ne'
      have hlog : ContinuousAt (fun x => -Real.log x) t := (Real.continuousAt_log hpos.ne').neg
      have hc : ContinuousAt (fun x => 1 / (x * (-Real.log x) ^ 2) + 2 / (x * (-Real.log x) ^ 3)) t := by
        have hd1 : t * (-Real.log t) ^ 2 ≠ 0 := mul_ne_zero hpos.ne' (pow_ne_zero 2 hL)
        have hd2 : t * (-Real.log t) ^ 3 ≠ 0 := mul_ne_zero hpos.ne' (pow_ne_zero 3 hL)
        exact (continuousAt_const.div (continuousAt_id.mul (hlog.pow 2)) hd1).add
          (continuousAt_const.div (continuousAt_id.mul (hlog.pow 3)) hd2)
      refine hc.congr ?_
      filter_upwards [Ioo_mem_nhds hpos hlt] with x hx
      exact (w_of_pos_lt hx.1 hx.2).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp [w, not_lt.mpr (mem_Ioi.mp hx).le]

/-! ### Part 2: Elementary FTC and IBP with at most two singularities -/

lemma ftc_no_sing {a b : ℝ} (hab : a ≤ b) {G H : ℝ → ℝ}
    (hGc : ContinuousOn G (Icc a b))
    (hGH : ∀ t ∈ Ioo a b, HasDerivAt G (H t) t)
    (hHc : ContinuousOn H (Ioo a b))
    (hHsign : (∀ t ∈ Ioo a b, 0 ≤ H t) ∨ (∀ t ∈ Ioo a b, H t ≤ 0)) :
    IntervalIntegrable H volume a b ∧
      ∀ (η η' : ℝ → ℝ), ContinuousOn η (Icc a b) → ContinuousOn η' (Icc a b) →
        (∀ t ∈ Ioo a b, HasDerivAt η (η' t) t) →
        ∫ t in a..b, (H t * η t + G t * η' t) = G b * η b - G a * η a := by
  have hint : IntervalIntegrable H volume a b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact IntervalIntegrable.refl
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      let an : ℕ → ℝ := fun n => a + (b - a) / (n + 3 : ℝ)
      let bn : ℕ → ℝ := fun n => b - (b - a) / (n + 3 : ℝ)
      have han_lt_bn : ∀ n : ℕ, an n < bn n := by
        intro n
        dsimp [an, bn]
        have hn : (0 : ℝ) < n + 3 := by positivity
        have hba : 0 < b - a := sub_pos.mpr hlt
        have h3 : (2 : ℝ) < n + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : 2 * ((b - a) / (n + 3 : ℝ)) < b - a := by
          rw [mul_div_assoc', div_lt_iff₀ hn]
          nlinarith
        linarith
      have hsub : ∀ n : ℕ, Icc (an n) (bn n) ⊆ Ioo a b := by
        intro n x hx
        have hba : 0 < b - a := sub_pos.mpr hlt
        have hn : (0 : ℝ) < n + 3 := by positivity
        have hd : 0 < (b - a) / (n + 3 : ℝ) := div_pos hba hn
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hfi : ∀ n : ℕ, IntegrableOn H (Ioc (an n) (bn n)) volume := by
        intro n
        exact ((hHc.mono (hsub n)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have ha_lim : Tendsto an atTop (𝓝 a) := by
        have h0 : Tendsto (fun n : ℕ => (b - a) / (n + 3 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [an] using tendsto_const_nhds.add h0
      have hb_lim : Tendsto bn atTop (𝓝 b) := by
        have h0 : Tendsto (fun n : ℕ => (b - a) / (n + 3 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [bn] using tendsto_const_nhds.sub h0
      have hG_bdd : ∀ n : ℕ, (∫ x in Ioc (an n) (bn n), ‖H x‖) ≤ |G b - G a| := by
        intro n
        have hle : an n ≤ bn n := (han_lt_bn n).le
        have hsub' : Icc (an n) (bn n) ⊆ Ioo a b := hsub n
        have hG_ftc : ∫ x in an n..bn n, H x = G (bn n) - G (an n) := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
            (hGc.mono (hsub'.trans Ioo_subset_Icc_self))
            (fun x hx => hGH x (hsub' (Ioo_subset_Icc_self hx)))
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hfi n)
        rcases hHsign with hpos | hneg
        · have hmono : MonotoneOn G (Icc a b) :=
            monotoneOn_of_deriv_nonneg (convex_Icc a b) hGc
              (fun x hx => (hGH x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
                rw [(hGH x hx').deriv]
                exact hpos x hx')
          have hnorm : (∫ x in Ioc (an n) (bn n), ‖H x‖) = ∫ x in an n..bn n, H x := by
            rw [← intervalIntegral.integral_of_le hle]
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le hle] at hx
            dsimp only
            rw [Real.norm_of_nonneg (hpos x (hsub' hx))]
          rw [hnorm, hG_ftc]
          have h1 : G a ≤ G (an n) := hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self (hsub' (left_mem_Icc.mpr hle))) (hsub' (left_mem_Icc.mpr hle)).1.le
          have h2 : G (bn n) ≤ G b := hmono (Ioo_subset_Icc_self (hsub' (right_mem_Icc.mpr hle))) (right_mem_Icc.mpr hab) (hsub' (right_mem_Icc.mpr hle)).2.le
          calc G (bn n) - G (an n) ≤ G b - G a := by linarith
            _ ≤ |G b - G a| := le_abs_self _
        · have hanti : AntitoneOn G (Icc a b) :=
            antitoneOn_of_deriv_nonpos (convex_Icc a b) hGc
              (fun x hx => (hGH x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
                rw [(hGH x hx').deriv]
                exact hneg x hx')
          have hnorm : (∫ x in Ioc (an n) (bn n), ‖H x‖) = -(∫ x in an n..bn n, H x) := by
            rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_neg]
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le hle] at hx
            dsimp only
            rw [Real.norm_of_nonpos (hneg x (hsub' hx))]
          rw [hnorm, hG_ftc]
          have h1 : G (an n) ≤ G a := hanti (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self (hsub' (left_mem_Icc.mpr hle))) (hsub' (left_mem_Icc.mpr hle)).1.le
          have h2 : G b ≤ G (bn n) := hanti (Ioo_subset_Icc_self (hsub' (right_mem_Icc.mpr hle))) (right_mem_Icc.mpr hab) (hsub' (right_mem_Icc.mpr hle)).2.le
          calc -(G (bn n) - G (an n)) = G (an n) - G (bn n) := by ring
            _ ≤ G a - G b := by linarith
            _ = -(G b - G a) := by ring
            _ ≤ |G b - G a| := neg_le_abs _
      exact integrableOn_Ioc_of_intervalIntegral_norm_bounded hfi ha_lim hb_lim (Eventually.of_forall hG_bdd)
  refine ⟨hint, fun η η' hηc hη'c hηd => ?_⟩
  have hprod_int : IntervalIntegrable (fun t => H t * η t + G t * η' t) volume a b := by
    have h1 : IntervalIntegrable (fun t => H t * η t) volume a b := by
      have hη_cont : ContinuousOn η (uIcc a b) := by rwa [uIcc_of_le hab]
      exact hint.mul_continuousOn hη_cont
    have h2 : IntervalIntegrable (fun t => G t * η' t) volume a b :=
      ((hGc.mul hη'c).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    exact h1.add h2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hGc.mul hηc)
    (fun t ht => (hGH t ht).mul (hηd t ht)) hprod_int

lemma ftc_one_sing {a b : ℝ} (hab : a ≤ b) (p : ℝ) {G H : ℝ → ℝ}
    (hGc : ContinuousOn G (Icc a b))
    (hGH : ∀ t ∈ Ioo a b, t ≠ p → HasDerivAt G (H t) t)
    (hHc : ContinuousOn H (Ioo a b \ {p}))
    (hHsign : (∀ t ∈ Ioo a b, t ≠ p → 0 ≤ H t) ∨ (∀ t ∈ Ioo a b, t ≠ p → H t ≤ 0)) :
    IntervalIntegrable H volume a b ∧
      ∀ (η η' : ℝ → ℝ), ContinuousOn η (Icc a b) → ContinuousOn η' (Icc a b) →
        (∀ t ∈ Ioo a b, HasDerivAt η (η' t) t) →
        ∫ t in a..b, (H t * η t + G t * η' t) = G b * η b - G a * η a := by
  by_cases hp : p ∈ Ioo a b
  · have hap : a ≤ p := hp.1.le
    have hpb : p ≤ b := hp.2.le
    have hsub1 : Ioo a p ⊆ Ioo a b \ {p} := fun t ht => ⟨⟨ht.1, ht.2.trans hp.2⟩, ht.2.ne⟩
    have hsub2 : Ioo p b ⊆ Ioo a b \ {p} := fun t ht => ⟨⟨hp.1.trans ht.1, ht.2⟩, ht.1.ne'⟩
    have hL := ftc_no_sing hap (hGc.mono (Icc_subset_Icc_right hpb))
      (fun t ht => hGH t (hsub1 ht).1 (hsub1 ht).2)
      (hHc.mono hsub1)
      (hHsign.imp (fun h t ht => h t (hsub1 ht).1 (hsub1 ht).2) (fun h t ht => h t (hsub1 ht).1 (hsub1 ht).2))
    have hR := ftc_no_sing hpb (hGc.mono (Icc_subset_Icc_left hap))
      (fun t ht => hGH t (hsub2 ht).1 (hsub2 ht).2)
      (hHc.mono hsub2)
      (hHsign.imp (fun h t ht => h t (hsub2 ht).1 (hsub2 ht).2) (fun h t ht => h t (hsub2 ht).1 (hsub2 ht).2))
    refine ⟨hL.1.trans hR.1, fun η η' hηc hη'c hηd => ?_⟩
    have h1 := hL.2 η η' (hηc.mono (Icc_subset_Icc_right hpb)) (hη'c.mono (Icc_subset_Icc_right hpb))
      (fun t ht => hηd t (hsub1 ht).1)
    have h2 := hR.2 η η' (hηc.mono (Icc_subset_Icc_left hap)) (hη'c.mono (Icc_subset_Icc_left hap))
      (fun t ht => hηd t (hsub2 ht).1)
    have hint1 : IntervalIntegrable (fun t => H t * η t + G t * η' t) volume a p := by
      exact (hL.1.mul_continuousOn (by rw [uIcc_of_le hap]; exact hηc.mono (Icc_subset_Icc_right hpb))).add
        (((hGc.mono (Icc_subset_Icc_right hpb)).mul (hη'c.mono (Icc_subset_Icc_right hpb))).mono (by rw [uIcc_of_le hap])).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => H t * η t + G t * η' t) volume p b := by
      exact (hR.1.mul_continuousOn (by rw [uIcc_of_le hpb]; exact hηc.mono (Icc_subset_Icc_left hap))).add
        (((hGc.mono (Icc_subset_Icc_left hap)).mul (hη'c.mono (Icc_subset_Icc_left hap))).mono (by rw [uIcc_of_le hpb])).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
    ring
  · have hsub : Ioo a b ⊆ Ioo a b \ {p} := fun t ht => ⟨ht, fun htp => hp (htp ▸ ht)⟩
    exact ftc_no_sing hab hGc (fun t ht => hGH t ht (hsub ht).2) (hHc.mono hsub)
      (hHsign.imp (fun h t ht => h t ht (hsub ht).2) (fun h t ht => h t ht (hsub ht).2))

lemma ftc_two_sing {a b : ℝ} (hab : a ≤ b) (p q : ℝ) {G H : ℝ → ℝ}
    (hGc : ContinuousOn G (Icc a b))
    (hGH : ∀ t ∈ Ioo a b, t ≠ p → t ≠ q → HasDerivAt G (H t) t)
    (hHc : ContinuousOn H (Ioo a b \ {p, q}))
    (hHsign : (∀ t ∈ Ioo a b, t ≠ p → t ≠ q → 0 ≤ H t) ∨ (∀ t ∈ Ioo a b, t ≠ p → t ≠ q → H t ≤ 0)) :
    IntervalIntegrable H volume a b ∧
      ∀ (η η' : ℝ → ℝ), ContinuousOn η (Icc a b) → ContinuousOn η' (Icc a b) →
        (∀ t ∈ Ioo a b, HasDerivAt η (η' t) t) →
        ∫ t in a..b, (H t * η t + G t * η' t) = G b * η b - G a * η a := by
  by_cases hp : p ∈ Ioo a b
  · have hap : a ≤ p := hp.1.le
    have hpb : p ≤ b := hp.2.le
    have hsub1 : Ioo a p \ {q} ⊆ Ioo a b \ {p, q} := by
      rintro t ⟨⟨ht1, ht2⟩, hne⟩
      exact ⟨⟨ht1, ht2.trans hp.2⟩, by simp [ht2.ne, hne]⟩
    have hsub2 : Ioo p b \ {q} ⊆ Ioo a b \ {p, q} := by
      rintro t ⟨⟨ht1, ht2⟩, hne⟩
      exact ⟨⟨hp.1.trans ht1, ht2⟩, by simp [ht1.ne', hne]⟩
    have hL := ftc_one_sing hap q (hGc.mono (Icc_subset_Icc_right hpb))
      (fun t ht hq => hGH t ⟨ht.1, ht.2.trans hp.2⟩ ht.2.ne hq)
      (hHc.mono hsub1)
      (hHsign.imp (fun h t ht hq => h t ⟨ht.1, ht.2.trans hp.2⟩ ht.2.ne hq)
        (fun h t ht hq => h t ⟨ht.1, ht.2.trans hp.2⟩ ht.2.ne hq))
    have hR := ftc_one_sing hpb q (hGc.mono (Icc_subset_Icc_left hap))
      (fun t ht hq => hGH t ⟨hp.1.trans ht.1, ht.2⟩ ht.1.ne' hq)
      (hHc.mono hsub2)
      (hHsign.imp (fun h t ht hq => h t ⟨hp.1.trans ht.1, ht.2⟩ ht.1.ne' hq)
        (fun h t ht hq => h t ⟨hp.1.trans ht.1, ht.2⟩ ht.1.ne' hq))
    refine ⟨hL.1.trans hR.1, fun η η' hηc hη'c hηd => ?_⟩
    have h1 := hL.2 η η' (hηc.mono (Icc_subset_Icc_right hpb)) (hη'c.mono (Icc_subset_Icc_right hpb))
      (fun t ht => hηd t ⟨ht.1, ht.2.trans hp.2⟩)
    have h2 := hR.2 η η' (hηc.mono (Icc_subset_Icc_left hap)) (hη'c.mono (Icc_subset_Icc_left hap))
      (fun t ht => hηd t ⟨hp.1.trans ht.1, ht.2⟩)
    have hint1 : IntervalIntegrable (fun t => H t * η t + G t * η' t) volume a p := by
      exact (hL.1.mul_continuousOn (by rw [uIcc_of_le hap]; exact hηc.mono (Icc_subset_Icc_right hpb))).add
        (((hGc.mono (Icc_subset_Icc_right hpb)).mul (hη'c.mono (Icc_subset_Icc_right hpb))).mono (by rw [uIcc_of_le hap])).intervalIntegrable
    have hint2 : IntervalIntegrable (fun t => H t * η t + G t * η' t) volume p b := by
      exact (hR.1.mul_continuousOn (by rw [uIcc_of_le hpb]; exact hηc.mono (Icc_subset_Icc_left hap))).add
        (((hGc.mono (Icc_subset_Icc_left hap)).mul (hη'c.mono (Icc_subset_Icc_left hap))).mono (by rw [uIcc_of_le hpb])).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
    ring
  · have hsub : Ioo a b \ {q} ⊆ Ioo a b \ {p, q} := by
      rintro t ⟨ht, hne⟩
      exact ⟨ht, by simp [show t ≠ p from fun h => hp (h ▸ ht), hne]⟩
    exact ftc_one_sing hab q hGc
      (fun t ht hq => hGH t ht (fun h => hp (h ▸ ht)) hq)
      (hHc.mono hsub)
      (hHsign.imp (fun h t ht hq => h t ht (fun h => hp (h ▸ ht)) hq)
        (fun h t ht hq => h t ht (fun h => hp (h ▸ ht)) hq))

/-! ### Part 3: Linear isometry equivalence `e1 : Coord 1 ≃ₗᵢ[ℝ] ℝ` -/

noncomputable def e1 : Coord 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    change |x 0| = √(x 0 ^ 2)
    exact (Real.sqrt_sq_eq_abs (x 0)).symm

lemma e1_axis : e1 (axis (n := 1) 0) = 1 := by
  change (EuclideanSpace.basisFun (Fin 1) ℝ 0) 0 = 1
  simp [EuclideanSpace.basisFun_apply]

lemma e1_symm_eq_smul (t : ℝ) : e1.symm t = t • axis (n := 1) 0 := by
  apply e1.injective
  simp [e1_axis]

lemma e1_measurePreserving : MeasurePreserving e1 volume volume :=
  e1.measurePreserving

lemma e1_symm_measurePreserving : MeasurePreserving e1.symm volume volume :=
  e1.symm.measurePreserving

lemma e1_image_ball (x : Coord 1) (r : ℝ) :
    e1 '' Metric.ball x r = Ioo (e1 x - r) (e1 x + r) := by
  ext t
  simp only [mem_image, Metric.mem_ball, dist_eq_norm, mem_Ioo]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← e1.norm_map, map_sub, Real.norm_eq_abs, abs_sub_lt_iff] at hy
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · intro ht
    refine ⟨e1.symm t, ?_, e1.apply_symm_apply t⟩
    rw [← e1.norm_map, map_sub, e1.apply_symm_apply, Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma e1_preimage_Ioo (x : Coord 1) (r : ℝ) :
    e1 ⁻¹' Ioo (e1 x - r) (e1 x + r) = Metric.ball x r := by
  rw [← e1_image_ball, Set.preimage_image_eq _ e1.injective]

lemma e1_inner (v w : Coord 1) : inner ℝ v w = e1 v * e1 w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_one, e1, mul_comm]
  rfl

lemma integrableOn_ball_iff {x : Coord 1} {r : ℝ} {f : Coord 1 → ℝ} :
    IntegrableOn f (Metric.ball x r) volume ↔
      IntegrableOn (f ∘ e1.symm) (Ioo (e1 x - r) (e1 x + r)) volume := by
  have hmp : MeasurePreserving e1.symm (volume.restrict (Ioo (e1 x - r) (e1 x + r)))
      (volume.restrict (Metric.ball x r)) := by
    have hpre : e1.symm ⁻¹' Metric.ball x r = Ioo (e1 x - r) (e1 x + r) := by
      ext t
      simp [← e1_preimage_Ioo]
    rw [← hpre]
    exact e1_symm_measurePreserving.restrict_preimage measurableSet_ball
  exact hmp.integrable_comp_emb e1.symm.toHomeomorph.measurableEmbedding |>.symm

lemma integral_ball_eq_intervalIntegral {x : Coord 1} {r : ℝ} (hr : 0 < r) (f : Coord 1 → ℝ) :
    (∫ y in Metric.ball x r, f y) = ∫ t in (e1 x - r)..(e1 x + r), f (e1.symm t) := by
  have hle : e1 x - r ≤ e1 x + r := by linarith
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have hpre : e1.symm ⁻¹' Metric.ball x r = Ioo (e1 x - r) (e1 x + r) := by
    ext t
    simp [← e1_preimage_Ioo]
  rw [← hpre]
  exact (e1_symm_measurePreserving.setIntegral_preimage_emb
    e1.symm.toHomeomorph.measurableEmbedding f (Metric.ball x r)).symm

lemma hasWeakPartial_of_1d {x : Coord 1} {r : ℝ} (hr : 0 < r) {f d : Coord 1 → ℝ}
    (hf : IntegrableOn (f ∘ e1.symm) (Ioo (e1 x - r) (e1 x + r)) volume)
    (hd : IntegrableOn (d ∘ e1.symm) (Ioo (e1 x - r) (e1 x + r)) volume)
    (hibp : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo (e1 x - r) (e1 x + r) →
      (∫ t in (e1 x - r)..(e1 x + r), f (e1.symm t) * deriv ψ t) =
        -(∫ t in (e1 x - r)..(e1 x + r), d (e1.symm t) * ψ t)) :
    HasWeakPartial (Metric.ball x r) 0 f d := by
  refine ⟨(integrableOn_ball_iff.mpr hf).locallyIntegrableOn,
    (integrableOn_ball_iff.mpr hd).locallyIntegrableOn, ?_⟩
  intro φ hφ_smooth hφ_supp hφ_tsupp
  let ψ : ℝ → ℝ := φ ∘ e1.symm
  have hψ_smooth : ContDiff ℝ ∞ ψ := hφ_smooth.comp e1.symm.toContinuousLinearEquiv.contDiff
  have hψ_supp : HasCompactSupport ψ := by
    exact hφ_supp.comp_homeomorph e1.symm.toHomeomorph
  have hψ_tsupp : tsupport ψ ⊆ Ioo (e1 x - r) (e1 x + r) := by
    have : tsupport ψ = e1.symm ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ e1.symm.toHomeomorph
    rw [this]
    intro t ht
    have hmem : e1.symm t ∈ Metric.ball x r := hφ_tsupp ht
    simpa [← e1_preimage_Ioo] using hmem
  have hderiv : ∀ t : ℝ, fderiv ℝ φ (e1.symm t) (axis (n := 1) 0) = deriv ψ t := by
    intro t
    have hφd : HasFDerivAt φ (fderiv ℝ φ (e1.symm t)) (e1.symm t) :=
      (hφ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have he1d : HasDerivAt (fun s : ℝ => e1.symm s) (axis (n := 1) 0) t := by
      have h1 := e1.symm.toContinuousLinearEquiv.hasFDerivAt (x := t)
      have h2 := h1.hasDerivAt
      have heq : (e1.symm.toContinuousLinearEquiv : ℝ →L[ℝ] Coord 1) 1 = axis (n := 1) 0 := by
        change e1.symm 1 = axis (n := 1) 0
        rw [e1_symm_eq_smul, one_smul]
      rwa [heq] at h2
    exact (hφd.comp_hasDerivAt t he1d).deriv.symm
  rw [integral_ball_eq_intervalIntegral hr, integral_ball_eq_intervalIntegral hr]
  simp_rw [hderiv]
  exact hibp ψ hψ_smooth hψ_supp hψ_tsupp

/-! ### Part 4: The Riemannian metric `myMetric` on `Coord 1` -/

noncomputable def myMetric :
    Bundle.ContinuousRiemannianMetric (Coord 1) (TangentSpace 𝓘(ℝ, Coord 1) : Coord 1 → Type) where
  inner x := (1 + u (e1 x)) • (innerSL ℝ : Coord 1 →L[ℝ] Coord 1 →L[ℝ] ℝ)
  symm x v w := by
    let v' : Coord 1 := v
    let w' : Coord 1 := w
    change (1 + u (e1 x)) * inner ℝ v' w' = (1 + u (e1 x)) * inner ℝ w' v'
    rw [real_inner_comm]
  pos x v hv := by
    let v' : Coord 1 := v
    change 0 < (1 + u (e1 x)) * inner ℝ v' v'
    have h1 : 0 < 1 + u (e1 x) := by linarith [u_nonneg (e1 x)]
    have h2 : 0 < inner ℝ v' v' := real_inner_self_pos.mpr hv
    exact mul_pos h1 h2
  isVonNBounded x := by
    have hsub : {v : Coord 1 | ((1 + u (e1 x)) • (innerSL ℝ : Coord 1 →L[ℝ] Coord 1 →L[ℝ] ℝ)) v v < 1} ⊆ Metric.ball 0 1 := by
      intro v hv
      simp only [mem_setOf_eq, ContinuousLinearMap.smul_apply, smul_eq_mul,
        innerSL_apply_apply, real_inner_self_eq_norm_sq] at hv
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : 1 ≤ 1 + u (e1 x) := by linarith [u_nonneg (e1 x)]
      have hsq : ‖v‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖v‖]
      nlinarith [norm_nonneg v]
    exact (NormedSpace.isVonNBounded_ball ℝ (Coord 1) 1).subset hsub
  continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have hc : Continuous (fun b : Coord 1 => (1 + u (e1 b)) • innerSL (𝕜 := ℝ) (E := Coord 1)) :=
      (continuous_const.add (continuous_u.comp e1.continuous)).smul continuous_const
    refine hc.continuousAt.congr ?_
    filter_upwards with b
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, chartAt_self_eq,
      tangentBundleCore, fderivWithin_univ]
    rfl

lemma metricCoeff_myMetric
    (e : OpenPartialHomeomorph (Coord 1) (Coord 1))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord 1) ∞ (Coord 1))
    {x : Coord 1} (hx : x ∈ e.target) :
    metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0 x =
      (1 + u (e1 (e.symm x))) * (deriv (fun t => e1 (e.symm (e1.symm t))) (e1 x)) ^ 2 := by
  unfold metricCoeff
  dsimp only [myMetric]
  let Dv : Coord 1 := mfderiv 𝓘(ℝ, Coord 1) 𝓘(ℝ, Coord 1) (e.symm : Coord 1 → Coord 1) x (axis (n := 1) 0)
  change (1 + u (e1 (e.symm x))) * inner ℝ Dv Dv = _
  have hD : Dv = fderiv ℝ (e.symm : Coord 1 → Coord 1) x (axis (n := 1) 0) := by
    dsimp only [Dv]
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hD, e1_inner]
  have hsmooth : ContDiffOn ℝ ∞ (e.symm : Coord 1 → Coord 1) e.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).contDiffOn
  have hdiff : DifferentiableAt ℝ (e.symm : Coord 1 → Coord 1) x :=
    (hsmooth.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hx)
  have hφd : HasDerivAt (fun t : ℝ => e1 (e.symm (e1.symm t)))
      (e1 (fderiv ℝ (e.symm : Coord 1 → Coord 1) x (axis (n := 1) 0))) (e1 x) := by
    have h1 : HasDerivAt (fun t : ℝ => e1.symm t) (axis (n := 1) 0) (e1 x) := by
      have h1' := (e1.symm.toContinuousLinearEquiv.hasFDerivAt (x := e1 x)).hasDerivAt
      have heq : (e1.symm.toContinuousLinearEquiv : ℝ →L[ℝ] Coord 1) 1 = axis (n := 1) 0 := by
        change e1.symm 1 = axis (n := 1) 0
        rw [e1_symm_eq_smul, one_smul]
      rwa [heq] at h1'
    have h2 : HasFDerivAt (e.symm : Coord 1 → Coord 1) (fderiv ℝ e.symm x) (e1.symm (e1 x)) := by
      simpa using hdiff.hasFDerivAt
    have h3 : HasFDerivAt (e1.toContinuousLinearEquiv : Coord 1 → ℝ)
        (e1.toContinuousLinearEquiv : Coord 1 →L[ℝ] ℝ) (e.symm (e1.symm (e1 x))) :=
      e1.toContinuousLinearEquiv.hasFDerivAt
    have hcomp := (h3.comp (e1.symm (e1 x)) h2).comp_hasDerivAt (e1 x) h1
    exact hcomp
  rw [hφd.deriv]
  ring

/-! ### Part 5: `IsW2pMetric 1 myMetric` -/

lemma deriv_chart_ne_zero
    (e : OpenPartialHomeomorph (Coord 1) (Coord 1))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord 1) ∞ (Coord 1))
    {t : ℝ} (ht : e1.symm t ∈ e.target) :
    deriv (fun s => e1 (e.symm (e1.symm s))) t ≠ 0 := by
  let φ : ℝ → ℝ := fun s => e1 (e.symm (e1.symm s))
  let ψ : ℝ → ℝ := fun s => e1 (e (e1.symm s))
  have hφs : ContDiffAt ℝ ∞ φ t := by
    have hs : ContDiffAt ℝ ∞ (e.symm : Coord 1 → Coord 1) (e1.symm t) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contDiffOn.contDiffAt (e.open_target.mem_nhds ht)
    exact (e1.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hs).comp t
      e1.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have hψs : ContDiffAt ℝ ∞ ψ (φ t) := by
    have hmem : e.symm (e1.symm t) ∈ e.source := e.map_target ht
    have hs : ContDiffAt ℝ ∞ (e : Coord 1 → Coord 1) (e.symm (e1.symm t)) :=
      (contMDiffOn_of_mem_maximalAtlas he).contDiffOn.contDiffAt (e.open_source.mem_nhds hmem)
    have heq : e1.symm (φ t) = e.symm (e1.symm t) := e1.symm_apply_apply _
    rw [← heq] at hs
    exact (e1.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hs).comp (φ t)
      e1.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have hcomp : HasDerivAt (ψ ∘ φ) (deriv ψ (φ t) * deriv φ t) t :=
    (hψs.differentiableAt (by simp)).hasDerivAt.comp t (hφs.differentiableAt (by simp)).hasDerivAt
  have hid : (ψ ∘ φ) =ᶠ[𝓝 t] id := by
    have hopen : IsOpen (e1.symm ⁻¹' e.target) := e.open_target.preimage e1.symm.continuous
    filter_upwards [hopen.mem_nhds ht] with s hs
    simp only [Function.comp_apply, ψ, φ, LinearIsometryEquiv.symm_apply_apply, id_eq]
    rw [e.right_inv hs, e1.apply_symm_apply]
  have h1 : HasDerivAt (ψ ∘ φ) 1 t := (hasDerivAt_id t).congr_of_eventuallyEq hid
  have heq : deriv ψ (φ t) * deriv φ t = 1 := hcomp.unique h1
  intro h0
  rw [h0, mul_zero] at heq
  norm_num at heq

lemma isW2pMetric_myMetric : IsW2pMetric (n := 1) (M := Coord 1) 1 myMetric := by
  intro e he x hx
  obtain ⟨r, hr, hcb⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ e.target := by
    obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.mp e.open_target x hx
    exact ⟨r' / 2, half_pos hr', (Metric.closedBall_subset_ball (half_lt_self hr')).trans hball⟩
  refine ⟨r, hr, Metric.ball_subset_closedBall.trans hcb, fun i j => ?_⟩
  fin_cases i; fin_cases j
  let a : ℝ := e1 x - r
  let b : ℝ := e1 x + r
  have hab : a ≤ b := by linarith
  have hIcc_sub : ∀ t ∈ Icc a b, e1.symm t ∈ e.target := by
    intro t ht
    apply hcb
    rw [Metric.mem_closedBall, dist_eq_norm, ← e1.norm_map]
    simp only [map_sub, LinearIsometryEquiv.apply_symm_apply, Real.norm_eq_abs]
    rw [abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let φ : ℝ → ℝ := fun t => e1 (e.symm (e1.symm t))
  have hφ_smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ φ t := by
    intro t ht
    have hs : ContDiffAt ℝ ∞ (e.symm : Coord 1 → Coord 1) (e1.symm t) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contDiffOn.contDiffAt (e.open_target.mem_nhds (hIcc_sub t ht))
    exact (e1.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hs).comp t
      e1.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have hφ's : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (deriv φ) t := fun t ht =>
    (hφ_smooth t ht).derivWithin (by simp)
  have hφ''s : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (deriv (deriv φ)) t := fun t ht =>
    (hφ's t ht).derivWithin (by simp)
  have hφ'''s : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (deriv (deriv (deriv φ))) t := fun t ht =>
    (hφ''s t ht).derivWithin (by simp)
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hφ_smooth t ht).continuousAt.continuousWithinAt
  have hφ'c : ContinuousOn (deriv φ) (Icc a b) := fun t ht => (hφ's t ht).continuousAt.continuousWithinAt
  have hφ''c : ContinuousOn (deriv (deriv φ)) (Icc a b) := fun t ht => (hφ''s t ht).continuousAt.continuousWithinAt
  have hφ'''c : ContinuousOn (deriv (deriv (deriv φ))) (Icc a b) := fun t ht => (hφ'''s t ht).continuousAt.continuousWithinAt
  have hφd : ∀ t ∈ Icc a b, HasDerivAt φ (deriv φ t) t := fun t ht =>
    ((hφ_smooth t ht).differentiableAt (by simp)).hasDerivAt
  have hφ'd : ∀ t ∈ Icc a b, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t ht =>
    ((hφ's t ht).differentiableAt (by simp)).hasDerivAt
  have hφ''d : ∀ t ∈ Icc a b, HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) t) t := fun t ht =>
    ((hφ''s t ht).differentiableAt (by simp)).hasDerivAt
  have hφ'_ne : ∀ t ∈ Icc a b, deriv φ t ≠ 0 := fun t ht =>
    deriv_chart_ne_zero e he (hIcc_sub t ht)
  -- `deriv φ` has constant sign on `Icc a b` by IVT
  have hφ'_sign : (∀ t ∈ Icc a b, 0 < deriv φ t) ∨ (∀ t ∈ Icc a b, deriv φ t < 0) := by
    have hne : deriv φ a ≠ 0 := hφ'_ne a (left_mem_Icc.mpr hab)
    rcases lt_or_gt_of_ne hne with ha_neg | ha_pos
    · right
      intro t ht
      by_contra hnot
      push_neg at hnot
      have h0 : (0 : ℝ) ∈ Icc (deriv φ a) (deriv φ t) := ⟨ha_neg.le, hnot⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 (hφ'c.mono (Icc_subset_Icc_right ht.2)) h0
      exact hφ'_ne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
    · left
      intro t ht
      by_contra hnot
      push_neg at hnot
      have h0 : (0 : ℝ) ∈ Icc (deriv φ t) (deriv φ a) := ⟨hnot, ha_pos.le⟩
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 (hφ'c.mono (Icc_subset_Icc_right ht.2)) h0
      exact hφ'_ne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  -- Hence `φ` is injective on `Icc a b`
  have hφ_inj : Set.InjOn φ (Icc a b) := by
    rcases hφ'_sign with hpos | hneg
    · exact (strictMonoOn_of_deriv_pos (convex_Icc a b) hφc
        (fun t ht => hpos t (Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)))).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Icc a b) hφc
        (fun t ht => hneg t (Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)))).injOn
  -- Define 1D metric coeff `F`, its first derivative `F'`, and its second weak derivative `F''`
  let F : ℝ → ℝ := fun t => (1 + u (φ t)) * (deriv φ t) ^ 2
  let g1 : ℝ → ℝ := fun t => (deriv φ t) ^ 3
  let g1' : ℝ → ℝ := fun t => 3 * (deriv φ t) ^ 2 * deriv (deriv φ) t
  let g2 : ℝ → ℝ := fun t => 2 * (1 + u (φ t)) * deriv φ t * deriv (deriv φ) t
  let g2' : ℝ → ℝ := fun t =>
    2 * (v (φ t) * deriv φ t) * deriv φ t * deriv (deriv φ) t +
    2 * (1 + u (φ t)) * (deriv (deriv φ) t * deriv (deriv φ) t + deriv φ t * deriv (deriv (deriv φ)) t)
  let F' : ℝ → ℝ := fun t => v (φ t) * g1 t + g2 t
  let F'' : ℝ → ℝ := fun t => w (φ t) * deriv φ t * g1 t + v (φ t) * g1' t + g2' t
  have hF_eq : ∀ t ∈ Ioo a b, metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0 (e1.symm t) = F t := by
    intro t ht
    rw [metricCoeff_myMetric e he (hIcc_sub t (Ioo_subset_Icc_self ht))]
    simp only [LinearIsometryEquiv.apply_symm_apply, F, φ]
  have hFc : ContinuousOn F (Icc a b) :=
    (continuousOn_const.add (continuous_u.comp_continuousOn hφc)).mul (hφ'c.pow 2)
  have hg1c : ContinuousOn g1 (Icc a b) := hφ'c.pow 3
  have hg1'c : ContinuousOn g1' (Icc a b) := ((continuousOn_const.mul (hφ'c.pow 2)).mul hφ''c)
  have hg2c : ContinuousOn g2 (Icc a b) :=
    ((continuousOn_const.mul (continuousOn_const.add (continuous_u.comp_continuousOn hφc))).mul hφ'c).mul hφ''c
  have hg2'c : ContinuousOn g2' (Icc a b) := by
    have h1 : ContinuousOn (fun t => 2 * (v (φ t) * deriv φ t) * deriv φ t * deriv (deriv φ) t) (Icc a b) :=
      (((continuousOn_const.mul ((continuous_v.comp_continuousOn hφc).mul hφ'c)).mul hφ'c).mul hφ''c)
    have h2 : ContinuousOn (fun t => 2 * (1 + u (φ t)) *
        (deriv (deriv φ) t * deriv (deriv φ) t + deriv φ t * deriv (deriv (deriv φ)) t)) (Icc a b) :=
      (continuousOn_const.mul (continuousOn_const.add (continuous_u.comp_continuousOn hφc))).mul
        ((hφ''c.mul hφ''c).add (hφ'c.mul hφ'''c))
    exact h1.add h2
  have hF'c : ContinuousOn F' (Icc a b) :=
    ((continuous_v.comp_continuousOn hφc).mul hg1c).add hg2c
  have hFd : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => 1 + u (φ s)) (v (φ t) * deriv φ t) t := by
      simpa using ((hasDerivAt_u (φ t)).comp t (hφd t ht)).const_add 1
    have h2 : HasDerivAt (fun s => (deriv φ s) ^ 2) (2 * deriv φ t * deriv (deriv φ) t) t := by
      have hm := (hφ'd t ht).mul (hφ'd t ht)
      have hfun : (deriv φ * deriv φ) = fun s => (deriv φ s) ^ 2 := by ext s; dsimp; ring
      rw [hfun, show deriv (deriv φ) t * deriv φ t + deriv φ t * deriv (deriv φ) t =
        2 * deriv φ t * deriv (deriv φ) t by ring] at hm
      exact hm
    have h3 := h1.mul h2
    have hfun : ((fun s => 1 + u (φ s)) * fun s => (deriv φ s) ^ 2) = F := rfl
    rw [hfun] at h3
    rw [show v (φ t) * deriv φ t * deriv φ t ^ 2 +
        (1 + u (φ t)) * (2 * deriv φ t * deriv (deriv φ) t) = F' t by
      dsimp only [F', g1, g2]; ring] at h3
    exact h3
  have hg1d : ∀ t ∈ Icc a b, HasDerivAt g1 (g1' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => deriv φ s * deriv φ s)
        (deriv (deriv φ) t * deriv φ t + deriv φ t * deriv (deriv φ) t) t :=
      (hφ'd t ht).mul (hφ'd t ht)
    have h2 := h1.mul (hφ'd t ht)
    have hfun : ((fun s => deriv φ s * deriv φ s) * deriv φ) = g1 := by
      ext s; dsimp only [Pi.mul_apply, g1]; ring
    rw [hfun] at h2
    rw [show (deriv (deriv φ) t * deriv φ t + deriv φ t * deriv (deriv φ) t) * deriv φ t +
        deriv φ t * deriv φ t * deriv (deriv φ) t = g1' t by dsimp only [g1']; ring] at h2
    exact h2
  have hg2d : ∀ t ∈ Icc a b, HasDerivAt g2 (g2' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => 2 * (1 + u (φ s))) (2 * (v (φ t) * deriv φ t)) t := by
      simpa using (((hasDerivAt_u (φ t)).comp t (hφd t ht)).const_add 1).const_mul 2
    have h2 : HasDerivAt (fun s => deriv φ s * deriv (deriv φ) s)
        (deriv (deriv φ) t * deriv (deriv φ) t + deriv φ t * deriv (deriv (deriv φ)) t) t :=
      (hφ'd t ht).mul (hφ''d t ht)
    have h3 := h1.mul h2
    have hfun : ((fun s => 2 * (1 + u (φ s))) * fun s => deriv φ s * deriv (deriv φ) s) = g2 := by
      ext s; dsimp only [Pi.mul_apply, g2]; ring
    rw [hfun] at h3
    rw [show 2 * (v (φ t) * deriv φ t) * (deriv φ t * deriv (deriv φ) t) +
        2 * (1 + u (φ t)) * (deriv (deriv φ) t * deriv (deriv φ) t + deriv φ t * deriv (deriv (deriv φ)) t) =
        g2' t by dsimp only [g2']; ring] at h3
    exact h3
  -- Find the at most two points where `φ t = 0` or `φ t = c0`
  classical
  let p0 : ℝ := if h : ∃ t ∈ Ioo a b, φ t = 0 then Classical.choose h else a - 1
  let q0 : ℝ := if h : ∃ t ∈ Ioo a b, φ t = c0 then Classical.choose h else a - 1
  have hφ_ne0 : ∀ t ∈ Ioo a b, t ≠ p0 → φ t ≠ 0 := by
    intro t ht hne h0
    have hex : ∃ s ∈ Ioo a b, φ s = 0 := ⟨t, ht, h0⟩
    have hp0_mem : p0 ∈ Ioo a b := by
      dsimp only [p0]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hp0_eq : φ p0 = 0 := by
      dsimp only [p0]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    exact hne (hφ_inj (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hp0_mem) (h0.trans hp0_eq.symm))
  have hφ_nec : ∀ t ∈ Ioo a b, t ≠ q0 → φ t ≠ c0 := by
    intro t ht hne hc
    have hex : ∃ s ∈ Ioo a b, φ s = c0 := ⟨t, ht, hc⟩
    have hq0_mem : q0 ∈ Ioo a b := by
      dsimp only [q0]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hq0_eq : φ q0 = c0 := by
      dsimp only [q0]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    exact hne (hφ_inj (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hq0_mem) (hc.trans hq0_eq.symm))
  -- Apply `ftc_two_sing` to `G = v ∘ φ` and `H = (w ∘ φ) * deriv φ`
  have hftc := ftc_two_sing hab p0 q0
    (continuous_v.comp_continuousOn hφc)
    (fun t ht hp hq => (hasDerivAt_v_of_ne (hφ_ne0 t ht hp) (hφ_nec t ht hq)).comp t (hφd t (Ioo_subset_Icc_self ht)))
    (fun t ⟨ht, hne⟩ => by
      have hp : t ≠ p0 := fun h => hne (by simp [h])
      have hq : t ≠ q0 := fun h => hne (by simp [h])
      have hc1 : ContinuousAt (fun s => w (φ s)) t :=
        (continuousAt_w_of_ne (hφ_ne0 t ht hp) (hφ_nec t ht hq)).comp (hφ_smooth t (Ioo_subset_Icc_self ht)).continuousAt
      have hc2 : ContinuousAt (deriv φ) t := (hφ's t (Ioo_subset_Icc_self ht)).continuousAt
      exact (hc1.mul hc2).continuousWithinAt)
    (hφ'_sign.imp
      (fun hpos t ht _ _ => mul_nonneg (w_nonneg (φ t)) (hpos t (Ioo_subset_Icc_self ht)).le)
      (fun hneg t ht _ _ => mul_nonpos_of_nonneg_of_nonpos (w_nonneg (φ t)) (hneg t (Ioo_subset_Icc_self ht)).le))
  -- Now package `W2pOn 1 (Metric.ball x r) (metricCoeff myMetric e 0 0)`
  have hF_int : IntegrableOn (fun t => metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0 (e1.symm t)) (Ioo a b) volume := by
    have hFc_int : IntegrableOn F (Ioo a b) volume := hFc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact hFc_int.congr_fun (fun t ht => (hF_eq t ht).symm) measurableSet_Ioo
  have hF'_int : IntegrableOn F' (Ioo a b) volume := hF'c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hF''_int : IntegrableOn F'' (Ioo a b) volume := by
    have h1 : IntervalIntegrable (fun t => w (φ t) * deriv φ t * g1 t) volume a b :=
      hftc.1.mul_continuousOn (by rw [uIcc_of_le hab]; exact hg1c)
    have h1' : IntegrableOn (fun t => w (φ t) * deriv φ t * g1 t) (Ioo a b) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h1).mono_set Ioo_subset_Ioc_self
    have h2 : IntegrableOn (fun t => v (φ t) * g1' t) (Ioo a b) volume :=
      ((continuous_v.comp_continuousOn hφc).mul hg1'c).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h3 : IntegrableOn g2' (Ioo a b) volume := hg2'c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact (h1'.add h2).add h3
  have hmemLp_F : MemLp (metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0) (ENNReal.ofReal 1)
      (volume.restrict (Metric.ball x r)) := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact integrableOn_ball_iff.mpr hF_int
  have hF'_comp : (F' ∘ e1) ∘ e1.symm = F' := by ext t; simp
  have hF''_comp : (F'' ∘ e1) ∘ e1.symm = F'' := by ext t; simp
  refine ⟨hmemLp_F, fun _ => F' ∘ e1, ?_, ?_⟩
  · intro l
    fin_cases l
    refine ⟨hasWeakPartial_of_1d hr hF_int (by rw [hF'_comp]; exact hF'_int) ?_, ?_⟩
    · intro ψ hψs _ hψt
      have hψa : ψ a = 0 := by
        by_contra hne
        exact lt_irrefl a (hψt (subset_tsupport ψ hne)).1
      have hψb : ψ b = 0 := by
        by_contra hne
        exact lt_irrefl b (hψt (subset_tsupport ψ hne)).2
      have hψc : ContinuousOn ψ (Icc a b) := hψs.continuous.continuousOn
      have hψ'c : ContinuousOn (deriv ψ) (Icc a b) :=
        (hψs.deriv' (n := ∞)).continuous.continuousOn
      have hψd : ∀ t ∈ Icc a b, HasDerivAt ψ (deriv ψ t) t := fun t _ =>
        (hψs.differentiable (by simp)).differentiableAt.hasDerivAt
      have hftc1 : ∫ t in a..b, (F' t * ψ t + F t * deriv ψ t) = F b * ψ b - F a * ψ a := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hFc.mul hψc)
          (fun t ht => (hFd t (Ioo_subset_Icc_self ht)).mul (hψd t (Ioo_subset_Icc_self ht)))
        exact (((hF'c.mul hψc).add (hFc.mul hψ'c)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
      rw [hψa, hψb, mul_zero, mul_zero, sub_zero] at hftc1
      have hadd := intervalIntegral.integral_add (μ := volume)
        (((hF'c.mul hψc).mono (by rw [uIcc_of_le hab])).intervalIntegrable)
        (((hFc.mul hψ'c).mono (by rw [uIcc_of_le hab])).intervalIntegrable)
      dsimp only [Pi.mul_apply] at hadd
      rw [hadd] at hftc1
      have hcongr : (∫ t in a..b, metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0 (e1.symm t) * deriv ψ t) =
          ∫ t in a..b, F t * deriv ψ t := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hF_eq t ht]
      change (∫ t in a..b, metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0 (e1.symm t) * deriv ψ t) =
        -(∫ t in a..b, (F' ∘ e1) (e1.symm t) * ψ t)
      rw [hcongr]
      simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      linarith
    · rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
      exact integrableOn_ball_iff.mpr (by rw [hF'_comp]; exact hF'_int)
  · intro l m
    fin_cases l; fin_cases m
    refine ⟨F'' ∘ e1, hasWeakPartial_of_1d hr (by rw [hF'_comp]; exact hF'_int)
      (by rw [hF''_comp]; exact hF''_int) ?_, ?_⟩
    · intro ψ hψs _ hψt
      have hψa : ψ a = 0 := by
        by_contra hne
        exact lt_irrefl a (hψt (subset_tsupport ψ hne)).1
      have hψb : ψ b = 0 := by
        by_contra hne
        exact lt_irrefl b (hψt (subset_tsupport ψ hne)).2
      have hψc : ContinuousOn ψ (Icc a b) := hψs.continuous.continuousOn
      have hψ'c : ContinuousOn (deriv ψ) (Icc a b) :=
        (hψs.deriv' (n := ∞)).continuous.continuousOn
      have hψd : ∀ t ∈ Icc a b, HasDerivAt ψ (deriv ψ t) t := fun t _ =>
        (hψs.differentiable (by simp)).differentiableAt.hasDerivAt
      -- Part A: `(v ∘ φ) * (g1 * ψ)` via `hftc.2`
      let η : ℝ → ℝ := fun t => g1 t * ψ t
      let η' : ℝ → ℝ := fun t => g1' t * ψ t + g1 t * deriv ψ t
      have hA : ∫ t in a..b, (w (φ t) * deriv φ t * η t + v (φ t) * η' t) =
          v (φ b) * η b - v (φ a) * η a :=
        hftc.2 η η' (hg1c.mul hψc) ((hg1'c.mul hψc).add (hg1c.mul hψ'c))
          (fun t ht => (hg1d t (Ioo_subset_Icc_self ht)).mul (hψd t (Ioo_subset_Icc_self ht)))
      rw [show η a = 0 by simp [η, hψa], show η b = 0 by simp [η, hψb], mul_zero, mul_zero, sub_zero] at hA
      -- Part B: `g2 * ψ` via standard FTC
      have hB : ∫ t in a..b, (g2' t * ψ t + g2 t * deriv ψ t) = g2 b * ψ b - g2 a * ψ a := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hg2c.mul hψc)
          (fun t ht => (hg2d t (Ioo_subset_Icc_self ht)).mul (hψd t (Ioo_subset_Icc_self ht)))
        exact (((hg2'c.mul hψc).add (hg2c.mul hψ'c)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
      rw [hψa, hψb, mul_zero, mul_zero, sub_zero] at hB
      have hintA : IntervalIntegrable (fun t => w (φ t) * deriv φ t * η t + v (φ t) * η' t) volume a b := by
        exact (hftc.1.mul_continuousOn (by rw [uIcc_of_le hab]; exact hg1c.mul hψc)).add
          ((((continuous_v.comp_continuousOn hφc).mul ((hg1'c.mul hψc).add (hg1c.mul hψ'c))).mono
            (by rw [uIcc_of_le hab])).intervalIntegrable)
      have hintB : IntervalIntegrable (fun t => g2' t * ψ t + g2 t * deriv ψ t) volume a b :=
        (((hg2'c.mul hψc).add (hg2c.mul hψ'c)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
      have hsum : ∫ t in a..b, (F'' t * ψ t + F' t * deriv ψ t) = 0 := by
        have hfun : (fun t => F'' t * ψ t + F' t * deriv ψ t) =
            fun t => (w (φ t) * deriv φ t * η t + v (φ t) * η' t) + (g2' t * ψ t + g2 t * deriv ψ t) := by
          ext t; dsimp only [F'', F', η, η']; ring
        rw [hfun, intervalIntegral.integral_add hintA hintB, hA, hB, add_zero]
      have hint1 : IntervalIntegrable (fun t => F'' t * ψ t) volume a b := by
        have hF''_ii : IntervalIntegrable F'' volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hF''_int
        exact hF''_ii.mul_continuousOn (by rw [uIcc_of_le hab]; exact hψc)
      have hint2 : IntervalIntegrable (fun t => F' t * deriv ψ t) volume a b :=
        ((hF'c.mul hψ'c).mono (by rw [uIcc_of_le hab])).intervalIntegrable
      rw [intervalIntegral.integral_add hint1 hint2] at hsum
      simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      linarith
    · rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
      exact integrableOn_ball_iff.mpr (by rw [hF''_comp]; exact hF''_int)

/-! ### Part 6: Non-integrability helpers for the contradiction at `P = 0` -/

lemma not_integrableOn_inv_sq {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioo 0 δ) volume := by
  intro hint
  have hM : ∀ ε ∈ Ioo 0 δ, (1 / ε - 1 / δ) ≤ ∫ t in Ioo 0 δ, 1 / t ^ 2 := by
    intro ε hε
    have hle : ε ≤ δ := hε.2.le
    have hftc : ∫ t in ε..δ, (1 : ℝ) / t ^ 2 = (-1 / δ) - (-1 / ε) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      · exact (continuousOn_const.div continuousOn_id (fun t ht => (hε.1.trans_le ht.1).ne'))
      · intro t ht
        have ht0 : t ≠ 0 := (hε.1.trans ht.1).ne'
        have hd := (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht0
        dsimp only [id] at hd
        rw [show (0 * t - -1 * 1) / t ^ 2 = 1 / t ^ 2 by ring] at hd
        exact hd
      · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
          (hint.mono_set (Ioo_subset_Ioo hε.1.le le_rfl))
    have hmono : (∫ t in Ioo ε δ, (1 : ℝ) / t ^ 2) ≤ ∫ t in Ioo 0 δ, 1 / t ^ 2 := by
      apply setIntegral_mono_set hint
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        positivity
      · exact Eventually.of_forall (Ioo_subset_Ioo hε.1.le le_rfl)
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at hftc
    have hrew : -1 / δ - -1 / ε = 1 / ε - 1 / δ := by ring
    linarith
  let I := ∫ t in Ioo 0 δ, (1 : ℝ) / t ^ 2
  let ε := min (δ / 2) (1 / (max I 0 + 1 / δ + 1))
  have hε0 : 0 < ε := by
    apply lt_min (half_pos hδ)
    have : 0 < max I 0 + 1 / δ + 1 := by positivity
    positivity
  have hεd : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hM ε ⟨hε0, hεd⟩
  have h2 : ε ≤ 1 / (max I 0 + 1 / δ + 1) := min_le_right _ _
  have h3 : max I 0 + 1 / δ + 1 ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    have hpos : 0 < max I 0 + 1 / δ + 1 := by positivity
    have := (le_div_iff₀ hpos).mp h2
    linarith
  have h4 : I ≤ max I 0 := le_max_left I 0
  linarith

lemma not_integrableOn_inv {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun t : ℝ => 1 / t) (Ioo 0 δ) volume := by
  intro hint
  have hM : ∀ ε ∈ Ioo 0 δ, Real.log δ - Real.log ε ≤ ∫ t in Ioo 0 δ, 1 / t := by
    intro ε hε
    have hle : ε ≤ δ := hε.2.le
    have hftc : ∫ t in ε..δ, (1 : ℝ) / t = Real.log δ - Real.log ε := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      · exact Real.continuousOn_log.mono (fun t ht => (hε.1.trans_le ht.1).ne')
      · intro t ht
        have ht0 : t ≠ 0 := (hε.1.trans ht.1).ne'
        simpa [one_div] using Real.hasDerivAt_log ht0
      · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
          (hint.mono_set (Ioo_subset_Ioo hε.1.le le_rfl))
    have hmono : (∫ t in Ioo ε δ, (1 : ℝ) / t) ≤ ∫ t in Ioo 0 δ, 1 / t := by
      apply setIntegral_mono_set hint
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact div_nonneg zero_le_one ht.1.le
      · exact Eventually.of_forall (Ioo_subset_Ioo hε.1.le le_rfl)
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  let I := ∫ t in Ioo 0 δ, (1 : ℝ) / t
  let ε := min (δ / 2) (Real.exp (Real.log δ - max I 0 - 1))
  have hε0 : 0 < ε := lt_min (half_pos hδ) (Real.exp_pos _)
  have hεd : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hM ε ⟨hε0, hεd⟩
  have h2 : Real.log ε ≤ Real.log δ - max I 0 - 1 := by
    have := Real.log_le_log hε0 (min_le_right _ _)
    rwa [Real.log_exp] at this
  have h3 : I ≤ max I 0 := le_max_left I 0
  linarith

lemma not_integrableOn_inv_mul_neg_log {δ : ℝ} (hδ : 0 < δ) (hδc : δ ≤ c0) :
    ¬ IntegrableOn (fun t : ℝ => 1 / (t * (-Real.log (t / 2)))) (Ioo 0 δ) volume := by
  intro hint
  have hLpos : ∀ t ∈ Ioo 0 δ, 0 < -Real.log (t / 2) := by
    intro t ht
    have h1 : t / 2 ≤ c0 := by linarith [ht.2, hδc]
    exact neg_log_pos (half_pos ht.1) h1
  have hM : ∀ ε ∈ Ioo 0 δ,
      Real.log (-Real.log (ε / 2)) - Real.log (-Real.log (δ / 2)) ≤
        ∫ t in Ioo 0 δ, 1 / (t * (-Real.log (t / 2))) := by
    intro ε hε
    have hle : ε ≤ δ := hε.2.le
    have hftc : ∫ t in ε..δ, (1 : ℝ) / (t * (-Real.log (t / 2))) =
        (-Real.log (-Real.log (δ / 2))) - (-Real.log (-Real.log (ε / 2))) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      · intro t ht
        have ht0 : 0 < t := hε.1.trans_le ht.1
        have hLt : 0 < -Real.log (t / 2) := neg_log_pos (half_pos ht0) (by linarith [ht.2, hδc])
        have hc1 : ContinuousAt (fun s : ℝ => -Real.log (s / 2)) t :=
          (ContinuousAt.comp (g := Real.log) (f := fun s : ℝ => s / 2)
            (Real.continuousAt_log (half_pos ht0).ne') (continuousAt_id.div_const (2 : ℝ))).neg
        exact (ContinuousAt.comp (g := Real.log) (f := fun s : ℝ => -Real.log (s / 2))
          (Real.continuousAt_log hLt.ne') hc1).neg.continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := hε.1.trans ht.1
        have hLt : 0 < -Real.log (t / 2) := hLpos t ⟨ht0, ht.2⟩
        have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
          simpa using (hasDerivAt_id t).div_const (2 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ => -Real.log (s / 2)) (-(1 / t)) t := by
          have hd := ((Real.hasDerivAt_log (half_pos ht0).ne').comp t h1).neg
          rw [show -((t / 2)⁻¹ * (1 / 2)) = -(1 / t) by field_simp [ht0.ne']] at hd
          exact hd
        have h3 : HasDerivAt (fun s : ℝ => -Real.log (-Real.log (s / 2)))
            (1 / (t * (-Real.log (t / 2)))) t := by
          have hd := ((Real.hasDerivAt_log hLt.ne').comp t h2).neg
          rw [show -((-Real.log (t / 2))⁻¹ * -(1 / t)) = 1 / (t * (-Real.log (t / 2))) by
            field_simp [ht0.ne', hLt.ne']] at hd
          exact hd
        exact h3
      · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
          (hint.mono_set (Ioo_subset_Ioo hε.1.le le_rfl))
    have hmono : (∫ t in Ioo ε δ, (1 : ℝ) / (t * (-Real.log (t / 2)))) ≤
        ∫ t in Ioo 0 δ, 1 / (t * (-Real.log (t / 2))) := by
      apply setIntegral_mono_set hint
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hLt := hLpos t ht
        have ht0 := ht.1
        positivity
      · exact Eventually.of_forall (Ioo_subset_Ioo hε.1.le le_rfl)
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  let I := ∫ t in Ioo 0 δ, (1 : ℝ) / (t * (-Real.log (t / 2)))
  let T := Real.exp (max I 0 + Real.log (-Real.log (δ / 2)) + 1)
  let ε := min (δ / 2) (2 * Real.exp (-T))
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have hεd : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hM ε ⟨hε0, hεd⟩
  have hε_le : ε / 2 ≤ Real.exp (-T) := by
    have := min_le_right (δ / 2) (2 * Real.exp (-T))
    linarith
  have hlog1 : Real.log (ε / 2) ≤ -T := by
    have := Real.log_le_log (half_pos hε0) hε_le
    rwa [Real.log_exp] at this
  have hT_le : T ≤ -Real.log (ε / 2) := by linarith
  have hT_pos : 0 < T := Real.exp_pos _
  have hlog2 : max I 0 + Real.log (-Real.log (δ / 2)) + 1 ≤ Real.log (-Real.log (ε / 2)) := by
    have := Real.log_le_log hT_pos hT_le
    rwa [Real.log_exp] at this
  have hI : I ≤ max I 0 := le_max_left I 0
  linarith

/-! ### Part 7: Universe-polymorphic lift `M1.{u} = ULift.{u} (Coord 1)` -/

universe u

abbrev M1 : Type u := ULift.{u} (Coord 1)

instance : SecondCountableTopology M1.{u} :=
  Homeomorph.ulift.isInducing.secondCountableTopology

instance : ChartedSpace (Coord 1) M1.{u} where
  atlas := {Homeomorph.ulift.toOpenPartialHomeomorph}
  chartAt _ := Homeomorph.ulift.toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

instance : IsManifold 𝓘(ℝ, Coord 1) ∞ M1.{u} where
  compatible := by
    rintro e₁ e₂ h₁ h₂
    simp only [atlas, Set.mem_singleton_iff] at h₁ h₂
    subst h₁; subst h₂
    have hrefl : Homeomorph.ulift.toOpenPartialHomeomorph.symm.trans
        Homeomorph.ulift.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl (Coord 1) := by
      ext x <;> simp
    rw [hrefl]
    exact StructureGroupoid.id_mem _

noncomputable def myMetricU :
    Bundle.ContinuousRiemannianMetric (Coord 1) (TangentSpace 𝓘(ℝ, Coord 1) : M1.{u} → Type) where
  inner x := (1 + u (e1 x.down)) • (innerSL ℝ : Coord 1 →L[ℝ] Coord 1 →L[ℝ] ℝ)
  symm x v w := by
    let v' : Coord 1 := v
    let w' : Coord 1 := w
    change (1 + u (e1 x.down)) * inner ℝ v' w' = (1 + u (e1 x.down)) * inner ℝ w' v'
    rw [real_inner_comm]
  pos x v hv := by
    let v' : Coord 1 := v
    change 0 < (1 + u (e1 x.down)) * inner ℝ v' v'
    have h1 : 0 < 1 + u (e1 x.down) := by linarith [u_nonneg (e1 x.down)]
    have h2 : 0 < inner ℝ v' v' := real_inner_self_pos.mpr hv
    exact mul_pos h1 h2
  isVonNBounded x := by
    have hsub : {v : Coord 1 | ((1 + u (e1 x.down)) • (innerSL ℝ : Coord 1 →L[ℝ] Coord 1 →L[ℝ] ℝ)) v v < 1} ⊆ Metric.ball 0 1 := by
      intro v hv
      simp only [mem_setOf_eq, ContinuousLinearMap.smul_apply, smul_eq_mul,
        innerSL_apply_apply, real_inner_self_eq_norm_sq] at hv
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : 1 ≤ 1 + u (e1 x.down) := by linarith [u_nonneg (e1 x.down)]
      have hsq : ‖v‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖v‖]
      nlinarith [norm_nonneg v]
    exact (NormedSpace.isVonNBounded_ball ℝ (Coord 1) 1).subset hsub
  continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have hc : Continuous (fun b : M1.{u} => (1 + u (e1 b.down)) • innerSL (𝕜 := ℝ) (E := Coord 1)) :=
      (continuous_const.add (continuous_u.comp (e1.continuous.comp Homeomorph.ulift.continuous))).smul
        continuous_const
    refine hc.continuousAt.congr ?_
    filter_upwards with b
    ext v w
    have hbase : b ∈ (trivializationAt (Coord 1) (TangentSpace 𝓘(ℝ, Coord 1)) x).baseSet := by
      change b ∈ (Homeomorph.ulift.toOpenPartialHomeomorph).source
      trivial
    have hbase2 : b ∈ (trivializationAt (Coord 1 →L[ℝ] ℝ)
        (fun y => TangentSpace 𝓘(ℝ, Coord 1) y →L[ℝ] ℝ) x).baseSet :=
      ⟨hbase, trivial⟩
    have hsymm : ∀ z : Coord 1,
        (trivializationAt (Coord 1) (TangentSpace 𝓘(ℝ, Coord 1)) x).symm b z = z := by
      intro z
      have hmk := (trivializationAt (Coord 1) (TangentSpace 𝓘(ℝ, Coord 1)) x).mk_symm hbase z
      have h2 := congr_arg Bundle.TotalSpace.snd hmk
      exact h2.trans ((tangentBundleCore 𝓘(ℝ, Coord 1) M1.{u}).coordChange_self
        ⟨chartAt (Coord 1) b, chart_mem_atlas (Coord 1) b⟩ b (mem_chart_source (Coord 1) b) z)
    have hbase3 : b ∈ (trivializationAt ℝ (fun _ : M1.{u} => ℝ) x).baseSet := trivial
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Bundle.Trivialization.continuousLinearMapAt_apply,
      Bundle.Trivialization.linearMapAt_apply, Bundle.Trivialization.symmL_apply,
      hbase, hbase2, hbase3, hsymm, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
    let u' : Coord 1 := (trivializationAt (Coord 1) (TangentSpace 𝓘(ℝ, Coord 1)) x).symmL ℝ b v
    change (1 + u (e1 b.down)) * inner ℝ v w = (1 + u (e1 b.down)) * inner ℝ u' w
    rw [show u' = v from (Bundle.Trivialization.symmL_apply _ hbase v).trans (hsymm v)]

def eDown (e : OpenPartialHomeomorph M1.{u} (Coord 1)) :
    OpenPartialHomeomorph (Coord 1) (Coord 1) :=
  Homeomorph.ulift.toOpenPartialHomeomorph.symm.trans e

lemma eDown_target (e : OpenPartialHomeomorph M1.{u} (Coord 1)) :
    (eDown e).target = e.target := by
  simp [eDown]

lemma eDown_mem_maximalAtlas
    {e : OpenPartialHomeomorph M1.{u} (Coord 1)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord 1) ∞ M1.{u}) :
    eDown e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord 1) ∞ (Coord 1) := by
  have h1 : eDown e ∈ contDiffGroupoid ∞ 𝓘(ℝ, Coord 1) :=
    (he Homeomorph.ulift.toOpenPartialHomeomorph rfl).2
  intro e' he'
  simp only [atlas, Set.mem_singleton_iff] at he'
  subst he'
  exact ⟨by simpa using (contDiffGroupoid ∞ 𝓘(ℝ, Coord 1)).symm h1, by simpa using h1⟩

lemma metricCoeff_myMetricU
    (e : OpenPartialHomeomorph M1.{u} (Coord 1))
    (i j : Fin 1) (x : Coord 1) :
    metricCoeff (n := 1) (M := M1.{u}) myMetricU e i j x =
      metricCoeff (n := 1) (M := Coord 1) myMetric (eDown e) i j x := by
  unfold metricCoeff
  dsimp only [myMetricU, myMetric]
  have hD : mfderiv 𝓘(ℝ, Coord 1) 𝓘(ℝ, Coord 1) (e.symm : Coord 1 → M1.{u}) x =
      mfderiv 𝓘(ℝ, Coord 1) 𝓘(ℝ, Coord 1) ((eDown e).symm : Coord 1 → Coord 1) x := by
    rw [mfderiv_eq_fderiv]
    by_cases hd : DifferentiableAt ℝ ((eDown e).symm : Coord 1 → Coord 1) x
    · have hmd : HasMFDerivAt 𝓘(ℝ, Coord 1) 𝓘(ℝ, Coord 1) (e.symm : Coord 1 → M1.{u}) x
          (fderiv ℝ ((eDown e).symm : Coord 1 → Coord 1) x) := by
        refine ⟨Homeomorph.ulift.symm.continuous.continuousAt.comp hd.continuousAt, ?_⟩
        rw [show (range (𝓘(ℝ, Coord 1) : Coord 1 → Coord 1)) = univ by simp,
          show (extChartAt 𝓘(ℝ, Coord 1) x) x = x by simp [extChartAt, chartAt_self_eq],
          show writtenInExtChartAt 𝓘(ℝ, Coord 1) 𝓘(ℝ, Coord 1) x (e.symm : Coord 1 → M1.{u}) =
            ((eDown e).symm : Coord 1 → Coord 1) by
            ext y; simp [writtenInExtChartAt, extChartAt, chartAt, chartAt_self_eq, eDown]]
        exact hd.hasFDerivAt.hasFDerivWithinAt
      exact hmd.mfderiv
    · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, Coord 1) 𝓘(ℝ, Coord 1) (e.symm : Coord 1 → M1.{u}) x := by
        intro h
        apply hd
        have h2 := h.2
        simpa [DifferentiableWithinAtProp, writtenInExtChartAt, extChartAt, chartAt,
          chartAt_self_eq, differentiableWithinAt_univ, eDown] using h2
      rw [mfderiv_zero_of_not_mdifferentiableAt hnot, fderiv_zero_of_not_differentiableAt hd]
      rfl
  rw [hD]
  rfl

lemma isW2pMetric_myMetricU : IsW2pMetric (n := 1) (M := M1.{u}) 1 myMetricU := by
  intro e he x hx
  have he' := eDown_mem_maximalAtlas he
  have hx' : x ∈ (eDown e).target := by rwa [eDown_target]
  obtain ⟨r, hr, hball, hw⟩ := isW2pMetric_myMetric (eDown e) he' x hx'
  refine ⟨r, hr, by rwa [← eDown_target], fun i j => ?_⟩
  have hfun : metricCoeff (n := 1) (M := M1.{u}) myMetricU e i j =
      metricCoeff (n := 1) (M := Coord 1) myMetric (eDown e) i j := by
    ext y; exact metricCoeff_myMetricU e i j y
  rw [hfun]
  exact hw i j

end OMA.P_mo_180749

open OMA.P_mo_180749

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180749.main) := by
  intro hmain
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have h2 : ((1 : ℕ) : ℝ) / 2 < 1 := by norm_num
  obtain ⟨eU, heU, h0_srcU, he0U, r, hr, hballU, hcompU⟩ :=
    hmain 1 1 h1 h2 M1 myMetricU isW2pMetric_myMetricU (ULift.up (0 : Coord 1))
  let e : OpenPartialHomeomorph (Coord 1) (Coord 1) := eDown eU
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord 1) ∞ (Coord 1) := eDown_mem_maximalAtlas heU
  have h0_src : (0 : Coord 1) ∈ e.source := by
    exact ⟨trivial, h0_srcU⟩
  have he0 : e (0 : Coord 1) = 0 := by
    exact he0U
  have hball : Metric.ball (0 : Coord 1) r ⊆ e.target := by
    simpa [e, eDown_target] using hballU
  have hmem := (hcompU 0 0).1
  have hfun_coeff : metricCoeff (n := 1) (M := M1) myMetricU eU 0 0 =
      metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0 := by
    ext y; exact metricCoeff_myMetricU eU 0 0 y
  rw [hfun_coeff, ENNReal.ofReal_one, memLp_one_iff_integrable] at hmem
  have hint0 : IntegrableOn (fun t : ℝ =>
      (metricCoeff (n := 1) (M := Coord 1) myMetric e 0 0 (e1.symm t) - 1) / t ^ 2)
      (Ioo (-r) r) volume := by
    have h := integrableOn_ball_iff.mp hmem
    simp only [map_zero, zero_sub, zero_add] at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioo
    simp only [Function.comp_apply, ↓reduceIte, e1.symm.norm_map, Real.norm_eq_abs, sq_abs]
  -- Define 1D chart map `φ` on `Ioo (-r) r`
  let φ : ℝ → ℝ := fun t => e1 (e.symm (e1.symm t))
  have hIoo_sub : ∀ t ∈ Ioo (-r) r, e1.symm t ∈ e.target := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_zero_right, e1.symm.norm_map, Real.norm_eq_abs, abs_lt]
    exact ht
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [map_zero, ← he0, e.left_inv h0_src, map_zero]
  have hφ_smooth : ∀ t ∈ Ioo (-r) r, ContDiffAt ℝ ∞ φ t := by
    intro t ht
    have hs : ContDiffAt ℝ ∞ (e.symm : Coord 1 → Coord 1) (e1.symm t) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contDiffOn.contDiffAt (e.open_target.mem_nhds (hIoo_sub t ht))
    exact (e1.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hs).comp t
      e1.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  let K : ℝ → ℝ := fun t => (1 + u (φ t)) * (deriv φ t) ^ 2 - 1
  have hintK : IntegrableOn (fun t : ℝ => K t / t ^ 2) (Ioo (-r) r) volume := by
    refine hint0.congr_fun (fun t ht => ?_) measurableSet_Ioo
    dsimp only
    rw [metricCoeff_myMetric e he (hIoo_sub t ht)]
    simp only [LinearIsometryEquiv.apply_symm_apply, K, φ]
  let A : ℝ := deriv φ 0
  let B : ℝ := deriv (deriv φ) 0
  have hA_ne : A ≠ 0 := deriv_chart_ne_zero e he (hIoo_sub 0 h0_mem)
  have hφ's0 : ContDiffAt ℝ ∞ (deriv φ) 0 := (hφ_smooth 0 h0_mem).derivWithin (by simp)
  have hφ''s0 : ContDiffAt ℝ ∞ (deriv (deriv φ)) 0 := hφ's0.derivWithin (by simp)
  have hK_cont0 : ContinuousAt K 0 := by
    have h1 : ContinuousAt (fun t => 1 + u (φ t)) 0 :=
      continuousAt_const.add (continuous_u.continuousAt.comp (hφ_smooth 0 h0_mem).continuousAt)
    have h2 : ContinuousAt (fun t => (deriv φ t) ^ 2) 0 := hφ's0.continuousAt.pow 2
    exact (h1.mul h2).sub continuousAt_const
  -- Step 1: `A ^ 2 = 1`
  have hA_sq : A ^ 2 = 1 := by
    by_contra hne
    have hK0 : K 0 ≠ 0 := by
      dsimp only [K]
      rw [hφ0, u_zero]
      intro h0
      apply hne
      linarith
    have hpos : 0 < |K 0| / 2 := half_pos (abs_pos.mpr hK0)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |K 0| / 2 ≤ |K t| := by
      have hc : ContinuousAt (fun t => |K t|) 0 := continuous_abs.continuousAt.comp hK_cont0
      have hlt : |K 0| / 2 < |K 0| := half_lt_self (abs_pos.mpr hK0)
      exact (hc.eventually (Ioi_mem_nhds hlt)).mono fun t ht => ht.le
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
    let δ' := min (δ / 2) (r / 2)
    have hδ'0 : 0 < δ' := lt_min (half_pos hδ0) (half_pos hr)
    have hsub : Ioo 0 δ' ⊆ Ioo (-r) r := fun t ht =>
      ⟨by linarith [ht.1], ht.2.trans_le ((min_le_right _ _).trans (by linarith))⟩
    have hinv_int : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioo 0 δ') volume := by
      have hdom : IntegrableOn (fun t : ℝ => (|K 0| / 2)⁻¹ * (|K t| / t ^ 2)) (Ioo 0 δ') volume := by
        have h1 : IntegrableOn (fun t : ℝ => |K t / t ^ 2|) (Ioo 0 δ') volume :=
          (hintK.mono_set hsub).norm
        have h2 : IntegrableOn (fun t : ℝ => |K t| / t ^ 2) (Ioo 0 δ') volume := by
          refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioo
          dsimp only
          rw [abs_div, abs_of_nonneg (sq_nonneg t)]
        exact h2.const_mul _
      refine hdom.mono' (by
        have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Ioo 0 δ') :=
          continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 ht.1.ne')
        exact hc.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le ((min_le_left _ _).trans (by linarith))
      have hKt : |K 0| / 2 ≤ |K t| := hδ_sub ht_dist
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : 0 < t ^ 2 := sq_pos_of_pos ht.1
      calc 1 / t ^ 2 = (|K 0| / 2)⁻¹ * ((|K 0| / 2) / t ^ 2) := by field_simp [hpos.ne']
        _ ≤ (|K 0| / 2)⁻¹ * (|K t| / t ^ 2) := by gcongr
    exact not_integrableOn_inv_sq hδ'0 hinv_int
  -- Step 2: `B = 0`
  have hK0 : K 0 = 0 := by
    dsimp only [K]
    rw [hφ0, u_zero]
    linarith [hA_sq]
  have hKd0 : HasDerivAt K (2 * A * B) 0 := by
    have h1 : HasDerivAt (fun t => 1 + u (φ t)) (v (φ 0) * A) 0 := by
      simpa [A] using ((hasDerivAt_u (φ 0)).comp 0 ((hφ_smooth 0 h0_mem).differentiableAt (by simp)).hasDerivAt).const_add 1
    have h2 : HasDerivAt (fun t => (deriv φ t) ^ 2) (2 * A * B) 0 := by
      have hd : HasDerivAt (deriv φ) B 0 := (hφ's0.differentiableAt (by simp)).hasDerivAt
      have hmul : HasDerivAt (fun t => deriv φ t * deriv φ t) (B * A + A * B) 0 := hd.mul hd
      have hfun : (fun t => deriv φ t * deriv φ t) = fun t => (deriv φ t) ^ 2 := by ext t; ring
      rw [hfun, show B * A + A * B = 2 * A * B by ring] at hmul
      exact hmul
    have h3 : HasDerivAt K (v (φ 0) * A * deriv φ 0 ^ 2 + (1 + u (φ 0)) * (2 * A * B)) 0 :=
      (h1.mul h2).sub_const 1
    rw [show v (φ 0) * A * deriv φ 0 ^ 2 + (1 + u (φ 0)) * (2 * A * B) = 2 * A * B by
      rw [hφ0, u_zero, v_zero]; ring] at h3
    exact h3
  have hB0 : B = 0 := by
    by_contra hne
    have hAB : 2 * A * B ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hA_ne) hne
    have hpos : 0 < |2 * A * B| / 2 := half_pos (abs_pos.mpr hAB)
    have htend : Tendsto (fun t : ℝ => t⁻¹ • (K (0 + t) - K 0)) (𝓝[≠] 0) (𝓝 (2 * A * B)) :=
      hasDerivAt_iff_tendsto_slope_zero.mp hKd0
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |2 * A * B| / 2 ≤ |K t / t| := by
      have htend_abs : Tendsto (fun t : ℝ => |K t / t|) (𝓝[≠] 0) (𝓝 |2 * A * B|) := by
        refine (continuous_abs.continuousAt.tendsto.comp htend).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        simp [hK0, div_eq_inv_mul]
      exact (htend_abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hAB)))).mono fun t ht => ht.le
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ0, hδ_sub⟩ := hev
    let δ' := min (δ / 2) (r / 2)
    have hδ'0 : 0 < δ' := lt_min (half_pos hδ0) (half_pos hr)
    have hsub : Ioo 0 δ' ⊆ Ioo (-r) r := fun t ht =>
      ⟨by linarith [ht.1], ht.2.trans_le ((min_le_right _ _).trans (by linarith))⟩
    have hinv_int : IntegrableOn (fun t : ℝ => 1 / t) (Ioo 0 δ') volume := by
      have hdom : IntegrableOn (fun t : ℝ => (|2 * A * B| / 2)⁻¹ * (|K t| / t ^ 2)) (Ioo 0 δ') volume := by
        have h1 : IntegrableOn (fun t : ℝ => |K t / t ^ 2|) (Ioo 0 δ') volume :=
          (hintK.mono_set hsub).norm
        have h2 : IntegrableOn (fun t : ℝ => |K t| / t ^ 2) (Ioo 0 δ') volume := by
          refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioo
          dsimp only
          rw [abs_div, abs_of_nonneg (sq_nonneg t)]
        exact h2.const_mul _
      refine hdom.mono' (by
        have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Ioo 0 δ') :=
          continuousOn_const.div continuousOn_id (fun t ht => ht.1.ne')
        exact hc.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le ((min_le_left _ _).trans (by linarith))
      have hKt : |2 * A * B| / 2 ≤ |K t / t| := hδ_sub ht_dist ht.1.ne'
      rw [abs_div, abs_of_pos ht.1] at hKt
      rw [Real.norm_of_nonneg (div_nonneg zero_le_one ht.1.le)]
      have ht0 : 0 < t := ht.1
      calc 1 / t = (|2 * A * B| / 2)⁻¹ * ((|2 * A * B| / 2) / t) := by field_simp [hpos.ne']
        _ ≤ (|2 * A * B| / 2)⁻¹ * ((|K t| / t) / t) := by gcongr
        _ = (|2 * A * B| / 2)⁻¹ * (|K t| / t ^ 2) := by ring
    exact not_integrableOn_inv hδ'0 hinv_int
  -- Step 3: `A ^ 2 = 1` and `B = 0` still contradict integrability via `u (φ t) / t ^ 2`
  let h : ℝ → ℝ := fun t => (deriv φ t) ^ 2 - 1
  have hh0 : h 0 = 0 := by dsimp only [h]; linarith [hA_sq]
  have hh_smooth : ∀ t ∈ Ioo (-r) r, ContDiffAt ℝ ∞ h t := fun t ht =>
    (((hφ_smooth t ht).derivWithin (by simp)).pow 2).sub contDiffAt_const
  have hh'0 : deriv h 0 = 0 := by
    have hd : HasDerivAt h (2 * A * B) 0 := by
      simpa [h, A, B, pow_one] using (((hφ's0.differentiableAt (by simp)).hasDerivAt).pow 2).sub_const 1
    rw [hd.deriv, hB0, mul_zero]
  -- Bound `|h t| ≤ M * t ^ 2` on `Icc (-r/2) (r/2)` using `hh''` continuity
  have hh''c : ContinuousOn (deriv (deriv h)) (Icc (-(r / 2)) (r / 2)) := by
    intro t ht
    have hmem : t ∈ Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (((hh_smooth t hmem).derivWithin (m := ∞) (by simp)).derivWithin (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh''c
  have hM0 : 0 ≤ M := by
    have := hM 0 ⟨by linarith, by linarith⟩
    exact (norm_nonneg _).trans this
  have hh_bound : ∀ t ∈ Icc (-(r / 2)) (r / 2), |h t| ≤ M * t ^ 2 := by
    have hh'_bound : ∀ s ∈ Icc (-(r / 2)) (r / 2), |deriv h s| ≤ M * |s| := by
      intro s hs
      have hsub : ∀ z ∈ uIcc 0 s, z ∈ Icc (-(r / 2)) (r / 2) := by
        intro z hz
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at hz
          exact ⟨by linarith [hz.1], hz.2.trans hs.2⟩
        · rw [uIcc_of_ge hs0] at hz
          exact ⟨hs.1.trans hz.1, by linarith [hz.2]⟩
      have hnorm : ‖deriv h s - deriv h 0‖ ≤ M * ‖s - 0‖ := by
        apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := deriv h) (f' := deriv (deriv h)) (s := uIcc 0 s)
        · intro z hz
          have hz' : z ∈ Ioo (-r) r := ⟨by linarith [(hsub z hz).1], by linarith [(hsub z hz).2]⟩
          exact (((hh_smooth z hz').derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
        · intro z hz
          exact hM z (hsub z hz)
        · exact convex_uIcc 0 s
        · exact left_mem_uIcc
        · exact right_mem_uIcc
      simpa [hh'0, Real.norm_eq_abs] using hnorm
    intro t ht
    have hsub : ∀ z ∈ uIcc 0 t, z ∈ Icc (-(r / 2)) (r / 2) := by
      intro z hz
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hz
        exact ⟨by linarith [hz.1], hz.2.trans ht.2⟩
      · rw [uIcc_of_ge ht0] at hz
        exact ⟨ht.1.trans hz.1, by linarith [hz.2]⟩
    have hnorm : ‖h t - h 0‖ ≤ (M * |t|) * ‖t - 0‖ := by
      apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := h) (f' := deriv h) (s := uIcc 0 t)
      · intro z hz
        have hz' : z ∈ Ioo (-r) r := ⟨by linarith [(hsub z hz).1], by linarith [(hsub z hz).2]⟩
        exact ((hh_smooth z hz').differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
      · intro z hz
        rw [Real.norm_eq_abs]
        have hz_abs : |z| ≤ |t| := by
          rcases le_total 0 t with h0t | ht0
          · rw [uIcc_of_le h0t] at hz
            rw [abs_of_nonneg hz.1, abs_of_nonneg h0t]
            exact hz.2
          · rw [uIcc_of_ge ht0] at hz
            rw [abs_of_nonpos hz.2, abs_of_nonpos ht0]
            linarith [hz.1]
        exact (hh'_bound z (hsub z hz)).trans (mul_le_mul_of_nonneg_left hz_abs hM0)
      · exact convex_uIcc 0 t
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    calc |h t| ≤ M * |t| * |t| := hnorm
      _ = M * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  -- Pick sign `s = A ∈ {1, -1}` so that `ψ t := φ (s * t)` has `ψ 0 = 0`, `ψ' 0 = 1`
  have hA_cases : A = 1 ∨ A = -1 := sq_eq_one_iff.mp hA_sq
  let ψ : ℝ → ℝ := fun t => φ (A * t)
  have hψd0 : HasDerivAt ψ 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => A * t) A 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul A
    have h2 : HasDerivAt φ A (A * 0) := by
      simpa [A] using ((hφ_smooth 0 h0_mem).differentiableAt (by simp)).hasDerivAt
    have h3 : HasDerivAt ψ (A * A) 0 := h2.comp 0 h1
    rw [show A * A = 1 by nlinarith [hA_sq]] at h3
    exact h3
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hψ_slope : Tendsto (fun t : ℝ => ψ t / t) (𝓝[≠] 0) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hψd0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [zero_add, hψ0, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hev1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 1 / 2 < ψ t / t ∧ ψ t / t < 2 :=
    hψ_slope.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < (deriv φ (A * t)) ^ 2 := by
    have hc : ContinuousAt (fun t : ℝ => (deriv φ (A * t)) ^ 2) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => deriv φ (A * t)) 0 :=
        ContinuousAt.comp (g := deriv φ) (f := fun t : ℝ => A * t)
          (by simpa using hφ's0.continuousAt) (continuousAt_const.mul continuousAt_id)
      exact h1.pow 2
    have hval : (deriv φ (A * 0)) ^ 2 = 1 := by simp [A, hA_sq]
    exact hc.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  obtain ⟨δ1, hδ1, hδ1_sub⟩ := hev1
  obtain ⟨δ2, hδ2, hδ2_sub⟩ := Metric.eventually_nhds_iff.mp hev2
  let δ := min (min (δ1 / 2) (δ2 / 2)) (min (r / 2) (c0 / 2))
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hδ1) (half_pos hδ2)) (lt_min (half_pos hr) (half_pos c0_pos))
  have hδc : δ ≤ c0 := (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith [c0_pos]))
  -- Integrability of `t ↦ K (A * t) / t ^ 2` on `Ioo 0 δ`
  have hintKA : IntegrableOn (fun t : ℝ => K (A * t) / t ^ 2) (Ioo 0 δ) volume := by
    have hδr : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rcases hA_cases with hA1 | hA1
    · rw [hA1]
      have hsub : Ioo 0 δ ⊆ Ioo (-r) r := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa using hintK.mono_set hsub
    · rw [hA1]
      have hsub : Ioo (-δ) 0 ⊆ Ioo (-r) r := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hneg := (hintK.mono_set hsub).comp_neg
      have hpre : -Ioo (-δ) 0 = Ioo 0 δ := by
        ext t; simp
      rw [hpre] at hneg
      refine hneg.congr_fun (fun t _ => ?_) measurableSet_Ioo
      simp
  -- Now compare `1 / (t * (-log (t / 2)))` with `4 * (|K (A * t) / t ^ 2| + M)` on `Ioo 0 δ`
  have hbad : IntegrableOn (fun t : ℝ => 1 / (t * (-Real.log (t / 2)))) (Ioo 0 δ) volume := by
    have hdom : IntegrableOn (fun t : ℝ => 4 * (|K (A * t) / t ^ 2| + M)) (Ioo 0 δ) volume :=
      (hintKA.norm.add (integrableOn_const (by simp))).const_mul 4
    refine hdom.mono' (by
      have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * (-Real.log (t / 2)))) (Ioo 0 δ) := by
        intro t ht
        have hLt : 0 < -Real.log (t / 2) := neg_log_pos (half_pos ht.1) (by linarith [ht.2, hδc])
        have hc1 : ContinuousAt (fun s : ℝ => -Real.log (s / 2)) t :=
          (ContinuousAt.comp (g := Real.log) (f := fun s : ℝ => s / 2)
            (Real.continuousAt_log (half_pos ht.1).ne') (continuousAt_id.div_const (2 : ℝ))).neg
        exact (continuousAt_const.div (continuousAt_id.mul hc1) (mul_ne_zero ht.1.ne' hLt.ne')).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have htd1 : dist t 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact ht.2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
    have htd2 : dist t 0 < δ2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact ht.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))
    have ⟨hψ_lo, hψ_hi⟩ := hδ1_sub htd1 ht0.ne'
    have hφ'_lo : 1 / 2 < (deriv φ (A * t)) ^ 2 := hδ2_sub htd2
    have hψ_ge : t / 2 < ψ t := by
      have := (lt_div_iff₀ ht0).mp hψ_lo
      linarith
    have hψ_le : ψ t < 2 * t := by
      have := (div_lt_iff₀ ht0).mp hψ_hi
      linarith
    have hψ_pos : 0 < ψ t := (half_pos ht0).trans hψ_ge
    have hψ_c0 : ψ t ≤ c0 := by
      have : δ ≤ c0 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [ht.2]
    have hu_eq : u (ψ t) = ψ t / (-Real.log (ψ t)) := u_of_pos_le hψ_pos hψ_c0
    have hL_pos1 : 0 < -Real.log (ψ t) := neg_log_pos hψ_pos hψ_c0
    have hL_pos2 : 0 < -Real.log (t / 2) := neg_log_pos (half_pos ht0) (by linarith [ht.2, hδc])
    have hL_le : -Real.log (ψ t) ≤ -Real.log (t / 2) := by
      have := Real.log_le_log (half_pos ht0) hψ_ge.le
      linarith
    have hu_lb : (t / 2) / (-Real.log (t / 2)) ≤ u (ψ t) := by
      rw [hu_eq]
      calc (t / 2) / (-Real.log (t / 2)) ≤ (t / 2) / (-Real.log (ψ t)) :=
            div_le_div_of_nonneg_left (half_pos ht0).le hL_pos1 hL_le
        _ ≤ ψ t / (-Real.log (ψ t)) :=
            div_le_div_of_nonneg_right hψ_ge.le hL_pos1.le
    have hAt_mem : A * t ∈ Icc (-(r / 2)) (r / 2) := by
      have hδr : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rcases hA_cases with hA1 | hA1 <;> rw [hA1]
      · exact ⟨by linarith, by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.2], by linarith⟩
    have hh_At : |h (A * t)| ≤ M * t ^ 2 := by
      have := hh_bound (A * t) hAt_mem
      have hsq : (A * t) ^ 2 = t ^ 2 := by rw [mul_pow, hA_sq, one_mul]
      rwa [hsq] at this
    have hK_eq : K (A * t) = h (A * t) + u (ψ t) * (deriv φ (A * t)) ^ 2 := by
      dsimp only [K, h, ψ]
      ring
    have hterm_lb : 1 / (4 * t * (-Real.log (t / 2))) ≤ u (ψ t) * (deriv φ (A * t)) ^ 2 / t ^ 2 := by
      have h1 : (t / 2) / (-Real.log (t / 2)) * (1 / 2) ≤ u (ψ t) * (deriv φ (A * t)) ^ 2 := by
        exact mul_le_mul hu_lb hφ'_lo.le (by norm_num) (u_nonneg _)
      have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg t)
      have heq : (t / 2) / (-Real.log (t / 2)) * (1 / 2) / t ^ 2 = 1 / (4 * t * (-Real.log (t / 2))) := by
        field_simp [ht0.ne', hL_pos2.ne']
        ring
      rwa [heq] at h2
    have htri : u (ψ t) * (deriv φ (A * t)) ^ 2 / t ^ 2 ≤ |K (A * t) / t ^ 2| + M := by
      have h1 : u (ψ t) * (deriv φ (A * t)) ^ 2 = K (A * t) - h (A * t) := by linarith [hK_eq]
      have h2 : u (ψ t) * (deriv φ (A * t)) ^ 2 ≤ |K (A * t)| + |h (A * t)| := by
        rw [h1]
        exact (le_abs_self _).trans (abs_sub _ _)
      have h3 : (|K (A * t)| + |h (A * t)|) / t ^ 2 ≤ |K (A * t) / t ^ 2| + M := by
        rw [add_div, abs_div, abs_of_nonneg (sq_nonneg t)]
        have h4 : |h (A * t)| / t ^ 2 ≤ M := (div_le_iff₀ (sq_pos_of_pos ht0)).mpr hh_At
        linarith
      exact (div_le_div_of_nonneg_right h2 (sq_nonneg t)).trans h3
    rw [Real.norm_of_nonneg (by positivity)]
    have hfinal : 1 / (t * (-Real.log (t / 2))) = 4 * (1 / (4 * t * (-Real.log (t / 2)))) := by
      field_simp [ht0.ne', hL_pos2.ne']
    rw [hfinal]
    exact mul_le_mul_of_nonneg_left (hterm_lb.trans htri) (by norm_num)
  exact not_integrableOn_inv_mul_neg_log hδ0 hδc hbad

