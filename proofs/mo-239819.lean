import OMAStatements.S_mo_239819
import Mathlib.Analysis.Calculus.SmoothSeries

open OMA.S_mo_239819 MeasureTheory Set Filter Topology

namespace OMA.BesselWork

noncomputable abbrev A := besselI0
noncomputable abbrev B := besselI1
noncomputable abbrev a (x : ℝ) (k : ℕ) := (x / 2) ^ (2*k) / (k.factorial : ℝ)^2
noncomputable abbrev b (x : ℝ) (k : ℕ) := (x / 2) ^ (2*k+1) / ((k.factorial : ℝ) * ((k+1).factorial : ℝ))
noncomputable abbrev c (x : ℝ) (k : ℕ) := a x k / (2 * (k+1 : ℕ))
noncomputable abbrev integrand (n x : ℝ) := Real.exp (-x) * A (x / n) ^ (n - 1) * B (x / n)

lemma A_series (x : ℝ) : A x = ∑' k, a x k := by
  unfold A besselI0
  congr 1
  funext k
  rw [a, pow_mul, show x ^ 2 / 4 = (x / 2) ^ 2 by ring]

lemma B_series (x : ℝ) : B x = ∑' k, b x k := by
  unfold B besselI1
  rw [← tsum_mul_left]
  congr 1
  funext k
  rw [b, pow_succ (x / 2) (2*k), pow_mul (x / 2) 2 k, show x ^ 2 / 4 = (x / 2) ^ 2 by ring]
  ring

lemma a_nonneg (x : ℝ) (k : ℕ) : 0 ≤ a x k := by
  dsimp only [a]
  rw [pow_mul]
  positivity

lemma sa (x : ℝ) : Summable (a x) := by
  apply (Real.summable_pow_div_factorial ((x / 2)^2)).of_nonneg_of_le (a_nonneg x)
  intro k
  dsimp only [a]
  rw [pow_mul]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  nlinarith

lemma b_eq (x : ℝ) (k : ℕ) : b x k = x * c x k := by
  dsimp only [a, b, c]
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma c_le (x : ℝ) (k : ℕ) : c x k ≤ a x k := by
  dsimp only [c]
  apply div_le_self (a_nonneg x k)
  push_cast
  linarith [show 0 ≤ (k : ℝ) by positivity]

lemma sc (x : ℝ) : Summable (c x) :=
  (sa x).of_nonneg_of_le (fun k => div_nonneg (a_nonneg x k) (by positivity)) (c_le x)

lemma sb (x : ℝ) : Summable (b x) := by
  change Summable (fun k => b x k)
  simpa only [b_eq] using (sc x).mul_left x

lemma norm_a_bound {x T : ℝ} (hx : |x| ≤ T) (k : ℕ) : ‖a x k‖ ≤ a T k := by
  dsimp only [a]
  simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), Nat.abs_cast]
  gcongr

lemma norm_b_bound {x T : ℝ} (hx : |x| ≤ T) (k : ℕ) : ‖b x k‖ ≤ b T k := by
  rw [b_eq, b_eq, norm_mul]
  change ‖x‖ * ‖a x k / (2 * (↑(k+1) : ℝ))‖ ≤ T * (a T k / (2 * (↑(k+1) : ℝ)))
  rw [norm_div, Real.norm_of_nonneg (show 0 ≤ 2 * (↑(k+1) : ℝ) by positivity), Real.norm_eq_abs x]
  exact mul_le_mul hx (div_le_div_of_nonneg_right (norm_a_bound hx k) (by positivity)) (by positivity) ((abs_nonneg x).trans hx)

lemma seriesD {g g' : ℕ → ℝ → ℝ} {u : ℝ → ℕ → ℝ}
    (hs : ∀ x, Summable fun k => g k x) (hu : ∀ T, Summable (u T))
    (hd : ∀ k x, HasDerivAt (g k) (g' k x) x)
    (hb : ∀ k x T, |x| ≤ T → ‖g' k x‖ ≤ u T k) (x : ℝ) :
    HasDerivAt (fun x => ∑' k, g k x) (∑' k, g' k x) x := by
  let T := |x| + 1
  have hx : x ∈ Ioo (-T) T := by
    exact ⟨by dsimp [T]; linarith [neg_abs_le x], by dsimp [T]; linarith [le_abs_self x]⟩
  exact hasDerivAt_tsum_of_isPreconnected (hu T) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun k y _ => hd k y) (fun k y hy => hb k y T (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)) hx (hs x) hx

lemma da_term (k : ℕ) (x : ℝ) : HasDerivAt (fun y => a y (k+1)) (b x k) x := by
  have h := ((((hasDerivAt_id x).div_const 2).pow (2*(k+1))).div_const (((k+1).factorial : ℝ)^2))
  refine h.congr_deriv ?_
  dsimp only [id, b]
  rw [show 2*(k+1)-1 = 2*k+1 by omega, Nat.factorial_succ]
  push_cast
  field_simp

lemma da (x : ℝ) : HasDerivAt A (B x) x := by
  have h := seriesD (g := fun k x => a x (k+1)) (g' := fun k x => b x k)
    (fun x => (sa x).comp_injective Nat.succ_injective) sb da_term
    (fun k x T h => norm_b_bound h k) x
  have e : A = fun y => 1 + ∑' k, a y (k+1) := by
    funext y
    rw [A_series, (sa y).tsum_eq_zero_add]
    simp [a]
  rw [e, B_series]
  exact h.const_add 1

lemma db_term (k : ℕ) (x : ℝ) : HasDerivAt (fun y => b y k) (a x k - c x k) x := by
  have h := ((((hasDerivAt_id x).div_const 2).pow (2*k+1)).div_const ((k.factorial : ℝ)*((k+1).factorial : ℝ)))
  refine h.congr_deriv ?_
  dsimp only [id, a, c]
  rw [show 2*k+1-1 = 2*k by omega, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma db_aux (x : ℝ) : HasDerivAt B (A x - ∑' k, c x k) x := by
  have h := seriesD (g := fun k x => b x k) (g' := fun k x => a x k - c x k) sb sa db_term (by
    intro k y T hy
    have hc : 0 ≤ c y k := div_nonneg (a_nonneg y k) (by positivity)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (c_le y k))]
    exact (sub_le_self _ hc).trans ((Real.norm_of_nonneg (a_nonneg y k)) ▸ norm_a_bound hy k)) x
  have he : B = fun y => ∑' k, b y k := funext B_series
  rw [he, A_series]
  exact h.congr_deriv ((sa x).tsum_sub (sc x))

lemma B_eq (x : ℝ) : B x = x * ∑' k, c x k := by
  rw [B_series]
  simp only [b_eq, tsum_mul_left]

lemma db {x : ℝ} (hx : x ≠ 0) : HasDerivAt B (A x - B x / x) x := by
  rw [B_eq x, mul_comm x, mul_div_cancel_right₀ _ hx]
  exact db_aux x

lemma cA : Continuous A := continuous_iff_continuousAt.mpr fun x => (da x).continuousAt
lemma cB : Continuous B := continuous_iff_continuousAt.mpr fun x => (db_aux x).continuousAt

lemma A0 : A 0 = 1 := by
  rw [A_series, (sa 0).tsum_eq_zero_add]
  simp [a, show ∀ k : ℕ, 2*(k+1) ≠ 0 by omega]

lemma B0 : B 0 = 0 := by rw [B_eq, zero_mul]

lemma A_gt {x : ℝ} (hx : 0 < x) : 1 < A x := by
  rw [A_series, (sa x).tsum_eq_zero_add, show a x 0 = 1 by simp [a], lt_add_iff_pos_right]
  refine ((sa x).comp_injective Nat.succ_injective).tsum_pos (fun k => a_nonneg x (k+1)) 0 ?_
  change 0 < (x / 2) ^ (2 * (1 : ℕ)) / ((1 : ℕ).factorial : ℝ)^2
  positivity

lemma A_pos (x : ℝ) : 0 < A x := by
  rw [A_series]
  exact (sa x).tsum_pos (a_nonneg x) 0 (by simp [a])

lemma B_ge {x : ℝ} (hx : 0 ≤ x) : x / 2 ≤ B x := by
  rw [B_series]
  simpa [b] using (sb x).le_tsum 0 (fun k _ => show 0 ≤ b x k by dsimp only [b]; positivity)

noncomputable def R (t : ℝ) := B t / A t
noncomputable def Q (t : ℝ) := 1 - R t / t - R t ^ 2
noncomputable def H (t : ℝ) := A t ^ 2 - 1 - t * B t
noncomputable def G (t : ℝ) := t * (A t ^ 2 - B t ^ 2) - (A t + 1) * B t

lemma dr {t : ℝ} (ht : 0 < t) : HasDerivAt R (Q t) t := by
  refine ((db ht.ne').div (da t) (A_pos t).ne').congr_deriv ?_
  unfold Q R
  field_simp [ht.ne', (A_pos t).ne']

lemma hn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H t := by
  have hm : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact ((cA.pow 2).sub continuous_const |>.sub (continuous_id.mul cB)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact ((((da x).pow 2).sub_const 1).sub ((hasDerivAt_id x).mul (db (show 0 < x from hx).ne'))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      have d := (((da x).pow 2).sub_const 1).sub ((hasDerivAt_id x).mul (db hx'.ne'))
      have d' : HasDerivAt H (A x * (2 * B x - x)) x := by
        refine d.congr_deriv ?_
        dsimp only [id]
        field_simp [hx'.ne']
        ring
      rw [d'.deriv]
      exact mul_nonneg (A_pos x).le (by linarith [B_ge hx'.le])
  have h := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr (le_refl 0)) ht ht
  simpa [H, A0] using h

lemma dg {t : ℝ} (ht : 0 < t) : HasDerivAt G ((A t + 1) * B t / t - A t) t := by
  have d := ((hasDerivAt_id t).mul (((da t).pow 2).sub ((db ht.ne').pow 2))).sub
    (((da t).add_const 1).mul (db ht.ne'))
  refine d.congr_deriv ?_
  simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
  field_simp [ht.ne']
  ring

lemma nonneg_of_deriv_at_neg {f : ℝ → ℝ} (hc : Continuous f) (h0 : 0 ≤ f 0)
    (hd : ∀ x > 0, f x < 0 → ∃ d > 0, HasDerivAt f d x) {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  by_contra! h
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hc.continuousOn
  have hyneg : f y < 0 := (hmin (right_mem_Icc.mpr ht.le)).trans_lt h
  have hyp : 0 < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
  obtain ⟨d, hd0, hd'⟩ := hd y hyp hyneg
  have hs : Tendsto (slope f y) (nhdsWithin y (Iio y)) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd').1
  have hl : ∀ᶠ z in nhdsWithin y (Iio y), z ∈ Iio y := self_mem_nhdsWithin
  have hr : ∀ᶠ z in nhdsWithin y (Iio y), z ∈ Ioi (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hyp)
  have hdle : d ≤ 0 := le_of_tendsto hs (by
    filter_upwards [hl, hr] with z hz hz'
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin ⟨hz'.le, hz.le.trans hy.2⟩)) (sub_nonpos.mpr hz.le))
  exact (not_lt_of_ge hdle) hd0

lemma gn {t : ℝ} (ht : 0 < t) : 0 ≤ G t := by
  apply nonneg_of_deriv_at_neg _ _ _ ht
  · exact (continuous_id.mul ((cA.pow 2).sub (cB.pow 2))).sub ((cA.add continuous_const).mul cB)
  · simp [G, B0]
  · intro x hx hg
    refine ⟨_, ?_, dg hx⟩
    apply sub_pos.mpr
    rw [lt_div_iff₀ hx]
    have he : (A x + 1) * B x - A x * x = (B x * H x - G x) / A x := by
      unfold H G
      field_simp [(A_pos x).ne']
      ring
    apply sub_pos.mp
    rw [he]
    exact div_pos (sub_pos.mpr (hg.trans_le (mul_nonneg (by linarith [B_ge hx.le]) (hn hx.le)))) (A_pos x)

lemma q_lower {t : ℝ} (ht : 0 < t) : R t / A t ≤ t * Q t := by
  have h := gn ht
  apply sub_nonneg.mp
  have he : t * Q t - R t / A t = G t / A t ^ 2 := by
    unfold Q R G
    field_simp [ht.ne', (A_pos t).ne']
    ring
  rw [he]
  positivity

lemma r_pos {t : ℝ} (ht : 0 < t) : 0 < R t := by
  exact div_pos (by linarith [B_ge ht.le]) (A_pos t)

lemma q_pos {t : ℝ} (ht : 0 < t) : 0 < Q t := by
  have h := (div_pos (r_pos ht) (A_pos t)).trans_le (q_lower ht)
  exact pos_of_mul_pos_right h ht.le

lemma r_upper {t : ℝ} (ht : 0 < t) : R t ≤ 1 - 1 / (2 * (1 + t)) := by
  have hq := q_pos ht
  have h' : R t ≤ (1 - R t ^ 2) * t := by
    unfold Q at hq
    exact (div_le_iff₀ ht).mp (by linarith)
  have hh : (1 - R t ^ 2) * t ≤ (2 * (1 - R t)) * t :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R t - 1)]) ht.le
  have hr1 : 0 ≤ 1 - R t := by
    have hr := r_pos ht
    have hdr := div_pos hr ht
    unfold Q at hq
    nlinarith
  suffices 1 / (2 * (1 + t)) ≤ 1 - R t by linarith
  apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + t))).mpr
  nlinarith [h'.trans hh]

noncomputable def D (t : ℝ) := t * R t - Real.log (A t)

lemma dD {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => D t - 1 + 1 / A t) (t * Q t - R t / A t) t := by
  refine ((((hasDerivAt_id t).mul (dr ht)).sub ((da t).log (A_pos t).ne')).sub_const 1 |>.add
    ((hasDerivAt_const t (1 : ℝ)).div (da t) (A_pos t).ne')).congr_deriv ?_
  dsimp only [id]
  unfold R
  field_simp [(A_pos t).ne']
  ring

lemma D_lower {t : ℝ} (ht : 0 < t) : 1 - 1 / A t ≤ D t := by
  have hm : MonotoneOn (fun t => D t - 1 + 1 / A t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · have cr : Continuous R := cB.div cA fun x => (A_pos x).ne'
      have cl : Continuous (fun t => Real.log (A t)) :=
        continuous_iff_continuousAt.mpr fun x => ((da x).log (A_pos x).ne').continuousAt
      exact ((((continuous_id.mul cr).sub cl).sub continuous_const).add
        (continuous_const.div cA fun x => (A_pos x).ne')).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (dD hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(dD hx).deriv]
      exact sub_nonneg.mpr (q_lower hx)
  have h := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr (le_refl 0)) ht.le ht.le
  change D 0 - 1 + 1 / A 0 ≤ D t - 1 + 1 / A t at h
  have h0 : D 0 - 1 + 1 / A 0 = 0 := by simp [D, A0]
  rw [h0] at h
  linarith

lemma dF {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => Real.log (A t) - t + Real.log (1 + t) / 2)
      (R t - 1 + 1 / (2 * (1 + t))) t := by
  have h : 0 < 1 + t := by linarith
  refine ((((da t).log (A_pos t).ne').sub (hasDerivAt_id t)).add
    ((((hasDerivAt_id t).const_add 1).log h.ne').div_const 2)).congr_deriv ?_
  dsimp only [id]
  unfold R
  field_simp [h.ne', (A_pos t).ne']

lemma log_upper {t : ℝ} (ht : 0 < t) : Real.log (A t) - t ≤ -Real.log (1 + t) / 2 := by
  have hm : AntitoneOn (fun t => Real.log (A t) - t + Real.log (1 + t) / 2) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro x hx
      exact (dF hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (dF (show 0 < x from hx).le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(dF (show 0 < x from hx).le).deriv]
      linarith [r_upper hx]
  have h := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr (le_refl 0)) ht.le ht.le
  simp only [A0, Real.log_one, sub_zero, add_zero, zero_div] at h
  linarith

lemma integrand_eq (n x : ℝ) (hn : n ≠ 0) :
    integrand n x = Real.exp (n * (Real.log (A (x / n)) - x / n)) * R (x / n) := by
  let t := x / n
  have h : n * t = x := by dsimp [t]; field_simp
  change Real.exp (-x) * (A t) ^ (n - 1) * B t = _
  change _ = Real.exp (n * (Real.log (A t) - t)) * R t
  rw [Real.rpow_def_of_pos (A_pos t)]
  have he : n * (Real.log (A t) - t) = -x + Real.log (A t) * (n - 1) + Real.log (A t) := by nlinarith [h]
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log (A_pos t), R]
  field_simp [(A_pos t).ne']

lemma bound {n x : ℝ} (hn : 3 ≤ n) (hx : 0 < x) :
    |integrand n x| ≤ (x + n) ^ (-n / 2) * (1 / n) ^ (-n / 2) := by
  have hn' : 0 < n := by linarith
  have ht : 0 < x / n := div_pos hx hn'
  have hr := r_pos ht
  have hr' : R (x / n) ≤ 1 := (r_upper ht).trans (sub_le_self _ (by positivity))
  rw [integrand_eq n x hn'.ne', abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hr.le)]
  calc
    _ ≤ Real.exp (n * (Real.log (A (x / n)) - x / n)) := mul_le_of_le_one_right (Real.exp_pos _).le hr'
    _ ≤ Real.exp (Real.log (1 + x / n) * (-n / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (log_upper ht) hn'.le]
    _ = _ := by
      rw [← Real.rpow_def_of_pos (show 0 < 1 + x / n by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
      ring

lemma integrable_work {n : ℝ} (hn : 3 ≤ n) : IntegrableOn (integrand n) (Ioi (0 : ℝ)) := by
  have hu : IntegrableOn (fun x : ℝ => (x + n) ^ (-n / 2)) (Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
  refine (hu.mul_const ((1 / n) ^ (-n / 2))).mono' ?_ ?_
  · have ht : Continuous (fun x : ℝ => x / n) := continuous_id.div_const _
    have hc : Continuous (integrand n) :=
      ((Real.continuous_exp.comp continuous_id.neg).mul
        ((cA.comp ht).rpow_const (fun x => Or.inl (A_pos (x / n)).ne'))).mul (cB.comp ht)
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (Real.norm_eq_abs _).symm ▸ bound hn hx

noncomputable def L (x n : ℝ) := Real.log n + n * Real.log (A (x / n)) + Real.log (R (x / n))

lemma dL {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    HasDerivAt (L x) ((1 - n * D (x / n) - (x / n) * Q (x / n) / R (x / n)) / n) n := by
  have ht := div_pos hx hn
  have hd := (hasDerivAt_const n x).div (hasDerivAt_id n) hn.ne'
  have hl := ((da (x / n)).log (A_pos (x / n)).ne').comp n hd
  have hr := ((dr ht).log (r_pos ht).ne').comp n hd
  refine (((Real.hasDerivAt_log hn.ne').add ((hasDerivAt_id n).mul hl)).add hr).congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq]
  unfold D
  have he : R (x / n) = B (x / n) / A (x / n) := rfl
  rw [← he]
  field_simp [hn.ne', (r_pos ht).ne']
  ring

lemma anti_L {x : ℝ} (hx : 0 < x) : StrictAntiOn (L x) (Ici 3) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro n hn
    exact (dL hx (by have : 3 ≤ n := hn; linarith)).continuousAt.continuousWithinAt
  · intro n hn
    rw [interior_Ici] at hn
    have hn' : 3 < n := hn
    have hnp : 0 < n := by linarith
    have ht := div_pos hx hnp
    rw [(dL hx hnp).deriv]
    apply div_neg_of_neg_of_pos _ hnp
    have hq : 1 / A (x / n) ≤ (x / n) * Q (x / n) / R (x / n) :=
      (le_div_iff₀ (r_pos ht)).mpr (by simpa [div_eq_mul_inv, mul_comm] using q_lower ht)
    have hD := D_lower ht
    have hp : 0 < 1 - 1 / A (x / n) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ (A_pos _)).mpr (by simpa using A_gt ht)
    nlinarith [mul_pos (show 0 < n - 1 by linarith) hp, mul_le_mul_of_nonneg_left hD hnp.le]

lemma exp_L {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    Real.exp (L x n - x) = n * integrand n x := by
  have h : n * (x / n) = x := by field_simp
  rw [integrand_eq n x hn.ne']
  unfold L
  have he : Real.log n + n * Real.log (A (x / n)) + Real.log (R (x / n)) - x =
      Real.log n + n * (Real.log (A (x / n)) - x / n) + Real.log (R (x / n)) := by nlinarith [h]
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log hn, Real.exp_log (r_pos (div_pos hx hn))]
  ring

lemma point_anti {x u v : ℝ} (hx : 0 < x) (hu : 3 ≤ u) (huv : u < v) :
    v * integrand v x < u * integrand u x := by
  rw [← exp_L hx (show 0 < v by linarith), ← exp_L hx (show 0 < u by linarith)]
  exact Real.exp_lt_exp.mpr (sub_lt_sub_right (anti_L hx hu (show v ∈ Ici 3 from le_trans hu huv.le) huv) _)

end OMA.BesselWork

open OMA.BesselWork

theorem OMA.solution : type_of% @OMA.S_mo_239819.main := by
  intro u hu v hv huv
  have hiu := (integrable_work hu).const_mul u
  have hiv := (integrable_work hv).const_mul v
  let f := fun x => u * integrand u x - v * integrand v x
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := hiu.sub hiv
  have hp : 0 < ∫ x in Ioi (0 : ℝ), f x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (f := f) ?_ hf).mpr
    · have he : Function.support f ∩ Ioi 0 = Ioi 0 := by
        apply inter_eq_right.mpr
        intro x hx
        exact (sub_pos.mpr (point_anti hx hu huv)).ne'
      rw [he]
      simp
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact (sub_pos.mpr (point_anti hx hu huv)).le
  change 0 < ∫ x in Ioi (0 : ℝ), u * integrand u x - v * integrand v x at hp
  rw [integral_sub hiu hiv, integral_const_mul, integral_const_mul] at hp
  exact sub_pos.mp hp
