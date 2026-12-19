import OMAStatements.S_mo_368533

open Filter Topology Finset
open OMA.S_mo_368533

namespace OMA
namespace NearestZero

private def Expansion (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun n => t ^ n * a n) (f t)

private lemma expansion_iff {f a} : Expansion f a ↔
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  simp [Expansion, hasFPowerSeriesAt_iff, FormalMultilinearSeries.coeff_ofScalars]

-- Iterating the divided difference removes the first m powers of the variable.
private lemma expansion_div_limit {f a} (hf : Expansion f a) (m : ℕ)
    (hv : ∀ i < m, a i = 0) :
    Tendsto (fun h => f h / h ^ m) (𝓝[≠] (0 : ℂ)) (𝓝 (a m)) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (𝕜 := ℂ) a
  have hp : HasFPowerSeriesAt f p 0 := expansion_iff.mp hf
  let g := fun k => (Function.swap dslope (0 : ℂ))^[k] f
  have hg (k : ℕ) : g k 0 = a k := by
    have e := (hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1
    change (FormalMultilinearSeries.fslope^[k] p).coeff 0 = g k 0 at e
    simpa [FormalMultilinearSeries.coeff_iterate_fslope,
      p, FormalMultilinearSeries.coeff_ofScalars] using e.symm
  rw [← hg m]
  apply (hp.has_fpower_series_iterate_dslope_fslope m).continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have eq := pow_sub_smul_iterate_dslope_of_zero (f := f) (a := 0) m
    (fun k hk => (hg k).trans (hv k hk)) h
  exact (eq_div_iff (pow_ne_zero _ hh)).2 (by simpa [mul_comm] using eq)

private def weight (m j : ℕ) : ℂ := (-1 : ℂ) ^ (m - j) * m.choose j

private lemma moment {n m : ℕ} (hn : n ≤ m) :
    ∑ j ∈ range (m + 1), weight m j * (j : ℂ) ^ n =
      if n = m then (m.factorial : ℂ) else 0 := by
  have e := fwdDiff_iter_eq_sum_shift (h := (1 : ℂ)) (fun x : ℂ => x ^ n) m 0
  by_cases h : n = m
  · subst n
    rw [fwdDiff_iter_eq_factorial] at e
    simpa [weight, zsmul_eq_mul] using e.symm
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne hn h)] at e
    simpa [weight, h, zsmul_eq_mul] using e.symm

private lemma expansion_difference {f a} (hf : Expansion f a) (m : ℕ) :
    Tendsto (fun h : ℂ => (∑ j ∈ range (m + 1), weight m j * f (h * j)) / h ^ m)
      (𝓝[≠] 0) (𝓝 ((m.factorial : ℂ) * a m)) := by
  let b := fun n => (∑ j ∈ range (m + 1), weight m j * (j : ℂ) ^ n) * a n
  have he : Expansion (fun h => ∑ j ∈ range (m + 1), weight m j * f (h * j)) b := by
    have each (j : ℕ) : ∀ᶠ h in 𝓝 (0 : ℂ),
        HasSum (fun n => h ^ n * (weight m j * (j : ℂ) ^ n * a n))
          (weight m j * f (h * j)) := by
      have ht : Tendsto (fun h : ℂ => h * j) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).mul_const (j : ℂ)
      filter_upwards [ht.eventually hf] with h hh
      convert! hh.mul_left (weight m j) using 1
      ext n
      ring
    filter_upwards [(eventually_all_finset (range (m + 1))).2
      (fun j _ => each j)] with h hh
    simpa [b, sum_mul, mul_sum] using hasSum_sum hh
  have hm : b m = (m.factorial : ℂ) * a m := by simp [b, moment le_rfl]
  rw [← hm]
  exact expansion_div_limit he m fun i hi => by simp [b, moment hi.le, hi.ne]

private noncomputable def reciprocal (w : ℂ) : ℂ :=
  if w = 1 then 0 else (riemannZeta w)⁻¹

private lemma reciprocal_diff {w : ℂ} (hw : ¬ IsZetaZero w) :
    DifferentiableAt ℂ reciprocal w := by
  by_cases h : w = 1
  · subst w
    suffices HasDerivAt reciprocal 1 1 from this.differentiableAt
    rw [hasDerivAt_iff_tendsto_slope]
    have ht := riemannZeta_residue_one.inv₀ one_ne_zero
    apply (show Tendsto _ _ (𝓝 (1 : ℂ)) by simpa only [inv_one] using ht).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [slope_def_field, reciprocal, show x ≠ 1 from hx, div_eq_mul_inv]
  · have hn : riemannZeta w ≠ 0 := fun e => hw ⟨h, e⟩
    apply ((differentiableAt_riemannZeta h).inv hn).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with x hx
    simp [reciprocal, hx]

private lemma reciprocal_analytic {w : ℂ} (hw : ¬ IsZetaZero w) :
    AnalyticAt ℂ reciprocal w := by
  have hn : riemannZeta w ≠ 0 := by
    rcases eq_or_ne w 1 with rfl | h
    · exact riemannZeta_one_ne_zero
    · exact fun e => hw ⟨h, e⟩
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [isClosed_riemannZetaZeros.isOpen_compl.mem_nhds
    (show w ∈ riemannZetaZerosᶜ from hn)] with x hx
  exact reciprocal_diff fun e => hx e.2

private lemma inner_limit {z : ℂ} (hz : z ≠ 1) {a}
    (ha : Expansion (fun h => reciprocal (z + h)) a) (m : ℕ) :
    Tendsto (difference z m) (𝓝[≠] (1 : ℝ)) (𝓝 (a m)) := by
  let h := fun c : ℝ => (c : ℂ) - 1
  have hc : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt (x := (1 : ℝ))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 1
      exact_mod_cast (show x ≠ 1 from hx)
  have hh : Tendsto h (𝓝[≠] 1) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    obtain ⟨hc₁, hc₂⟩ := tendsto_nhdsWithin_iff.mp hc
    exact ⟨by simpa [h] using hc₁.sub_const 1, hc₂.mono fun x hx => sub_ne_zero.mpr hx⟩
  have hres := (riemannZeta_residue_one.comp hc).pow m
  have hd := (expansion_difference ha m).comp hh
  have hlim := (hres.mul hd).div_const (m.factorial : ℂ)
  have fac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have each (j : ℕ) : ∀ᶠ c in 𝓝[≠] (1 : ℝ), z + h c * j ≠ 1 := by
    have e := (tendsto_nhdsWithin_iff.mp hh).1.mul_const (j : ℂ)
    exact (show Tendsto (fun c => z + h c * j) _ (𝓝 z) by simpa using e.const_add z).eventually_ne hz
  apply (show Tendsto _ _ (𝓝 (a m)) by simpa [fac] using hlim).congr'
  filter_upwards [(eventually_all_finset (range (m + 1))).2 (fun j _ => each j),
    (tendsto_nhdsWithin_iff.mp hh).2] with c hc' hn
  change ((h c * riemannZeta c) ^ m *
    ((∑ j ∈ range (m + 1), weight m j * reciprocal (z + h c * j)) / h c ^ m)) /
    m.factorial = _
  have hw (j : ℕ) (hj : j ∈ range (m + 1)) :
      weight m j = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ j * m.choose j) := by
    have he : m - j + j = m := Nat.sub_add_cancel (by simpa using hj)
    have ep : (-1 : ℂ) ^ m = (-1) ^ (m - j) * (-1) ^ j := by rw [← pow_add, he]
    rw [ep]
    unfold weight
    have es : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    linear_combination -( (-1 : ℂ) ^ (m-j) * m.choose j) * es
  unfold difference
  change _ = _ * ∑ j ∈ range (m + 1), _ / riemannZeta (z + h c * j)
  simp_rw [div_eq_mul_inv]
  rw [show (∑ j ∈ range (m + 1), weight m j * reciprocal (z + h c * j)) =
      (-1 : ℂ) ^ m * ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ j * m.choose j * (riemannZeta (z + h c * j))⁻¹ by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by simp [hw j hj, reciprocal, hc' j hj, mul_assoc]]
  have hn' : h c ≠ 0 := hn
  rw [mul_pow]
  field_simp

private abbrev DiskAnalytic (f : ℂ → ℂ) :=
  AnalyticOnNhd ℂ f (Metric.closedBall 0 1)

-- Analyticity on the closed disk gives convergence of the Taylor series at 1.
private lemma regular_coefficients {f : ℂ → ℂ} (hf : DiskAnalytic f) :
    ∃ a, Expansion f a ∧ Tendsto a atTop (𝓝 0) := by
  obtain ⟨δ, hδ, he⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [cthickening_closedBall hδ.le zero_le_one] at he
  have hd : DifferentiableOn ℂ f (Metric.ball 0 (δ + 1)) :=
    fun t ht => (he (Metric.ball_subset_closedBall ht)).differentiableAt.differentiableWithinAt
  let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have hs {t : ℂ} (ht : t ∈ Metric.ball 0 (δ + 1)) :
      HasSum (fun n => t ^ n * a n) (f t) := by
    simpa [a, smul_eq_mul, mul_left_comm] using Complex.hasSum_taylorSeries_on_ball hd ht
  refine ⟨a, eventually_of_mem (Metric.ball_mem_nhds 0 (by linarith : 0 < δ + 1)) (fun _ ht => hs ht), ?_⟩
  have h1 := hs (t := 1) (by simpa [Metric.mem_ball] using hδ)
  simpa using h1.summable.tendsto_atTop_zero

private lemma binomial_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((k + n).choose k : ℂ) / ((n : ℂ) + 1) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℂ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih.mul ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (k : ℂ)
      |>.const_add 1)
    have h' := h.div_const ((k : ℂ) + 1)
    apply (show Tendsto _ _ (𝓝 (1 / ((k + 1).factorial : ℂ))) by
      simpa [Nat.factorial_succ, div_eq_mul_inv, mul_comm] using h').congr
    intro n
    have e : ((k : ℂ) + n + 1) * ((k + n).choose k : ℂ) =
        (((k + 1 + n).choose (k + 1) : ℕ) : ℂ) * (k + 1) := by
      exact_mod_cast (show (k+n+1) * (k+n).choose k = (k+1+n).choose (k+1) * (k+1) by
        simpa [Nat.add_right_comm] using Nat.add_one_mul_choose_eq (k+n) k)
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    rw [pow_succ]
    field_simp
    linear_combination e

private lemma disk_slope {f : ℂ → ℂ} (hf : DiskAnalytic f) :
    DiskAnalytic (fun t => -dslope f 1 t) := by
  intro t ht
  apply AnalyticAt.neg
  rcases eq_or_ne t 1 with rfl | hn
  · obtain ⟨p, hp⟩ := hf 1 ht
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · apply AnalyticAt.congr _ (dslope_eventuallyEq_slope_of_ne f hn).symm
    rw [show slope f 1 = fun t => (f t - f 1) / (t - 1) from funext (slope_def_field f 1)]
    exact
      ((hf t ht).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn)

-- Split off the highest pole using f(t) = f(1) + (t - 1) dslope(f, 1, t).
private lemma add_pole_term {f : ℂ → ℂ} (j : ℕ) (ih : ∃ b,
    Expansion (fun t => -dslope f 1 t / (1 - t) ^ j) b ∧
    Tendsto (fun n : ℕ => b n / ((n : ℂ) + 1) ^ j) atTop (𝓝 0)) :
    ∃ a, Expansion (fun t => f t / (1 - t) ^ (j + 1)) a ∧
      Tendsto (fun n : ℕ => a n / ((n : ℂ) + 1) ^ j) atTop (𝓝 (f 1 / j.factorial)) := by
  obtain ⟨b, hb, hb0⟩ := ih
  let a := fun n : ℕ => f 1 * ((j + n).choose j : ℂ) + b n
  have hc := (expansion_iff.mpr
    (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero j).hasFPowerSeriesAt)
  refine ⟨a, ?_, ?_⟩
  · filter_upwards [hb, hc, isOpen_ne.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1)] with t h₁ h₂ ht
    have e := (h₂.mul_left (f 1)).add h₁
    have hsub : (t - 1) * dslope f 1 t = f t - f 1 := sub_smul_dslope f 1 t
    convert! e using 1
    · ext n
      simp [a]
      ring
    · have hn := sub_ne_zero.mpr ht.symm
      rw [pow_succ]
      field_simp
      linear_combination (norm := ring_nf) -hsub
  · simpa [a, div_eq_mul_inv, add_mul, mul_assoc] using
      ((binomial_limit j).const_mul (f 1)).add hb0

private lemma pole_coefficients (k : ℕ) {f : ℂ → ℂ} (hf : DiskAnalytic f) :
    ∃ a, Expansion (fun t => f t / (1 - t) ^ (k + 1)) a ∧
      Tendsto (fun n : ℕ => a n / ((n : ℂ) + 1) ^ k) atTop (𝓝 (f 1 / k.factorial)) := by
  induction k generalizing f with
  | zero =>
    apply add_pole_term 0
    simpa using regular_coefficients (disk_slope hf)
  | succ k ih =>
    apply add_pole_term (k + 1)
    obtain ⟨b, hb, hlim⟩ := ih (disk_slope hf)
    refine ⟨b, hb, ?_⟩
    simpa [pow_succ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hlim.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))

-- In the coordinate w = z + (ρ - z)t, the unique nearest zero lies at t = 1.
private lemma zeta_numerator {z ρ : ℂ} (hz : z ≠ 1) (hz₀ : ¬ IsZetaZero z)
    (hρ : IsZetaZero ρ)
    (hu : ∀ w, IsZetaZero w → w ≠ ρ → ‖z - ρ‖ < ‖z - w‖) :
    ∃ (k : ℕ) (f : ℂ → ℂ), DiskAnalytic f ∧ f 1 ≠ 0 ∧
      ∀ t ≠ 1, f t / (1 - t) ^ (k + 1) = reciprocal (z + (ρ - z) * t) := by
  let r := ρ - z
  let w := fun t : ℂ => z + r * t
  have hr : r ≠ 0 := sub_ne_zero.mpr fun e => hz₀ (e ▸ hρ)
  have hw : w 1 = ρ := by simp [w, r]
  have hwA (t : ℂ) : AnalyticAt ℂ w t := by unfold w; fun_prop
  have hv : ¬ ∀ᶠ u in 𝓝 ρ, riemannZeta u = 0 := by
    intro e
    have eq := analyticOn_riemannZeta.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := (0 : ℂ)))
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hρ.1 e
    exact hz₀ ⟨hz, eq hz⟩
  obtain ⟨l, g, hg, hg₀, hgEq⟩ :=
    (analyticOn_riemannZeta ρ hρ.1).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hv
  obtain _ | k := l
  · have e := hgEq.self_of_nhds
    simp [hρ.2] at e
    exact (hg₀ e.symm).elim
  let v := fun t => (((-r) ^ (k + 1)) * g (w t))⁻¹
  let f := fun t : ℂ => if t = 1 then v t else (1 - t) ^ (k + 1) * reciprocal (w t)
  have hv₀ : v 1 ≠ 0 := by simp [v, hw, hr, hg₀]
  refine ⟨k, f, ?_, by simpa [f] using hv₀, fun t ht => by
    simp [f, ht, sub_ne_zero.mpr ht.symm, w, r]⟩
  intro t ht
  by_cases h : t = 1
  · subst t
    have hg' : AnalyticAt ℂ g (w 1) := hw ▸ hg
    have hvA : AnalyticAt ℂ v 1 :=
      (analyticAt_const.mul (hg'.comp (hwA 1))).inv (by simp [hw, hr, hg₀])
    apply hvA.congr
    have hwt : Tendsto w (𝓝 1) (𝓝 ρ) := hw ▸ (hwA 1).continuousAt.tendsto
    filter_upwards [hwt.eventually hgEq, hwt.eventually_ne hρ.1] with t he hne
    by_cases ht : t = 1
    · simp [f, ht]
    have hw' : w t - ρ = (-r) * (1 - t) := by dsimp [w, r]; ring
    have hne' := sub_ne_zero.mpr (Ne.symm ht)
    simp only [f, if_neg ht, reciprocal, if_neg hne, he, smul_eq_mul, hw', mul_pow, v,
      mul_inv_rev]
    linear_combination -((g (w t))⁻¹ * ((-r) ^ (k + 1))⁻¹) *
      mul_inv_cancel₀ (pow_ne_zero (k + 1) hne')
  · have hn : w t ≠ ρ := by
      intro e
      have : r * (t - 1) = 0 := by dsimp [w, r] at e ⊢; linear_combination e
      exact h (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr))
    have hnorm : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall] using ht
    have hreg : ¬ IsZetaZero (w t) := by
      intro e
      have bad := hu _ e hn
      rw [norm_sub_rev z ρ, norm_sub_rev z (w t), show w t - z = r * t by simp [w],
        norm_mul] at bad
      exact (not_lt_of_ge (mul_le_of_le_one_right (norm_nonneg r) hnorm)) bad
    have ha : AnalyticAt ℂ (fun x => (1 - x) ^ (k + 1) * reciprocal (w x)) t :=
      ((analyticAt_const.sub analyticAt_id).pow (k + 1)).mul
        ((reciprocal_analytic hreg).comp (hwA t))
    apply ha.congr
    filter_upwards [isOpen_ne.mem_nhds h] with x hx
    simp [f, hx]

private lemma normalized_ratio {a : ℕ → ℂ} {k : ℕ} {L r : ℂ} (hr : r ≠ 0)
    (hL : L ≠ 0) (ha : Tendsto (fun n : ℕ => a n / ((n : ℂ) + 1) ^ k) atTop (𝓝 L)) :
    Tendsto (fun n => (a n / r ^ n) / (a (n + 1) / r ^ (n + 1))) atTop (𝓝 r) := by
  let u := fun n : ℕ => a n / ((n : ℂ) + 1) ^ k
  have hq : Tendsto (fun n => u n / u (n + 1)) atTop (𝓝 1) := by
    have e : Tendsto (fun n => u n / u (n + 1)) atTop (𝓝 (L / L)) :=
      ha.div (ha.comp (tendsto_add_atTop_nat 1)) hL
    rwa [div_self hL] at e
  have hs := (tendsto_natCast_div_add_atTop (1 : ℂ)).comp (tendsto_add_atTop_nat 1)
  have ht := ((hs.pow k).mul hq).const_mul r
  apply (show Tendsto _ _ (𝓝 r) by simpa using ht).congr
  intro n
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (n+1).succ_ne_zero
  change r * ((((n : ℂ) + 1) / ((n : ℂ) + 1 + 1)) ^ k *
    (u n / u (n + 1))) = _
  simp only [u, Nat.cast_add, Nat.cast_one, div_pow, pow_succ r]
  by_cases hn : a (n + 1) = 0
  · simp [hn]
  · field_simp

end NearestZero
end OMA

open OMA.NearestZero

theorem OMA.solution : type_of% @OMA.S_mo_368533.main := by
  intro s ρ z hz hρ hu
  have hz1 : z ≠ 1 := by
    intro e
    simpa [z] using congrArg Complex.re e
  let r := ρ - z
  have hr : r ≠ 0 := sub_ne_zero.mpr fun e => hz (e ▸ hρ)
  obtain ⟨k, f, hf, hf₁, he⟩ := zeta_numerator hz1 hz hρ hu
  obtain ⟨a, ha, hl⟩ := pole_coefficients k hf
  let b := fun n => a n / r ^ n
  have hb : Expansion (fun h => reciprocal (z + h)) b := by
    have ht : Tendsto (fun h : ℂ => h / r) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).div_const r
    filter_upwards [ht.eventually ha, ht.eventually_ne (zero_ne_one : (0 : ℂ) ≠ 1)] with h hs hn
    rw [he _ hn] at hs
    simpa [b, ← show r = ρ - z from rfl, mul_pow, div_eq_mul_inv, hr,
      mul_assoc, mul_comm, mul_left_comm] using hs
  refine ⟨b, inner_limit hz1 hb, fun _ => ?_⟩
  have hL : f 1 / (k.factorial : ℂ) ≠ 0 := div_ne_zero hf₁ (by exact_mod_cast k.factorial_ne_zero)
  simpa [b, r] using (normalized_ratio hr hL hl).const_add z
