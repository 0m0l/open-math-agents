import OMAStatements.S_mo_199031
import Mathlib

open MeasureTheory Filter Topology Real Complex Set
open OMA.S_mo_199031

namespace MO199031

/-! ### Part 1: Elementary calculus helpers -/

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun x => (f x).re) f'.re t := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun x => (f x).im) f'.im t := by
  simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun x => starRingEnd ℂ (f x)) (starRingEnd ℂ f') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

lemma conj_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    starRingEnd ℂ (∫ u in a..b, f u) = ∫ u in a..b, starRingEnd ℂ (f u) := by
  simpa using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm

lemma integral_Iic_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (c : ℝ) (hf : IntegrableOn f (Ioi c)) :
    ∫ u in Iic (-c), f (-u) = ∫ u in Ioi c, f u := by
  have hneg_int : IntegrableOn (fun u => f (-u)) (Iic (-c)) := by
    have h1 : IntegrableOn f (Ici c) := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have h2 := h1.comp_neg
    rwa [Set.neg_Ici] at h2
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic (-c) hneg_int tendsto_neg_atTop_atBot
  have h2 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi c hf tendsto_id
  refine tendsto_nhds_unique (h1.congr fun b => ?_) h2
  simp [neg_neg, intervalIntegral.integral_comp_neg f (a := -b) (b := -c)]

lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hp y (by rw [interior_Ici] at hy; exact le_of_lt hy.out))
  exact h0.trans (hmono Set.self_mem_Ici hx hx)

lemma abs_integral_midpoint_sub_le {g g' g'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hcg'' : ContinuousOn g'' (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g'' x| ≤ M) :
    |(∫ x in a..b, g x) - (b - a) * g ((a + b) / 2)| ≤ M * (b - a) ^ 3 / 24 := by
  set m := (a + b) / 2 with hm_def
  set r := (b - a) / 2 with hr_def
  have hr : 0 ≤ r := by linarith [hr_def]
  have hcg : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hcg' : ContinuousOn g' (Icc a b) := fun x hx => (hg' x hx).continuousAt.continuousWithinAt
  have hmem_add : ∀ {t : ℝ}, 0 ≤ t → t ≤ r → m + t ∈ Icc a b := fun ht1 ht2 =>
    ⟨by linarith [hm_def, hr_def], by linarith [hm_def, hr_def]⟩
  have hmem_sub : ∀ {t : ℝ}, 0 ≤ t → t ≤ r → m - t ∈ Icc a b := fun ht1 ht2 =>
    ⟨by linarith [hm_def, hr_def], by linarith [hm_def, hr_def]⟩
  have h1 : ∀ s ∈ Icc (0 : ℝ) r, |g (m + s) + g (m - s) - 2 * g m| ≤ M * s ^ 2 := by
    intro s hs
    have hdiff : ∀ t ∈ Icc (0 : ℝ) s,
        HasDerivAt (fun u => g (m + u) + g (m - u) - 2 * g m) (g' (m + t) - g' (m - t)) t := by
      intro t ht
      have d1 := (hg (m + t) (hmem_add ht.1 (ht.2.trans hs.2))).comp t ((hasDerivAt_id t).const_add m)
      have d2 := (hg (m - t) (hmem_sub ht.1 (ht.2.trans hs.2))).comp t ((hasDerivAt_id t).const_sub m)
      exact ((d1.add d2).sub_const (2 * g m)).congr_deriv (by ring)
    have hgb : ∀ t ∈ Icc (0 : ℝ) s, |g' (m + t) - g' (m - t)| ≤ 2 * M * t := by
      intro t ht
      have hsub : Icc (m - t) (m + t) ⊆ Icc a b := fun y hy =>
        ⟨le_trans (hmem_sub ht.1 (ht.2.trans hs.2)).1 hy.1, le_trans hy.2 (hmem_add ht.1 (ht.2.trans hs.2)).2⟩
      have hftc : ∫ y in (m - t)..(m + t), g'' y = g' (m + t) - g' (m - t) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y hy => hg' y (hsub (by rwa [Set.uIcc_of_le (by linarith [ht.1])] at hy)))
          ((hcg''.mono hsub).intervalIntegrable_of_Icc (by linarith [ht.1]))
      rw [← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (f := g'') (a := m - t) (b := m + t) (fun y hy => by
          rw [Set.uIoc_of_le (by linarith [ht.1])] at hy
          exact hbnd y (hsub ⟨le_of_lt hy.1, hy.2⟩))
      rw [Real.norm_eq_abs, show |(m + t) - (m - t)| = 2 * t by
        rw [show (m + t) - (m - t) = 2 * t by ring, abs_of_nonneg (by linarith [ht.1])]] at hle
      linarith
    have hint1 : IntervalIntegrable (fun t => g' (m + t) - g' (m - t)) volume 0 s :=
      ContinuousOn.intervalIntegrable_of_Icc hs.1 <|
        (hcg'.comp (continuousOn_const.add continuousOn_id) fun t ht => hmem_add ht.1 (ht.2.trans hs.2)).sub
          (hcg'.comp (continuousOn_const.sub continuousOn_id) fun t ht => hmem_sub ht.1 (ht.2.trans hs.2))
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hdiff t (by rwa [Set.uIcc_of_le hs.1] at ht)) hint1
    have h0val : g (m + 0) + g (m - 0) - 2 * g m = 0 := by ring
    rw [h0val, sub_zero] at hftc2
    rw [← hftc2]
    have hle2 : |∫ t in (0 : ℝ)..s, (g' (m + t) - g' (m - t))| ≤ ∫ t in (0 : ℝ)..s, (2 * M * t) :=
      (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
        (intervalIntegral.integral_mono_on hs.1 hint1.abs
          (Continuous.intervalIntegrable (by fun_prop) 0 s) fun t ht => hgb t ht)
    have heval : ∫ t in (0 : ℝ)..s, (2 * M * t) = M * s ^ 2 := by
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => M * t ^ 2) (f' := fun t => 2 * M * t) (a := 0) (b := s)
        (fun t _ => ((hasDerivAt_pow 2 t).const_mul M).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) 0 s)
      simpa using hft
    linarith
  have hsplit : (∫ x in a..b, g x) - (b - a) * g m =
      ∫ s in (0 : ℝ)..r, (g (m + s) + g (m - s) - 2 * g m) := by
    have hgi : IntervalIntegrable g volume a b := hcg.intervalIntegrable_of_Icc hab
    have h1i : IntervalIntegrable g volume a m := hgi.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le hab]; exact ⟨by linarith [hm_def], by linarith [hm_def]⟩))
    have h2i : IntervalIntegrable g volume m b := hgi.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le hab]; exact ⟨by linarith [hm_def], by linarith [hm_def]⟩))
    have hadd : ∫ x in a..b, g x = (∫ x in a..m, g x) + (∫ x in m..b, g x) :=
      (intervalIntegral.integral_add_adjacent_intervals h1i h2i).symm
    have hpos : ∫ x in m..b, g x = ∫ s in (0 : ℝ)..r, g (m + s) := by
      have := intervalIntegral.integral_comp_add_left g m (a := (0 : ℝ)) (b := r)
      rw [add_zero, show m + r = b by linarith [hm_def, hr_def]] at this
      exact this.symm
    have hneg : ∫ x in a..m, g x = ∫ s in (0 : ℝ)..r, g (m - s) := by
      have := intervalIntegral.integral_comp_sub_left g m (a := (0 : ℝ)) (b := r)
      rw [sub_zero, show m - r = a by linarith [hm_def, hr_def]] at this
      exact this.symm
    have hi1 : IntervalIntegrable (fun s => g (m + s)) volume 0 r :=
      ContinuousOn.intervalIntegrable_of_Icc hr
        (hcg.comp (continuousOn_const.add continuousOn_id) fun s hs => hmem_add hs.1 hs.2)
    have hi2 : IntervalIntegrable (fun s => g (m - s)) volume 0 r :=
      ContinuousOn.intervalIntegrable_of_Icc hr
        (hcg.comp (continuousOn_const.sub continuousOn_id) fun s hs => hmem_sub hs.1 hs.2)
    rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
      hadd, hpos, hneg]
    have h2r : b - a = 2 * r := by linarith [hr_def]
    rw [h2r]; ring
  rw [hsplit]
  have hi3 : IntervalIntegrable (fun s => g (m + s) + g (m - s) - 2 * g m) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr <|
      ((hcg.comp (continuousOn_const.add continuousOn_id) fun s hs => hmem_add hs.1 hs.2).add
        (hcg.comp (continuousOn_const.sub continuousOn_id) fun s hs => hmem_sub hs.1 hs.2)).sub continuousOn_const
  have hle3 : |∫ s in (0 : ℝ)..r, (g (m + s) + g (m - s) - 2 * g m)| ≤
      ∫ s in (0 : ℝ)..r, (M * s ^ 2) :=
    (intervalIntegral.abs_integral_le_integral_abs hr).trans
      (intervalIntegral.integral_mono_on hr hi3.abs
        (Continuous.intervalIntegrable (by fun_prop) 0 r) fun s hs => h1 s hs)
  have heval3 : ∫ s in (0 : ℝ)..r, (M * s ^ 2) = M * r ^ 3 / 3 := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => M * s ^ 3 / 3) (f' := fun s => M * s ^ 2) (a := 0) (b := r)
      (fun s _ => (((hasDerivAt_pow 3 s).const_mul M).div_const 3).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 r)
    simpa using hft
  rw [heval3] at hle3
  have : M * r ^ 3 / 3 = M * (b - a) ^ 3 / 24 := by rw [hr_def]; ring
  linarith

lemma abs_midpoint_sub_avg_le {g g' g'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hcg'' : ContinuousOn g'' (Icc a b))
    (hbnd : ∀ x ∈ Icc a b, |g'' x| ≤ M) :
    |g ((a + b) / 2) - (g a + g b) / 2| ≤ M * (b - a) ^ 2 / 8 := by
  set m := (a + b) / 2 with hm_def
  set r := (b - a) / 2 with hr_def
  have hr : 0 ≤ r := by linarith [hr_def]
  have hmem_add : ∀ {t : ℝ}, 0 ≤ t → t ≤ r → m + t ∈ Icc a b := fun ht1 ht2 =>
    ⟨by linarith [hm_def, hr_def], by linarith [hm_def, hr_def]⟩
  have hmem_sub : ∀ {t : ℝ}, 0 ≤ t → t ≤ r → m - t ∈ Icc a b := fun ht1 ht2 =>
    ⟨by linarith [hm_def, hr_def], by linarith [hm_def, hr_def]⟩
  have h1 : |g (m + r) + g (m - r) - 2 * g m| ≤ M * r ^ 2 := by
    have hdiff : ∀ t ∈ Icc (0 : ℝ) r,
        HasDerivAt (fun u => g (m + u) + g (m - u) - 2 * g m) (g' (m + t) - g' (m - t)) t := by
      intro t ht
      have d1 := (hg (m + t) (hmem_add ht.1 ht.2)).comp t ((hasDerivAt_id t).const_add m)
      have d2 := (hg (m - t) (hmem_sub ht.1 ht.2)).comp t ((hasDerivAt_id t).const_sub m)
      exact ((d1.add d2).sub_const (2 * g m)).congr_deriv (by ring)
    have hgb : ∀ t ∈ Icc (0 : ℝ) r, |g' (m + t) - g' (m - t)| ≤ 2 * M * t := by
      intro t ht
      have hsub : Icc (m - t) (m + t) ⊆ Icc a b := fun y hy =>
        ⟨le_trans (hmem_sub ht.1 ht.2).1 hy.1, le_trans hy.2 (hmem_add ht.1 ht.2).2⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => hg' y (hsub (by rwa [Set.uIcc_of_le (by linarith [ht.1])] at hy)))
        ((hcg''.mono hsub).intervalIntegrable_of_Icc (by linarith [ht.1]))
      rw [← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (f := g'') (a := m - t) (b := m + t) (fun y hy => by
          rw [Set.uIoc_of_le (by linarith [ht.1])] at hy
          exact hbnd y (hsub ⟨le_of_lt hy.1, hy.2⟩))
      rw [Real.norm_eq_abs, show |(m + t) - (m - t)| = 2 * t by
        rw [show (m + t) - (m - t) = 2 * t by ring, abs_of_nonneg (by linarith [ht.1])]] at hle
      linarith
    have hcg' : ContinuousOn g' (Icc a b) := fun x hx => (hg' x hx).continuousAt.continuousWithinAt
    have hint : IntervalIntegrable (fun t => g' (m + t) - g' (m - t)) volume 0 r :=
      ContinuousOn.intervalIntegrable_of_Icc hr <|
        (hcg'.comp (continuousOn_const.add continuousOn_id) fun t ht => hmem_add ht.1 ht.2).sub
          (hcg'.comp (continuousOn_const.sub continuousOn_id) fun t ht => hmem_sub ht.1 ht.2)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hdiff t (by rwa [Set.uIcc_of_le hr] at ht)) hint
    have h0val : g (m + 0) + g (m - 0) - 2 * g m = 0 := by ring
    rw [h0val, sub_zero] at hftc2
    rw [← hftc2]
    have hle2 : |∫ t in (0 : ℝ)..r, (g' (m + t) - g' (m - t))| ≤ ∫ t in (0 : ℝ)..r, (2 * M * t) :=
      (intervalIntegral.abs_integral_le_integral_abs hr).trans
        (intervalIntegral.integral_mono_on hr hint.abs
          (Continuous.intervalIntegrable (by fun_prop) 0 r) fun t ht => hgb t ht)
    have heval : ∫ t in (0 : ℝ)..r, (2 * M * t) = M * r ^ 2 := by
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => M * t ^ 2) (f' := fun t => 2 * M * t) (a := 0) (b := r)
        (fun t _ => ((hasDerivAt_pow 2 t).const_mul M).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) 0 r)
      simpa using hft
    linarith
  have heq : g m - (g a + g b) / 2 = -(g (m + r) + g (m - r) - 2 * g m) / 2 := by
    have ha' : m - r = a := by linarith [hm_def, hr_def]
    have hb' : m + r = b := by linarith [hm_def, hr_def]
    rw [ha', hb']; ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : M * r ^ 2 / 2 = M * (b - a) ^ 2 / 8 := by rw [hr_def]; ring
  linarith

lemma integrableOn_inv_pow_Ioi {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun u : ℝ => (u ^ k)⁻¹) (Ioi c) := by
  have hlt : (-(k : ℝ)) < -1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hi := integrableOn_Ioi_rpow_of_lt hlt hc
  refine hi.congr_fun (fun u hu => ?_) measurableSet_Ioi
  simp only [Real.rpow_neg (le_of_lt (hc.trans hu.out)), Real.rpow_natCast]

lemma integral_inv_pow_Ioi {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    ∫ u in Ioi c, (u ^ k)⁻¹ = 1 / (((k - 1 : ℕ) : ℝ) * c ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have h1 : ∀ u ∈ Ici c, HasDerivAt (fun x : ℝ => -((m + 1 : ℝ) * x ^ (m + 1))⁻¹) ((u ^ (m + 2))⁻¹) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt (hc.trans_le hu)
    have hd : HasDerivAt (fun x : ℝ => (m + 1 : ℝ) * x ^ (m + 1)) ((m + 1 : ℝ) * ((m + 1 : ℝ) * u ^ m)) u :=
      ((hasDerivAt_pow (m + 1) u).const_mul (m + 1 : ℝ)).congr_deriv (by simp [Nat.cast_add, Nat.cast_one])
    refine (hd.inv (by positivity)).neg.congr_deriv ?_
    have hpow : u ^ (m + 2) = u ^ m * u ^ 2 := by ring
    have hpow1 : u ^ (m + 1) = u ^ m * u := by ring
    rw [hpow, hpow1]
    field_simp [hu0, hm]
  have htend : Tendsto (fun x : ℝ => -((m + 1 : ℝ) * x ^ (m + 1))⁻¹) atTop (nhds 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (m + 1)) atTop atTop := tendsto_pow_atTop (by omega)
    have hmul : Tendsto (fun x : ℝ => (m + 1 : ℝ) * x ^ (m + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hpow
    simpa using (tendsto_inv_atTop_zero.comp hmul).neg
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' h1 (integrableOn_inv_pow_Ioi hc (by omega)) htend
  rw [hval, zero_sub, neg_neg]
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]; push_cast; rw [one_div]

lemma integrableOn_inv_abs_pow_Iic {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun u : ℝ => (|u| ^ k)⁻¹) (Iic (-c)) := by
  have hi : IntegrableOn (fun u : ℝ => (u ^ k)⁻¹) (Ioi c) := integrableOn_inv_pow_Ioi hc hk
  have hi2 : IntegrableOn (fun u : ℝ => (u ^ k)⁻¹) (Ici c) := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hneg : IntegrableOn (fun u : ℝ => ((-u) ^ k)⁻¹) (Iic (-c)) := by
    have hcomp := hi2.comp_neg
    rwa [Set.neg_Ici] at hcomp
  refine hneg.congr_fun (fun u hu => ?_) measurableSet_Iic
  have hu0 : u ≤ 0 := le_trans hu (by linarith)
  rw [abs_of_nonpos hu0]

lemma integral_inv_abs_pow_Iic {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) :
    ∫ u in Iic (-c), (|u| ^ k)⁻¹ = 1 / (((k - 1 : ℕ) : ℝ) * c ^ (k - 1)) := by
  have h1 : ∫ u in Iic (-c), (|u| ^ k)⁻¹ = ∫ u in Iic (-c), ((-u) ^ k)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
    rw [abs_of_nonpos (le_trans hu (by linarith))]
  rw [h1, integral_Iic_comp_neg (fun u : ℝ => (u ^ k)⁻¹) c (integrableOn_inv_pow_Ioi hc hk),
    integral_inv_pow_Ioi hc hk]

/-! ### Part 2: Fresnel function F(t) = lim_{a -> -infty} int_a^t exp(i u^2) du -/

noncomputable def eI (u : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ) ^ 2)

lemma eI_eq (u : ℝ) : eI u = Complex.exp (((u ^ 2 : ℝ) : ℂ) * Complex.I) := by
  simp only [eI, ofReal_pow, mul_comm]

lemma norm_eI (u : ℝ) : ‖eI u‖ = 1 := by
  rw [eI_eq, Complex.norm_exp_ofReal_mul_I]

lemma re_eI (u : ℝ) : (eI u).re = Real.cos (u ^ 2) := by
  rw [eI_eq, Complex.exp_ofReal_mul_I_re]

lemma im_eI (u : ℝ) : (eI u).im = Real.sin (u ^ 2) := by
  rw [eI_eq, Complex.exp_ofReal_mul_I_im]

lemma continuous_eI : Continuous eI := by
  unfold eI; fun_prop

lemma hasDerivAt_eI (u : ℝ) : HasDerivAt eI (2 * Complex.I * (u : ℂ) * eI u) u := by
  have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have hsq : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (u : ℂ)) u := by
    have h := hof.mul hof
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Pi.mul_apply]; ring)
  have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) ^ 2) (2 * Complex.I * (u : ℂ)) u :=
    (hsq.const_mul Complex.I).congr_deriv (by ring)
  exact h1.cexp.congr_deriv (by unfold eI; ring)

lemma eI_neg (u : ℝ) : eI (-u) = eI u := by
  simp [eI]

lemma eI_ibp1 {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ∫ u in a..b, eI u =
      eI b / (2 * Complex.I * (b : ℂ)) - eI a / (2 * Complex.I * (a : ℂ)) +
        ∫ u in a..b, eI u / (2 * Complex.I * (u : ℂ) ^ 2) := by
  have hne : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx; rw [uIcc_of_le hab] at hx; linarith [hx.2]
  have hu : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => (2 * Complex.I * (t : ℂ))⁻¹)
        (-(2 * Complex.I * (x : ℂ) ^ 2)⁻¹) x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hne x hx)
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => 2 * Complex.I * (t : ℂ)) (2 * Complex.I) x :=
      (hof.const_mul (2 * Complex.I)).congr_deriv (by ring)
    refine (h1.inv (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hx0)).congr_deriv ?_
    field_simp [hx0, Complex.I_ne_zero]
  have hv : ∀ x ∈ uIcc a b, HasDerivAt eI (2 * Complex.I * (x : ℂ) * eI x) x :=
    fun x _ => hasDerivAt_eI x
  have hu' : IntervalIntegrable (fun x : ℝ => -(2 * Complex.I * (x : ℂ) ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (pow_ne_zero 2 (ofReal_ne_zero.mpr (hne x hx)))
  have hv' : IntervalIntegrable (fun x : ℝ => 2 * Complex.I * (x : ℂ) * eI x) volume a b :=
    Continuous.intervalIntegrable (by unfold eI; fun_prop) a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ x in a..b, (2 * Complex.I * (x : ℂ))⁻¹ * (2 * Complex.I * (x : ℂ) * eI x) =
      ∫ x in a..b, eI x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hne x hx)
    field_simp [hx0, Complex.I_ne_zero]
  have hrhs : ∫ x in a..b, (-(2 * Complex.I * (x : ℂ) ^ 2)⁻¹) * eI x =
      -∫ x in a..b, eI x / (2 * Complex.I * (x : ℂ) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_; ring
  rw [hlhs, hrhs] at hibp
  rw [hibp]; simp only [div_eq_mul_inv]; ring

lemma eI_ibp2 {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ∫ u in a..b, eI u / (2 * Complex.I * (u : ℂ) ^ 2) =
      eI b / (-4 * (b : ℂ) ^ 3) - eI a / (-4 * (a : ℂ) ^ 3) +
        ∫ u in a..b, (-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4) := by
  have hne : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx; rw [uIcc_of_le hab] at hx; linarith [hx.2]
  have hu : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => (-4 * (t : ℂ) ^ 3)⁻¹) (3 / (4 * (x : ℂ) ^ 4)) x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hne x hx)
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hcb : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 3) (3 * (x : ℂ) ^ 2) x :=
      (hof.pow 3).congr_deriv (by simp)
    have h1 : HasDerivAt (fun t : ℝ => -4 * (t : ℂ) ^ 3) (-12 * (x : ℂ) ^ 2) x :=
      (hcb.const_mul (-4 : ℂ)).congr_deriv (by ring)
    refine (h1.inv (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx0))).congr_deriv ?_
    field_simp [hx0]; ring
  have hv : ∀ x ∈ uIcc a b, HasDerivAt eI (2 * Complex.I * (x : ℂ) * eI x) x :=
    fun x _ => hasDerivAt_eI x
  have hu' : IntervalIntegrable (fun x : ℝ => (3 : ℂ) / (4 * (x : ℂ) ^ 4)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (ofReal_ne_zero.mpr (hne x hx)))
  have hv' : IntervalIntegrable (fun x : ℝ => 2 * Complex.I * (x : ℂ) * eI x) volume a b :=
    Continuous.intervalIntegrable (by unfold eI; fun_prop) a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ x in a..b, (-4 * (x : ℂ) ^ 3)⁻¹ * (2 * Complex.I * (x : ℂ) * eI x) =
      ∫ x in a..b, eI x / (2 * Complex.I * (x : ℂ) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hne x hx)
    have h4 : (-4 * (x : ℂ) ^ 3) = (2 * Complex.I * (x : ℂ)) * (2 * Complex.I * (x : ℂ) ^ 2) := by
      linear_combination -4 * (x : ℂ) ^ 3 * Complex.I_sq
    have hne1 : 2 * Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hx0
    have hne2 : 2 * Complex.I * (x : ℂ) ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 hx0)
    rw [h4, mul_inv, mul_comm (2 * Complex.I * (x : ℂ))⁻¹, mul_assoc, ← mul_assoc (2 * Complex.I * (x : ℂ))⁻¹, inv_mul_cancel₀ hne1, one_mul, div_eq_mul_inv, mul_comm]
  have hrhs : ∫ x in a..b, ((3 : ℂ) / (4 * (x : ℂ) ^ 4)) * eI x =
      -∫ x in a..b, (-3 : ℂ) * eI x / (4 * (x : ℂ) ^ 4) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_; ring
  rw [hlhs, hrhs] at hibp
  rw [hibp]; simp only [div_eq_mul_inv]; ring

lemma integrableOn_eI_div_sq {b : ℝ} (hb : b < 0) :
    IntegrableOn (fun u : ℝ => eI u / (2 * Complex.I * (u : ℂ) ^ 2)) (Iic b) := by
  have hb' : 0 < -b := by linarith
  have hmaj : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * (|u| ^ 2)⁻¹) (Iic b) := by
    have h1 := (integrableOn_inv_abs_pow_Iic hb' (k := 2) (by norm_num)).const_mul (1 / 2 : ℝ)
    rwa [neg_neg] at h1
  refine hmaj.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic) ?_
  · refine continuous_eI.continuousOn.div (by fun_prop) fun u hu => ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (pow_ne_zero 2 (ofReal_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt hu hb))))
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [norm_div, norm_eI, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [div_eq_mul_inv, one_mul, mul_inv, one_div]

lemma integrableOn_eI_div_pow4 {b : ℝ} (hb : b < 0) :
    IntegrableOn (fun u : ℝ => (-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4)) (Iic b) := by
  have hb' : 0 < -b := by linarith
  have hmaj : IntegrableOn (fun u : ℝ => (3 / 4 : ℝ) * (|u| ^ 4)⁻¹) (Iic b) := by
    have h1 := (integrableOn_inv_abs_pow_Iic hb' (k := 4) (by norm_num)).const_mul (3 / 4 : ℝ)
    rwa [neg_neg] at h1
  refine hmaj.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic) ?_
  · refine (continuousOn_const.mul continuous_eI.continuousOn).div (by fun_prop) fun u hu => ?_
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 4 (ofReal_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt hu hb))))
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_eI, mul_one, norm_mul,
      Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    ring_nf; rfl

noncomputable def F (t : ℝ) : ℂ :=
  Filter.limUnder Filter.atBot (fun a : ℝ => ∫ u in a..t, eI u)

lemma tendsto_eI_integral_neg {b : ℝ} (hb : b < 0) :
    Tendsto (fun a : ℝ => ∫ u in a..b, eI u) atBot
      (nhds (eI b / (2 * Complex.I * (b : ℂ)) +
        ∫ u in Iic b, eI u / (2 * Complex.I * (u : ℂ) ^ 2))) := by
  have h1 : Tendsto (fun a : ℝ => eI a / (2 * Complex.I * (a : ℂ))) atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun a : ℝ => ‖eI a / (2 * Complex.I * (a : ℂ))‖) =ᶠ[atBot]
        fun a : ℝ => (2 * (-a))⁻¹ := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
      rw [norm_div, norm_eI, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha, one_div]
    rw [tendsto_congr' heq]
    have hneg : Tendsto (fun a : ℝ => 2 * (-a)) atBot atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_neg_atBot_atTop
    exact tendsto_inv_atTop_zero.comp hneg
  have h2 := MeasureTheory.intervalIntegral_tendsto_integral_Iic b (integrableOn_eI_div_sq hb) tendsto_id
  have hcomb : Tendsto (fun a : ℝ =>
      eI b / (2 * Complex.I * (b : ℂ)) - eI a / (2 * Complex.I * (a : ℂ)) +
        ∫ u in a..b, eI u / (2 * Complex.I * (u : ℂ) ^ 2)) atBot
      (nhds (eI b / (2 * Complex.I * (b : ℂ)) - 0 +
        ∫ u in Iic b, eI u / (2 * Complex.I * (u : ℂ) ^ 2))) :=
    (tendsto_const_nhds.sub h1).add h2
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_le_atBot b] with a ha
  exact (eI_ibp1 ha hb).symm

lemma tendsto_integral_eI (t : ℝ) :
    Tendsto (fun a : ℝ => ∫ u in a..t, eI u) atBot (nhds (F t)) := by
  have hL1 := tendsto_eI_integral_neg (b := (-1 : ℝ)) (by norm_num)
  set L : ℂ := (eI (-1) / (2 * Complex.I * ((-1 : ℝ) : ℂ)) +
      ∫ u in Iic (-1 : ℝ), eI u / (2 * Complex.I * (u : ℂ) ^ 2)) + ∫ u in (-1 : ℝ)..t, eI u
  have hL : Tendsto (fun a : ℝ => ∫ u in a..t, eI u) atBot (nhds L) := by
    have hadd := hL1.add (tendsto_const_nhds (x := ∫ u in (-1 : ℝ)..t, eI u))
    refine hadd.congr fun a => ?_
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_eI.intervalIntegrable a (-1)) (continuous_eI.intervalIntegrable (-1) t)
  have hFL : F t = L := hL.limUnder_eq
  rwa [hFL]

lemma F_eq_add_integral (a b : ℝ) : F b = F a + ∫ u in a..b, eI u := by
  have h1 := tendsto_integral_eI b
  have h2 := (tendsto_integral_eI a).add (tendsto_const_nhds (x := ∫ u in a..b, eI u))
  have h3 : Tendsto (fun x : ℝ => ∫ u in x..b, eI u) atBot (nhds (F a + ∫ u in a..b, eI u)) :=
    h2.congr fun x => intervalIntegral.integral_add_adjacent_intervals
      (continuous_eI.intervalIntegrable x a) (continuous_eI.intervalIntegrable a b)
  exact tendsto_nhds_unique h1 h3

lemma F_neg_eq {b : ℝ} (hb : b < 0) :
    F b = eI b / (2 * Complex.I * (b : ℂ)) +
      ∫ u in Iic b, eI u / (2 * Complex.I * (u : ℂ) ^ 2) :=
  tendsto_nhds_unique (tendsto_integral_eI b) (tendsto_eI_integral_neg hb)

lemma F_asymp2 {b : ℝ} (hb : b < 0) :
    ‖F b - eI b / (2 * Complex.I * (b : ℂ))‖ ≤ 1 / (2 * |b| ^ 3) := by
  rw [F_neg_eq hb, add_sub_cancel_left]
  have h1 : Tendsto (fun a : ℝ => eI a / (-4 * (a : ℂ) ^ 3)) atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun a : ℝ => ‖eI a / (-4 * (a : ℂ) ^ 3)‖) =ᶠ[atBot]
        fun a : ℝ => (4 * (-a) ^ 3)⁻¹ := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
      rw [norm_div, norm_eI, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha, one_div]
    rw [tendsto_congr' heq]
    have hpow : Tendsto (fun x : ℝ => x ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact tendsto_inv_atTop_zero.comp
      (Tendsto.const_mul_atTop (by norm_num) (hpow.comp tendsto_neg_atBot_atTop))
  have h2 := MeasureTheory.intervalIntegral_tendsto_integral_Iic b (integrableOn_eI_div_pow4 hb) tendsto_id
  have h3 := MeasureTheory.intervalIntegral_tendsto_integral_Iic b (integrableOn_eI_div_sq hb) tendsto_id
  have h4 : Tendsto (fun a : ℝ => ∫ u in a..b, eI u / (2 * Complex.I * (u : ℂ) ^ 2)) atBot
      (nhds (eI b / (-4 * (b : ℂ) ^ 3) + ∫ u in Iic b, (-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4))) := by
    have hc := ((tendsto_const_nhds (x := eI b / (-4 * (b : ℂ) ^ 3))).sub h1).add h2
    rw [sub_zero] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_le_atBot b] with a ha
    exact (eI_ibp2 ha hb).symm
  rw [tendsto_nhds_unique h3 h4]
  have hnb : 0 < -b := by linarith
  have habs : |b| = -b := abs_of_neg hb
  have ht1 : ‖eI b / (-4 * (b : ℂ) ^ 3)‖ = 1 / (4 * |b| ^ 3) := by
    rw [norm_div, norm_eI, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
  have ht2 : ‖∫ u in Iic b, (-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4)‖ ≤ 1 / (4 * |b| ^ 3) := by
    calc ‖∫ u in Iic b, (-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4)‖
        ≤ ∫ u in Iic b, ‖(-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ u in Iic b, (3 / 4 : ℝ) * (|u| ^ 4)⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
          rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_eI, mul_one,
            norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          ring
      _ = (3 / 4 : ℝ) * ∫ u in Iic (-(-b)), (|u| ^ 4)⁻¹ := by
          rw [neg_neg, integral_const_mul]
      _ = (3 / 4 : ℝ) * (1 / (3 * (-b) ^ 3)) := by
          rw [integral_inv_abs_pow_Iic hnb (k := 4) (by norm_num)]; norm_num
      _ = 1 / (4 * |b| ^ 3) := by rw [habs]; ring
  calc ‖eI b / (-4 * (b : ℂ) ^ 3) + ∫ u in Iic b, (-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4)‖
      ≤ ‖eI b / (-4 * (b : ℂ) ^ 3)‖ + ‖∫ u in Iic b, (-3 : ℂ) * eI u / (4 * (u : ℂ) ^ 4)‖ :=
        norm_add_le _ _
    _ ≤ 1 / (4 * |b| ^ 3) + 1 / (4 * |b| ^ 3) := by linarith
    _ = 1 / (2 * |b| ^ 3) := by ring

lemma norm_F_le_neg {b : ℝ} (hb : b < 0) :
    ‖F b‖ ≤ 1 / (2 * |b|) + 1 / (2 * |b| ^ 3) := by
  have h1 := F_asymp2 hb
  have h2 : ‖eI b / (2 * Complex.I * (b : ℂ))‖ = 1 / (2 * |b|) := by
    rw [norm_div, norm_eI, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  calc ‖F b‖ = ‖(F b - eI b / (2 * Complex.I * (b : ℂ))) + eI b / (2 * Complex.I * (b : ℂ))‖ := by ring_nf
    _ ≤ ‖F b - eI b / (2 * Complex.I * (b : ℂ))‖ + ‖eI b / (2 * Complex.I * (b : ℂ))‖ := norm_add_le _ _
    _ ≤ 1 / (2 * |b| ^ 3) + 1 / (2 * |b|) := by linarith
    _ = 1 / (2 * |b|) + 1 / (2 * |b| ^ 3) := by ring

lemma norm_F_le_inv {b : ℝ} (hb : b ≤ -1) : ‖F b‖ ≤ 1 / |b| := by
  have h1 := norm_F_le_neg (by linarith : b < 0)
  have hab : 1 ≤ |b| := by rw [abs_of_neg (by linarith)]; linarith
  have hpow : |b| ≤ |b| ^ 3 := by nlinarith [sq_nonneg |b|]
  have hle : 1 / (2 * |b| ^ 3) ≤ 1 / (2 * |b|) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have heq : 1 / (2 * |b|) + 1 / (2 * |b|) = 1 / |b| := by ring
  linarith

lemma norm_F_le_five_eighths {b : ℝ} (hb : b ≤ -2) : ‖F b‖ ≤ 5 / (8 * |b|) := by
  have h1 := norm_F_le_neg (by linarith : b < 0)
  have hab : 2 ≤ |b| := by rw [abs_of_neg (by linarith)]; linarith
  have hpow : 4 * |b| ≤ |b| ^ 3 := by nlinarith [sq_nonneg |b|]
  have hle : 1 / (2 * |b| ^ 3) ≤ 1 / (8 * |b|) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have heq : 1 / (2 * |b|) + 1 / (8 * |b|) = 5 / (8 * |b|) := by ring
  linarith

lemma tendsto_F_atBot : Tendsto F atBot (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop)
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with b hb
  have := norm_F_le_inv hb
  rwa [abs_of_neg (by linarith), one_div] at this

lemma hasDerivAt_F (t : ℝ) : HasDerivAt F (eI t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (continuous_eI.intervalIntegrable 0 t)
    (continuous_eI.stronglyMeasurableAtFilter volume (nhds t))
    continuous_eI.continuousAt
  have h2 := h.const_add (F 0)
  have heq : (fun x => F 0 + ∫ u in (0 : ℝ)..x, eI u) = F := by
    ext x; exact (F_eq_add_integral 0 x).symm
  rwa [heq] at h2

lemma continuous_F : Continuous F := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_F t).continuousAt


lemma F_symm (t : ℝ) : F t + F (-t) = 2 * F 0 := by
  rw [F_eq_add_integral 0 t, F_eq_add_integral 0 (-t)]
  have hneg : ∫ u in (0 : ℝ)..(-t), eI u = -(∫ u in (0 : ℝ)..t, eI u) := by
    have h1 := intervalIntegral.integral_comp_neg eI (a := (0 : ℝ)) (b := t)
    simp only [eI_neg, neg_zero] at h1
    rw [intervalIntegral.integral_symm (-t) 0, ← h1]
  rw [hneg]; ring

lemma hasDerivAt_F_neg (t : ℝ) : HasDerivAt (fun x => F (-x)) (-eI (-t)) t := by
  have h : HasDerivAt (fun x => 2 * F 0 - F x) (-eI t) t :=
    ((hasDerivAt_const t (2 * F 0)).sub (hasDerivAt_F t)).congr_deriv (by ring)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv (by rw [eI_neg])
  linear_combination F_symm x

lemma tendsto_F_atTop : Tendsto F atTop (nhds (2 * F 0)) := by
  have h := (tendsto_const_nhds (x := 2 * F 0)).sub (tendsto_F_atBot.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  change 2 * F 0 - F (-t) = F t
  linear_combination -(F_symm t)

lemma F_zero_eq : F 0 = ((Real.sqrt (Real.pi / 8) : ℝ) : ℂ) * (1 + Complex.I) := by
  set F0fun : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, eI u
  have hF0_eq : ∀ t, F0fun t = F t - F 0 := fun t => by
    simp only [F0fun]; linear_combination -(F_eq_add_integral 0 t)
  have hF0_cont : Continuous F0fun :=
    (continuous_F.sub continuous_const).congr fun t => (hF0_eq t).symm
  have hF0_tend : Tendsto F0fun atTop (nhds (F 0)) := by
    have h := tendsto_F_atTop.sub_const (F 0)
    have : 2 * F 0 - F 0 = F 0 := by ring
    rw [this] at h
    exact h.congr fun t => (hF0_eq t).symm
  have hF0_deriv : ∀ t, HasDerivAt F0fun (eI t) t := fun t =>
    ((hasDerivAt_F t).sub_const (F 0)).congr_of_eventuallyEq (Eventually.of_forall fun x => hF0_eq x)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ‖F0fun t‖ ≤ B := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hF0_tend 1 zero_lt_one
    set M0 := max M 0
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF0_cont.continuousOn (s := Icc (0 : ℝ) M0))
    refine ⟨max 0 (max C (‖F 0‖ + 1)), le_max_left _ _, fun t ht => ?_⟩
    by_cases htm : t ≤ M0
    · exact (hC t ⟨ht, htm⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 := hM t (le_trans (le_max_left M 0) (le_of_not_ge htm))
      rw [dist_eq_norm] at h1
      have h2 : ‖F0fun t‖ ≤ ‖F 0‖ + 1 := by
        calc ‖F0fun t‖ = ‖(F0fun t - F 0) + F 0‖ := by ring_nf
          _ ≤ ‖F0fun t - F 0‖ + ‖F 0‖ := norm_add_le _ _
          _ ≤ 1 + ‖F 0‖ := by linarith
          _ = ‖F 0‖ + 1 := by ring
      exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hkern_int_of : ∀ {ε : ℝ}, 0 < ε → IntegrableOn (fun t : ℝ => 2 * ε * t * Real.exp (-ε * t ^ 2)) (Ioi 0) := by
    intro ε hε
    have hmaj1 : IntegrableOn (fun t : ℝ => 2 * ε * Real.exp (-ε * t ^ 2) + 4 * Real.exp (-(ε / 2) * t ^ 2)) (Ioi 0) :=
      (((integrable_exp_neg_mul_sq hε).const_mul (2 * ε)).add
        ((integrable_exp_neg_mul_sq (by linarith : 0 < ε / 2)).const_mul 4)).integrableOn
    refine hmaj1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht.out
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle1 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have hexp : ε / 2 * t ^ 2 ≤ Real.exp (ε / 2 * t ^ 2) := le_trans (by linarith) (Real.add_one_le_exp _)
    have hsplit : Real.exp (ε / 2 * t ^ 2) * Real.exp (-ε * t ^ 2) = Real.exp (-(ε / 2) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos (-ε * t ^ 2)))
    rw [hsplit] at h1
    have h2 : 2 * ε * t * Real.exp (-ε * t ^ 2) ≤ 2 * ε * (1 + t ^ 2) * Real.exp (-ε * t ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (by positivity)) (le_of_lt (Real.exp_pos _))
    linarith [h1, h2]
  have hkern_deriv : ∀ {ε : ℝ} (t : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-ε * x ^ 2)) (2 * ε * t * Real.exp (-ε * t ^ 2)) t := by
    intro ε t
    have h0 : HasDerivAt (fun x : ℝ => -ε * x ^ 2) (-2 * ε * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (-ε)).congr_deriv (by ring)
    exact h0.exp.neg.congr_deriv (by ring)
  have hgauss : ∀ ε : ℝ, 0 < ε →
      ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) ^ (1 / 2 : ℂ) / 2 =
        ∫ t in Ioi (0 : ℝ), ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F0fun t := by
    intro ε hε
    have hb : (0 : ℝ) < ((ε : ℂ) - Complex.I).re := by simp [hε]
    have hg := integral_gaussian_complex hb
    have hfun : (fun x : ℝ => Complex.exp (-((ε : ℂ) - Complex.I) * (x : ℂ) ^ 2)) =
        fun x : ℝ => ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * eI x := by
      ext x; rw [Complex.ofReal_exp, eI, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun] at hg
    have hint_all : Integrable (fun x : ℝ => ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * eI x) := by
      refine (integrable_exp_neg_mul_sq hε).mono' (Continuous.aestronglyMeasurable (by unfold eI; fun_prop)) ?_
      filter_upwards with x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eI, mul_one]
    have heven : ∫ x : ℝ, ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * eI x =
        2 * ∫ x in Ioi (0 : ℝ), ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * eI x := by
      have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_all
      rw [Set.compl_Ioi] at hsplit
      have hneg : ∫ x in Iic (0 : ℝ), ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * eI x =
          ∫ x in Ioi (0 : ℝ), ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * eI x := by
        have := integral_Iic_comp_neg (fun x : ℝ => ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ) * eI x) 0 hint_all.integrableOn
        simpa [eI_neg] using this
      rw [← hsplit, hneg]; ring
    have hhalf : ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) ^ (1 / 2 : ℂ) / 2 =
        ∫ t in Ioi (0 : ℝ), ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * eI t := by
      rw [← hg, heven]; ring
    rw [hhalf]
    have hint_rhs : IntegrableOn (fun t : ℝ => ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F0fun t) (Ioi 0) := by
      refine ((hkern_int_of hε).mul_const B).mono'
        (((Complex.continuous_ofReal.comp (by fun_prop)).mul hF0_cont).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ 2 * ε * t * Real.exp (-ε * t ^ 2) := by have := le_of_lt ht.out; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hB.2 t (le_of_lt ht.out)) hnn
    have ht1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_all.integrableOn tendsto_id
    have ht2 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_rhs tendsto_id
    have hbdry : Tendsto (fun R : ℝ => ((Real.exp (-ε * R ^ 2) : ℝ) : ℂ) * F0fun R) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp : Tendsto (fun R : ℝ => Real.exp (-ε * R ^ 2) * B) atTop (nhds 0) := by
        have hsq : Tendsto (fun x : ℝ => ε * x ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop hε (tendsto_pow_atTop (by norm_num))
        simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).mul_const B
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hB.2 R hR) (le_of_lt (Real.exp_pos _))
    have ht3 := hbdry.add ht2
    rw [zero_add] at ht3
    have hibp_eq : ∀ R : ℝ, 0 ≤ R →
        ∫ t in (0 : ℝ)..R, ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * eI t =
          ((Real.exp (-ε * R ^ 2) : ℝ) : ℂ) * F0fun R +
            ∫ t in (0 : ℝ)..R, ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F0fun t := by
      intro R hR
      have hu : ∀ t ∈ uIcc (0 : ℝ) R,
          HasDerivAt (fun x : ℝ => ((Real.exp (-ε * x ^ 2) : ℝ) : ℂ))
            (((-2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ)) t := by
        intro t _
        have h0 : HasDerivAt (fun x : ℝ => -ε * x ^ 2) (-2 * ε * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (-ε)).congr_deriv (by ring)
        exact (h0.exp.congr_deriv (by ring)).ofReal_comp
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun t _ => hF0_deriv t)
        (Continuous.intervalIntegrable (by fun_prop) 0 R) (continuous_eI.intervalIntegrable 0 R)
      have h0 : F0fun 0 = 0 := by simp [F0fun]
      rw [h0, mul_zero, sub_zero] at hibp
      have hneg : ∫ t in (0 : ℝ)..R, (((-2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ)) * F0fun t =
          -(∫ t in (0 : ℝ)..R, ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F0fun t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ => ?_; push_cast; ring
      rw [hibp, hneg]; ring
    exact tendsto_nhds_unique ht1 (ht3.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact (hibp_eq R hR).symm))
  have hlim_rhs : Tendsto (fun ε : ℝ =>
      ∫ t in Ioi (0 : ℝ), ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F0fun t)
      (nhdsWithin 0 (Ioi 0)) (nhds (F 0)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hF0_tend (δ / 2) (by linarith)
    set M0 := max M 0
    have hM0 : 0 ≤ M0 := le_max_right _ _
    have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        (1 - Real.exp (-ε * M0 ^ 2)) * (B + ‖F 0‖) < δ / 2 := by
      have hc : Tendsto (fun ε : ℝ => (1 - Real.exp (-ε * M0 ^ 2)) * (B + ‖F 0‖))
          (nhdsWithin 0 (Ioi 0)) (nhds ((1 - Real.exp (-0 * M0 ^ 2)) * (B + ‖F 0‖))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, zero_mul] at hc
      exact hc.eventually (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsm
    have hε0 : 0 < ε := hε.out
    rw [dist_eq_norm]
    have hkern_int : IntegrableOn (fun t : ℝ => 2 * ε * t * Real.exp (-ε * t ^ 2)) (Ioi 0) :=
      hkern_int_of hε0
    have hkern_one : ∫ t in Ioi (0 : ℝ), 2 * ε * t * Real.exp (-ε * t ^ 2) = 1 := by
      have ht : Tendsto (fun x : ℝ => -Real.exp (-ε * x ^ 2)) atTop (nhds 0) := by
        have hsq : Tendsto (fun x : ℝ => ε * x ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop hε0 (tendsto_pow_atTop (by norm_num))
        simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).neg
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hkern_deriv t) hkern_int ht
    have hint1 : IntegrableOn (fun t : ℝ => ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F0fun t) (Ioi 0) := by
      refine (hkern_int.mul_const B).mono'
        (((Complex.continuous_ofReal.comp (by fun_prop)).mul hF0_cont).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ 2 * ε * t * Real.exp (-ε * t ^ 2) := by have := le_of_lt ht.out; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hB.2 t (le_of_lt ht.out)) hnn
    have hint2 : IntegrableOn (fun t : ℝ => ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F 0) (Ioi 0) :=
      (hkern_int.ofReal).mul_const (F 0)
    have hF0_int : ∫ t in Ioi (0 : ℝ), ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F 0 = F 0 := by
      rw [integral_mul_const]
      have hof : ∫ t in Ioi (0 : ℝ), ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) =
          ((∫ t in Ioi (0 : ℝ), 2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hkern_int
      rw [hof, hkern_one, Complex.ofReal_one, one_mul]
    rw [← hF0_int, ← integral_sub hint1 hint2]
    have hrew : (fun t : ℝ => ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F0fun t -
        ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * F 0) =
        fun t => ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * (F0fun t - F 0) := by ext t; ring
    rw [hrew]
    let maj : ℝ → ℝ := fun t => (2 * ε * t * Real.exp (-ε * t ^ 2)) *
      (if t ≤ M0 then (B + ‖F 0‖) else δ / 2)
    have hmaj_int : IntegrableOn maj (Ioi 0) := by
      have h1 : IntegrableOn (fun t => (2 * ε * t * Real.exp (-ε * t ^ 2)) * (B + ‖F 0‖)) (Ioi 0) :=
        hkern_int.mul_const _
      refine (h1.add (hkern_int.mul_const (δ / 2))).mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
          (AEMeasurable.aestronglyMeasurable (Measurable.aemeasurable
            (measurable_const.ite measurableSet_Iic measurable_const)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hnn : 0 ≤ 2 * ε * t * Real.exp (-ε * t ^ 2) := by have := le_of_lt ht.out; positivity
        have hBnn : 0 ≤ B + ‖F 0‖ := add_nonneg hB.1 (norm_nonneg _)
        simp only [maj, Pi.add_apply, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg (mul_nonneg hnn hBnn)]; linarith [mul_nonneg hnn (by linarith : 0 ≤ δ / 2)]
        · rw [abs_of_nonneg (mul_nonneg hnn (by linarith))]; linarith [mul_nonneg hnn hBnn]
    have hdiff_int : IntegrableOn (fun t : ℝ => ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * (F0fun t - F 0)) (Ioi 0) :=
      (hint1.sub hint2).congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hnorm_le : ‖∫ t in Ioi (0 : ℝ), ((2 * ε * t * Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * (F0fun t - F 0)‖ ≤
        ∫ t in Ioi (0 : ℝ), maj t := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hdiff_int.norm hmaj_int measurableSet_Ioi fun t ht => ?_
      have hnn : 0 ≤ 2 * ε * t * Real.exp (-ε * t ^ 2) := by have := le_of_lt ht.out; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      simp only [maj]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      split_ifs with htm
      · exact (norm_sub_le _ _).trans (add_le_add (hB.2 t (le_of_lt ht.out)) le_rfl)
      · have hgt : M ≤ t := le_trans (le_max_left M 0) (le_of_lt (lt_of_not_ge htm))
        exact le_of_lt (by simpa [dist_eq_norm] using hM t hgt)
    have hsplit_maj : ∫ t in Ioi (0 : ℝ), maj t =
        (∫ t in Ioc (0 : ℝ) M0, (2 * ε * t * Real.exp (-ε * t ^ 2)) * (B + ‖F 0‖)) +
          ∫ t in Ioi M0, (2 * ε * t * Real.exp (-ε * t ^ 2)) * (δ / 2) := by
      have hunion : Ioi (0 : ℝ) = Ioc 0 M0 ∪ Ioi M0 := (Set.Ioc_union_Ioi_eq_Ioi hM0).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hmaj_int.mono_set Set.Ioc_subset_Ioi_self) (hmaj_int.mono_set (Set.Ioi_subset_Ioi hM0))]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_; simp [maj, ht.2]
      · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_; simp [maj, not_le.mpr ht.out]
    have hpart1 : ∫ t in Ioc (0 : ℝ) M0, (2 * ε * t * Real.exp (-ε * t ^ 2)) * (B + ‖F 0‖) =
        (1 - Real.exp (-ε * M0 ^ 2)) * (B + ‖F 0‖) := by
      rw [integral_mul_const, ← intervalIntegral.integral_of_le hM0]
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => -Real.exp (-ε * x ^ 2)) (f' := fun x : ℝ => 2 * ε * x * Real.exp (-ε * x ^ 2))
        (a := 0) (b := M0) (fun x _ => hkern_deriv x)
        (Continuous.intervalIntegrable (by fun_prop) 0 M0)
      rw [hft]; simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero]; ring
    have hpart2 : ∫ t in Ioi M0, (2 * ε * t * Real.exp (-ε * t ^ 2)) * (δ / 2) ≤ δ / 2 := by
      rw [integral_mul_const]
      have ht : Tendsto (fun x : ℝ => -Real.exp (-ε * x ^ 2)) atTop (nhds 0) := by
        have hsq : Tendsto (fun x : ℝ => ε * x ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop hε0 (tendsto_pow_atTop (by norm_num))
        simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).neg
      have hev := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hkern_deriv t)
        (hkern_int.mono_set (Set.Ioi_subset_Ioi hM0)) ht
      rw [hev, zero_sub, neg_neg]
      have hexp1 : Real.exp (-ε * M0 ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg M0])
      nlinarith
    linarith
  have harg : Tendsto (fun ε : ℝ => (Real.pi : ℂ) / ((ε : ℂ) - Complex.I))
      (nhdsWithin 0 (Ioi 0)) (nhds ((Real.pi : ℂ) * Complex.I)) := by
    have h1 : Tendsto (fun ε : ℝ => (Real.pi : ℂ) / ((ε : ℂ) - Complex.I))
        (nhds 0) (nhds ((Real.pi : ℂ) / ((0 : ℂ) - Complex.I))) := by
      refine tendsto_const_nhds.div ?_ (by simp)
      exact Complex.continuous_ofReal.continuousAt.tendsto.sub tendsto_const_nhds
    have hdiv : (Real.pi : ℂ) / ((0 : ℂ) - Complex.I) = (Real.pi : ℂ) * Complex.I := by
      rw [zero_sub, div_neg, div_I, neg_neg]
    rw [hdiv] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hcongr : Tendsto (fun ε : ℝ => ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) ^ (1 / 2 : ℂ) / 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (F 0)) :=
    hlim_rhs.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hgauss ε hε.out).symm)
  have hF0sq : F 0 ^ 2 = (Real.pi : ℂ) * Complex.I / 4 := by
    have hsq1 : Tendsto (fun ε : ℝ => (((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) ^ (1 / 2 : ℂ) / 2) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (F 0 ^ 2)) := hcongr.pow 2
    have hsq2 : Tendsto (fun ε : ℝ => ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) / 4)
        (nhdsWithin 0 (Ioi 0)) (nhds ((Real.pi : ℂ) * Complex.I / 4)) := harg.div_const 4
    have hsq1' : Tendsto (fun ε : ℝ => ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) / 4)
        (nhdsWithin 0 (Ioi 0)) (nhds (F 0 ^ 2)) := by
      refine hsq1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hden : (ε : ℂ) - Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this
      have hz : (Real.pi : ℂ) / ((ε : ℂ) - Complex.I) ≠ 0 :=
        div_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne') hden
      rw [div_pow, sq, ← Complex.cpow_add _ _ hz]
      have hhalf : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
      rw [hhalf, Complex.cpow_one]; norm_num
    exact tendsto_nhds_unique hsq1' hsq2
  have hF0_re_nn : 0 ≤ (F 0).re := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hcongr
    refine ge_of_tendsto hre ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [Function.comp_apply]
    have hden : (ε : ℂ) - Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    have hz : (Real.pi : ℂ) / ((ε : ℂ) - Complex.I) ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne') hden
    rw [Complex.cpow_def_of_ne_zero hz]
    have hmul : Complex.log ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) * (1 / 2 : ℂ) =
        ((Complex.log ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I))).re / 2 : ℝ) +
          ((Complex.arg ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.mul_re]; ring
      · simp [Complex.mul_im, Complex.log_im]; ring
    have hexp_re : (Complex.exp (Complex.log ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) * (1 / 2 : ℂ)) / 2).re =
        Real.exp ((Complex.log ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I))).re / 2) *
          Real.cos (Complex.arg ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) / 2) / 2 := by
      have hdiv2 : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by
        have h := Complex.div_ofReal_re z 2; simp at h ⊢
      rw [hdiv2, hmul, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hexp_re]
    have harg_b : Complex.arg ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · linarith [Complex.neg_pi_lt_arg ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I))]
      · linarith [Complex.arg_le_pi ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I))]
    have hcos_nn : 0 ≤ Real.cos (Complex.arg ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I)) / 2) :=
      Real.cos_nonneg_of_mem_Icc harg_b
    positivity
  have hre_sq : (F 0).re ^ 2 - (F 0).im ^ 2 = 0 := by
    have h0 := congrArg Complex.re hF0sq
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re] at h0
    simp [sq, Complex.mul_re] at h0; linarith
  have him_sq : 2 * (F 0).re * (F 0).im = Real.pi / 4 := by
    have h0 := congrArg Complex.im hF0sq
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im] at h0
    simp [sq, Complex.mul_im] at h0; linarith
  have hre_eq_im : (F 0).re = (F 0).im := by
    have hprod : ((F 0).re - (F 0).im) * ((F 0).re + (F 0).im) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exfalso; have : 2 * (F 0).re * (-(F 0).re) = Real.pi / 4 := by nlinarith
      nlinarith [Real.pi_pos, sq_nonneg (F 0).re]
  have hsq_val : (F 0).re ^ 2 = Real.pi / 8 := by rw [← hre_eq_im] at him_sq; linarith
  have hre_val : (F 0).re = Real.sqrt (Real.pi / 8) := by
    rw [← hsq_val, Real.sqrt_sq hF0_re_nn]
  apply Complex.ext
  · simp [hre_val]
  · simp [← hre_eq_im, hre_val]

/-! ### Part 3: R(t) = ||F(t)||^2 / 2, Rp(t) = R'(t), and positivity of Rp(-t) for t >= 0 -/

noncomputable def R (t : ℝ) : ℝ := ((F t).re ^ 2 + (F t).im ^ 2) / 2

noncomputable def Rp (t : ℝ) : ℝ := (eI t * starRingEnd ℂ (F t)).re

lemma R_eq_norm_sq (t : ℝ) : R t = ‖F t‖ ^ 2 / 2 := by
  simp only [R, Complex.sq_norm, Complex.normSq_apply]; ring

lemma R_nonneg (t : ℝ) : 0 ≤ R t := by
  rw [R_eq_norm_sq]; positivity

lemma tendsto_R_atBot : Tendsto R atBot (nhds 0) := by
  have h0 : Tendsto (fun a => ‖F a‖ ^ 2 / 2) atBot (nhds 0) := by
    simpa using (tendsto_F_atBot.norm.pow 2).div_const 2
  exact h0.congr fun a => (R_eq_norm_sq a).symm

lemma hasDerivAt_R (t : ℝ) : HasDerivAt R (Rp t) t := by
  have hre : HasDerivAt (fun x => (F x).re) (eI t).re t := hasDerivAt_re (hasDerivAt_F t)
  have him : HasDerivAt (fun x => (F x).im) (eI t).im t := hasDerivAt_im (hasDerivAt_F t)
  have h : HasDerivAt R (((2 * (F t).re ^ (2 - 1) * (eI t).re) + (2 * (F t).im ^ (2 - 1) * (eI t).im)) / 2) t :=
    (((hre.pow 2).add (him.pow 2)).div_const 2)
  refine h.congr_deriv ?_
  simp only [Rp, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma continuous_R : Continuous R := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_R t).continuousAt

lemma continuous_Rp : Continuous Rp := by
  unfold Rp
  exact Complex.continuous_re.comp (continuous_eI.mul (Complex.continuous_conj.comp continuous_F))

lemma R_zero : R 0 = Real.pi / 8 := by
  rw [R_eq_norm_sq, F_zero_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1I : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  rw [mul_pow, Real.sq_sqrt (by positivity), h1I]; ring

lemma norm_F_zero : ‖F 0‖ = Real.sqrt (Real.pi / 4) := by
  have h := R_zero
  rw [R_eq_norm_sq] at h
  have hsq : ‖F 0‖ ^ 2 = Real.pi / 4 := by linarith
  rw [← Real.sqrt_sq (norm_nonneg (F 0)), hsq]

lemma Rp_abs_le_neg {u : ℝ} (hu : u < 0) : |Rp u| ≤ 1 / (2 * |u| ^ 3) := by
  have h1 : Rp u = (eI u * starRingEnd ℂ (F u - eI u / (2 * Complex.I * (u : ℂ)))).re := by
    unfold Rp
    have hsplit : F u = (F u - eI u / (2 * Complex.I * (u : ℂ))) + eI u / (2 * Complex.I * (u : ℂ)) := by ring
    conv_lhs => rw [hsplit]
    rw [map_add, mul_add, Complex.add_re]
    suffices h0 : (eI u * starRingEnd ℂ (eI u / (2 * Complex.I * (u : ℂ)))).re = 0 by linarith
    have he : eI u * starRingEnd ℂ (eI u) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, norm_eI]; norm_num
    rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hcalc : eI u * (starRingEnd ℂ (eI u) / (2 * -Complex.I * (u : ℂ))) =
        (eI u * starRingEnd ℂ (eI u)) / (2 * -Complex.I * (u : ℂ)) := by ring
    rw [hcalc, he]
    have hrew : (1 : ℂ) / (2 * -Complex.I * (u : ℂ)) = ((1 / (2 * u) : ℝ) : ℂ) * Complex.I := by
      have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_lt hu)
      push_cast; field_simp [hu0, Complex.I_ne_zero]; linear_combination -Complex.I_sq
    rw [hrew]; simp
  rw [h1]
  calc |(eI u * starRingEnd ℂ (F u - eI u / (2 * Complex.I * (u : ℂ)))).re|
      ≤ ‖eI u * starRingEnd ℂ (F u - eI u / (2 * Complex.I * (u : ℂ)))‖ := Complex.abs_re_le_norm _
    _ = ‖F u - eI u / (2 * Complex.I * (u : ℂ))‖ := by
        rw [norm_mul, norm_eI, one_mul, Complex.norm_conj]
    _ ≤ 1 / (2 * |u| ^ 3) := F_asymp2 hu

lemma Rp_neg_eq_lim {t : ℝ} (_ht : 0 < t) :
    Tendsto (fun B : ℝ => ∫ s in t..B, Real.cos (s ^ 2 - t ^ 2)) atTop (nhds (Rp (-t))) := by
  have h1 := (tendsto_integral_eI (-t)).comp tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun B : ℝ => (eI (-t) * starRingEnd ℂ (∫ u in (-B)..(-t), eI u)).re) atTop (nhds (Rp (-t))) :=
    (Complex.continuous_re.comp (continuous_const.mul Complex.continuous_conj)).continuousAt.tendsto.comp h1
  refine h2.congr fun B => ?_
  have hneg : ∫ u in (-B)..(-t), eI u = ∫ s in t..B, eI s := by
    have := intervalIntegral.integral_comp_neg eI (a := t) (b := B)
    simpa [eI_neg] using this.symm
  rw [hneg]
  have hconj : starRingEnd ℂ (∫ s in t..B, eI s) = ∫ s in t..B, starRingEnd ℂ (eI s) :=
    conj_intervalIntegral (continuous_eI.intervalIntegrable t B)
  rw [hconj, ← intervalIntegral.integral_const_mul]
  have hre : (∫ s in t..B, eI (-t) * starRingEnd ℂ (eI s)).re =
      ∫ s in t..B, (eI (-t) * starRingEnd ℂ (eI s)).re := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm
      (continuous_const.mul (Complex.continuous_conj.comp continuous_eI) |>.intervalIntegrable t B)).symm
  rw [hre]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, eI_neg, re_eI, im_eI, re_eI, im_eI,
    Real.cos_sub]
  ring

lemma Rp_neg_nonneg_of_pos {t : ℝ} (ht : 0 < t) : 0 ≤ Rp (-t) := by
  -- Use subsequence B_k = sqrt(t^2 + 2*k*pi) -> infty
  let B : ℕ → ℝ := fun k => Real.sqrt (t ^ 2 + 2 * (k : ℝ) * Real.pi)
  have hBtend : Tendsto B atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => t ^ 2 + 2 * (k : ℝ) * Real.pi) atTop atTop := by
      refine tendsto_atTop_add_const_left atTop (t ^ 2) ?_
      have h2 : Tendsto (fun k : ℕ => (2 * Real.pi) * (k : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      exact h2.congr fun k => by ring
    exact Real.tendsto_sqrt_atTop.comp h1
  have hlim : Tendsto (fun k : ℕ => ∫ s in t..(B k), Real.cos (s ^ 2 - t ^ 2)) atTop (nhds (Rp (-t))) :=
    (Rp_neg_eq_lim ht).comp hBtend
  refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  -- Substitute s = sqrt(t^2 + v), v in [0, 2*k*pi]
  set U : ℝ := 2 * (k : ℝ) * Real.pi
  have hU : 0 ≤ U := by positivity
  have hsub : ∫ s in t..(B k), Real.cos (s ^ 2 - t ^ 2) =
      ∫ v in (0 : ℝ)..U, Real.cos v / (2 * Real.sqrt (t ^ 2 + v)) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := U)
      (f := fun v => Real.sqrt (t ^ 2 + v))
      (f' := fun v => (2 * Real.sqrt (t ^ 2 + v))⁻¹)
      (g := fun s => Real.cos (s ^ 2 - t ^ 2))
      (fun v hv => by
        rw [uIcc_of_le hU] at hv
        have hp : 0 < t ^ 2 + v := by nlinarith [hv.1]
        exact (((hasDerivAt_id v).const_add (t ^ 2)).sqrt hp.ne').congr_deriv (by simp))
      (ContinuousOn.inv₀ (continuousOn_const.mul (by fun_prop)) fun v hv => by
        rw [uIcc_of_le hU] at hv
        exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hv.1])).ne')
      (by fun_prop)
    simp only [add_zero, Real.sqrt_sq (le_of_lt ht)] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hU] at hv
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (by nlinarith [hv.1]), add_sub_cancel_left]
    ring
  rw [hsub]
  -- Integrate by parts: cos v = (sin v)'
  have hibp : ∫ v in (0 : ℝ)..U, Real.cos v / (2 * Real.sqrt (t ^ 2 + v)) =
      ∫ v in (0 : ℝ)..U, Real.sin v / (4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v)) := by
    have hu : ∀ v ∈ uIcc (0 : ℝ) U,
        HasDerivAt (fun x => (2 * Real.sqrt (t ^ 2 + x))⁻¹)
          (-(4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v))⁻¹) v := by
      intro v hv
      rw [uIcc_of_le hU] at hv
      have hp : 0 < t ^ 2 + v := by nlinarith [hv.1]
      have hsq := ((hasDerivAt_id v).const_add (t ^ 2)).sqrt hp.ne'
      have h2 := (hsq.const_mul 2).inv (by positivity)
      refine h2.congr_deriv ?_
      have hrt : Real.sqrt (t ^ 2 + v) ^ 2 = t ^ 2 + v := Real.sq_sqrt (le_of_lt hp)
      have hrt0 : Real.sqrt (t ^ 2 + v) ≠ 0 := by positivity
      dsimp only [id_eq]; field_simp [hrt0, hp.ne']; rw [hrt]; ring
    have hv : ∀ v ∈ uIcc (0 : ℝ) U, HasDerivAt Real.sin (Real.cos v) v := fun v _ => Real.hasDerivAt_sin v
    have hu' : IntervalIntegrable (fun v => -(4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v))⁻¹) volume 0 U := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun v hv => ?_)
      rw [uIcc_of_le hU] at hv
      have hp : 0 < t ^ 2 + v := by nlinarith [hv.1]
      positivity
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'
      (Real.continuous_cos.intervalIntegrable 0 U)
    have hsinU : Real.sin U = 0 := by
      simp only [U]
      rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k)
    rw [hsinU, Real.sin_zero, mul_zero, mul_zero, sub_zero, zero_sub] at h
    have hlhs : ∫ v in (0 : ℝ)..U, (2 * Real.sqrt (t ^ 2 + v))⁻¹ * Real.cos v =
        ∫ v in (0 : ℝ)..U, Real.cos v / (2 * Real.sqrt (t ^ 2 + v)) :=
      intervalIntegral.integral_congr fun v _ => by ring
    have hrhs : -(∫ v in (0 : ℝ)..U, -(4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v))⁻¹ * Real.sin v) =
        ∫ v in (0 : ℝ)..U, Real.sin v / (4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun v _ => ?_; ring
    rw [← hlhs, h, hrhs]
  rw [hibp]
  -- Split [0, 2*k*pi] into k periods [2*j*pi, 2*(j+1)*pi], each >= 0!
  let w : ℝ → ℝ := fun v => (4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v))⁻¹
  have hw_cont : ContinuousOn (fun v => Real.sin v * w v) (Ici 0) := by
    refine Real.continuous_sin.continuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun v hv => ?_)
    have hp : 0 < t ^ 2 + v := by have hv0 : 0 ≤ v := hv; nlinarith
    positivity
  have hsum : ∫ v in (0 : ℝ)..U, Real.sin v / (4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v)) =
      ∑ j ∈ Finset.range k, ∫ v in (2 * (j : ℝ) * Real.pi)..(2 * ((j + 1 : ℕ) : ℝ) * Real.pi),
        Real.sin v * w v := by
    have hrew : (fun v => Real.sin v / (4 * (t ^ 2 + v) * Real.sqrt (t ^ 2 + v))) =
        fun v => Real.sin v * w v := by ext v; simp [w, div_eq_mul_inv]
    rw [hrew]
    have hsum' := intervalIntegral.sum_integral_adjacent_intervals (n := k)
      (a := fun j : ℕ => 2 * (j : ℝ) * Real.pi) (f := fun v => Real.sin v * w v)
      (fun j _ => (hw_cont.mono (fun v hv => by
        rw [uIcc_of_le (by push_cast; nlinarith [Real.pi_pos])] at hv
        exact le_trans (by positivity) hv.1)).intervalIntegrable (μ := volume))
    simpa [U] using hsum'.symm
  rw [hsum]
  refine Finset.sum_nonneg fun j _ => ?_
  set a0 : ℝ := 2 * (j : ℝ) * Real.pi
  have ha0 : 0 ≤ a0 := by positivity
  have h2 : 2 * ((j + 1 : ℕ) : ℝ) * Real.pi = a0 + 2 * Real.pi := by simp only [a0]; push_cast; ring
  rw [h2]
  have hi1 : IntervalIntegrable (fun v => Real.sin v * w v) volume a0 (a0 + Real.pi) :=
    (hw_cont.mono fun v hv => by rw [uIcc_of_le (by linarith [Real.pi_pos])] at hv; exact le_trans ha0 hv.1).intervalIntegrable
  have hi2 : IntervalIntegrable (fun v => Real.sin v * w v) volume (a0 + Real.pi) (a0 + 2 * Real.pi) :=
    (hw_cont.mono fun v hv => by rw [uIcc_of_le (by linarith [Real.pi_pos])] at hv; exact le_trans ha0 (by linarith [hv.1, Real.pi_pos])).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hshift : ∫ v in (a0 + Real.pi)..(a0 + 2 * Real.pi), Real.sin v * w v =
      ∫ v in a0..(a0 + Real.pi), -(Real.sin v * w (v + Real.pi)) := by
    have := intervalIntegral.integral_comp_add_right (fun v => Real.sin v * w v) Real.pi
      (a := a0) (b := a0 + Real.pi)
    rw [show a0 + Real.pi + Real.pi = a0 + 2 * Real.pi by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [Real.sin_add_pi]; ring
  rw [hshift]
  have hi3 : IntervalIntegrable (fun v => -(Real.sin v * w (v + Real.pi))) volume a0 (a0 + Real.pi) := by
    have hcomp : ContinuousOn (fun v => -(Real.sin v * w (v + Real.pi))) (Icc a0 (a0 + Real.pi)) := by
      refine ContinuousOn.neg (Real.continuous_sin.continuousOn.mul ?_)
      refine ContinuousOn.inv₀ (by fun_prop) fun v hv => ?_
      have hp : 0 < t ^ 2 + (v + Real.pi) := by nlinarith [hv.1, Real.pi_pos]
      positivity
    exact hcomp.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  rw [← intervalIntegral.integral_add hi1 hi3]
  refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun v hv => ?_
  have hsin_nn : 0 ≤ Real.sin v := by
    have hv' : v - a0 ∈ Icc 0 Real.pi := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hper : Real.sin v = Real.sin (v - a0) := by
      have : v = (v - a0) + (j : ℕ) * (2 * Real.pi) := by simp only [a0]; ring
      conv_lhs => rw [this, Real.sin_add_nat_mul_two_pi]
    rw [hper]; exact Real.sin_nonneg_of_mem_Icc hv'
  have hw_dec : w (v + Real.pi) ≤ w v := by
    simp only [w]
    have hv0 : 0 ≤ v := le_trans ha0 hv.1
    have hp1 : 0 < t ^ 2 + v := by nlinarith
    have hp2 : t ^ 2 + v ≤ t ^ 2 + (v + Real.pi) := by linarith [Real.pi_pos]
    refine inv_anti₀ (by positivity) ?_
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt hp2) (Real.sqrt_nonneg _) (by positivity)
  nlinarith

lemma Rp_nonneg_of_nonpos {u : ℝ} (hu : u ≤ 0) : 0 ≤ Rp u := by
  by_cases h0 : u = 0
  · subst h0
    have ht : Tendsto (fun n : ℕ => Rp (-((n + 1 : ℝ)⁻¹))) atTop (nhds (Rp 0)) := by
      have h1 : Tendsto (fun n : ℕ => -((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      exact continuous_Rp.continuousAt.tendsto.comp h1
    exact ge_of_tendsto ht (Eventually.of_forall fun n => Rp_neg_nonneg_of_pos (by positivity))
  · have hpos : 0 < -u := by linarith [lt_of_le_of_ne hu h0]
    simpa [neg_neg] using Rp_neg_nonneg_of_pos hpos

lemma R_mono_nonpos : MonotoneOn R (Iic 0) :=
  monotoneOn_of_deriv_nonneg (convex_Iic 0) continuous_R.continuousOn
    (fun x _ => (hasDerivAt_R x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hasDerivAt_R x).deriv]; exact Rp_nonneg_of_nonpos (Set.mem_Iic.mp (interior_subset hx)))

lemma R_le_R_zero {u : ℝ} (hu : u ≤ 0) : R u ≤ Real.pi / 8 := by
  rw [← R_zero]; exact R_mono_nonpos hu Set.self_mem_Iic hu

lemma norm_F_le_of_nonpos {u : ℝ} (hu : u ≤ 0) : ‖F u‖ ≤ Real.sqrt (Real.pi / 4) := by
  have h := R_le_R_zero hu
  rw [R_eq_norm_sq] at h
  have hsq : ‖F u‖ ^ 2 ≤ Real.pi / 4 := by linarith
  calc ‖F u‖ = Real.sqrt (‖F u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (Real.pi / 4) := Real.sqrt_le_sqrt hsq

lemma norm_F_global_le (t : ℝ) : ‖F t‖ ≤ 27 / 10 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq : Real.sqrt (Real.pi / 4) ≤ 9 / 10 := by
    rw [Real.sqrt_le_iff]; constructor; · norm_num
    · linarith
  by_cases ht : t ≤ 0
  · linarith [norm_F_le_of_nonpos ht]
  · have hnt : -t ≤ 0 := by linarith
    have hsym := F_symm t
    have hFt : F t = 2 * F 0 - F (-t) := by linear_combination hsym
    rw [hFt]
    calc ‖2 * F 0 - F (-t)‖ ≤ ‖2 * F 0‖ + ‖F (-t)‖ := norm_sub_le _ _
      _ = 2 * ‖F 0‖ + ‖F (-t)‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * Real.sqrt (Real.pi / 4) + Real.sqrt (Real.pi / 4) := by
          linarith [norm_F_zero, norm_F_le_of_nonpos hnt]
      _ ≤ 27 / 10 := by linarith

lemma R_global_le (t : ℝ) : R t ≤ 37 / 10 := by
  rw [R_eq_norm_sq]
  have h := norm_F_global_le t
  have hnn : 0 ≤ ‖F t‖ := norm_nonneg _
  nlinarith

lemma Rp_global_le (t : ℝ) : |Rp t| ≤ 27 / 10 := by
  unfold Rp
  calc |(eI t * starRingEnd ℂ (F t)).re| ≤ ‖eI t * starRingEnd ℂ (F t)‖ := Complex.abs_re_le_norm _
    _ = ‖F t‖ := by rw [norm_mul, norm_eI, one_mul, Complex.norm_conj]
    _ ≤ 27 / 10 := norm_F_global_le t

/-! ### Part 4: Divergence of gAlt for n = 2 and n = 3 -> total 2 (gAlt 2) = total 3 (gAlt 3) -/

noncomputable def c0 : ℝ := Classical.epsilon (fun _ : ℝ => False)

lemma limUnder_of_not_tendsto {α : Type*} {l : Filter α} {g : α → ℝ}
    (h : ¬ ∃ L : ℝ, Tendsto g l (nhds L)) : Filter.limUnder l g = c0 := by
  unfold Filter.limUnder Filter.lim c0
  congr 1; ext x; exact iff_false_intro fun hx => h ⟨x, hx⟩

lemma J_of_tendsto {f : ℝ → ℝ} {t L : ℝ}
    (h : Tendsto (fun a : ℝ => ∫ u in a..t, f u) atBot (nhds L)) : J f t = L :=
  h.limUnder_eq

lemma J_const_ae {f : ℝ → ℝ} (h : f =ᵐ[volume] fun _ => c0) (t : ℝ) : J f t = c0 := by
  have hint : ∀ a : ℝ, ∫ u in a..t, f u = (t - a) * c0 := fun a => by
    rw [intervalIntegral.integral_congr_ae (by filter_upwards [h] with u hu _; exact hu)]
    simp [smul_eq_mul]
  by_cases hc : c0 = 0
  · have ht : Tendsto (fun a : ℝ => ∫ u in a..t, f u) atBot (nhds 0) := by
      simp [hint, hc]
    rw [J_of_tendsto ht, hc]
  · refine limUnder_of_not_tendsto fun ⟨L, hL⟩ => ?_
    have hL' : Tendsto (fun a : ℝ => (t - a) * c0) atBot (nhds L) := hL.congr hint
    have hnorm := hL'.norm
    have hdiv : Tendsto (fun a : ℝ => ‖(t - a) * c0‖) atBot atTop := by
      have hta : Tendsto (fun a : ℝ => t - a) atBot atTop :=
        (tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop).congr fun a => by ring
      have hmul : Tendsto (fun a : ℝ => (t - a) * |c0|) atBot atTop :=
        Tendsto.atTop_mul_const (abs_pos.mpr hc) hta
      refine hmul.congr' ?_
      filter_upwards [eventually_le_atBot t] with a ha
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t - a)]
    exact not_tendsto_nhds_of_tendsto_atTop hdiv ‖L‖ hnorm

noncomputable def Q (u : ℝ) : ℝ := Real.cos (u ^ 2) * (F u).im - Real.sin (u ^ 2) * (F u).re

lemma continuous_Q : Continuous Q := by
  unfold Q; exact (Real.continuous_cos.comp (continuous_pow 2) |>.mul (Complex.continuous_im.comp continuous_F)).sub
    (Real.continuous_sin.comp (continuous_pow 2) |>.mul (Complex.continuous_re.comp continuous_F))

lemma Q_ge_of_le_neg_two {u : ℝ} (hu : u ≤ -2) : 1 / (4 * (-u)) ≤ Q u := by
  have hu0 : u < 0 := by linarith
  have hQeq : Q u = -(eI u * starRingEnd ℂ (F u)).im := by
    simp only [Q, Complex.mul_im, Complex.conj_re, Complex.conj_im, re_eI, im_eI]; ring
  have hsplit : F u = (F u - eI u / (2 * Complex.I * (u : ℂ))) + eI u / (2 * Complex.I * (u : ℂ)) := by ring
  have hmain : (eI u * starRingEnd ℂ (eI u / (2 * Complex.I * (u : ℂ)))).im = 1 / (2 * u) := by
    have he : eI u * starRingEnd ℂ (eI u) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, norm_eI]; norm_num
    rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hcalc : eI u * (starRingEnd ℂ (eI u) / (2 * -Complex.I * (u : ℂ))) =
        (eI u * starRingEnd ℂ (eI u)) / (2 * -Complex.I * (u : ℂ)) := by ring
    rw [hcalc, he]
    have hrew : (1 : ℂ) / (2 * -Complex.I * (u : ℂ)) = ((1 / (2 * u) : ℝ) : ℂ) * Complex.I := by
      have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_lt hu0)
      push_cast; field_simp [hu', Complex.I_ne_zero]; linear_combination -Complex.I_sq
    rw [hrew]; simp
  have herr : |(eI u * starRingEnd ℂ (F u - eI u / (2 * Complex.I * (u : ℂ)))).im| ≤ 1 / (2 * (-u) ^ 3) := by
    calc |(eI u * starRingEnd ℂ (F u - eI u / (2 * Complex.I * (u : ℂ)))).im|
        ≤ ‖eI u * starRingEnd ℂ (F u - eI u / (2 * Complex.I * (u : ℂ)))‖ := Complex.abs_im_le_norm _
      _ = ‖F u - eI u / (2 * Complex.I * (u : ℂ))‖ := by rw [norm_mul, norm_eI, one_mul, Complex.norm_conj]
      _ ≤ 1 / (2 * |u| ^ 3) := F_asymp2 hu0
      _ = 1 / (2 * (-u) ^ 3) := by rw [abs_of_neg hu0]
  rw [hQeq]; conv_rhs => rw [hsplit]
  rw [map_add, mul_add, Complex.add_im, hmain]
  have h1 : 1 / (2 * (-u) ^ 3) ≤ 1 / (4 * (-u)) := by
    refine one_div_le_one_div_of_le (by linarith) ?_
    nlinarith [sq_nonneg u]
  have h2 : -(1 / (2 * u)) = 2 * (1 / (4 * (-u))) := by ring
  have h3 := (abs_le.mp herr).2
  linarith

lemma tendsto_integral_Q_atTop (t : ℝ) :
    Tendsto (fun a : ℝ => ∫ u in a..t, Q u) atBot atTop := by
  have hsub : Tendsto (fun a : ℝ => (1 / 4 : ℝ) * Real.log (-a / 2) + ∫ u in (-2 : ℝ)..t, Q u) atBot atTop := by
    have hlog : Tendsto (fun a : ℝ => Real.log (-a / 2)) atBot atTop :=
      Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const (by norm_num) tendsto_neg_atBot_atTop)
    exact (Tendsto.const_mul_atTop (by norm_num) hlog).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atBot ?_ hsub
  filter_upwards [eventually_le_atBot (-2 : ℝ)] with a ha
  have hadd : ∫ u in a..t, Q u = (∫ u in a..(-2 : ℝ), Q u) + ∫ u in (-2 : ℝ)..t, Q u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_Q.intervalIntegrable a (-2)) (continuous_Q.intervalIntegrable (-2) t)).symm
  rw [hadd]
  have hle : ∫ u in a..(-2 : ℝ), 1 / (4 * (-u)) ≤ ∫ u in a..(-2 : ℝ), Q u := by
    refine intervalIntegral.integral_mono_on ha ?_ (continuous_Q.intervalIntegrable a (-2))
      (fun u hu => Q_ge_of_le_neg_two hu.2)
    refine ContinuousOn.intervalIntegrable_of_Icc ha ?_
    exact continuousOn_const.div (by fun_prop) fun u hu => by linarith [hu.2]
  have heval : ∫ u in a..(-2 : ℝ), 1 / (4 * (-u)) = (1 / 4 : ℝ) * Real.log (-a / 2) := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(1 / 4 : ℝ) * Real.log (-x))
      (f' := fun x => 1 / (4 * (-x))) (a := a) (b := -2)
      (fun x hx => by
        rw [uIcc_of_le ha] at hx
        have hx0 : -x ≠ 0 := by linarith [hx.2]
        have h1 : HasDerivAt (fun y : ℝ => Real.log (-y)) ((-1) / (-x)) x := by
          have := (hasDerivAt_id x).neg.log hx0
          simpa using this
        exact (h1.const_mul (-(1 / 4 : ℝ))).congr_deriv (by field_simp [hx0]))
      (ContinuousOn.intervalIntegrable_of_Icc ha
        (continuousOn_const.div (by fun_prop) fun u hu => by linarith [hu.2]))
    rw [hft, neg_neg, Real.log_div (by linarith) (by norm_num)]; ring
  linarith

lemma J_cos_Rp_add_sin_Q_eq_c0 {α t : ℝ} (hsin : Real.sin α ≠ 0) :
    J (fun u => Real.cos α * Rp u + Real.sin α * Q u) t = c0 := by
  refine limUnder_of_not_tendsto fun ⟨L, hL⟩ => ?_
  have hint : ∀ a : ℝ, ∫ u in a..t, (Real.cos α * Rp u + Real.sin α * Q u) =
      Real.cos α * (R t - R a) + Real.sin α * ∫ u in a..t, Q u := fun a => by
    have hi1 : IntervalIntegrable (fun u => Real.cos α * Rp u) volume a t :=
      (continuous_const.mul continuous_Rp).intervalIntegrable a t
    have hi2 : IntervalIntegrable (fun u => Real.sin α * Q u) volume a t :=
      (continuous_const.mul continuous_Q).intervalIntegrable a t
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_R u)
        (continuous_Rp.intervalIntegrable a t)]
  have hRlim : Tendsto (fun a : ℝ => Real.cos α * (R t - R a)) atBot (nhds (Real.cos α * R t)) := by
    have hR0 : Tendsto R atBot (nhds 0) := by
      have h0 : Tendsto (fun a => ‖F a‖ ^ 2 / 2) atBot (nhds 0) := by
        simpa using (tendsto_F_atBot.norm.pow 2).div_const 2
      exact h0.congr fun a => (R_eq_norm_sq a).symm
    simpa using (tendsto_const_nhds.sub hR0).const_mul (Real.cos α)
  have hQlim : Tendsto (fun a : ℝ => ∫ u in a..t, Q u) atBot
      (nhds ((L - Real.cos α * R t) / Real.sin α)) := by
    have hsub := (hL.congr hint).sub hRlim
    have hdiv := hsub.div_const (Real.sin α)
    refine hdiv.congr fun a => ?_; field_simp [hsin]; ring
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_integral_Q_atTop t) _ hQlim

lemma elim_cos_sub_sq (α : ℝ) (t : ℝ) :
    J (fun u => Real.cos (α - u ^ 2)) t = Real.cos α * (F t).re + Real.sin α * (F t).im := by
  have hre : Tendsto (fun a : ℝ => ∫ u in a..t, Real.cos (u ^ 2)) atBot (nhds (F t).re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_integral_eI t)
    refine h1.congr fun a => ?_
    have := (Complex.reCLM.intervalIntegral_comp_comm (continuous_eI.intervalIntegrable (μ := volume) a t)).symm
    simpa [re_eI] using this
  have him : Tendsto (fun a : ℝ => ∫ u in a..t, Real.sin (u ^ 2)) atBot (nhds (F t).im) := by
    have h1 := Complex.continuous_im.continuousAt.tendsto.comp (tendsto_integral_eI t)
    refine h1.congr fun a => ?_
    have := (Complex.imCLM.intervalIntegral_comp_comm (continuous_eI.intervalIntegrable (μ := volume) a t)).symm
    simpa [im_eI] using this
  refine J_of_tendsto ?_
  have hcomb := (hre.const_mul (Real.cos α)).add (him.const_mul (Real.sin α))
  refine hcomb.congr fun a => ?_
  have hi1 : IntervalIntegrable (fun u => Real.cos α * Real.cos (u ^ 2)) volume a t :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_pow 2))).intervalIntegrable a t
  have hi2 : IntervalIntegrable (fun u => Real.sin α * Real.sin (u ^ 2)) volume a t :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_pow 2))).intervalIntegrable a t
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Real.cos_sub]

lemma ae_sin_sub_sq_ne_zero (c : ℝ) : ∀ᵐ u ∂volume, Real.sin (c - u ^ 2) ≠ 0 := by
  have hsub : {u : ℝ | Real.sin (c - u ^ 2) = 0} ⊆
      ⋃ k : ℤ, ({Real.sqrt (c - (k : ℝ) * Real.pi), -Real.sqrt (c - (k : ℝ) * Real.pi)} : Set ℝ) := by
    intro u hu
    rw [Set.mem_ofPred_eq, Real.sin_eq_zero_iff] at hu
    obtain ⟨k, hk⟩ := hu
    rw [mem_iUnion]; refine ⟨k, ?_⟩
    have hsq : u ^ 2 = c - (k : ℝ) * Real.pi := by linarith
    have hnn : 0 ≤ c - (k : ℝ) * Real.pi := by rw [← hsq]; positivity
    rcases eq_or_eq_neg_of_sq_eq_sq u (Real.sqrt (c - (k : ℝ) * Real.pi)) (by rw [Real.sq_sqrt hnn, hsq]) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcnt : ({u : ℝ | Real.sin (c - u ^ 2) = 0}).Countable :=
    (Set.countable_iUnion fun _ => (Set.countable_singleton _).union (Set.countable_singleton _)).mono hsub
  rw [ae_iff]; simp only [not_not]; exact hcnt.measure_zero volume

lemma total_gAlt_two : total 2 (gAlt 2) = c0 := by
  have hfold : (List.range (2 * 2 - 1)).reverse.foldl (fun F i => elim F (i + 1)) (gAlt 2) =
      elim (elim (elim (gAlt 2) 3) 2) 1 := rfl
  have h1 : ∀ s : ℕ → ℝ, elim (gAlt 2) 3 s =
      Real.cos (s 0 ^ 2 - s 1 ^ 2) * Rp (s 2) + Real.sin (s 0 ^ 2 - s 1 ^ 2) * Q (s 2) := by
    intro s
    unfold elim gAlt
    have heq : (fun u => Real.cos (∑ k ∈ Finset.range (2 * 2), (-1) ^ k * Function.update s 3 u k ^ 2)) =
        fun u => Real.cos ((s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2) - u ^ 2) := by
      ext u; simp [Finset.sum_range_succ]; ring_nf
    rw [heq, elim_cos_sub_sq, Real.cos_add, Real.sin_add]
    simp only [Rp, Q, Complex.mul_re, Complex.conj_re, Complex.conj_im, re_eI, im_eI]; ring
  have h2 : ∀ s : ℕ → ℝ, Real.sin (s 0 ^ 2 - s 1 ^ 2) ≠ 0 →
      elim (elim (gAlt 2) 3) 2 s = c0 := by
    intro s hsin
    change J (fun u => elim (gAlt 2) 3 (Function.update s 2 u)) (s (2 - 1)) = c0
    have heq : (fun u => elim (gAlt 2) 3 (Function.update s 2 u)) =
        fun u => Real.cos (s 0 ^ 2 - s 1 ^ 2) * Rp u + Real.sin (s 0 ^ 2 - s 1 ^ 2) * Q u := by
      ext u; rw [h1]; simp
    rw [heq]; exact J_cos_Rp_add_sin_Q_eq_c0 hsin
  have h3 : ∀ s : ℕ → ℝ, elim (elim (elim (gAlt 2) 3) 2) 1 s = c0 := by
    intro s; unfold elim
    refine J_const_ae ?_ _
    filter_upwards [ae_sin_sub_sq_ne_zero (s 0 ^ 2)] with u hu
    have hsin : Real.sin (Function.update s 1 u 0 ^ 2 - Function.update s 1 u 1 ^ 2) ≠ 0 := by simpa using hu
    exact h2 (Function.update s 1 u) hsin
  unfold total; rw [hfold]
  have hJ : ∀ b : ℝ, J (fun x => elim (elim (elim (gAlt 2) 3) 2) 1 (Function.update (fun _ => 0) 0 x)) b = c0 := by
    intro b; refine J_const_ae ?_ b
    filter_upwards with x; exact h3 _
  simp only [hJ]
  exact tendsto_const_nhds.limUnder_eq

lemma total_gAlt_three : total 3 (gAlt 3) = c0 := by
  have hfold : (List.range (2 * 3 - 1)).reverse.foldl (fun F i => elim F (i + 1)) (gAlt 3) =
      elim (elim (elim (elim (elim (gAlt 3) 5) 4) 3) 2) 1 := rfl
  have h1 : ∀ s : ℕ → ℝ, elim (gAlt 3) 5 s =
      Real.cos (s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2 - s 3 ^ 2) * Rp (s 4) +
        Real.sin (s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2 - s 3 ^ 2) * Q (s 4) := by
    intro s; unfold elim gAlt
    have heq : (fun u => Real.cos (∑ k ∈ Finset.range (2 * 3), (-1) ^ k * Function.update s 5 u k ^ 2)) =
        fun u => Real.cos ((s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2 - s 3 ^ 2 + s 4 ^ 2) - u ^ 2) := by
      ext u; simp [Finset.sum_range_succ]; ring_nf
    rw [heq, elim_cos_sub_sq, Real.cos_add, Real.sin_add]
    simp only [Rp, Q, Complex.mul_re, Complex.conj_re, Complex.conj_im, re_eI, im_eI]; ring
  have h2 : ∀ s : ℕ → ℝ, Real.sin (s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2 - s 3 ^ 2) ≠ 0 →
      elim (elim (gAlt 3) 5) 4 s = c0 := by
    intro s hsin
    change J (fun u => elim (gAlt 3) 5 (Function.update s 4 u)) (s (4 - 1)) = c0
    have heq : (fun u => elim (gAlt 3) 5 (Function.update s 4 u)) =
        fun u => Real.cos (s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2 - s 3 ^ 2) * Rp u +
          Real.sin (s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2 - s 3 ^ 2) * Q u := by
      ext u; rw [h1]; simp
    rw [heq]; exact J_cos_Rp_add_sin_Q_eq_c0 hsin
  have h3 : ∀ s : ℕ → ℝ, elim (elim (elim (gAlt 3) 5) 4) 3 s = c0 := by
    intro s; unfold elim
    refine J_const_ae ?_ _
    filter_upwards [ae_sin_sub_sq_ne_zero (s 0 ^ 2 - s 1 ^ 2 + s 2 ^ 2)] with u hu
    have hsin : Real.sin (Function.update s 3 u 0 ^ 2 - Function.update s 3 u 1 ^ 2 +
        Function.update s 3 u 2 ^ 2 - Function.update s 3 u 3 ^ 2) ≠ 0 := by simpa using hu
    exact h2 (Function.update s 3 u) hsin
  have h4 : ∀ s : ℕ → ℝ, elim (elim (elim (elim (gAlt 3) 5) 4) 3) 2 s = c0 := fun s =>
    J_const_ae (Eventually.of_forall fun u => h3 _) _
  have h5 : ∀ s : ℕ → ℝ, elim (elim (elim (elim (elim (gAlt 3) 5) 4) 3) 2) 1 s = c0 := fun s =>
    J_const_ae (Eventually.of_forall fun u => h4 _) _
  unfold total; rw [hfold]
  have hJ : ∀ b : ℝ, J (fun x => elim (elim (elim (elim (elim (gAlt 3) 5) 4) 3) 2) 1
      (Function.update (fun _ => 0) 0 x)) b = c0 := fun b =>
    J_const_ae (Eventually.of_forall fun _ => h5 _) b
  simp only [hJ]
  exact tendsto_const_nhds.limUnder_eq

/-! ### Part 5: Exact L^1 integral formulas for total 2 (gProd 2) and total 3 (gProd 3) -/

lemma integrableOn_R_Iic (t : ℝ) : IntegrableOn R (Iic t) := by
  have h1 : IntegrableOn R (Iic (-1 : ℝ)) := by
    have hmaj : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * (|u| ^ 2)⁻¹) (Iic (-1)) :=
      (integrableOn_inv_abs_pow_Iic zero_lt_one (k := 2) (by norm_num)).const_mul (1 / 2)
    refine hmaj.mono' continuous_R.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (R_nonneg u), R_eq_norm_sq]
    have hF := norm_F_le_inv hu
    have hsq : ‖F u‖ ^ 2 ≤ (1 / |u|) ^ 2 := by nlinarith [norm_nonneg (F u)]
    rw [one_div, inv_pow] at hsq; linarith
  by_cases ht : t ≤ -1
  · exact h1.mono_set (Set.Iic_subset_Iic.mpr ht)
  · have hunion : Iic t = Iic (-1) ∪ Ioc (-1) t := (Set.Iic_union_Ioc_eq_Iic (le_of_not_ge ht)).symm
    rw [hunion]
    exact h1.union (continuous_R.integrableOn_Ioc)

noncomputable def H1 (t : ℝ) : ℂ :=
  ∫ u in Iic t, starRingEnd ℂ (eI u) * (R u : ℂ)

lemma integrableOn_H1_integrand (t : ℝ) :
    IntegrableOn (fun u : ℝ => starRingEnd ℂ (eI u) * (R u : ℂ)) (Iic t) := by
  refine (integrableOn_R_Iic t).mono'
    ((Complex.continuous_conj.comp continuous_eI).mul (Complex.continuous_ofReal.comp continuous_R)
      |>.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (R_nonneg u)]

lemma H1_eq_add_integral (a b : ℝ) :
    H1 b = H1 a + ∫ u in a..b, starRingEnd ℂ (eI u) * (R u : ℂ) := by
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic b (integrableOn_H1_integrand b) tendsto_id
  have h2 := (MeasureTheory.intervalIntegral_tendsto_integral_Iic a (integrableOn_H1_integrand a) tendsto_id).add
    (tendsto_const_nhds (x := ∫ u in a..b, starRingEnd ℂ (eI u) * (R u : ℂ)))
  have h3 : Tendsto (fun x : ℝ => ∫ u in x..b, starRingEnd ℂ (eI u) * (R u : ℂ)) atBot
      (nhds (H1 a + ∫ u in a..b, starRingEnd ℂ (eI u) * (R u : ℂ))) :=
    h2.congr fun x => intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable ((Complex.continuous_conj.comp continuous_eI).mul
        (Complex.continuous_ofReal.comp continuous_R)) x a)
      (Continuous.intervalIntegrable ((Complex.continuous_conj.comp continuous_eI).mul
        (Complex.continuous_ofReal.comp continuous_R)) a b)
  exact tendsto_nhds_unique h1 h3

lemma hasDerivAt_H1 (t : ℝ) : HasDerivAt H1 (starRingEnd ℂ (eI t) * (R t : ℂ)) t := by
  have hc : Continuous (fun u : ℝ => starRingEnd ℂ (eI u) * (R u : ℂ)) :=
    (Complex.continuous_conj.comp continuous_eI).mul (Complex.continuous_ofReal.comp continuous_R)
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt).const_add (H1 0)
  have heq : (fun x => H1 0 + ∫ u in (0 : ℝ)..x, starRingEnd ℂ (eI u) * (R u : ℂ)) = H1 := by
    ext x; exact (H1_eq_add_integral 0 x).symm
  rwa [heq] at h

lemma continuous_H1 : Continuous H1 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_H1 t).continuousAt

lemma tendsto_H1_atBot : Tendsto H1 atBot (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop)
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
  have ht0 : 0 < -t := by linarith
  calc ‖H1 t‖ ≤ ∫ u in Iic t, ‖starRingEnd ℂ (eI u) * (R u : ℂ)‖ := norm_integral_le_integral_norm _
    _ = ∫ u in Iic t, R u := by
        refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
        rw [norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (R_nonneg u)]
    _ ≤ ∫ u in Iic (-(-t)), (|u| ^ 2)⁻¹ := by
        rw [neg_neg]
        refine setIntegral_mono_on (integrableOn_R_Iic t)
          (by simpa [neg_neg] using integrableOn_inv_abs_pow_Iic ht0 (k := 2) (by norm_num))
          measurableSet_Iic fun u hu => ?_
        rw [R_eq_norm_sq]
        have hF := norm_F_le_inv (le_trans hu ht)
        have hsq : ‖F u‖ ^ 2 ≤ (1 / |u|) ^ 2 := by nlinarith [norm_nonneg (F u)]
        rw [one_div, inv_pow] at hsq
        have hnn : 0 ≤ (|u| ^ 2)⁻¹ := by positivity
        linarith
    _ = (-t)⁻¹ := by
        rw [integral_inv_abs_pow_Iic ht0 (k := 2) (by norm_num)]; norm_num

lemma norm_H1_le_neg_two {t : ℝ} (ht : t ≤ -2) : ‖H1 t‖ ≤ 1 / (4 * (-t) ^ 3) := by
  have ht0 : t < 0 := by linarith
  have hnt : 0 < -t := by linarith
  -- IBP on [a, t] for a <= t <= -2: e^{-iu^2} = (e^{-iu^2})' / (-2 i u)
  have hconj_deriv : ∀ u : ℝ, HasDerivAt (fun x => starRingEnd ℂ (eI x))
      (-2 * Complex.I * (u : ℂ) * starRingEnd ℂ (eI u)) u := fun u =>
    (hasDerivAt_conj (hasDerivAt_eI u)).congr_deriv (by
      simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring)
  have hibp : ∀ a : ℝ, a ≤ t →
      ∫ u in a..t, starRingEnd ℂ (eI u) * (R u : ℂ) =
        starRingEnd ℂ (eI t) * (R t : ℂ) / (-2 * Complex.I * (t : ℂ)) -
        starRingEnd ℂ (eI a) * (R a : ℂ) / (-2 * Complex.I * (a : ℂ)) -
        ∫ u in a..t, starRingEnd ℂ (eI u) *
          (((Rp u : ℂ) / (-2 * Complex.I * (u : ℂ))) - ((R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2))) := by
    intro a ha
    have hne : ∀ x ∈ uIcc a t, x ≠ 0 := fun x hx => by
      rw [uIcc_of_le ha] at hx; linarith [hx.2]
    have hu : ∀ x ∈ uIcc a t,
        HasDerivAt (fun y : ℝ => (R y : ℂ) / (-2 * Complex.I * (y : ℂ)))
          (((Rp x : ℂ) / (-2 * Complex.I * (x : ℂ))) - ((R x : ℂ) / (-2 * Complex.I * (x : ℂ) ^ 2))) x := by
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hne x hx)
      have h1 : HasDerivAt (fun y : ℝ => (R y : ℂ)) (Rp x : ℂ) x := (hasDerivAt_R x).ofReal_comp
      have h2 : HasDerivAt (fun y : ℝ => -2 * Complex.I * (y : ℂ)) (-2 * Complex.I) x :=
        (((Complex.ofRealCLM.hasDerivAt (x := x))).const_mul (-2 * Complex.I)).congr_deriv (by simp)
      have hd := h1.div h2 (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hx0)
      refine hd.congr_deriv ?_; field_simp [hx0, Complex.I_ne_zero]
    have hv : ∀ x ∈ uIcc a t, HasDerivAt (fun y => starRingEnd ℂ (eI y))
        (-2 * Complex.I * (x : ℂ) * starRingEnd ℂ (eI x)) x := fun x _ => hconj_deriv x
    have hu' : IntervalIntegrable (fun x : ℝ =>
        ((Rp x : ℂ) / (-2 * Complex.I * (x : ℂ))) - ((R x : ℂ) / (-2 * Complex.I * (x : ℂ) ^ 2))) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((Complex.continuous_ofReal.comp continuous_Rp).continuousOn.div (by fun_prop) fun x hx => ?_).sub
        ((Complex.continuous_ofReal.comp continuous_R).continuousOn.div (by fun_prop) fun x hx => ?_)
      · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (ofReal_ne_zero.mpr (hne x hx))
      · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 (ofReal_ne_zero.mpr (hne x hx)))
    have hv' : IntervalIntegrable (fun x : ℝ => -2 * Complex.I * (x : ℂ) * starRingEnd ℂ (eI x)) volume a t :=
      Continuous.intervalIntegrable ((continuous_const.mul Complex.continuous_ofReal).mul (Complex.continuous_conj.comp continuous_eI)) a t
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hlhs : ∫ x in a..t, ((R x : ℂ) / (-2 * Complex.I * (x : ℂ))) *
        (-2 * Complex.I * (x : ℂ) * starRingEnd ℂ (eI x)) =
        ∫ x in a..t, starRingEnd ℂ (eI x) * (R x : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hne x hx)
      field_simp [hx0, Complex.I_ne_zero]
    have hrhs : ∫ x in a..t, (((Rp x : ℂ) / (-2 * Complex.I * (x : ℂ))) -
        ((R x : ℂ) / (-2 * Complex.I * (x : ℂ) ^ 2))) * starRingEnd ℂ (eI x) =
        ∫ x in a..t, starRingEnd ℂ (eI x) *
          (((Rp x : ℂ) / (-2 * Complex.I * (x : ℂ))) - ((R x : ℂ) / (-2 * Complex.I * (x : ℂ) ^ 2))) :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [hlhs, hrhs] at h; rw [h]; ring
  -- Bound integrand on Iic t: R(u) <= 1/(4 u^2), |Rp(u)| <= 1/(2 |u|^3)
  have hR_le : ∀ u ≤ -2, R u ≤ 1 / (4 * u ^ 2) := fun u hu => by
    rw [R_eq_norm_sq]
    have h1 := norm_F_le_five_eighths hu
    have hsq : ‖F u‖ ^ 2 ≤ (5 / (8 * |u|)) ^ 2 := by nlinarith [norm_nonneg (F u)]
    have hab : |u| ^ 2 = u ^ 2 := sq_abs u
    rw [div_pow, mul_pow, hab] at hsq; norm_num at hsq
    have hpos : 0 < u ^ 2 := by nlinarith
    have : 25 / (64 * u ^ 2) ≤ 1 / (2 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hdiv2 : (1 / (2 * u ^ 2)) / 2 = 1 / (4 * u ^ 2) := by ring
    linarith
  have hint_rem : IntegrableOn (fun u : ℝ => starRingEnd ℂ (eI u) *
      (((Rp u : ℂ) / (-2 * Complex.I * (u : ℂ))) - ((R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2)))) (Iic t) := by
    have hmaj : IntegrableOn (fun u : ℝ => (3 / 8 : ℝ) * (|u| ^ 4)⁻¹) (Iic t) := by
      have h0 : IntegrableOn (fun u : ℝ => (3 / 8 : ℝ) * (|u| ^ 4)⁻¹) (Iic (-(-t))) :=
        (integrableOn_inv_abs_pow_Iic hnt (k := 4) (by norm_num)).const_mul (3 / 8)
      rwa [neg_neg] at h0
    refine hmaj.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic) ?_
    · refine (Complex.continuous_conj.comp continuous_eI).continuousOn.mul ?_
      refine ((Complex.continuous_ofReal.comp continuous_Rp).continuousOn.div (by fun_prop) fun u hu => ?_).sub
        ((Complex.continuous_ofReal.comp continuous_R).continuousOn.div (by fun_prop) fun u hu => ?_)
      · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
          (ofReal_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt hu ht0)))
      · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
          (pow_ne_zero 2 (ofReal_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt hu ht0))))
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      have hu2 : u ≤ -2 := le_trans hu ht
      have hu0 : u < 0 := by linarith
      rw [norm_mul, Complex.norm_conj, norm_eI, one_mul]
      calc ‖(Rp u : ℂ) / (-2 * Complex.I * (u : ℂ)) - (R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2)‖
          ≤ ‖(Rp u : ℂ) / (-2 * Complex.I * (u : ℂ))‖ + ‖(R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2)‖ :=
            norm_sub_le _ _
        _ = |Rp u| / (2 * |u|) + R u / (2 * |u| ^ 2) := by
            rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (R_nonneg u), norm_mul, norm_mul, norm_neg,
              Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
              norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (1 / (2 * |u| ^ 3)) / (2 * |u|) + (1 / (4 * u ^ 2)) / (2 * |u| ^ 2) := by
            exact add_le_add (div_le_div_of_nonneg_right (Rp_abs_le_neg hu0) (by positivity))
              (div_le_div_of_nonneg_right (hR_le u hu2) (by positivity))
        _ = (3 / 8 : ℝ) * (|u| ^ 4)⁻¹ := by rw [← sq_abs u]; field_simp [abs_pos.mpr (ne_of_lt hu0)]; ring
  have hlim1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic t (integrableOn_H1_integrand t) tendsto_id
  have hlim2 := MeasureTheory.intervalIntegral_tendsto_integral_Iic t hint_rem tendsto_id
  have hlim_a : Tendsto (fun a : ℝ => starRingEnd ℂ (eI a) * (R a : ℂ) / (-2 * Complex.I * (a : ℂ))) atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop)
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with a ha
    rw [norm_div, norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (R_nonneg a), norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    have hRa := hR_le a ha
    have : (1 / (4 * a ^ 2)) / (2 * (-a)) ≤ (-a)⁻¹ := by
      rw [div_le_iff₀ (by linarith)]
      have ha0 : -a ≠ 0 := by linarith
      have ha2 : 0 < 4 * a ^ 2 := by nlinarith
      have h2 : (-a)⁻¹ * (2 * (-a)) = 2 := by rw [mul_left_comm, inv_mul_cancel₀ ha0, mul_one]
      have ha4 : 4 ≤ a ^ 2 := by nlinarith
      rw [h2, div_le_iff₀ ha2]; nlinarith
    exact (div_le_div_of_nonneg_right hRa (by linarith)).trans this
  have hH1_eq : H1 t = starRingEnd ℂ (eI t) * (R t : ℂ) / (-2 * Complex.I * (t : ℂ)) -
      ∫ u in Iic t, starRingEnd ℂ (eI u) *
        (((Rp u : ℂ) / (-2 * Complex.I * (u : ℂ))) - ((R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2))) := by
    have hc := ((tendsto_const_nhds (x := starRingEnd ℂ (eI t) * (R t : ℂ) / (-2 * Complex.I * (t : ℂ)))).sub hlim_a).sub hlim2
    rw [sub_zero] at hc
    exact tendsto_nhds_unique hlim1 (hc.congr' (by filter_upwards [eventually_le_atBot t] with a ha; exact (hibp a ha).symm))
  rw [hH1_eq]
  have hb1 : ‖starRingEnd ℂ (eI t) * (R t : ℂ) / (-2 * Complex.I * (t : ℂ))‖ ≤ 1 / (8 * (-t) ^ 3) := by
    rw [norm_div, norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (R_nonneg t), norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg ht0]
    calc R t / (2 * (-t)) ≤ (1 / (4 * t ^ 2)) / (2 * (-t)) :=
          div_le_div_of_nonneg_right (hR_le t ht) (by linarith)
      _ = 1 / (8 * (-t) ^ 3) := by ring
  have hb2 : ‖∫ u in Iic t, starRingEnd ℂ (eI u) *
      (((Rp u : ℂ) / (-2 * Complex.I * (u : ℂ))) - ((R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2)))‖ ≤
      1 / (8 * (-t) ^ 3) := by
    calc _ ≤ ∫ u in Iic t, ‖starRingEnd ℂ (eI u) *
          (((Rp u : ℂ) / (-2 * Complex.I * (u : ℂ))) - ((R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Iic (-(-t)), (3 / 8 : ℝ) * (|u| ^ 4)⁻¹ := by
          rw [neg_neg]
          have hmaj4 : IntegrableOn (fun u : ℝ => (3 / 8 : ℝ) * (|u| ^ 4)⁻¹) (Iic t) := by
            have h0 : IntegrableOn (fun u : ℝ => (3 / 8 : ℝ) * (|u| ^ 4)⁻¹) (Iic (-(-t))) :=
              (integrableOn_inv_abs_pow_Iic hnt (k := 4) (by norm_num)).const_mul (3 / 8)
            rwa [neg_neg] at h0
          refine setIntegral_mono_on hint_rem.norm hmaj4
            measurableSet_Iic fun u hu => ?_
          have hu2 : u ≤ -2 := le_trans hu ht
          have hu0 : u < 0 := by linarith
          rw [norm_mul, Complex.norm_conj, norm_eI, one_mul]
          calc ‖(Rp u : ℂ) / (-2 * Complex.I * (u : ℂ)) - (R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2)‖
              ≤ ‖(Rp u : ℂ) / (-2 * Complex.I * (u : ℂ))‖ + ‖(R u : ℂ) / (-2 * Complex.I * (u : ℂ) ^ 2)‖ :=
                norm_sub_le _ _
            _ = |Rp u| / (2 * |u|) + R u / (2 * |u| ^ 2) := by
                rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_of_nonneg (R_nonneg u), norm_mul, norm_mul, norm_neg,
                  Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
                  norm_pow, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ (1 / (2 * |u| ^ 3)) / (2 * |u|) + (1 / (4 * u ^ 2)) / (2 * |u| ^ 2) :=
                add_le_add (div_le_div_of_nonneg_right (Rp_abs_le_neg hu0) (by positivity))
                  (div_le_div_of_nonneg_right (hR_le u hu2) (by positivity))
            _ = (3 / 8 : ℝ) * (|u| ^ 4)⁻¹ := by rw [← sq_abs u]; field_simp [abs_pos.mpr (ne_of_lt hu0)]; ring
      _ = 1 / (8 * (-t) ^ 3) := by
          rw [integral_const_mul, integral_inv_abs_pow_Iic hnt (k := 4) (by norm_num)]; norm_num; ring
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ 1 / (8 * (-t) ^ 3) + 1 / (8 * (-t) ^ 3) := by linarith
    _ = 1 / (4 * (-t) ^ 3) := by ring

noncomputable def P2 (t : ℝ) : ℝ := (F t * H1 t).re - R t ^ 2 / 2

lemma hasDerivAt_P2 (t : ℝ) : HasDerivAt P2 ((eI t * H1 t).re) t := by
  have h1 : HasDerivAt (fun x => (F x * H1 x).re) ((eI t * H1 t + F t * (starRingEnd ℂ (eI t) * (R t : ℂ))).re) t :=
    hasDerivAt_re ((hasDerivAt_F t).mul (hasDerivAt_H1 t))
  have h2 : HasDerivAt (fun x => R x ^ 2 / 2) (R t * Rp t) t :=
    (((hasDerivAt_R t).pow 2).div_const 2).congr_deriv (by simp; ring)
  have h := h1.sub h2
  refine h.congr_deriv ?_
  rw [Complex.add_re]
  have heq : (F t * (starRingEnd ℂ (eI t) * (R t : ℂ))).re = R t * Rp t := by
    have hassoc : F t * (starRingEnd ℂ (eI t) * (R t : ℂ)) = (R t : ℂ) * (F t * starRingEnd ℂ (eI t)) := by ring
    rw [hassoc, Complex.re_ofReal_mul]
    congr 1
    have hconj : (F t * starRingEnd ℂ (eI t)).re = (starRingEnd ℂ (F t * starRingEnd ℂ (eI t))).re :=
      (Complex.conj_re _).symm
    rw [hconj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rfl
  linarith

lemma continuous_P2 : Continuous P2 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_P2 t).continuousAt

lemma abs_P2_le_neg_two {t : ℝ} (ht : t ≤ -2) : |P2 t| ≤ 3 / (16 * t ^ 4) := by
  unfold P2
  have hF := norm_F_le_five_eighths ht
  have hH := norm_H1_le_neg_two ht
  have ht0 : t < 0 := by linarith
  have hab : |t| = -t := abs_of_neg ht0
  have hR : R t ≤ 1 / (4 * t ^ 2) := by
    rw [R_eq_norm_sq]
    have hsq : ‖F t‖ ^ 2 ≤ (5 / (8 * |t|)) ^ 2 := by nlinarith [norm_nonneg (F t)]
    rw [div_pow, mul_pow, sq_abs] at hsq; norm_num at hsq
    have ht2 : 0 < t ^ 2 := by nlinarith
    have : 25 / (64 * t ^ 2) ≤ 1 / (2 * t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hdiv2 : (1 / (2 * t ^ 2)) / 2 = 1 / (4 * t ^ 2) := by ring
    linarith
  have h1 : |(F t * H1 t).re| ≤ 5 / (32 * t ^ 4) := by
    have hnt : 0 < -t := by linarith
    calc |(F t * H1 t).re| ≤ ‖F t * H1 t‖ := Complex.abs_re_le_norm _
      _ = ‖F t‖ * ‖H1 t‖ := norm_mul _ _
      _ ≤ (5 / (8 * (-t))) * (1 / (4 * (-t) ^ 3)) := by
          rw [hab] at hF; exact mul_le_mul hF hH (norm_nonneg _) (by positivity)
      _ = 5 / (32 * t ^ 4) := by ring
  have h2 : R t ^ 2 / 2 ≤ 1 / (32 * t ^ 4) := by
    have hsq : R t ^ 2 ≤ (1 / (4 * t ^ 2)) ^ 2 := by nlinarith [R_nonneg t]
    have : (1 / (4 * t ^ 2)) ^ 2 / 2 = 1 / (32 * t ^ 4) := by ring
    linarith
  calc |(F t * H1 t).re - R t ^ 2 / 2| ≤ |(F t * H1 t).re| + |R t ^ 2 / 2| := abs_sub _ _
    _ = |(F t * H1 t).re| + R t ^ 2 / 2 := by
        have hnn : 0 ≤ R t ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
        rw [abs_of_nonneg hnn]
    _ ≤ 5 / (32 * t ^ 4) + 1 / (32 * t ^ 4) := by linarith
    _ = 3 / (16 * t ^ 4) := by ring

lemma tendsto_P2_atBot : Tendsto P2 atBot (nhds 0) := by
  have h1 : Tendsto (fun t => (F t * H1 t).re) atBot (nhds 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp (tendsto_F_atBot.mul tendsto_H1_atBot)
  have h2 : Tendsto (fun t => R t ^ 2 / 2) atBot (nhds 0) := by
    simpa using (tendsto_R_atBot.pow 2).div_const 2
  have hsub : Tendsto (fun t => (F t * H1 t).re - R t ^ 2 / 2) atBot (nhds 0) := by
    simpa using h1.sub h2
  exact hsub

lemma norm_H1_log_bound {b : ℝ} (hb : 1 ≤ b) :
    ‖H1 b‖ ≤ ‖H1 1‖ + 15 + 3 * Real.log b := by
  -- IBP on [1, b]: conj(eI u) = d/du (conj(F u - 2*F 0)) = d/du (-conj(F(-u)))
  have hderiv_negF : ∀ u : ℝ, HasDerivAt (fun x => -starRingEnd ℂ (F (-x))) (starRingEnd ℂ (eI u)) u := fun u => by
    have h1 : HasDerivAt (fun x => F (-x)) (-eI (-u)) u := hasDerivAt_F_neg u
    exact (hasDerivAt_conj h1).neg.congr_deriv (by simp [eI_neg])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 : ℝ)) (b := b)
    (u := fun x => (R x : ℂ)) (u' := fun x => (Rp x : ℂ))
    (v := fun x => -starRingEnd ℂ (F (-x))) (v' := fun x => starRingEnd ℂ (eI x))
    (fun x _ => (hasDerivAt_R x).ofReal_comp) (fun x _ => hderiv_negF x)
    (Continuous.intervalIntegrable (Complex.continuous_ofReal.comp continuous_Rp) 1 b)
    (Continuous.intervalIntegrable (Complex.continuous_conj.comp continuous_eI) 1 b)
  have hcomm : ∫ x in (1 : ℝ)..b, starRingEnd ℂ (eI x) * (R x : ℂ) =
      ∫ x in (1 : ℝ)..b, (R x : ℂ) * starRingEnd ℂ (eI x) :=
    intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  rw [H1_eq_add_integral 1 b, hcomm, hibp]
  have hrem : ‖∫ x in (1 : ℝ)..b, (Rp x : ℂ) * (-starRingEnd ℂ (F (-x)))‖ ≤ 3 * Real.log b := by
    calc ‖∫ x in (1 : ℝ)..b, (Rp x : ℂ) * (-starRingEnd ℂ (F (-x)))‖
        ≤ ∫ x in (1 : ℝ)..b, ‖(Rp x : ℂ) * (-starRingEnd ℂ (F (-x)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb
      _ ≤ ∫ x in (1 : ℝ)..b, (3 : ℝ) / x := by
          refine intervalIntegral.integral_mono_on hb ?_
            (ContinuousOn.intervalIntegrable_of_Icc hb (continuousOn_const.div continuousOn_id fun x hx => by linarith [hx.1]))
            fun x hx => ?_
          · exact (Continuous.intervalIntegrable ((Complex.continuous_ofReal.comp continuous_Rp).mul (Complex.continuous_conj.comp (continuous_F.comp continuous_neg)).neg).norm 1 b)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_conj]
            have h1 := Rp_global_le x
            have h2 := norm_F_le_inv (by linarith [hx.1] : -x ≤ -1)
            rw [abs_of_neg (by linarith [hx.1]), neg_neg] at h2
            calc |Rp x| * ‖F (-x)‖ ≤ (27 / 10) * (1 / x) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
              _ ≤ 3 / x := by
                  rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith [hx.1])
      _ = 3 * Real.log b := by
          rw [show (fun x : ℝ => (3 : ℝ) / x) = fun x => 3 * x⁻¹ by ext x; ring,
            intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
            div_one]
  have hb1 : ‖(R b : ℂ) * (-starRingEnd ℂ (F (-b)))‖ ≤ 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (R_nonneg b), norm_neg, Complex.norm_conj]
    have hF := norm_F_le_inv (by linarith : -b ≤ -1)
    rw [abs_of_neg (by linarith), neg_neg] at hF
    have hF1 : ‖F (-b)‖ ≤ 1 := hF.trans (div_le_one_of_le₀ hb (by linarith))
    linarith [mul_le_mul (R_global_le b) hF1 (norm_nonneg _) (by norm_num)]
  have hb2 : ‖(R 1 : ℂ) * (-starRingEnd ℂ (F (-1)))‖ ≤ 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (R_nonneg 1), norm_neg, Complex.norm_conj]
    have hF := norm_F_le_inv (le_refl (-1 : ℝ))
    rw [abs_of_neg (by norm_num), neg_neg, div_one] at hF
    linarith [mul_le_mul (R_global_le 1) hF (norm_nonneg _) (by norm_num)]
  calc ‖H1 1 + ((R b : ℂ) * (-starRingEnd ℂ (F (-b))) - (R 1 : ℂ) * (-starRingEnd ℂ (F (-1))) -
        ∫ x in (1 : ℝ)..b, (Rp x : ℂ) * (-starRingEnd ℂ (F (-x))))‖
      ≤ ‖H1 1‖ + ‖(R b : ℂ) * (-starRingEnd ℂ (F (-b))) - (R 1 : ℂ) * (-starRingEnd ℂ (F (-1))) -
        ∫ x in (1 : ℝ)..b, (Rp x : ℂ) * (-starRingEnd ℂ (F (-x)))‖ := norm_add_le _ _
    _ ≤ ‖H1 1‖ + (‖(R b : ℂ) * (-starRingEnd ℂ (F (-b)))‖ + ‖(R 1 : ℂ) * (-starRingEnd ℂ (F (-1)))‖ +
        ‖∫ x in (1 : ℝ)..b, (Rp x : ℂ) * (-starRingEnd ℂ (F (-x)))‖) := by
        linarith [norm_sub_le ((R b : ℂ) * (-starRingEnd ℂ (F (-b))) - (R 1 : ℂ) * (-starRingEnd ℂ (F (-1))))
          (∫ x in (1 : ℝ)..b, (Rp x : ℂ) * (-starRingEnd ℂ (F (-x)))),
          norm_sub_le ((R b : ℂ) * (-starRingEnd ℂ (F (-b)))) ((R 1 : ℂ) * (-starRingEnd ℂ (F (-1))))]
    _ ≤ ‖H1 1‖ + 15 + 3 * Real.log b := by linarith

lemma tendsto_F_neg_mul_H1_atTop : Tendsto (fun b : ℝ => (F (-b) * H1 b).re) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun b : ℝ => (‖H1 1‖ + 15) * b⁻¹ + 3 * (Real.log b / b)) atTop (nhds 0) := by
    have h1 : Tendsto (fun b : ℝ => (‖H1 1‖ + 15) * b⁻¹) atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (‖H1 1‖ + 15)
    have h2 : Tendsto (fun b : ℝ => 3 * (Real.log b / b)) atTop (nhds 0) := by
      have hlog : Tendsto (fun b : ℝ => Real.log b / b) atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using hlog.const_mul 3
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  rw [Real.norm_eq_abs]
  have hF := norm_F_le_inv (by linarith : -b ≤ -1)
  rw [abs_of_neg (by linarith), neg_neg] at hF
  calc |(F (-b) * H1 b).re| ≤ ‖F (-b) * H1 b‖ := Complex.abs_re_le_norm _
    _ = ‖F (-b)‖ * ‖H1 b‖ := norm_mul _ _
    _ ≤ (1 / b) * (‖H1 1‖ + 15 + 3 * Real.log b) :=
        mul_le_mul hF (norm_H1_log_bound hb) (norm_nonneg _) (by positivity)
    _ = (‖H1 1‖ + 15) * b⁻¹ + 3 * (Real.log b / b) := by ring

lemma integrable_Rp_neg_mul_R : Integrable (fun t : ℝ => Rp (-t) * R t) := by
  have hneg : IntegrableOn (fun t : ℝ => Rp (-t) * R t) (Iic 0) := by
    refine ((integrableOn_R_Iic 0).const_mul (27 / 10 : ℝ)).mono'
      ((continuous_Rp.comp continuous_neg).mul continuous_R |>.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (R_nonneg t)]
    exact mul_le_mul_of_nonneg_right (Rp_global_le (-t)) (R_nonneg t)
  have hpos1 : IntegrableOn (fun t : ℝ => Rp (-t) * R t) (Ioc 0 1) :=
    ((continuous_Rp.comp continuous_neg).mul continuous_R).integrableOn_Ioc
  have hpos2 : IntegrableOn (fun t : ℝ => Rp (-t) * R t) (Ioi 1) := by
    have hmaj : IntegrableOn (fun t : ℝ => ((1 / 2) * (37 / 10) : ℝ) * (t ^ 3)⁻¹) (Ioi 1) :=
      (integrableOn_inv_pow_Ioi zero_lt_one (k := 3) (by norm_num)).const_mul _
    refine hmaj.mono' ((continuous_Rp.comp continuous_neg).mul continuous_R |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (R_nonneg t)]
    have ht1 : 1 < t := ht.out
    have h1 := Rp_abs_le_neg (by linarith : -t < 0)
    rw [abs_of_neg (by linarith : -t < 0), neg_neg] at h1
    calc |Rp (-t)| * R t ≤ (1 / (2 * t ^ 3)) * (37 / 10) :=
          mul_le_mul h1 (R_global_le t) (R_nonneg t) (by positivity)
      _ = ((1 / 2) * (37 / 10)) * (t ^ 3)⁻¹ := by ring
  have hpos : IntegrableOn (fun t : ℝ => Rp (-t) * R t) (Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hpos1.union hpos2
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

lemma hasDerivAt_P2_add_Fneg_H1 (t : ℝ) :
    HasDerivAt (fun x => P2 x + (F (-x) * H1 x).re) (Rp (-t) * R t) t := by
  have h1 := hasDerivAt_P2 t
  have hFn : HasDerivAt (fun x => F (-x)) (-eI (-t)) t := hasDerivAt_F_neg t
  have h2 := hasDerivAt_re (hFn.mul (hasDerivAt_H1 t))
  have h := h1.add h2
  refine h.congr_deriv ?_
  rw [Complex.add_re, neg_mul, Complex.neg_re, eI_neg]
  have heq : (F (-t) * (starRingEnd ℂ (eI t) * (R t : ℂ))).re = Rp (-t) * R t := by
    have hassoc : F (-t) * (starRingEnd ℂ (eI t) * (R t : ℂ)) = (R t : ℂ) * (F (-t) * starRingEnd ℂ (eI t)) := by ring
    rw [hassoc, Complex.re_ofReal_mul, mul_comm]
    congr 1
    have hconj := (Complex.conj_re (F (-t) * starRingEnd ℂ (eI t))).symm
    rw [hconj, map_mul, Complex.conj_conj, mul_comm, ← eI_neg t]; rfl
  linarith

lemma P2_add_Fneg_H1_eq (b : ℝ) :
    P2 b + (F (-b) * H1 b).re = ∫ t in Iic b, Rp (-t) * R t := by
  have ht0 : Tendsto (fun t => P2 t + (F (-t) * H1 t).re) atBot (nhds 0) := by
    have hFnH : Tendsto (fun t => (F (-t) * H1 t).re) atBot (nhds 0) := by
      have hFtop : Tendsto (fun t => F (-t)) atBot (nhds (2 * F 0)) :=
        tendsto_F_atTop.comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp (hFtop.mul tendsto_H1_atBot)
    simpa using tendsto_P2_atBot.add hFnH
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := b)
    (fun t _ => hasDerivAt_P2_add_Fneg_H1 t) integrable_Rp_neg_mul_R.integrableOn ht0
  linarith

lemma tendsto_P2_atTop :
    Tendsto P2 atTop (nhds (∫ t : ℝ, Rp (-t) * R t)) := by
  have hint := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) integrable_Rp_neg_mul_R.integrableOn tendsto_id
  have hIic : Tendsto (fun b : ℝ => ∫ t in Iic b, Rp (-t) * R t) atTop
      (nhds (∫ t : ℝ, Rp (-t) * R t)) := by
    have hsplit : ∫ t : ℝ, Rp (-t) * R t =
        (∫ t in Iic (0 : ℝ), Rp (-t) * R t) + ∫ t in Ioi (0 : ℝ), Rp (-t) * R t := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi
          integrable_Rp_neg_mul_R.integrableOn integrable_Rp_neg_mul_R.integrableOn]
    rw [hsplit]
    have h1 := (tendsto_const_nhds (x := ∫ t in Iic (0 : ℝ), Rp (-t) * R t)).add hint
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    dsimp only [id_eq]
    rw [intervalIntegral.integral_of_le hb,
      ← setIntegral_union (Set.Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc
        integrable_Rp_neg_mul_R.integrableOn integrable_Rp_neg_mul_R.integrableOn,
      Set.Iic_union_Ioc_eq_Iic hb]
  have hsub := hIic.sub tendsto_F_neg_mul_H1_atTop
  rw [sub_zero] at hsub
  exact hsub.congr fun b => by linear_combination -(P2_add_Fneg_H1_eq b)

lemma total_gProd_two : total 2 (gProd 2) = ∫ t : ℝ, Rp (-t) * R t := by
  have hfold : (List.range (2 * 2 - 1)).reverse.foldl (fun F i => elim F (i + 1)) (gProd 2) =
      elim (elim (elim (gProd 2) 3) 2) 1 := rfl
  have h1 : ∀ s : ℕ → ℝ, elim (gProd 2) 3 s = Real.cos (s 0 ^ 2 - s 1 ^ 2) * Rp (s 2) := by
    intro s; unfold elim gProd
    have heq : (fun u => ∏ j ∈ Finset.range 2,
        Real.cos (Function.update s 3 u (2 * j) ^ 2 - Function.update s 3 u (2 * j + 1) ^ 2)) =
        fun u => Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - u ^ 2) := by
      ext u; simp [Finset.prod_range_succ]
    rw [heq]
    have ht : Tendsto (fun a : ℝ => ∫ u in a..(s 2), Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - u ^ 2))
        atBot (nhds (Real.cos (s 0 ^ 2 - s 1 ^ 2) * Rp (s 2))) := by
      have hsub := (tendsto_integral_eI (s 2))
      have hre : Tendsto (fun a : ℝ => ∫ u in a..(s 2), Real.cos (s 2 ^ 2 - u ^ 2))
          atBot (nhds (Rp (s 2))) := by
        have h' : Tendsto (fun a : ℝ => (eI (s 2) * starRingEnd ℂ (∫ u in a..(s 2), eI u)).re)
            atBot (nhds (Rp (s 2))) :=
          (Complex.continuous_re.comp (continuous_const.mul Complex.continuous_conj)).continuousAt.tendsto.comp hsub
        refine h'.congr fun a => ?_
        have hconj : starRingEnd ℂ (∫ u in a..(s 2), eI u) = ∫ u in a..(s 2), starRingEnd ℂ (eI u) :=
          conj_intervalIntegral (continuous_eI.intervalIntegrable a (s 2))
        rw [hconj, ← intervalIntegral.integral_const_mul]
        have hr : (∫ u in a..(s 2), eI (s 2) * starRingEnd ℂ (eI u)).re =
            ∫ u in a..(s 2), (eI (s 2) * starRingEnd ℂ (eI u)).re := by
          simpa using (Complex.reCLM.intervalIntegral_comp_comm
            ((continuous_const.mul (Complex.continuous_conj.comp continuous_eI)).intervalIntegrable a (s 2))).symm
        rw [hr]; refine intervalIntegral.integral_congr fun u _ => ?_
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_eI, im_eI, re_eI, im_eI, Real.cos_sub]; ring
      simpa [intervalIntegral.integral_const_mul] using hre.const_mul (Real.cos (s 0 ^ 2 - s 1 ^ 2))
    exact J_of_tendsto ht
  have h2 : ∀ s : ℕ → ℝ, elim (elim (gProd 2) 3) 2 s = Real.cos (s 0 ^ 2 - s 1 ^ 2) * R (s 1) := by
    intro s
    change J (fun u => elim (gProd 2) 3 (Function.update s 2 u)) (s (2 - 1)) = Real.cos (s 0 ^ 2 - s 1 ^ 2) * R (s 1)
    have heq : (fun u => elim (gProd 2) 3 (Function.update s 2 u)) =
        fun u => Real.cos (s 0 ^ 2 - s 1 ^ 2) * Rp u := by ext u; rw [h1]; simp
    rw [heq]; refine J_of_tendsto ?_
    have hR0 : Tendsto R atBot (nhds 0) := tendsto_R_atBot
    have ht := ((tendsto_const_nhds (x := R (s 1))).sub hR0).const_mul (Real.cos (s 0 ^ 2 - s 1 ^ 2))
    rw [sub_zero] at ht
    refine ht.congr fun a => ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_R u)
        (continuous_Rp.intervalIntegrable a (s 1))]
  have h3 : ∀ s : ℕ → ℝ, elim (elim (elim (gProd 2) 3) 2) 1 s = (eI (s 0) * H1 (s 0)).re := by
    intro s
    change J (fun u => elim (elim (gProd 2) 3) 2 (Function.update s 1 u)) (s (1 - 1)) = (eI (s 0) * H1 (s 0)).re
    have heq : (fun u => elim (elim (gProd 2) 3) 2 (Function.update s 1 u)) =
        fun u => Real.cos (s 0 ^ 2 - u ^ 2) * R u := by ext u; rw [h2]; simp
    rw [heq]; refine J_of_tendsto ?_
    have hH := MeasureTheory.intervalIntegral_tendsto_integral_Iic (s 0) (integrableOn_H1_integrand (s 0)) tendsto_id
    have ht : Tendsto (fun a : ℝ => (eI (s 0) * ∫ u in a..(s 0), starRingEnd ℂ (eI u) * (R u : ℂ)).re) atBot (nhds (eI (s 0) * H1 (s 0)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hH.const_mul (eI (s 0)))
    refine ht.congr fun a => ?_
    rw [← intervalIntegral.integral_const_mul]
    have hr : (∫ u in a..(s 0), eI (s 0) * (starRingEnd ℂ (eI u) * (R u : ℂ))).re =
        ∫ u in a..(s 0), (eI (s 0) * (starRingEnd ℂ (eI u) * (R u : ℂ))).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm
        ((continuous_const.mul ((Complex.continuous_conj.comp continuous_eI).mul
          (Complex.continuous_ofReal.comp continuous_R))).intervalIntegrable a (s 0))).symm
    rw [hr]; refine intervalIntegral.integral_congr fun u _ => ?_
    have : eI (s 0) * (starRingEnd ℂ (eI u) * (R u : ℂ)) = (R u : ℂ) * (eI (s 0) * starRingEnd ℂ (eI u)) := by ring
    rw [this, Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      re_eI, im_eI, re_eI, im_eI, Real.cos_sub]; ring
  have hJ : ∀ b : ℝ, J (fun x => elim (elim (elim (gProd 2) 3) 2) 1 (Function.update (fun _ => 0) 0 x)) b = P2 b := by
    intro b
    have heq : (fun x => elim (elim (elim (gProd 2) 3) 2) 1 (Function.update (fun _ => 0) 0 x)) =
        fun x => (eI x * H1 x).re := by ext x; rw [h3]; simp
    rw [heq]; refine J_of_tendsto ?_
    have ht := (tendsto_const_nhds (x := P2 b)).sub tendsto_P2_atBot
    rw [sub_zero] at ht
    refine ht.congr fun a => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_P2 x)
      ((Complex.continuous_re.comp (continuous_eI.mul continuous_H1)).intervalIntegrable a b)).symm
  unfold total; rw [hfold]
  simp only [hJ]
  exact tendsto_P2_atTop.limUnder_eq

lemma total_gProd_two_symm :
    total 2 (gProd 2) = 2 * (∫ t in Ioi (0 : ℝ), R t * Rp (-t)) - R 0 ^ 2 := by
  rw [total_gProd_two]
  have hsplit : ∫ t : ℝ, Rp (-t) * R t =
      (∫ t in Iic (0 : ℝ), Rp (-t) * R t) + ∫ t in Ioi (0 : ℝ), Rp (-t) * R t := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi
        integrable_Rp_neg_mul_R.integrableOn integrable_Rp_neg_mul_R.integrableOn]
  have hneg_ibp : ∫ t in Iic (0 : ℝ), Rp (-t) * R t =
      (∫ t in Ioi (0 : ℝ), R t * Rp (-t)) - R 0 ^ 2 := by
    -- d/dt [ -R(-t) * R(t) ] = Rp(-t)*R(t) - R(-t)*Rp(t)
    have hprod_deriv : ∀ t : ℝ,
        HasDerivAt (fun x => -R (-x) * R x) (Rp (-t) * R t - R (-t) * Rp t) t := fun t => by
      have h1 : HasDerivAt (fun x => -R (-x)) (Rp (-t)) t := by
        have h0 : HasDerivAt (R ∘ Neg.neg) (Rp (-t) * -1) t := (hasDerivAt_R (-t)).comp t (hasDerivAt_neg t)
        exact h0.neg.congr_deriv (by ring)
      exact (h1.mul (hasDerivAt_R t)).congr_deriv (by ring)
    have hint_sym : IntegrableOn (fun t : ℝ => R (-t) * Rp t) (Iic 0) := by
      have h1 : IntegrableOn (fun t : ℝ => R t * Rp (-t)) (Ici 0) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact integrable_Rp_neg_mul_R.integrableOn.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
      have h2 := h1.comp_neg
      rw [Set.neg_Ici, neg_zero] at h2
      exact h2.congr_fun (fun t _ => by simp) measurableSet_Iic
    have hlim0 : Tendsto (fun t => -R (-t) * R t) atBot (nhds 0) := by
      have hRtop : Tendsto (fun t => -R (-t)) atBot (nhds (-(‖2 * F 0‖ ^ 2 / 2))) := by
        have h0 := (((tendsto_F_atTop.comp tendsto_neg_atBot_atTop).norm.pow 2).div_const 2).neg
        exact h0.congr fun t => by simp [R_eq_norm_sq]
      simpa using hRtop.mul tendsto_R_atBot
    have hft := integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ => hprod_deriv t) (integrable_Rp_neg_mul_R.integrableOn.sub hint_sym) hlim0
    rw [integral_sub integrable_Rp_neg_mul_R.integrableOn hint_sym, neg_zero, sub_zero] at hft
    have hcomp : ∫ t in Iic (0 : ℝ), R (-t) * Rp t = ∫ t in Ioi (0 : ℝ), R t * Rp (-t) := by
      have hi : IntegrableOn (fun x : ℝ => R x * Rp (-x)) (Ioi 0) :=
        integrable_Rp_neg_mul_R.integrableOn.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
      have := integral_Iic_comp_neg (fun x : ℝ => R x * Rp (-x)) 0 hi
      simpa using this
    linarith
  have hcomm : ∫ t in Ioi (0 : ℝ), Rp (-t) * R t = ∫ t in Ioi (0 : ℝ), R t * Rp (-t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  linarith

lemma P2_le_total_add {b : ℝ} (hb : 0 ≤ b) :
    P2 b ≤ total 2 (gProd 2) + ‖F (-b)‖ * ‖H1 b‖ := by
  have h1 := P2_add_Fneg_H1_eq b
  have h2 : ∫ t in Iic b, Rp (-t) * R t ≤ ∫ t : ℝ, Rp (-t) * R t := by
    have hsplit : ∫ t : ℝ, Rp (-t) * R t =
        (∫ t in Iic b, Rp (-t) * R t) + ∫ t in Ioi b, Rp (-t) * R t := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := b),
        setIntegral_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi
          integrable_Rp_neg_mul_R.integrableOn integrable_Rp_neg_mul_R.integrableOn]
    have hnn : 0 ≤ ∫ t in Ioi b, Rp (-t) * R t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (Rp_nonneg_of_nonpos (by linarith [ht.out])) (R_nonneg t)
    linarith
  have h3 : -(F (-b) * H1 b).re ≤ ‖F (-b)‖ * ‖H1 b‖ := by
    have := neg_le_abs (F (-b) * H1 b).re
    calc -(F (-b) * H1 b).re ≤ |(F (-b) * H1 b).re| := this
      _ ≤ ‖F (-b) * H1 b‖ := Complex.abs_re_le_norm _
      _ = ‖F (-b)‖ * ‖H1 b‖ := norm_mul _ _
  rw [total_gProd_two]; linarith

-- Now H2 and P3 for n = 3!
lemma integrableOn_P2_Iic (t : ℝ) : IntegrableOn P2 (Iic t) := by
  have h1 : IntegrableOn P2 (Iic (-2 : ℝ)) := by
    have hmaj : IntegrableOn (fun u : ℝ => (3 / 16 : ℝ) * (|u| ^ 4)⁻¹) (Iic (-2)) :=
      (integrableOn_inv_abs_pow_Iic (by norm_num : (0 : ℝ) < 2) (k := 4) (by norm_num)).const_mul (3 / 16)
    refine hmaj.mono' continuous_P2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [Real.norm_eq_abs]
    have := abs_P2_le_neg_two hu
    have hsq : |u| ^ 4 = u ^ 4 := by
      calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
        _ = (u ^ 2) ^ 2 := by rw [sq_abs]
        _ = u ^ 4 := by ring
    rw [hsq]; linarith [show (3 / 16 : ℝ) * (u ^ 4)⁻¹ = 3 / (16 * u ^ 4) by ring]
  by_cases ht : t ≤ -2
  · exact h1.mono_set (Set.Iic_subset_Iic.mpr ht)
  · rw [← Set.Iic_union_Ioc_eq_Iic (le_of_not_ge ht)]
    exact h1.union continuous_P2.integrableOn_Ioc

lemma P2_bdd_on_Ici_zero : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |P2 t| ≤ M := by
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp tendsto_P2_atTop 1 zero_lt_one
  set T := max M0 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_P2.continuousOn (s := Icc 0 T))
  refine ⟨max 0 (max C (|∫ t : ℝ, Rp (-t) * R t| + 1)), le_max_left _ _, fun t ht => ?_⟩
  by_cases htT : t ≤ T
  · exact (show |P2 t| ≤ C by simpa [Real.norm_eq_abs] using hC t ⟨ht, htT⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 := hM0 t (le_trans (le_max_left M0 0) (le_of_not_ge htT))
    rw [Real.dist_eq] at h1
    have h2 : |P2 t| ≤ |∫ t : ℝ, Rp (-t) * R t| + 1 := by
      have := abs_sub_abs_le_abs_sub (P2 t) (∫ t : ℝ, Rp (-t) * R t); linarith
    exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))

lemma integrable_Rp_neg_mul_P2 : Integrable (fun t : ℝ => Rp (-t) * P2 t) := by
  obtain ⟨M, hMnn, hM⟩ := P2_bdd_on_Ici_zero
  have hneg : IntegrableOn (fun t : ℝ => Rp (-t) * P2 t) (Iic 0) := by
    refine ((integrableOn_P2_Iic 0).norm.const_mul (27 / 10 : ℝ)).mono'
      ((continuous_Rp.comp continuous_neg).mul continuous_P2 |>.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Rp_global_le (-t)) (abs_nonneg _)
  have hpos1 : IntegrableOn (fun t : ℝ => Rp (-t) * P2 t) (Ioc 0 1) :=
    ((continuous_Rp.comp continuous_neg).mul continuous_P2).integrableOn_Ioc
  have hpos2 : IntegrableOn (fun t : ℝ => Rp (-t) * P2 t) (Ioi 1) := by
    have hmaj : IntegrableOn (fun t : ℝ => ((1 / 2) * M : ℝ) * (t ^ 3)⁻¹) (Ioi 1) :=
      (integrableOn_inv_pow_Ioi zero_lt_one (k := 3) (by norm_num)).const_mul _
    refine hmaj.mono' ((continuous_Rp.comp continuous_neg).mul continuous_P2 |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have ht1 : 1 < t := ht.out
    have h1 := Rp_abs_le_neg (by linarith : -t < 0)
    rw [abs_of_neg (by linarith : -t < 0), neg_neg] at h1
    calc |Rp (-t)| * |P2 t| ≤ (1 / (2 * t ^ 3)) * M :=
          mul_le_mul h1 (hM t (by linarith)) (abs_nonneg _) (by positivity)
      _ = ((1 / 2) * M) * (t ^ 3)⁻¹ := by ring
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hneg.union (hpos1.union hpos2)

noncomputable def H2 (t : ℝ) : ℂ :=
  ∫ u in Iic t, starRingEnd ℂ (eI u) * (P2 u : ℂ)

lemma integrableOn_H2_integrand (t : ℝ) :
    IntegrableOn (fun u : ℝ => starRingEnd ℂ (eI u) * (P2 u : ℂ)) (Iic t) := by
  refine (integrableOn_P2_Iic t).norm.mono'
    ((Complex.continuous_conj.comp continuous_eI).mul (Complex.continuous_ofReal.comp continuous_P2)
      |>.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real]

lemma H2_eq_add_integral (a b : ℝ) :
    H2 b = H2 a + ∫ u in a..b, starRingEnd ℂ (eI u) * (P2 u : ℂ) := by
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic b (integrableOn_H2_integrand b) tendsto_id
  have h2 := (MeasureTheory.intervalIntegral_tendsto_integral_Iic a (integrableOn_H2_integrand a) tendsto_id).add
    (tendsto_const_nhds (x := ∫ u in a..b, starRingEnd ℂ (eI u) * (P2 u : ℂ)))
  have hc : Continuous (fun u : ℝ => starRingEnd ℂ (eI u) * (P2 u : ℂ)) :=
    (Complex.continuous_conj.comp continuous_eI).mul (Complex.continuous_ofReal.comp continuous_P2)
  exact tendsto_nhds_unique h1 (h2.congr fun x =>
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x a) (hc.intervalIntegrable a b))

lemma hasDerivAt_H2 (t : ℝ) : HasDerivAt H2 (starRingEnd ℂ (eI t) * (P2 t : ℂ)) t := by
  have hc : Continuous (fun u : ℝ => starRingEnd ℂ (eI u) * (P2 u : ℂ)) :=
    (Complex.continuous_conj.comp continuous_eI).mul (Complex.continuous_ofReal.comp continuous_P2)
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt).const_add (H2 0)
  have heq : (fun x => H2 0 + ∫ u in (0 : ℝ)..x, starRingEnd ℂ (eI u) * (P2 u : ℂ)) = H2 := by
    ext x; exact (H2_eq_add_integral 0 x).symm
  rwa [heq] at h

lemma continuous_H2 : Continuous H2 := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_H2 t).continuousAt

lemma tendsto_H2_atBot : Tendsto H2 atBot (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop)
  filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
  have ht0 : 0 < -t := by linarith
  calc ‖H2 t‖ ≤ ∫ u in Iic t, ‖starRingEnd ℂ (eI u) * (P2 u : ℂ)‖ := norm_integral_le_integral_norm _
    _ = ∫ u in Iic t, |P2 u| := by
        refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
        rw [norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∫ u in Iic (-(-t)), (|u| ^ 2)⁻¹ := by
        rw [neg_neg]
        refine setIntegral_mono_on (integrableOn_P2_Iic t).norm
          (by simpa [neg_neg] using integrableOn_inv_abs_pow_Iic ht0 (k := 2) (by norm_num))
          measurableSet_Iic fun u hu => ?_
        have hu2 : u ≤ -2 := le_trans hu ht
        have h1 := abs_P2_le_neg_two hu2
        have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
        have hle : 3 / (16 * u ^ 4) ≤ (u ^ 2)⁻¹ := by
          have hu4 : 0 < 16 * u ^ 4 := by
            have : 4 ≤ u ^ 2 := by nlinarith
            nlinarith
          rw [div_le_iff₀ hu4, inv_mul_eq_div]
          have hdiv : 16 * u ^ 4 / u ^ 2 = 16 * u ^ 2 := by
            rw [show 16 * u ^ 4 = (16 * u ^ 2) * u ^ 2 by ring, mul_div_cancel_right₀ _ (by nlinarith [hu2] : u ^ 2 ≠ 0)]
          rw [hdiv]; nlinarith
        rw [hsq]; exact h1.trans hle
    _ = (-t)⁻¹ := by rw [integral_inv_abs_pow_Iic ht0 (k := 2) (by norm_num)]; norm_num

lemma tendsto_F_neg_mul_H2_atTop : Tendsto (fun b : ℝ => (F (-b) * H2 b).re) atTop (nhds 0) := by
  obtain ⟨M, hMnn, hM⟩ := P2_bdd_on_Ici_zero
  -- By IBP on [1, b]: ||H2 b|| <= C1 + C2 * log b + C3 * (log b)^2
  set C1 : ℝ := ‖H2 1‖ + 2 * M
  set C2 : ℝ := ‖H1 1‖ + 15
  have hH2_bnd : ∀ b : ℝ, 1 ≤ b → ‖H2 b‖ ≤ C1 + C2 * Real.log b + (3 / 2) * Real.log b ^ 2 := by
    intro b hb
    have hderiv_negF : ∀ u : ℝ, HasDerivAt (fun x => -starRingEnd ℂ (F (-x))) (starRingEnd ℂ (eI u)) u := fun u => by
      have h1 : HasDerivAt (fun x => F (-x)) (-eI (-u)) u := hasDerivAt_F_neg u
      exact (hasDerivAt_conj h1).neg.congr_deriv (by simp [eI_neg])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 : ℝ)) (b := b)
      (u := fun x => (P2 x : ℂ)) (u' := fun x => (((eI x * H1 x).re : ℝ) : ℂ))
      (v := fun x => -starRingEnd ℂ (F (-x))) (v' := fun x => starRingEnd ℂ (eI x))
      (fun x _ => (hasDerivAt_P2 x).ofReal_comp) (fun x _ => hderiv_negF x)
      (Continuous.intervalIntegrable (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (continuous_eI.mul continuous_H1))) 1 b)
      (Continuous.intervalIntegrable (Complex.continuous_conj.comp continuous_eI) 1 b)
    have hcomm : ∫ x in (1 : ℝ)..b, starRingEnd ℂ (eI x) * (P2 x : ℂ) =
        ∫ x in (1 : ℝ)..b, (P2 x : ℂ) * starRingEnd ℂ (eI x) :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [H2_eq_add_integral 1 b, hcomm, hibp]
    have hrem : ‖∫ x in (1 : ℝ)..b, (((eI x * H1 x).re : ℝ) : ℂ) * (-starRingEnd ℂ (F (-x)))‖ ≤
        C2 * Real.log b + (3 / 2) * Real.log b ^ 2 := by
      calc _ ≤ ∫ x in (1 : ℝ)..b, ‖(((eI x * H1 x).re : ℝ) : ℂ) * (-starRingEnd ℂ (F (-x)))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hb
        _ ≤ ∫ x in (1 : ℝ)..b, (C2 * x⁻¹ + 3 * (Real.log x * x⁻¹)) := by
            refine intervalIntegral.integral_mono_on hb
              (Continuous.intervalIntegrable ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_eI.mul continuous_H1))).mul (Complex.continuous_conj.comp (continuous_F.comp continuous_neg)).neg).norm 1 b)
              (ContinuousOn.intervalIntegrable_of_Icc hb
                ((continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))).add
                  (continuousOn_const.mul ((Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)).mul
                    (continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))))))
              fun x hx => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_conj]
            have h1 : |(eI x * H1 x).re| ≤ ‖H1 x‖ := by
              calc |(eI x * H1 x).re| ≤ ‖eI x * H1 x‖ := Complex.abs_re_le_norm _
                _ = ‖H1 x‖ := by rw [norm_mul, norm_eI, one_mul]
            have h2 := h1.trans (norm_H1_log_bound hx.1)
            have hF := norm_F_le_inv (by linarith [hx.1] : -x ≤ -1)
            rw [abs_of_neg (by linarith [hx.1]), neg_neg, one_div] at hF
            calc |(eI x * H1 x).re| * ‖F (-x)‖ ≤ (C2 + 3 * Real.log x) * x⁻¹ :=
                  mul_le_mul h2 hF (norm_nonneg _) (by
                    have : 0 ≤ Real.log x := Real.log_nonneg hx.1; positivity)
              _ = C2 * x⁻¹ + 3 * (Real.log x * x⁻¹) := by ring
        _ = C2 * Real.log b + (3 / 2) * Real.log b ^ 2 := by
            have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun x => C2 * Real.log x + (3 / 2) * Real.log x ^ 2)
              (f' := fun x => C2 * x⁻¹ + 3 * (Real.log x * x⁻¹)) (a := 1) (b := b)
              (fun x hx => by
                rw [uIcc_of_le hb] at hx
                have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
                have hlog := Real.hasDerivAt_log hx0
                have hsq := (hlog.pow 2).const_mul (3 / 2 : ℝ)
                exact ((hlog.const_mul C2).add hsq).congr_deriv (by simp; ring))
              (ContinuousOn.intervalIntegrable_of_Icc hb
                ((continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))).add
                  (continuousOn_const.mul ((Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)).mul
                    (continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))))))
            simpa [Real.log_one] using hft
    have hbb : ‖(P2 b : ℂ) * (-starRingEnd ℂ (F (-b)))‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_conj]
      have hF := norm_F_le_inv (by linarith : -b ≤ -1)
      rw [abs_of_neg (by linarith), neg_neg] at hF
      have hF1 : ‖F (-b)‖ ≤ 1 := hF.trans (div_le_one_of_le₀ hb (by linarith))
      simpa using mul_le_mul (hM b (by linarith)) hF1 (norm_nonneg _) hMnn
    have hb1 : ‖(P2 1 : ℂ) * (-starRingEnd ℂ (F (-1)))‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_conj]
      have hF := norm_F_le_inv (le_refl (-1 : ℝ))
      rw [abs_of_neg (by norm_num), neg_neg, div_one] at hF
      simpa using mul_le_mul (hM 1 zero_le_one) hF (norm_nonneg _) hMnn
    have htri := norm_add_le (H2 1) ((P2 b : ℂ) * (-starRingEnd ℂ (F (-b))) -
      (P2 1 : ℂ) * (-starRingEnd ℂ (F (-1))) -
      ∫ x in (1 : ℝ)..b, (((eI x * H1 x).re : ℝ) : ℂ) * (-starRingEnd ℂ (F (-x))))
    have htri2 := norm_sub_le ((P2 b : ℂ) * (-starRingEnd ℂ (F (-b))) -
      (P2 1 : ℂ) * (-starRingEnd ℂ (F (-1))))
      (∫ x in (1 : ℝ)..b, (((eI x * H1 x).re : ℝ) : ℂ) * (-starRingEnd ℂ (F (-x))))
    have htri3 := norm_sub_le ((P2 b : ℂ) * (-starRingEnd ℂ (F (-b))))
      ((P2 1 : ℂ) * (-starRingEnd ℂ (F (-1))))
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun b : ℝ => C1 * b⁻¹ + C2 * (Real.log b / b) + (3 / 2) * (Real.log b ^ 2 / b)) atTop (nhds 0) := by
    have h1 : Tendsto (fun b : ℝ => C1 * b⁻¹) atTop (nhds 0) := by simpa using tendsto_inv_atTop_zero.const_mul C1
    have h2 : Tendsto (fun b : ℝ => C2 * (Real.log b / b)) atTop (nhds 0) := by
      simpa [Real.rpow_one] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul C2
    have h3 : Tendsto (fun b : ℝ => (3 / 2 : ℝ) * (Real.log b ^ 2 / b)) atTop (nhds 0) := by
      simpa [Real.rpow_one] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul (3 / 2 : ℝ)
    simpa using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  rw [Real.norm_eq_abs]
  have hF := norm_F_le_inv (by linarith : -b ≤ -1)
  rw [abs_of_neg (by linarith), neg_neg] at hF
  calc |(F (-b) * H2 b).re| ≤ ‖F (-b) * H2 b‖ := Complex.abs_re_le_norm _
    _ = ‖F (-b)‖ * ‖H2 b‖ := norm_mul _ _
    _ ≤ (1 / b) * (C1 + C2 * Real.log b + (3 / 2) * Real.log b ^ 2) :=
        mul_le_mul hF (hH2_bnd b hb) (norm_nonneg _) (by positivity)
    _ = C1 * b⁻¹ + C2 * (Real.log b / b) + (3 / 2) * (Real.log b ^ 2 / b) := by ring

noncomputable def P3 (t : ℝ) : ℝ :=
  -(F (-t) * H2 t).re + ∫ u in Iic t, Rp (-u) * P2 u

lemma hasDerivAt_P3 (t : ℝ) : HasDerivAt P3 ((eI t * H2 t).re) t := by
  have hFn : HasDerivAt (fun x => F (-x)) (-eI (-t)) t := hasDerivAt_F_neg t
  have h1 := (hasDerivAt_re (hFn.mul (hasDerivAt_H2 t))).neg
  have hc : Continuous (fun u : ℝ => Rp (-u) * P2 u) :=
    (continuous_Rp.comp continuous_neg).mul continuous_P2
  have hI : HasDerivAt (fun x => ∫ u in Iic x, Rp (-u) * P2 u) (Rp (-t) * P2 t) t := by
    have h0 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt).const_add
      (∫ u in Iic (0 : ℝ), Rp (-u) * P2 u)
    have heq : (fun x => (∫ u in Iic (0 : ℝ), Rp (-u) * P2 u) + ∫ u in (0 : ℝ)..x, Rp (-u) * P2 u) =
        fun x => ∫ u in Iic x, Rp (-u) * P2 u := by
      ext x
      have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic x integrable_Rp_neg_mul_P2.integrableOn tendsto_id
      have h2 := (MeasureTheory.intervalIntegral_tendsto_integral_Iic 0 integrable_Rp_neg_mul_P2.integrableOn tendsto_id).add
        (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..x, Rp (-u) * P2 u))
      exact (tendsto_nhds_unique h1 (h2.congr fun a =>
        intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 x))).symm
    rwa [heq] at h0
  have h := h1.add hI
  refine h.congr_deriv ?_
  rw [Complex.add_re, neg_mul, Complex.neg_re, eI_neg]
  have heq : (F (-t) * (starRingEnd ℂ (eI t) * (P2 t : ℂ))).re = Rp (-t) * P2 t := by
    have hassoc : F (-t) * (starRingEnd ℂ (eI t) * (P2 t : ℂ)) = (P2 t : ℂ) * (F (-t) * starRingEnd ℂ (eI t)) := by ring
    rw [hassoc, Complex.re_ofReal_mul, mul_comm]
    congr 1
    have hconj := (Complex.conj_re (F (-t) * starRingEnd ℂ (eI t))).symm
    rw [hconj, map_mul, Complex.conj_conj, mul_comm, ← eI_neg t]; rfl
  linarith

lemma tendsto_P3_atBot : Tendsto P3 atBot (nhds 0) := by
  have h1 : Tendsto (fun t => -(F (-t) * H2 t).re) atBot (nhds 0) := by
    have hFtop : Tendsto (fun t => F (-t)) atBot (nhds (2 * F 0)) :=
      tendsto_F_atTop.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp (hFtop.mul tendsto_H2_atBot)).neg
  have h2 : Tendsto (fun t => ∫ u in Iic t, Rp (-u) * P2 u) atBot (nhds 0) := by
    have hc : Continuous (fun u : ℝ => Rp (-u) * P2 u) :=
      (continuous_Rp.comp continuous_neg).mul continuous_P2
    have h0 := MeasureTheory.intervalIntegral_tendsto_integral_Iic (0 : ℝ) integrable_Rp_neg_mul_P2.integrableOn tendsto_id
    have hsub := (tendsto_const_nhds (x := ∫ u in Iic (0 : ℝ), Rp (-u) * P2 u)).sub h0
    rw [sub_self] at hsub
    refine hsub.congr fun t => ?_
    have hsplit : ∫ u in Iic (0 : ℝ), Rp (-u) * P2 u =
        (∫ u in Iic t, Rp (-u) * P2 u) + ∫ u in t..(0 : ℝ), Rp (-u) * P2 u := by
      have ha := MeasureTheory.intervalIntegral_tendsto_integral_Iic 0 integrable_Rp_neg_mul_P2.integrableOn tendsto_id
      have hb := (MeasureTheory.intervalIntegral_tendsto_integral_Iic t integrable_Rp_neg_mul_P2.integrableOn tendsto_id).add
        (tendsto_const_nhds (x := ∫ u in t..(0 : ℝ), Rp (-u) * P2 u))
      exact tendsto_nhds_unique ha (hb.congr fun a =>
        intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a t) (hc.intervalIntegrable t 0))
    dsimp only [id_eq]; linarith
  have hsum : Tendsto (fun t => -(F (-t) * H2 t).re + ∫ u in Iic t, Rp (-u) * P2 u) atBot (nhds 0) := by
    simpa using h1.add h2
  exact hsum

lemma tendsto_P3_atTop : Tendsto P3 atTop (nhds (∫ t : ℝ, Rp (-t) * P2 t)) := by
  have hint := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) integrable_Rp_neg_mul_P2.integrableOn tendsto_id
  have hIic : Tendsto (fun b : ℝ => ∫ t in Iic b, Rp (-t) * P2 t) atTop
      (nhds (∫ t : ℝ, Rp (-t) * P2 t)) := by
    have hsplit : ∫ t : ℝ, Rp (-t) * P2 t =
        (∫ t in Iic (0 : ℝ), Rp (-t) * P2 t) + ∫ t in Ioi (0 : ℝ), Rp (-t) * P2 t := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi
          integrable_Rp_neg_mul_P2.integrableOn integrable_Rp_neg_mul_P2.integrableOn]
    rw [hsplit]
    have h1 := (tendsto_const_nhds (x := ∫ t in Iic (0 : ℝ), Rp (-t) * P2 t)).add hint
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    dsimp only [id_eq]
    rw [intervalIntegral.integral_of_le hb,
      ← setIntegral_union (Set.Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc
        integrable_Rp_neg_mul_P2.integrableOn integrable_Rp_neg_mul_P2.integrableOn,
      Set.Iic_union_Ioc_eq_Iic hb]
  have hsum : Tendsto (fun t => -(F (-t) * H2 t).re + ∫ u in Iic t, Rp (-u) * P2 u) atTop (nhds (∫ t : ℝ, Rp (-t) * P2 t)) := by
    simpa using tendsto_F_neg_mul_H2_atTop.neg.add hIic
  exact hsum

lemma total_gProd_three : total 3 (gProd 3) = ∫ t : ℝ, Rp (-t) * P2 t := by
  have hfold : (List.range (2 * 3 - 1)).reverse.foldl (fun F i => elim F (i + 1)) (gProd 3) =
      elim (elim (elim (elim (elim (gProd 3) 5) 4) 3) 2) 1 := rfl
  have h1 : ∀ s : ℕ → ℝ, elim (gProd 3) 5 s =
      Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - s 3 ^ 2) * Rp (s 4) := by
    intro s; unfold elim gProd
    have heq : (fun u => ∏ j ∈ Finset.range 3,
        Real.cos (Function.update s 5 u (2 * j) ^ 2 - Function.update s 5 u (2 * j + 1) ^ 2)) =
        fun u => (Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - s 3 ^ 2)) * Real.cos (s 4 ^ 2 - u ^ 2) := by
      ext u; simp [Finset.prod_range_succ]
    rw [heq]; refine J_of_tendsto ?_
    have hre : Tendsto (fun a : ℝ => ∫ u in a..(s 4), Real.cos (s 4 ^ 2 - u ^ 2)) atBot (nhds (Rp (s 4))) := by
      have h' : Tendsto (fun a : ℝ => (eI (s 4) * starRingEnd ℂ (∫ u in a..(s 4), eI u)).re) atBot (nhds (Rp (s 4))) :=
        (Complex.continuous_re.comp (continuous_const.mul Complex.continuous_conj)).continuousAt.tendsto.comp (tendsto_integral_eI (s 4))
      refine h'.congr fun a => ?_
      have hconj : starRingEnd ℂ (∫ u in a..(s 4), eI u) = ∫ u in a..(s 4), starRingEnd ℂ (eI u) :=
        conj_intervalIntegral (continuous_eI.intervalIntegrable a (s 4))
      rw [hconj, ← intervalIntegral.integral_const_mul]
      have hr : (∫ u in a..(s 4), eI (s 4) * starRingEnd ℂ (eI u)).re =
          ∫ u in a..(s 4), (eI (s 4) * starRingEnd ℂ (eI u)).re := by
        simpa using (Complex.reCLM.intervalIntegral_comp_comm
          ((continuous_const.mul (Complex.continuous_conj.comp continuous_eI)).intervalIntegrable a (s 4))).symm
      rw [hr]; refine intervalIntegral.integral_congr fun u _ => ?_
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_eI, im_eI, re_eI, im_eI, Real.cos_sub]; ring
    simpa [intervalIntegral.integral_const_mul] using
      hre.const_mul (Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - s 3 ^ 2))
  have h2 : ∀ s : ℕ → ℝ, elim (elim (gProd 3) 5) 4 s =
      Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - s 3 ^ 2) * R (s 3) := by
    intro s
    change J (fun u => elim (gProd 3) 5 (Function.update s 4 u)) (s (4 - 1)) = _
    have heq : (fun u => elim (gProd 3) 5 (Function.update s 4 u)) =
        fun u => (Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - s 3 ^ 2)) * Rp u := by
      ext u; rw [h1]; simp
    rw [heq]; refine J_of_tendsto ?_
    have hR0 : Tendsto R atBot (nhds 0) := tendsto_R_atBot
    have ht := ((tendsto_const_nhds (x := R (s 3))).sub hR0).const_mul
      (Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - s 3 ^ 2))
    rw [sub_zero] at ht
    refine ht.congr fun a => ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_R u)
        (continuous_Rp.intervalIntegrable a (s 3))]
  have h3 : ∀ s : ℕ → ℝ, elim (elim (elim (gProd 3) 5) 4) 3 s =
      Real.cos (s 0 ^ 2 - s 1 ^ 2) * (eI (s 2) * H1 (s 2)).re := by
    intro s
    change J (fun u => elim (elim (gProd 3) 5) 4 (Function.update s 3 u)) (s (3 - 1)) = _
    have heq : (fun u => elim (elim (gProd 3) 5) 4 (Function.update s 3 u)) =
        fun u => Real.cos (s 0 ^ 2 - s 1 ^ 2) * (Real.cos (s 2 ^ 2 - u ^ 2) * R u) := by
      ext u; rw [h2]; simp [mul_assoc]
    rw [heq]; refine J_of_tendsto ?_
    have hH := MeasureTheory.intervalIntegral_tendsto_integral_Iic (s 2) (integrableOn_H1_integrand (s 2)) tendsto_id
    have ht : Tendsto (fun a : ℝ => (eI (s 2) * ∫ u in a..(s 2), starRingEnd ℂ (eI u) * (R u : ℂ)).re) atBot (nhds (eI (s 2) * H1 (s 2)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hH.const_mul (eI (s 2)))
    have ht2 := ht.const_mul (Real.cos (s 0 ^ 2 - s 1 ^ 2))
    refine ht2.congr fun a => ?_
    rw [intervalIntegral.integral_const_mul]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    have hr : (∫ u in a..(s 2), eI (s 2) * (starRingEnd ℂ (eI u) * (R u : ℂ))).re =
        ∫ u in a..(s 2), (eI (s 2) * (starRingEnd ℂ (eI u) * (R u : ℂ))).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm
        ((continuous_const.mul ((Complex.continuous_conj.comp continuous_eI).mul
          (Complex.continuous_ofReal.comp continuous_R))).intervalIntegrable a (s 2))).symm
    rw [hr]; refine intervalIntegral.integral_congr fun u _ => ?_
    have : eI (s 2) * (starRingEnd ℂ (eI u) * (R u : ℂ)) = (R u : ℂ) * (eI (s 2) * starRingEnd ℂ (eI u)) := by ring
    rw [this, Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      re_eI, im_eI, re_eI, im_eI, Real.cos_sub]; ring
  have h4 : ∀ s : ℕ → ℝ, elim (elim (elim (elim (gProd 3) 5) 4) 3) 2 s =
      Real.cos (s 0 ^ 2 - s 1 ^ 2) * P2 (s 1) := by
    intro s
    change J (fun u => elim (elim (elim (gProd 3) 5) 4) 3 (Function.update s 2 u)) (s (2 - 1)) = _
    have heq : (fun u => elim (elim (elim (gProd 3) 5) 4) 3 (Function.update s 2 u)) =
        fun u => Real.cos (s 0 ^ 2 - s 1 ^ 2) * (eI u * H1 u).re := by ext u; rw [h3]; simp
    rw [heq]; refine J_of_tendsto ?_
    have ht := ((tendsto_const_nhds (x := P2 (s 1))).sub tendsto_P2_atBot).const_mul (Real.cos (s 0 ^ 2 - s 1 ^ 2))
    rw [sub_zero] at ht
    refine ht.congr fun a => ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_P2 u)
        ((Complex.continuous_re.comp (continuous_eI.mul continuous_H1)).intervalIntegrable a (s 1))]
  have h5 : ∀ s : ℕ → ℝ, elim (elim (elim (elim (elim (gProd 3) 5) 4) 3) 2) 1 s =
      (eI (s 0) * H2 (s 0)).re := by
    intro s
    change J (fun u => elim (elim (elim (elim (gProd 3) 5) 4) 3) 2 (Function.update s 1 u)) (s (1 - 1)) = _
    have heq : (fun u => elim (elim (elim (elim (gProd 3) 5) 4) 3) 2 (Function.update s 1 u)) =
        fun u => Real.cos (s 0 ^ 2 - u ^ 2) * P2 u := by ext u; rw [h4]; simp
    rw [heq]; refine J_of_tendsto ?_
    have hH := MeasureTheory.intervalIntegral_tendsto_integral_Iic (s 0) (integrableOn_H2_integrand (s 0)) tendsto_id
    have ht : Tendsto (fun a : ℝ => (eI (s 0) * ∫ u in a..(s 0), starRingEnd ℂ (eI u) * (P2 u : ℂ)).re) atBot (nhds (eI (s 0) * H2 (s 0)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hH.const_mul (eI (s 0)))
    refine ht.congr fun a => ?_
    rw [← intervalIntegral.integral_const_mul]
    have hr : (∫ u in a..(s 0), eI (s 0) * (starRingEnd ℂ (eI u) * (P2 u : ℂ))).re =
        ∫ u in a..(s 0), (eI (s 0) * (starRingEnd ℂ (eI u) * (P2 u : ℂ))).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm
        ((continuous_const.mul ((Complex.continuous_conj.comp continuous_eI).mul
          (Complex.continuous_ofReal.comp continuous_P2))).intervalIntegrable a (s 0))).symm
    rw [hr]; refine intervalIntegral.integral_congr fun u _ => ?_
    have : eI (s 0) * (starRingEnd ℂ (eI u) * (P2 u : ℂ)) = (P2 u : ℂ) * (eI (s 0) * starRingEnd ℂ (eI u)) := by ring
    rw [this, Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      re_eI, im_eI, re_eI, im_eI, Real.cos_sub]; ring
  have hJ : ∀ b : ℝ, J (fun x => elim (elim (elim (elim (elim (gProd 3) 5) 4) 3) 2) 1
      (Function.update (fun _ => 0) 0 x)) b = P3 b := by
    intro b
    have heq : (fun x => elim (elim (elim (elim (elim (gProd 3) 5) 4) 3) 2) 1
        (Function.update (fun _ => 0) 0 x)) = fun x => (eI x * H2 x).re := by ext x; rw [h5]; simp
    rw [heq]; refine J_of_tendsto ?_
    have ht := (tendsto_const_nhds (x := P3 b)).sub tendsto_P3_atBot
    rw [sub_zero] at ht
    refine ht.congr fun a => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_P3 x)
      ((Complex.continuous_re.comp (continuous_eI.mul continuous_H2)).intervalIntegrable a b)).symm
  unfold total; rw [hfold]
  simp only [hJ]
  exact tendsto_P3_atTop.limUnder_eq

lemma total_gProd_three_le_tails :
    total 3 (gProd 3) ≤ (∫ t in (-5 / 2 : ℝ)..(5 / 2 : ℝ), Rp (-t) * P2 t) +
      R (-5 / 2) * total 2 (gProd 2) + 108 / 10000 +
      (‖H1 (5 / 2)‖ * 4 / 375 + 148 / 1000) := by
  set T : ℝ := 5 / 2
  have hT : 0 < T := by positivity
  rw [total_gProd_three]
  have hsplit : ∫ t : ℝ, Rp (-t) * P2 t =
      (∫ t in Iic (-T), Rp (-t) * P2 t) + (∫ t in (-T)..T, Rp (-t) * P2 t) +
        (∫ t in Ioi T, Rp (-t) * P2 t) := by
    have h1 : ∫ t : ℝ, Rp (-t) * P2 t =
        (∫ t in Iic T, Rp (-t) * P2 t) + ∫ t in Ioi T, Rp (-t) * P2 t := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := T),
        setIntegral_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi
          integrable_Rp_neg_mul_P2.integrableOn integrable_Rp_neg_mul_P2.integrableOn]
    have h2 : ∫ t in Iic T, Rp (-t) * P2 t =
        (∫ t in Iic (-T), Rp (-t) * P2 t) + ∫ t in Ioc (-T) T, Rp (-t) * P2 t := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc
        integrable_Rp_neg_mul_P2.integrableOn integrable_Rp_neg_mul_P2.integrableOn,
        Set.Iic_union_Ioc_eq_Iic (by linarith)]
    rw [h1, h2, intervalIntegral.integral_of_le (by linarith)]
  rw [hsplit]
  -- Negative tail: (-infty, -5/2]
  have hneg : ∫ t in Iic (-T), Rp (-t) * P2 t ≤ 108 / 10000 := by
    calc ∫ t in Iic (-T), Rp (-t) * P2 t
        ≤ ∫ t in Iic (-T), |Rp (-t) * P2 t| :=
          setIntegral_mono_on integrable_Rp_neg_mul_P2.integrableOn
            integrable_Rp_neg_mul_P2.integrableOn.norm measurableSet_Iic fun t _ => le_abs_self _
      _ ≤ ∫ t in Iic (-T), ((27 / 10) * (3 / 16) : ℝ) * (|t| ^ 4)⁻¹ := by
          refine setIntegral_mono_on integrable_Rp_neg_mul_P2.integrableOn.norm
            ((integrableOn_inv_abs_pow_Iic hT (k := 4) (by norm_num)).const_mul _)
            measurableSet_Iic fun t ht => ?_
          rw [abs_mul]
          have h1 := Rp_global_le (-t)
          have h2 := abs_P2_le_neg_two (show t ≤ -2 by have hle : t ≤ -T := ht.out; simp only [T] at hle; linarith)
          have hsq : |t| ^ 4 = t ^ 4 := by
            calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
              _ = (t ^ 2) ^ 2 := by rw [sq_abs]
              _ = t ^ 4 := by ring
          calc |Rp (-t)| * |P2 t| ≤ (27 / 10) * (3 / (16 * t ^ 4)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            _ = ((27 / 10) * (3 / 16)) * (|t| ^ 4)⁻¹ := by rw [hsq]; ring
      _ = 108 / 10000 := by
          rw [integral_const_mul, integral_inv_abs_pow_Iic hT (k := 4) (by norm_num)]
          simp only [T]; norm_num
  -- Positive tail: (5/2, +infty)
  have hRp_int : IntegrableOn (fun t : ℝ => Rp (-t)) (Ioi T) := by
    have hmaj : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * (t ^ 3)⁻¹) (Ioi T) :=
      (integrableOn_inv_pow_Ioi hT (k := 3) (by norm_num)).const_mul (1 / 2)
    refine hmaj.mono' (continuous_Rp.comp continuous_neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    have ht' : T < t := ht.out
    have h1 := Rp_abs_le_neg (by linarith : -t < 0)
    rw [abs_of_neg (by linarith : -t < 0), neg_neg] at h1
    linarith [show (1 / 2 : ℝ) * (t ^ 3)⁻¹ = 1 / (2 * t ^ 3) by ring]
  have hRp_val : ∫ t in Ioi T, Rp (-t) = R (-T) := by
    have hd : ∀ t ∈ Ici T, HasDerivAt (fun x => -R (-x)) (Rp (-t)) t := fun t _ => by
      have h0 : HasDerivAt (R ∘ Neg.neg) (Rp (-t) * -1) t := (hasDerivAt_R (-t)).comp t (hasDerivAt_neg t)
      exact h0.neg.congr_deriv (by ring)
    have hlim : Tendsto (fun x => -R (-x)) atTop (nhds 0) := by
      simpa using (tendsto_R_atBot.comp tendsto_neg_atTop_atBot).neg
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hd hRp_int hlim
    linarith
  have hH1_lin : ∀ t ≥ T, ‖H1 t‖ ≤ ‖H1 T‖ + (37 / 10 : ℝ) * t := by
    intro t ht
    rw [H1_eq_add_integral T t]
    have hint : ‖∫ u in T..t, starRingEnd ℂ (eI u) * (R u : ℂ)‖ ≤ (37 / 10 : ℝ) * (t - T) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 37 / 10)
        (f := fun u => starRingEnd ℂ (eI u) * (R u : ℂ)) (a := T) (b := t) fun u _ => by
          rw [norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (R_nonneg u)]
          exact R_global_le u
      rw [abs_of_nonneg (by linarith)] at h; linarith
    calc ‖H1 T + ∫ u in T..t, starRingEnd ℂ (eI u) * (R u : ℂ)‖
        ≤ ‖H1 T‖ + ‖∫ u in T..t, starRingEnd ℂ (eI u) * (R u : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖H1 T‖ + (37 / 10) * (t - T) := by linarith
      _ ≤ ‖H1 T‖ + (37 / 10) * t := by nlinarith
  have hpos : ∫ t in Ioi T, Rp (-t) * P2 t ≤
      R (-T) * total 2 (gProd 2) + (‖H1 T‖ * 4 / 375 + 148 / 1000) := by
    have hmaj : IntegrableOn (fun t : ℝ => Rp (-t) * total 2 (gProd 2) +
        ((1 / 2) * ‖H1 T‖) * (t ^ 4)⁻¹ + ((1 / 2) * (37 / 10)) * (t ^ 3)⁻¹) (Ioi T) :=
      ((hRp_int.mul_const _).add ((integrableOn_inv_pow_Ioi hT (k := 4) (by norm_num)).const_mul _)).add
        ((integrableOn_inv_pow_Ioi hT (k := 3) (by norm_num)).const_mul _)
    have hle : ∫ t in Ioi T, Rp (-t) * P2 t ≤
        ∫ t in Ioi T, (Rp (-t) * total 2 (gProd 2) +
          ((1 / 2) * ‖H1 T‖) * (t ^ 4)⁻¹ + ((1 / 2) * (37 / 10)) * (t ^ 3)⁻¹) := by
      refine setIntegral_mono_on integrable_Rp_neg_mul_P2.integrableOn hmaj measurableSet_Ioi fun t ht => ?_
      have htT : T ≤ t := le_of_lt ht
      have hRp_nn : 0 ≤ Rp (-t) := Rp_nonneg_of_nonpos (by linarith)
      have hRp_ub : Rp (-t) ≤ 1 / (2 * t ^ 3) := by
        have h1 := Rp_abs_le_neg (by linarith : -t < 0)
        rw [abs_of_neg (by linarith : -t < 0), neg_neg] at h1
        exact (le_abs_self _).trans h1
      have hF_ub : ‖F (-t)‖ ≤ 1 / t := by
        have h1 := norm_F_le_inv (show -t ≤ -1 by simp only [T] at htT; linarith)
        rwa [abs_of_neg (by linarith : -t < 0), neg_neg] at h1
      have hP2 := P2_le_total_add (by linarith : 0 ≤ t)
      have h1 : Rp (-t) * P2 t ≤ Rp (-t) * total 2 (gProd 2) + Rp (-t) * (‖F (-t)‖ * ‖H1 t‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hP2 hRp_nn]
      have h2 : Rp (-t) * (‖F (-t)‖ * ‖H1 t‖) ≤
          (1 / (2 * t ^ 3)) * ((1 / t) * (‖H1 T‖ + (37 / 10) * t)) :=
        mul_le_mul hRp_ub (mul_le_mul hF_ub (hH1_lin t htT) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      have h3 : (1 / (2 * t ^ 3)) * ((1 / t) * (‖H1 T‖ + (37 / 10) * t)) =
          ((1 / 2) * ‖H1 T‖) * (t ^ 4)⁻¹ + ((1 / 2) * (37 / 10)) * (t ^ 3)⁻¹ := by
        have ht0 : t ≠ 0 := by linarith
        field_simp [ht0]
      linarith
    have heval : ∫ t in Ioi T, (Rp (-t) * total 2 (gProd 2) +
        ((1 / 2) * ‖H1 T‖) * (t ^ 4)⁻¹ + ((1 / 2) * (37 / 10)) * (t ^ 3)⁻¹) =
        R (-T) * total 2 (gProd 2) + (‖H1 T‖ * 4 / 375 + 148 / 1000) := by
      have hi1 : IntegrableOn (fun t : ℝ => Rp (-t) * total 2 (gProd 2)) (Ioi T) := hRp_int.mul_const _
      have hi2 : IntegrableOn (fun t : ℝ => ((1 / 2) * ‖H1 T‖) * (t ^ 4)⁻¹) (Ioi T) :=
        (integrableOn_inv_pow_Ioi hT (k := 4) (by norm_num)).const_mul _
      have hi3 : IntegrableOn (fun t : ℝ => ((1 / 2) * (37 / 10)) * (t ^ 3)⁻¹) (Ioi T) :=
        (integrableOn_inv_pow_Ioi hT (k := 3) (by norm_num)).const_mul _
      have hi12 : IntegrableOn (fun t : ℝ => Rp (-t) * total 2 (gProd 2) + ((1 / 2) * ‖H1 T‖) * (t ^ 4)⁻¹) (Ioi T) := hi1.add hi2
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_mul_const, hRp_val, integral_const_mul, integral_const_mul,
        integral_inv_pow_Ioi hT (k := 4) (by norm_num),
        integral_inv_pow_Ioi hT (k := 3) (by norm_num)]
      simp only [T]; norm_num; ring
    linarith
  linarith

/-! ### Part 6: Fixed-point Int certificate (S = 10^6, T = 5/2, N = 200) -/

def S : ℤ := 1000000
def Sn : ℕ := 1000000

lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp

lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

lemma hasDerivAt_cos_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (u ^ 2)) (-2 * x * Real.sin (x ^ 2)) x := by
  have h : HasDerivAt (Real.cos ∘ fun u : ℝ => u ^ 2) (-Real.sin (x ^ 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (Real.hasDerivAt_cos (x ^ 2)).comp x (hasDerivAt_pow 2 x)
  exact h.congr_deriv (by norm_num; ring)

lemma hasDerivAt_sin_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (u ^ 2)) (2 * x * Real.cos (x ^ 2)) x := by
  have h : HasDerivAt (Real.sin ∘ fun u : ℝ => u ^ 2) (Real.cos (x ^ 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (Real.hasDerivAt_sin (x ^ 2)).comp x (hasDerivAt_pow 2 x)
  exact h.congr_deriv (by norm_num; ring)

lemma and4_elim {a b c d : Bool} (h : (((a && b) && c) && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  exact ⟨h3.1, h3.2, h2.2, h1.2⟩

def ed (a : ℤ) (d : ℕ) : ℤ := a / (d : ℤ)
def cdiv (a : ℕ) (b : ℕ) : ℕ := (a + b - 1) / b

lemma ed_le (a : ℤ) {d : ℕ} (hd : 0 < d) : (ed a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  have h1 : (ed a d) * (d : ℤ) ≤ a := by
    have := Int.mul_ediv_add_emod a (d : ℤ)
    have hr := Int.emod_nonneg a (by omega : (d : ℤ) ≠ 0)
    unfold ed; nlinarith
  exact_mod_cast h1

lemma lt_ed_add_one (a : ℤ) {d : ℕ} (hd : 0 < d) : (a : ℝ) / (d : ℝ) < (ed a d : ℝ) + 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hd']
  have h1 : a < (ed a d + 1) * (d : ℤ) := by
    have := Int.mul_ediv_add_emod a (d : ℤ)
    have hr := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < (d : ℤ))
    unfold ed; nlinarith
  have h2 : (a : ℝ) < ((ed a d + 1) * (d : ℤ) : ℤ) := by exact_mod_cast h1
  push_cast at h2; linarith

lemma abs_sub_ed_le (a : ℤ) {d : ℕ} (hd : 0 < d) : |(a : ℝ) / (d : ℝ) - (ed a d : ℝ)| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [ed_le a hd, lt_ed_add_one a hd]

lemma le_cdiv (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h1 : a ≤ cdiv a b * b := by
    unfold cdiv
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hsub : a + b - 1 + 1 = a + b := Nat.sub_add_cancel (by omega)
    nlinarith
  exact_mod_cast h1

def Encl (x : ℝ) (c : ℤ) (e : ℕ) : Prop := |x - (c : ℝ) / (Sn : ℝ)| ≤ (e : ℝ) / (Sn : ℝ)

lemma Encl_add {x y : ℝ} {cx cy : ℤ} {ex ey : ℕ} (hx : Encl x cx ex) (hy : Encl y cy ey) :
    Encl (x + y) (cx + cy) (ex + ey) := by
  unfold Encl at *
  have : x + y - ((cx + cy : ℤ) : ℝ) / (Sn : ℝ) = (x - (cx : ℝ) / Sn) + (y - (cy : ℝ) / Sn) := by
    push_cast; ring
  rw [this]; push_cast; rw [add_div]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

lemma Encl_sub {x y : ℝ} {cx cy : ℤ} {ex ey : ℕ} (hx : Encl x cx ex) (hy : Encl y cy ey) :
    Encl (x - y) (cx - cy) (ex + ey) := by
  unfold Encl at *
  have : x - y - ((cx - cy : ℤ) : ℝ) / (Sn : ℝ) = (x - (cx : ℝ) / Sn) - (y - (cy : ℝ) / Sn) := by
    push_cast; ring
  rw [this]; push_cast; rw [add_div]
  exact (abs_sub _ _).trans (add_le_add hx hy)

lemma Encl_neg {x : ℝ} {c : ℤ} {e : ℕ} (hx : Encl x c e) : Encl (-x) (-c) e := by
  unfold Encl at *
  have : -x - ((-c : ℤ) : ℝ) / (Sn : ℝ) = -(x - (c : ℝ) / Sn) := by push_cast; ring
  rw [this, abs_neg]; exact hx

lemma Encl_two_mul {x : ℝ} {c : ℤ} {e : ℕ} (hx : Encl x c e) : Encl (2 * x) (2 * c) (2 * e) := by
  have h := Encl_add hx hx
  rw [show x + x = 2 * x by ring, show c + c = 2 * c by ring, show e + e = 2 * e by omega] at h
  exact h

lemma Encl_one : Encl 1 S 0 := by
  unfold Encl S Sn; norm_num

lemma Encl_div_nat {x : ℝ} {c : ℤ} {e : ℕ} (hx : Encl x c e) {d : ℕ} (hd : 0 < d) :
    Encl (x / (d : ℝ)) (ed c d) (cdiv e d + 1) := by
  unfold Encl at *
  have hS : (0 : ℝ) < (Sn : ℝ) := by unfold Sn; norm_num
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : |x / d - (c : ℝ) / (Sn : ℝ) / d| ≤ (e : ℝ) / (Sn : ℝ) / d := by
    rw [← sub_div, abs_div, abs_of_pos hd']
    exact div_le_div_of_nonneg_right hx (le_of_lt hd')
  have h2 : |(c : ℝ) / d - (ed c d : ℝ)| ≤ 1 := abs_sub_ed_le c hd
  have h3 : |(c : ℝ) / (Sn : ℝ) / d - (ed c d : ℝ) / (Sn : ℝ)| ≤ 1 / (Sn : ℝ) := by
    have : (c : ℝ) / (Sn : ℝ) / d - (ed c d : ℝ) / (Sn : ℝ) = ((c : ℝ) / d - (ed c d : ℝ)) / (Sn : ℝ) := by ring
    rw [this, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h2 (le_of_lt hS)
  have h4 : (e : ℝ) / (Sn : ℝ) / d ≤ (cdiv e d : ℝ) / (Sn : ℝ) := by
    rw [show (e : ℝ) / (Sn : ℝ) / d = ((e : ℝ) / d) / (Sn : ℝ) by ring]
    exact div_le_div_of_nonneg_right (le_cdiv e hd) (le_of_lt hS)
  have htri : |x / d - (ed c d : ℝ) / (Sn : ℝ)| ≤
      |x / d - (c : ℝ) / (Sn : ℝ) / d| + |(c : ℝ) / (Sn : ℝ) / d - (ed c d : ℝ) / (Sn : ℝ)| := by
    have := abs_add_le (x / d - (c : ℝ) / (Sn : ℝ) / d) ((c : ℝ) / (Sn : ℝ) / d - (ed c d : ℝ) / (Sn : ℝ))
    simpa [sub_add_sub_cancel] using this
  push_cast; rw [add_div]; linarith

lemma Encl_weaken {x : ℝ} {c : ℤ} {e1 e2 : ℕ} (h : Encl x c e1) (hle : e1 ≤ e2) : Encl x c e2 := by
  unfold Encl at *
  have hS : (0 : ℝ) < (Sn : ℝ) := by unfold Sn; norm_num
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hS))

lemma Encl_pert {x y : ℝ} {c : ℤ} {e d : ℕ} (hx : Encl x c e)
    (hd : |y - x| ≤ (d : ℝ) / (Sn : ℝ)) : Encl y c (e + d) := by
  unfold Encl at *
  push_cast; rw [add_div]
  have htri := abs_add_le (y - x) (x - (c : ℝ) / Sn)
  simpa [sub_add_sub_cancel] using htri.trans (by linarith)

def mulIv (x : ℤ) (ex : ℕ) (y : ℤ) (ey : ℕ) : ℤ × ℕ :=
  (ed (x * y) Sn, cdiv (x.natAbs * ey + y.natAbs * ex + ex * ey) Sn + 1)

lemma Encl_mulIv {x y : ℝ} {cx cy : ℤ} {ex ey : ℕ} (hx : Encl x cx ex) (hy : Encl y cy ey) :
    Encl (x * y) (mulIv cx ex cy ey).1 (mulIv cx ex cy ey).2 := by
  unfold Encl mulIv at *
  simp only
  have hS : (0 : ℝ) < (Sn : ℝ) := by unfold Sn; norm_num
  have hSn : 0 < Sn := by unfold Sn; norm_num
  set dx := x - (cx : ℝ) / Sn
  set dy := y - (cy : ℝ) / Sn
  have hprod : x * y - ((cx : ℝ) / Sn) * ((cy : ℝ) / Sn) =
      ((cx : ℝ) / Sn) * dy + ((cy : ℝ) / Sn) * dx + dx * dy := by
    simp only [dx, dy]; ring
  have h1 : |x * y - ((cx : ℝ) / Sn) * ((cy : ℝ) / Sn)| ≤
      (((cx.natAbs * ey + cy.natAbs * ex + ex * ey : ℕ) : ℝ) / Sn) / Sn := by
    rw [hprod]
    have ha : |((cx : ℝ) / Sn) * dy| ≤ (cx.natAbs : ℝ) * (ey : ℝ) / Sn ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos hS]
      have hcx : |(cx : ℝ)| = (cx.natAbs : ℝ) := abs_intCast_eq_natAbs cx
      rw [hcx]
      calc (cx.natAbs : ℝ) / Sn * |dy| ≤ (cx.natAbs : ℝ) / Sn * ((ey : ℝ) / Sn) :=
            mul_le_mul_of_nonneg_left hy (by positivity)
        _ = (cx.natAbs : ℝ) * (ey : ℝ) / Sn ^ 2 := by ring
    have hb : |((cy : ℝ) / Sn) * dx| ≤ (cy.natAbs : ℝ) * (ex : ℝ) / Sn ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos hS]
      have hcy : |(cy : ℝ)| = (cy.natAbs : ℝ) := abs_intCast_eq_natAbs cy
      rw [hcy]
      calc (cy.natAbs : ℝ) / Sn * |dx| ≤ (cy.natAbs : ℝ) / Sn * ((ex : ℝ) / Sn) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = (cy.natAbs : ℝ) * (ex : ℝ) / Sn ^ 2 := by ring
    have hc : |dx * dy| ≤ (ex : ℝ) * (ey : ℝ) / Sn ^ 2 := by
      rw [abs_mul]
      calc |dx| * |dy| ≤ ((ex : ℝ) / Sn) * ((ey : ℝ) / Sn) :=
            mul_le_mul hx hy (abs_nonneg _) (by positivity)
        _ = (ex : ℝ) * (ey : ℝ) / Sn ^ 2 := by ring
    have htri := abs_add_three (((cx : ℝ) / Sn) * dy) (((cy : ℝ) / Sn) * dx) (dx * dy)
    push_cast
    calc _ ≤ (cx.natAbs : ℝ) * ey / Sn ^ 2 + (cy.natAbs : ℝ) * ex / Sn ^ 2 + (ex : ℝ) * ey / Sn ^ 2 := by linarith
      _ = (((cx.natAbs : ℝ) * ey + (cy.natAbs : ℝ) * ex + (ex : ℝ) * ey) / Sn) / Sn := by ring
  have h2 : |((cx : ℝ) / Sn) * ((cy : ℝ) / Sn) - (ed (cx * cy) Sn : ℝ) / Sn| ≤ 1 / Sn := by
    have : ((cx : ℝ) / Sn) * ((cy : ℝ) / Sn) - (ed (cx * cy) Sn : ℝ) / Sn =
        (((cx * cy : ℤ) : ℝ) / Sn - (ed (cx * cy) Sn : ℝ)) / Sn := by push_cast; ring
    rw [this, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right (abs_sub_ed_le (cx * cy) hSn) (le_of_lt hS)
  have h3 := div_le_div_of_nonneg_right (le_cdiv (cx.natAbs * ey + cy.natAbs * ex + ex * ey) hSn) (le_of_lt hS)
  have htri := abs_add_le (x * y - ((cx : ℝ) / Sn) * ((cy : ℝ) / Sn))
    (((cx : ℝ) / Sn) * ((cy : ℝ) / Sn) - (ed (cx * cy) Sn : ℝ) / Sn)
  simp only [sub_add_sub_cancel] at htri
  push_cast; rw [add_div]; linarith

-- Elementary Taylor bounds for cos y and sin y on [0, 1] (100% self-contained!)
lemma cos_sin_taylor_ladder {x : ℝ} (hx : 0 ≤ x) :
    (0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) ∧
    (0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x) ∧
    (0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x) ∧
    (0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)) := by
  have h1 : ∀ u ≥ 0, 0 ≤ 1 - Real.cos u := fun u _ => by linarith [Real.cos_le_one u]
  have h2 : ∀ u ≥ 0, 0 ≤ u - Real.sin u := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => t - Real.sin t) (by simp)
      (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)) h1 hu
  have h3 : ∀ u ≥ 0, 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t) (by norm_num)
      (fun t => ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by norm_num; ring))
      h2 hu
  have h4 : ∀ u ≥ 0, 0 ≤ Real.sin u - (u - u ^ 3 / 6) := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) (by norm_num)
      (fun t => ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by norm_num; ring))
      h3 hu
  have h5 : ∀ u ≥ 0, 0 ≤ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) (by norm_num)
      (fun t => (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t))).congr_deriv (by norm_num; ring))
      h4 hu
  have h6 : ∀ u ≥ 0, 0 ≤ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by norm_num)
      (fun t => (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t))).congr_deriv (by norm_num; ring))
      h5 hu
  have h7 : ∀ u ≥ 0, 0 ≤ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (by norm_num)
      (fun t => ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by norm_num; ring))
      h6 hu
  have h8 : ∀ u ≥ 0, 0 ≤ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by norm_num)
      (fun t => ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by norm_num; ring))
      h7 hu
  have h9 : ∀ u ≥ 0, 0 ≤ (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t) (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by norm_num)
      (fun t => ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)).congr_deriv (by norm_num; ring))
      h8 hu
  have h10 : ∀ u ≥ 0, 0 ≤ (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t) (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t) (by norm_num)
      (fun t => ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
        ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)).congr_deriv (by norm_num; ring))
      h9 hu
  have h11 : ∀ u ≥ 0, 0 ≤ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800) := fun u hu =>
    nonneg_of_deriv_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)) (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t) (by norm_num)
      (fun t => ((Real.hasDerivAt_cos t).sub ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800))).congr_deriv (by norm_num; ring))
      h10 hu
  exact ⟨h8 x hx, h9 x hx, h10 x hx, h11 x hx⟩

lemma cos_taylor8 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320)| ≤ 1 / (Sn : ℝ) := by
  obtain ⟨_, h9, _, h11⟩ := cos_sin_taylor_ladder hy0
  have hy10 : y ^ 10 ≤ 1 := by
    calc y ^ 10 ≤ 1 ^ 10 := pow_le_pow_left₀ hy0 hy1 10
      _ = 1 := one_pow 10
  rw [abs_le]; unfold Sn; constructor <;> linarith

lemma sin_taylor7 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)| ≤ 3 / (Sn : ℝ) := by
  obtain ⟨h8, _, h10, _⟩ := cos_sin_taylor_ladder hy0
  have hy9 : y ^ 9 ≤ 1 := by
    calc y ^ 9 ≤ 1 ^ 9 := pow_le_pow_left₀ hy0 hy1 9
      _ = 1 := one_pow 9
  rw [abs_le]; unfold Sn; constructor <;> linarith

def dblCS (st : ℤ × ℕ × ℤ × ℕ) : ℤ × ℕ × ℤ × ℕ :=
  let (c, ec, s, es) := st
  let (cc, ecc) := mulIv c ec c ec
  let (sc, esc) := mulIv s es c ec
  (2 * cc - S, 2 * ecc, 2 * sc, 2 * esc)

lemma Encl_dblCS {θ : ℝ} {st : ℤ × ℕ × ℤ × ℕ}
    (hc : Encl (Real.cos θ) st.1 st.2.1) (hs : Encl (Real.sin θ) st.2.2.1 st.2.2.2) :
    Encl (Real.cos (2 * θ)) (dblCS st).1 (dblCS st).2.1 ∧
    Encl (Real.sin (2 * θ)) (dblCS st).2.2.1 (dblCS st).2.2.2 := by
  rcases st with ⟨c, ec, s, es⟩
  unfold dblCS; simp only
  constructor
  · have h1 := Encl_mulIv hc hc
    have h2 := Encl_sub (Encl_two_mul h1) Encl_one
    rw [add_zero] at h2
    have hcos : Real.cos (2 * θ) = 2 * (Real.cos θ * Real.cos θ) - 1 := by
      rw [Real.cos_two_mul]; ring
    rwa [hcos]
  · have h1 := Encl_mulIv hs hc
    have h2 := Encl_two_mul h1
    have hsin : Real.sin (2 * θ) = 2 * (Real.sin θ * Real.cos θ) := by
      rw [Real.sin_two_mul]; ring
    rwa [hsin]

def cosSinBase (y : ℤ) : ℤ × ℕ × ℤ × ℕ :=
  let (y2, e2) := mulIv y 1 y 1
  let (y3, e3) := mulIv y2 e2 y 1
  let (y4, e4) := mulIv y2 e2 y2 e2
  let (y5, e5) := mulIv y4 e4 y 1
  let (y6, e6) := mulIv y4 e4 y2 e2
  let (y7, e7) := mulIv y6 e6 y 1
  let (y8, e8) := mulIv y4 e4 y4 e4
  (S - ed y2 2 + ed y4 24 - ed y6 720 + ed y8 40320,
   cdiv e2 2 + 1 + (cdiv e4 24 + 1) + (cdiv e6 720 + 1) + (cdiv e8 40320 + 1) + 1,
   y - ed y3 6 + ed y5 120 - ed y7 5040,
   1 + (cdiv e3 6 + 1) + (cdiv e5 120 + 1) + (cdiv e7 5040 + 1) + 3)

def cosSinIv (yNum yDen : ℕ) : ℤ × ℕ × ℤ × ℕ :=
  dblCS (dblCS (dblCS (cosSinBase (ed ((yNum : ℤ) * S) yDen))))

lemma Encl_cosSinBase {y : ℝ} {yi : ℤ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hy_encl : Encl y yi 1) :
    let st := cosSinBase yi
    Encl (Real.cos y) st.1 st.2.1 ∧ Encl (Real.sin y) st.2.2.1 st.2.2.2 := by
  dsimp only [cosSinBase]
  have h2 := Encl_mulIv hy_encl hy_encl
  rcases hp2 : mulIv yi 1 yi 1 with ⟨y2, e2⟩
  rw [hp2] at h2; dsimp only at h2 ⊢
  have h3 := Encl_mulIv h2 hy_encl
  rcases hp3 : mulIv y2 e2 yi 1 with ⟨y3, e3⟩
  rw [hp3] at h3; dsimp only at h3 ⊢
  have h4 := Encl_mulIv h2 h2
  rcases hp4 : mulIv y2 e2 y2 e2 with ⟨y4, e4⟩
  rw [hp4] at h4; dsimp only at h4 ⊢
  have h5 := Encl_mulIv h4 hy_encl
  rcases hp5 : mulIv y4 e4 yi 1 with ⟨y5, e5⟩
  rw [hp5] at h5; dsimp only at h5 ⊢
  have h6 := Encl_mulIv h4 h2
  rcases hp6 : mulIv y4 e4 y2 e2 with ⟨y6, e6⟩
  rw [hp6] at h6; dsimp only at h6 ⊢
  have h7 := Encl_mulIv h6 hy_encl
  rcases hp7 : mulIv y6 e6 yi 1 with ⟨y7, e7⟩
  rw [hp7] at h7; dsimp only at h7 ⊢
  have h8 := Encl_mulIv h4 h4
  rcases hp8 : mulIv y4 e4 y4 e4 with ⟨y8, e8⟩
  rw [hp8] at h8; dsimp only at h8 ⊢
  constructor
  · have hp := Encl_add (Encl_sub (Encl_add (Encl_sub Encl_one (Encl_div_nat h2 (d := 2) (by norm_num)))
      (Encl_div_nat h4 (d := 24) (by norm_num))) (Encl_div_nat h6 (d := 720) (by norm_num))) (Encl_div_nat h8 (d := 40320) (by norm_num))
    rw [zero_add] at hp
    have hpoly : 1 - y * y / (2 : ℕ) + y * y * (y * y) / (24 : ℕ) - y * y * (y * y) * (y * y) / (720 : ℕ) +
        y * y * (y * y) * (y * y * (y * y)) / (40320 : ℕ) =
        1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 := by push_cast; ring
    rw [hpoly] at hp
    exact Encl_pert hp (by simpa using cos_taylor8 hy0 hy1)
  · have hp := Encl_sub (Encl_add (Encl_sub hy_encl (Encl_div_nat h3 (d := 6) (by norm_num)))
      (Encl_div_nat h5 (d := 120) (by norm_num))) (Encl_div_nat h7 (d := 5040) (by norm_num))
    have hpoly : y - y * y * y / (6 : ℕ) + y * y * (y * y) * y / (120 : ℕ) - y * y * (y * y) * (y * y) * y / (5040 : ℕ) =
        y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 := by push_cast; ring
    rw [hpoly] at hp
    exact Encl_pert hp (by simpa using sin_taylor7 hy0 hy1)

lemma Encl_cosSinIv {yNum yDen : ℕ} (hd : 0 < yDen) (hle : yNum ≤ yDen) :
    let st := cosSinIv yNum yDen
    Encl (Real.cos (8 * ((yNum : ℝ) / (yDen : ℝ)))) st.1 st.2.1 ∧
    Encl (Real.sin (8 * ((yNum : ℝ) / (yDen : ℝ)))) st.2.2.1 st.2.2.2 := by
  set y : ℝ := (yNum : ℝ) / (yDen : ℝ)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hle
  have hy_encl : Encl y (ed ((yNum : ℤ) * S) yDen) 1 := by
    unfold Encl
    have hS : (0 : ℝ) < (Sn : ℝ) := by unfold Sn; norm_num
    have h := abs_sub_ed_le ((yNum : ℤ) * S) hd
    have hrew : y - (ed ((yNum : ℤ) * S) yDen : ℝ) / (Sn : ℝ) =
        (((yNum : ℤ) * S : ℤ) / (yDen : ℝ) - (ed ((yNum : ℤ) * S) yDen : ℝ)) / (Sn : ℝ) := by
      simp only [y, S, Sn]; push_cast; field_simp [hS.ne']
    rw [hrew, abs_div, abs_of_pos hS]
    simpa using div_le_div_of_nonneg_right h (le_of_lt hS)
  have hbase := Encl_cosSinBase hy0 hy1 hy_encl
  have hd1 := Encl_dblCS hbase.1 hbase.2
  have hd2 := Encl_dblCS hd1.1 hd1.2
  have hd3 := Encl_dblCS hd2.1 hd2.2
  have h8y : 2 * (2 * (2 * y)) = 8 * y := by ring
  rw [h8y] at hd3
  exact hd3

-- Compute F at positive half-steps j/80 (j = 0..200) and derive negative half-steps via F(-t) = 2*F(0) - F(t)!
def F0c : ℤ := 626657
def F0e : ℕ := 10

lemma Encl_F0 : Encl (F 0).re F0c F0e ∧ Encl (F 0).im F0c F0e := by
  have hre : (F 0).re = Real.sqrt (Real.pi / 8) := by rw [F_zero_eq]; simp
  have him : (F 0).im = Real.sqrt (Real.pi / 8) := by rw [F_zero_eq]; simp
  have hpi1 : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlo : (F0c : ℝ) / Sn - (F0e : ℝ) / Sn ≤ Real.sqrt (Real.pi / 8) := by
    rw [Real.le_sqrt (by unfold F0c F0e Sn; norm_num) (by positivity)]
    unfold F0c F0e Sn; norm_num at *; linarith
  have hhi : Real.sqrt (Real.pi / 8) ≤ (F0c : ℝ) / Sn + (F0e : ℝ) / Sn := by
    rw [Real.sqrt_le_iff]; constructor; · unfold F0c F0e Sn; norm_num
    · unfold F0c F0e Sn; norm_num; linarith
  have hb : Encl (Real.sqrt (Real.pi / 8)) F0c F0e := by
    unfold Encl; rw [abs_le]; constructor <;> linarith
  exact ⟨hre ▸ hb, him ▸ hb⟩

def stepF (j : ℕ) (st : ℤ × ℤ × ℕ) : ℤ × ℤ × ℕ :=
  let (fx, fy, fe) := st
  let cs := cosSinIv ((2 * j + 1) ^ 2) 204800
  (fx + ed cs.1 80, fy + ed cs.2.2.1 80, fe + cdiv (max cs.2.1 cs.2.2.2) 80 + 4)

def FPosArr : Array (ℤ × ℤ × ℕ) := #[(626657,626657,10), (639157,626657,23), (651657,626661,36), (664157,626673,49), (676657,626696,62), (689157,626735,75), (701657,626794,88), (714157,626876,101), (726657,626985,114), (739157,627126,127), (751656,627302,140), (764154,627517,153), (776651,627775,166), (789147,628079,179), (801642,628434,191), (814135,628844,203), (826626,629312,215), (839114,629843,227), (851600,630440,239), (864082,631107,251), (876560,631849,263), (889033,632669,275), (901501,633570,287), (913962,634557,299), (926415,635634,311), (938860,636804,323), (951296,638071,335), (963720,639439,347), (976132,640912,359), (988532,642494,371), (1000916,644188,383), (1013284,645998,395), (1025634,647928,407), (1037964,649981,419), (1050272,652161,431), (1062556,654472,443), (1074815,656917,455), (1087045,659500,467), (1099244,662224,479), (1111410,665093,491), (1123540,668110,503), (1135631,671278,515), (1147681,674601,527), (1159686,678082,539), (1171644,681724,551), (1183550,685530,563), (1195401,689503,575), (1207194,693646,587), (1218925,697961,599), (1230590,702452,611), (1242184,707121,623), (1253704,711971,635), (1265145,717004,647), (1276504,722222,659), (1287774,727627,671), (1298951,733222,683), (1310030,739008,695), (1321006,744987,707), (1331874,751161,719), (1342628,757530,731), (1353263,764097,743), (1363773,770862,755), (1374152,777826,767), (1384394,784990,779), (1394493,792354,791), (1404442,799918,803), (1414237,807683,815), (1423869,815648,827), (1433332,823813,839), (1442619,832178,851), (1451724,840741,863), (1460640,849501,875), (1469359,858457,887), (1477874,867607,898), (1486178,876949,909), (1494264,886480,920), (1502125,896198,931), (1509753,906100,942), (1517140,916183,953), (1524279,926443,964), (1531163,936876,975), (1537783,947478,986), (1544133,958244,997), (1550206,969169,1008), (1555993,980248,1019), (1561487,991475,1030), (1566681,1002844,1041), (1571568,1014348,1052), (1576140,1025981,1063), (1580390,1037735,1074), (1584312,1049603,1085), (1587898,1061576,1095), (1591142,1073647,1105), (1594038,1085806,1115), (1596580,1098044,1125), (1598762,1110352,1135), (1600577,1122719,1145), (1602021,1135135,1155), (1603087,1147589,1165), (1603771,1160070,1175), (1604069,1172566,1185), (1603977,1185065,1195), (1603490,1197555,1204), (1602605,1210023,1213), (1601319,1222456,1222), (1599630,1234841,1231), (1597536,1247164,1240), (1595035,1259411,1249), (1592126,1271567,1258), (1588808,1283618,1267), (1585081,1295549,1276), (1580947,1307345,1285), (1576406,1318990,1294), (1571460,1330470,1303), (1566112,1341768,1312), (1560365,1352868,1321), (1554223,1363755,1330), (1547690,1374412,1339), (1540772,1384823,1348), (1533475,1394972,1356), (1525806,1404843,1364), (1517772,1414419,1372), (1509382,1423685,1380), (1500645,1432624,1388), (1491571,1441221,1396), (1482170,1449460,1404), (1472455,1457325,1412), (1462438,1464802,1420), (1452132,1471876,1428), (1441551,1478532,1436), (1430711,1484756,1444), (1419627,1490535,1452), (1408315,1495855,1460), (1396794,1500704,1468), (1385081,1505070,1476), (1373196,1508942,1484), (1361158,1512309,1492), (1348988,1515162,1500), (1336707,1517491,1507), (1324337,1519289,1514), (1311900,1520548,1521), (1299420,1521262,1528), (1286921,1521426,1535), (1274427,1521035,1542), (1261963,1520086,1549), (1249554,1518577,1556), (1237226,1516508,1563), (1225005,1513879,1570), (1212918,1510691,1577), (1200991,1506948,1584), (1189251,1502654,1591), (1177725,1497814,1598), (1166440,1492436,1605), (1155423,1486528,1612), (1144701,1480100,1619), (1134301,1473164,1626), (1124249,1465733,1633), (1114571,1457821,1640), (1105292,1449444,1647), (1096438,1440619,1654), (1088033,1431365,1661), (1080101,1421703,1668), (1072665,1411654,1675), (1065747,1401242,1683), (1059368,1390491,1690), (1053548,1379428,1697), (1048306,1368079,1704), (1043660,1356474,1711), (1039626,1344642,1718), (1036218,1332615,1725), (1033450,1320425,1732), (1031333,1308105,1739), (1029877,1295690,1746), (1029090,1283214,1753), (1028978,1270714,1760), (1029546,1258226,1767), (1030795,1245788,1774), (1032726,1233438,1781), (1035337,1221213,1788), (1038623,1209152,1795), (1042579,1197294,1802), (1047195,1185677,1809), (1052460,1174340,1816), (1058361,1163320,1823), (1064882,1152656,1830), (1072006,1142384,1837), (1079711,1132541,1844), (1087975,1123162,1851), (1096772,1114282,1858), (1106076,1105934,1865), (1115856,1098150,1872), (1126081,1090960,1879), (1136716,1084392,1886), (1147726,1078474,1892), (1159073,1073230,1898), (1170717,1068683,1904), (1182616,1064854,1910), (1194727,1061761,1916), (1207005,1059419,1922), (1219405,1057840,1928), (1231879,1057035,1934)]

def getFPos (j : ℕ) : ℤ × ℤ × ℕ := FPosArr.getD j (0, 0, 0)

def getF (j : ℕ) : ℤ × ℤ × ℕ :=
  if 200 ≤ j then getFPos (j - 200)
  else
    let (fx, fy, fe) := getFPos (200 - j)
    (2 * F0c - fx, 2 * F0c - fy, fe + 2 * F0e)

set_option maxRecDepth 200000 in
lemma getFPos_zero : getFPos 0 = (F0c, F0c, F0e) := by decide

def checkFPos : Bool := (List.range 200).all fun j => getFPos (j + 1) == stepF j (getFPos j)

set_option maxRecDepth 200000 in
lemma checkFPos_true : checkFPos = true := by decide

lemma getFPos_succ : ∀ j : ℕ, j < 200 → getFPos (j + 1) = stepF j (getFPos j) := fun j hj => by
  have h := List.all_eq_true.mp checkFPos_true j (List.mem_range.mpr hj)
  simpa using h

lemma Encl_FPos : ∀ j : ℕ, j ≤ 200 →
    let st := getFPos j
    Encl (F ((j : ℝ) / 80)).re st.1 st.2.2 ∧ Encl (F ((j : ℝ) / 80)).im st.2.1 st.2.2 := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [getFPos_zero]; simp only [Nat.cast_zero, zero_div]; exact Encl_F0
  | succ j ih =>
    intro hj
    have hjlt : j < 200 := by omega
    obtain ⟨ihx, ihy⟩ := ih (by omega)
    rw [getFPos_succ j hjlt]
    rcases hst : getFPos j with ⟨fx, fy, fe⟩
    rw [hst] at ihx ihy; dsimp only at ihx ihy
    unfold stepF; simp only
    set a : ℝ := (j : ℝ) / 80
    set b : ℝ := ((j + 1 : ℕ) : ℝ) / 80
    set m : ℝ := (2 * (j : ℝ) + 1) / 160
    have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
    have hm : (a + b) / 2 = m := by simp only [a, b, m]; push_cast; ring
    have hba : b - a = 1 / 80 := by simp only [a, b]; push_cast; ring
    have hnum_le : (2 * j + 1) ^ 2 ≤ 204800 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 * j + 1 ≤ 400) 2) (by norm_num)
    have hcs := Encl_cosSinIv (yNum := (2 * j + 1) ^ 2) (yDen := 204800) (by norm_num) hnum_le
    have harg : 8 * ((((2 * j + 1) ^ 2 : ℕ) : ℝ) / (204800 : ℕ)) = m ^ 2 := by
      simp only [m]; push_cast; ring
    rw [harg] at hcs
    have hFstep : F b = F a + ∫ u in a..b, eI u := F_eq_add_integral a b
    have hre_step : (F b).re = (F a).re + ∫ u in a..b, Real.cos (u ^ 2) := by
      rw [hFstep, Complex.add_re]
      refine congrArg ((F a).re + ·) ?_
      have hre := (Complex.reCLM.intervalIntegral_comp_comm (continuous_eI.intervalIntegrable (μ := volume) a b)).symm
      simpa [re_eI] using hre
    have him_step : (F b).im = (F a).im + ∫ u in a..b, Real.sin (u ^ 2) := by
      rw [hFstep, Complex.add_im]
      refine congrArg ((F a).im + ·) ?_
      have him := (Complex.imCLM.intervalIntegral_comp_comm (continuous_eI.intervalIntegrable (μ := volume) a b)).symm
      simpa [im_eI] using him
    have hmid_cos : |(∫ u in a..b, Real.cos (u ^ 2)) - (1 / 80) * Real.cos (m ^ 2)| ≤ 3 / (Sn : ℝ) := by
      have hmid := abs_integral_midpoint_sub_le (g := fun u => Real.cos (u ^ 2))
        (g' := fun u => -2 * u * Real.sin (u ^ 2))
        (g'' := fun u => -2 * Real.sin (u ^ 2) - 4 * u ^ 2 * Real.cos (u ^ 2))
        (a := a) (b := b) (M := 27) hab (by norm_num)
        (fun x _ => hasDerivAt_cos_sq x)
        (fun x _ => by
          have h1 : HasDerivAt (fun u => -2 * u) (-2) x := by
            simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
          exact (h1.mul (hasDerivAt_sin_sq x)).congr_deriv (by ring))
        (Continuous.continuousOn (by fun_prop))
        (fun x hx => by
          have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ a) hx.1
          have hx1 : x ≤ 5 / 2 := le_trans hx.2 (by
            simp only [b]; have : ((j + 1 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast hj
            linarith)
          calc |-2 * Real.sin (x ^ 2) - 4 * x ^ 2 * Real.cos (x ^ 2)|
              ≤ |-2 * Real.sin (x ^ 2)| + |4 * x ^ 2 * Real.cos (x ^ 2)| := abs_sub _ _
            _ = 2 * |Real.sin (x ^ 2)| + 4 * x ^ 2 * |Real.cos (x ^ 2)| := by
                rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * x ^ 2)]
            _ ≤ 2 * 1 + 4 * (5 / 2) ^ 2 * 1 := by
                have hs := Real.abs_sin_le_one (x ^ 2)
                have hc := Real.abs_cos_le_one (x ^ 2)
                have hxsq : x ^ 2 ≤ (5 / 2) ^ 2 := by nlinarith
                nlinarith
            _ = 27 := by norm_num)
      rw [hm, hba] at hmid
      exact hmid.trans (by unfold Sn; norm_num)
    have hmid_sin : |(∫ u in a..b, Real.sin (u ^ 2)) - (1 / 80) * Real.sin (m ^ 2)| ≤ 3 / (Sn : ℝ) := by
      have hmid := abs_integral_midpoint_sub_le (g := fun u => Real.sin (u ^ 2))
        (g' := fun u => 2 * u * Real.cos (u ^ 2))
        (g'' := fun u => 2 * Real.cos (u ^ 2) - 4 * u ^ 2 * Real.sin (u ^ 2))
        (a := a) (b := b) (M := 27) hab (by norm_num)
        (fun x _ => hasDerivAt_sin_sq x)
        (fun x _ => by
          have h1 : HasDerivAt (fun u => 2 * u) 2 x := by
            simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
          exact (h1.mul (hasDerivAt_cos_sq x)).congr_deriv (by ring))
        (Continuous.continuousOn (by fun_prop))
        (fun x hx => by
          have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ a) hx.1
          have hx1 : x ≤ 5 / 2 := le_trans hx.2 (by
            simp only [b]; have : ((j + 1 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast hj
            linarith)
          calc |2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2)|
              ≤ |2 * Real.cos (x ^ 2)| + |4 * x ^ 2 * Real.sin (x ^ 2)| := abs_sub _ _
            _ = 2 * |Real.cos (x ^ 2)| + 4 * x ^ 2 * |Real.sin (x ^ 2)| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * x ^ 2)]
            _ ≤ 2 * 1 + 4 * (5 / 2) ^ 2 * 1 := by
                have hs := Real.abs_sin_le_one (x ^ 2)
                have hc := Real.abs_cos_le_one (x ^ 2)
                have hxsq : x ^ 2 ≤ (5 / 2) ^ 2 := by nlinarith
                nlinarith
            _ = 27 := by norm_num)
      rw [hm, hba] at hmid
      exact hmid.trans (by unfold Sn; norm_num)
    set cs := cosSinIv ((2 * j + 1) ^ 2) 204800
    constructor
    · rw [hre_step]
      have hd := Encl_div_nat (Encl_weaken hcs.1 (le_max_left cs.2.1 cs.2.2.2)) (d := 80) (by norm_num)
      have hdiv : Real.cos (m ^ 2) / (80 : ℕ) = (1 / 80) * Real.cos (m ^ 2) := by push_cast; ring
      rw [hdiv] at hd
      have hpert := Encl_pert hd hmid_cos
      have hsum := Encl_add ihx hpert
      exact Encl_weaken hsum (Nat.le_of_eq (by ring))
    · rw [him_step]
      have hd := Encl_div_nat (Encl_weaken hcs.2 (le_max_right cs.2.1 cs.2.2.2)) (d := 80) (by norm_num)
      have hdiv : Real.sin (m ^ 2) / (80 : ℕ) = (1 / 80) * Real.sin (m ^ 2) := by push_cast; ring
      rw [hdiv] at hd
      have hpert := Encl_pert hd hmid_sin
      have hsum := Encl_add ihy hpert
      exact Encl_weaken hsum (Nat.le_of_eq (by ring))

lemma Encl_getF {j : ℕ} (hj : j ≤ 400) :
    let st := getF j
    Encl (F (((j : ℝ) - 200) / 80)).re st.1 st.2.2 ∧
    Encl (F (((j : ℝ) - 200) / 80)).im st.2.1 st.2.2 := by
  unfold getF
  split_ifs with h200
  · have hsub : j - 200 ≤ 200 := by omega
    have h := Encl_FPos (j - 200) hsub
    have heq : (((j - 200 : ℕ) : ℝ) / 80) = ((j : ℝ) - 200) / 80 := by
      rw [Nat.cast_sub h200]; norm_num
    rwa [heq] at h
  · have hsub : 200 - j ≤ 200 := by omega
    have h := Encl_FPos (200 - j) hsub
    rcases hst : getFPos (200 - j) with ⟨fx, fy, fe⟩
    rw [hst] at h; dsimp only at h ⊢
    have hsym := F_symm (((200 - j : ℕ) : ℝ) / 80)
    have hneg : -(((200 - j : ℕ) : ℝ) / 80) = ((j : ℝ) - 200) / 80 := by
      rw [Nat.cast_sub (by omega : j ≤ 200)]; push_cast; ring
    have hFeq : F (((j : ℝ) - 200) / 80) = 2 * F 0 - F (((200 - j : ℕ) : ℝ) / 80) := by
      rw [← hneg]; linear_combination hsym
    rw [hFeq, Complex.sub_re, Complex.sub_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
    obtain ⟨h0x, h0y⟩ := Encl_F0
    constructor
    · exact Encl_weaken (Encl_sub (Encl_two_mul h0x) h.1) (Nat.le_of_eq (add_comm _ _))
    · exact Encl_weaken (Encl_sub (Encl_two_mul h0y) h.2) (Nat.le_of_eq (add_comm _ _))

-- Helper: enclosure of R(t_j) from getF j
def getR (j : ℕ) : ℤ × ℕ :=
  let (fx, fy, fe) := getF j
  let (x2, ex2) := mulIv fx fe fx fe
  let (y2, ey2) := mulIv fy fe fy fe
  (ed (x2 + y2) 2, cdiv (ex2 + ey2) 2 + 1)

lemma Encl_getR {j : ℕ} (hj : j ≤ 400) :
    Encl (R (((j : ℝ) - 200) / 80)) (getR j).1 (getR j).2 := by
  obtain ⟨hx, hy⟩ := Encl_getF hj
  unfold getR R
  have h1 := Encl_mulIv hx hx
  have h2 := Encl_mulIv hy hy
  have h3 := Encl_div_nat (Encl_add h1 h2) (d := 2) (by norm_num)
  simpa [sq] using h3

-- Helper: enclosure of Rp(-t_j) = cos(t_j^2)*(F(-t_j)).re + sin(t_j^2)*(F(-t_j)).im at midpoint j = 2*k + 1
def getRpNegMid (k : ℕ) : ℤ × ℕ :=
  let j := 2 * k + 1
  let jn := 400 - j
  let (fnx, fny, fne) := getF jn
  let num := ((2 * (k : ℤ) - 199).natAbs) ^ 2
  let cs := cosSinIv num 51200
  let (p1, ep1) := mulIv cs.1 cs.2.1 fnx fne
  let (p2, ep2) := mulIv cs.2.2.1 cs.2.2.2 fny fne
  (p1 + p2, ep1 + ep2)

lemma Encl_getRpNegMid {k : ℕ} (hk : k < 200) :
    Encl (Rp (-(((2 * (k : ℝ) - 199) / 80)))) (getRpNegMid k).1 (getRpNegMid k).2 := by
  unfold getRpNegMid
  set j := 2 * k + 1
  set jn := 400 - j
  have hjn : jn ≤ 400 := by omega
  have hFn := Encl_getF hjn
  have htneg : (((jn : ℝ) - 200) / 80) = -((2 * (k : ℝ) - 199) / 80) := by
    have : (jn : ℝ) = 400 - (2 * (k : ℝ) + 1) := by
      have : jn = 400 - (2 * k + 1) := rfl
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; ring
  rw [htneg] at hFn
  set num := ((2 * (k : ℤ) - 199).natAbs) ^ 2
  have hnum_le : num ≤ 51200 := by
    have hle : (2 * (k : ℤ) - 199).natAbs ≤ 200 := by omega
    calc num ≤ 200 ^ 2 := Nat.pow_le_pow_left hle 2
      _ ≤ 51200 := by norm_num
  have hcs := Encl_cosSinIv (yNum := num) (yDen := 51200) (by norm_num) hnum_le
  have harg : 8 * ((num : ℝ) / (51200 : ℕ)) = ((2 * (k : ℝ) - 199) / 80) ^ 2 := by
    have hab : ((2 * (k : ℤ) - 199).natAbs : ℝ) ^ 2 = (2 * (k : ℝ) - 199) ^ 2 := by
      have h1 : ((2 * (k : ℤ) - 199).natAbs : ℝ) = |(2 * (k : ℝ) - 199)| := by
        have hcast : ((2 * (k : ℤ) - 199 : ℤ) : ℝ) = 2 * (k : ℝ) - 199 := by push_cast; ring
        rw [← hcast, abs_intCast_eq_natAbs]
      rw [h1, sq_abs]
    simp only [num]; push_cast; rw [hab]; ring
  rw [harg] at hcs
  have hRp_eq : Rp (-((2 * (k : ℝ) - 199) / 80)) =
      Real.cos (((2 * (k : ℝ) - 199) / 80) ^ 2) * (F (-((2 * (k : ℝ) - 199) / 80))).re +
      Real.sin (((2 * (k : ℝ) - 199) / 80) ^ 2) * (F (-((2 * (k : ℝ) - 199) / 80))).im := by
    simp only [Rp, eI_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im, re_eI, im_eI]; ring
  rw [hRp_eq]
  exact Encl_add (Encl_mulIv hcs.1 hFn.1) (Encl_mulIv hcs.2 hFn.2)

-- H1 table on t_k = (-100 + k)/40 for k = 0..200
def stepH1 (k : ℕ) (st : ℤ × ℤ × ℕ) : ℤ × ℤ × ℕ :=
  let (hx, hy, he) := st
  let j := 2 * k + 1
  let (rm, erm) := getR j
  let num := ((2 * (k : ℤ) - 199).natAbs) ^ 2
  let cs := cosSinIv num 51200
  let (cr, ecr) := mulIv cs.1 cs.2.1 rm erm
  let (sr, esr) := mulIv cs.2.2.1 cs.2.2.2 rm erm
  (hx + ed cr 40, hy - ed sr 40, he + cdiv (max ecr esr) 40 + 94)

def H1Arr : Array (ℤ × ℤ × ℕ) := #[(0,0,16000), (489,47,16106), (978,157,16213), (1459,329,16320), (1925,562,16427), (2368,855,16533), (2782,1206,16638), (3159,1611,16743), (3494,2066,16849), (3780,2567,16955), (4012,3108,17061), (4186,3683,17167), (4297,4286,17272), (4342,4911,17377), (4318,5551,17483), (4224,6198,17590), (4058,6846,17697), (3820,7486,17805), (3511,8112,17912), (3131,8716,18019), (2682,9292,18125), (2166,9832,18230), (1586,10330,18336), (946,10780,18442), (250,11175,18548), (-498,11510,18655), (-1292,11780,18761), (-2128,11980,18867), (-2999,12106,18972), (-3900,12155,19078), (-4824,12123,19185), (-5765,12008,19293), (-6716,11807,19401), (-7670,11519,19509), (-8621,11142,19617), (-9562,10677,19725), (-10485,10122,19833), (-11384,9479,19940), (-12253,8748,20046), (-13085,7930,20152), (-13873,7027,20258), (-14611,6041,20365), (-15293,4974,20472), (-15913,3829,20579), (-16465,2609,20686), (-16944,1317,20793), (-17344,-43,20899), (-17660,-1468,21005), (-17888,-2954,21111), (-18023,-4496,21218), (-18060,-6090,21326), (-17996,-7732,21434), (-17826,-9417,21543), (-17547,-11141,21652), (-17155,-12899,21761), (-16647,-14687,21870), (-16020,-16499,21979), (-15271,-18331,22088), (-14397,-20178,22197), (-13396,-22036,22305), (-12265,-23900,22413), (-11001,-25765,22520), (-9602,-27626,22627), (-8066,-29480,22733), (-6391,-31321,22839), (-4574,-33146,22945), (-2614,-34950,23051), (-508,-36729,23157), (1747,-38479,23263), (4152,-40197,23369), (6710,-41878,23475), (9424,-43519,23581), (12296,-45116,23687), (15329,-46667,23793), (18526,-48168,23898), (21890,-49616,24003), (25425,-51008,24108), (29134,-52341,24214), (33021,-53613,24320), (37090,-54822,24426), (41346,-55966,24532), (45794,-57043,24638), (50439,-58051,24745), (55286,-58990,24852), (60341,-59858,24959), (65611,-60655,25066), (71103,-61380,25173), (76824,-62034,25279), (82782,-62617,25385), (88986,-63130,25491), (95444,-63575,25597), (102166,-63954,25703), (109162,-64270,25808), (116443,-64525,25913), (124020,-64724,26018), (131905,-64872,26123), (140110,-64975,26227), (148648,-65040,26331), (157533,-65074,26434), (166780,-65086,26537), (176403,-65087,26639), (186418,-65088,26741), (196840,-65102,26844), (207686,-65144,26948), (218973,-65230,27053), (230717,-65378,27160), (242936,-65608,27268), (255647,-65943,27377), (268867,-66407,27487), (282613,-67027,27598), (296902,-67833,27711), (311749,-68857,27825), (327171,-70134,27941), (343182,-71702,28058), (359794,-73602,28177), (377020,-75878,28297), (394867,-78578,28419), (413344,-81752,28543), (432455,-85455,28668), (452202,-89744,28795), (472582,-94680,28924), (493590,-100328,29054), (515212,-106754,29186), (537434,-114029,29320), (560235,-122227,29456), (583587,-131422,29593), (607453,-141693,29732), (631793,-153119,29873), (656554,-165779,30015), (681678,-179755,30159), (707095,-195126,30304), (732731,-211973,30451), (758495,-230372,30599), (784287,-250396,30747), (809999,-272115,30896), (835510,-295592,31046), (860688,-320884,31196), (885389,-348039,31347), (909463,-377095,31497), (932743,-408077,31647), (955056,-440999,31801), (976220,-475858,31959), (996044,-512635,32121), (1014331,-551291,32287), (1030880,-591770,32457), (1045488,-633993,32631), (1057954,-677859,32809), (1068072,-723242,32991), (1075647,-769993,33176), (1080488,-817936,33364), (1082415,-866870,33555), (1081266,-916570,33749), (1076891,-966785,33945), (1069169,-1017243,34143), (1057997,-1067647,34341), (1043303,-1117683,34540), (1025049,-1167021,34739), (1003230,-1215316,34937), (977876,-1262213,35134), (949061,-1307354,35328), (916900,-1350382,35519), (881550,-1390942,35706), (843213,-1428693,35889), (802130,-1463309,36072), (758587,-1494488,36260), (712909,-1521958,36452), (665455,-1545479,36647), (616618,-1564854,36845), (566817,-1579929,37046), (516492,-1590599,37248), (466097,-1596811,37451), (416093,-1598572,37654), (366942,-1595937,37857), (319096,-1589020,38060), (272990,-1577991,38261), (229038,-1563067,38460), (187620,-1544518,38656), (149081,-1522652,38847), (113720,-1497816,39033), (81792,-1470383,39212), (53500,-1440749,39391), (28998,-1409323,39578), (8386,-1376519,39770), (-8283,-1342748,39966), (-21002,-1308412,40166), (-29806,-1273896,40368), (-34766,-1239567,40571), (-35983,-1205768,40774), (-33581,-1172816,40977), (-27702,-1141006,41178), (-18499,-1110608,41376), (-6130,-1081876,41570), (9239,-1055048,41758), (27443,-1030354,41940), (48310,-1008021,42115), (71664,-988278,42291), (97315,-971360,42475), (125055,-957511,42666), (154646,-946984,42863), (185815,-940037,43065), (218241,-936929,43270)]

def getH1 (k : ℕ) : ℤ × ℤ × ℕ := H1Arr.getD k (0, 0, 0)

set_option maxRecDepth 200000 in
lemma getH1_zero : getH1 0 = (0, 0, 16000) := by decide

def checkH1Step : Bool := (List.range 200).all fun k => getH1 (k + 1) == stepH1 k (getH1 k)

set_option maxRecDepth 200000 in
lemma checkH1Step_true : checkH1Step = true := by decide

lemma getH1_succ : ∀ k : ℕ, k < 200 → getH1 (k + 1) = stepH1 k (getH1 k) := fun k hk => by
  have h := List.all_eq_true.mp checkH1Step_true k (List.mem_range.mpr hk)
  simpa using h

lemma hasDerivAt_Rp (t : ℝ) :
    HasDerivAt Rp (2 * t * (Complex.I * eI t * starRingEnd ℂ (F t)).re + 1) t := by
  have h1 := hasDerivAt_eI t
  have h2 : HasDerivAt (fun x => starRingEnd ℂ (F x)) (starRingEnd ℂ (eI t)) t :=
    hasDerivAt_conj (hasDerivAt_F t)
  have h := hasDerivAt_re (h1.mul h2)
  refine h.congr_deriv ?_
  rw [Complex.add_re]
  have he : eI t * starRingEnd ℂ (eI t) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_eI]; norm_num
  rw [he, Complex.one_re]
  have hrew : 2 * Complex.I * (t : ℂ) * eI t * starRingEnd ℂ (F t) =
      ((2 * t : ℝ) : ℂ) * (Complex.I * eI t * starRingEnd ℂ (F t)) := by push_cast; ring
  rw [hrew, Complex.re_ofReal_mul]

lemma abs_Rp_deriv_le (t : ℝ) : |2 * t * (Complex.I * eI t * starRingEnd ℂ (F t)).re + 1| ≤ 2 * |t| * (27 / 10) + 1 := by
  have h1 : |(Complex.I * eI t * starRingEnd ℂ (F t)).re| ≤ 27 / 10 := by
    calc _ ≤ ‖Complex.I * eI t * starRingEnd ℂ (F t)‖ := Complex.abs_re_le_norm _
      _ = ‖F t‖ := by rw [norm_mul, norm_mul, Complex.norm_I, norm_eI, one_mul, one_mul, Complex.norm_conj]
      _ ≤ 27 / 10 := norm_F_global_le t
  calc |2 * t * (Complex.I * eI t * starRingEnd ℂ (F t)).re + 1|
      ≤ |2 * t * (Complex.I * eI t * starRingEnd ℂ (F t)).re| + 1 := by
        simpa using abs_add_le (2 * t * (Complex.I * eI t * starRingEnd ℂ (F t)).re) 1
    _ = 2 * |t| * |(Complex.I * eI t * starRingEnd ℂ (F t)).re| + 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 2 * |t| * (27 / 10) + 1 := by nlinarith [abs_nonneg t]

lemma Encl_getH1 : ∀ k : ℕ, k ≤ 200 →
    let st := getH1 k
    Encl (H1 (((k : ℝ) - 100) / 40)).re st.1 st.2.2 ∧
    Encl (H1 (((k : ℝ) - 100) / 40)).im st.2.1 st.2.2 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [getH1_zero]
    have ht : (((0 : ℕ) : ℝ) - 100) / 40 = -5 / 2 := by norm_num
    rw [ht]
    have hnorm := norm_H1_le_neg_two (by norm_num : (-5 / 2 : ℝ) ≤ -2)
    have hbnd : ‖H1 (-5 / 2)‖ ≤ (16000 : ℝ) / Sn := by
      refine hnorm.trans (by unfold Sn; norm_num)
    constructor <;> (unfold Encl; simp only [Int.cast_zero, zero_div, sub_zero])
    · exact (Complex.abs_re_le_norm _).trans hbnd
    · exact (Complex.abs_im_le_norm _).trans hbnd
  | succ k ih =>
    intro hk
    have hklt : k < 200 := by omega
    obtain ⟨ihx, ihy⟩ := ih (by omega)
    rw [getH1_succ k hklt]
    rcases hst : getH1 k with ⟨hx, hy, he⟩
    rw [hst] at ihx ihy; dsimp only at ihx ihy
    unfold stepH1; simp only
    set a : ℝ := ((k : ℝ) - 100) / 40
    set b : ℝ := (((k + 1 : ℕ) : ℝ) - 100) / 40
    set m : ℝ := (2 * (k : ℝ) - 199) / 80
    have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
    have hm : (a + b) / 2 = m := by simp only [a, b, m]; push_cast; ring
    have hba : b - a = 1 / 40 := by simp only [a, b]; push_cast; ring
    have hHstep := H1_eq_add_integral a b
    have hre_step : (H1 b).re = (H1 a).re + ∫ u in a..b, Real.cos (u ^ 2) * R u := by
      rw [hHstep, Complex.add_re]
      refine congrArg ((H1 a).re + ·) ?_
      have hc : Continuous (fun u : ℝ => starRingEnd ℂ (eI u) * (R u : ℂ)) :=
        (Complex.continuous_conj.comp continuous_eI).mul (Complex.continuous_ofReal.comp continuous_R)
      have hre := (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) a b)).symm
      change Complex.reCLM (∫ u in a..b, starRingEnd ℂ (eI u) * (R u : ℂ)) = _
      rw [hre]; refine intervalIntegral.integral_congr fun u _ => ?_
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_eI]
    have him_step : (H1 b).im = (H1 a).im - ∫ u in a..b, Real.sin (u ^ 2) * R u := by
      rw [hHstep, Complex.add_im]
      have hc : Continuous (fun u : ℝ => starRingEnd ℂ (eI u) * (R u : ℂ)) :=
        (Complex.continuous_conj.comp continuous_eI).mul (Complex.continuous_ofReal.comp continuous_R)
      have him := (Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) a b)).symm
      have hneg : (∫ u in a..b, starRingEnd ℂ (eI u) * (R u : ℂ)).im = -(∫ u in a..b, Real.sin (u ^ 2) * R u) := by
        change Complex.imCLM (∫ u in a..b, starRingEnd ℂ (eI u) * (R u : ℂ)) = _
        rw [him, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im, im_eI]
      linarith
    -- Second derivative bound for cos(u^2)*R(u) and sin(u^2)*R(u) on [-5/2, 5/2] is <= 142 -> midpoint err <= 93/Sn
    have hmid_cos : |(∫ u in a..b, Real.cos (u ^ 2) * R u) - (1 / 40) * (Real.cos (m ^ 2) * R m)| ≤ 93 / (Sn : ℝ) := by
      have hmid := abs_integral_midpoint_sub_le
        (g := fun u => Real.cos (u ^ 2) * R u)
        (g' := fun u => (-2 * u * Real.sin (u ^ 2)) * R u + Real.cos (u ^ 2) * Rp u)
        (g'' := fun u => (-2 * Real.sin (u ^ 2) - 4 * u ^ 2 * Real.cos (u ^ 2)) * R u +
          2 * (-2 * u * Real.sin (u ^ 2)) * Rp u +
          Real.cos (u ^ 2) * (2 * u * (Complex.I * eI u * starRingEnd ℂ (F u)).re + 1))
        (a := a) (b := b) (M := 142) hab (by norm_num)
        (fun x _ => (hasDerivAt_cos_sq x).mul (hasDerivAt_R x))
        (fun x _ => by
          have h1 : HasDerivAt (fun u => -2 * u * Real.sin (u ^ 2)) (-2 * Real.sin (x ^ 2) - 4 * x ^ 2 * Real.cos (x ^ 2)) x := by
            have ha' : HasDerivAt (fun u => -2 * u) (-2) x := by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
            exact (ha'.mul (hasDerivAt_sin_sq x)).congr_deriv (by ring)
          exact ((h1.mul (hasDerivAt_R x)).add ((hasDerivAt_cos_sq x).mul (hasDerivAt_Rp x))).congr_deriv (by ring))
        (Continuous.continuousOn (by
          have hcontF : Continuous (fun u : ℝ => (Complex.I * eI u * starRingEnd ℂ (F u)).re) :=
            Complex.continuous_re.comp ((continuous_const.mul continuous_eI).mul (Complex.continuous_conj.comp continuous_F))
          have h1 : Continuous (fun u : ℝ => (-2 * Real.sin (u ^ 2) - 4 * u ^ 2 * Real.cos (u ^ 2)) * R u) := by
            exact (((continuous_const.mul (Real.continuous_sin.comp (continuous_pow 2))).sub
              ((continuous_const.mul (continuous_pow 2)).mul (Real.continuous_cos.comp (continuous_pow 2)))).mul continuous_R)
          have h2 : Continuous (fun u : ℝ => 2 * (-2 * u * Real.sin (u ^ 2)) * Rp u) :=
            (continuous_const.mul ((continuous_const.mul continuous_id).mul (Real.continuous_sin.comp (continuous_pow 2)))).mul continuous_Rp
          have h3 : Continuous (fun u : ℝ => Real.cos (u ^ 2) * (2 * u * (Complex.I * eI u * starRingEnd ℂ (F u)).re + 1)) :=
            (Real.continuous_cos.comp (continuous_pow 2)).mul (((continuous_const.mul continuous_id).mul hcontF).add continuous_const)
          exact (h1.add h2).add h3))
        (fun x hx => by
          have hxb : |x| ≤ 5 / 2 := by
            rw [abs_le]; constructor
            · have : -5 / 2 ≤ a := by simp only [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
              linarith [hx.1]
            · have : b ≤ 5 / 2 := by
                simp only [b]; have : ((k + 1 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast hk
                linarith
              linarith [hx.2]
          have hcs1 := Real.abs_sin_le_one (x ^ 2)
          have hcc1 := Real.abs_cos_le_one (x ^ 2)
          have hxsq : x ^ 2 ≤ 25 / 4 := by nlinarith [sq_abs x, abs_nonneg x]
          have ht1 : |(-2 * Real.sin (x ^ 2) - 4 * x ^ 2 * Real.cos (x ^ 2)) * R x| ≤ 27 * (37 / 10) := by
            rw [abs_mul, abs_of_nonneg (R_nonneg x)]
            have hA : |-2 * Real.sin (x ^ 2) - 4 * x ^ 2 * Real.cos (x ^ 2)| ≤ 27 := by
              calc _ ≤ |-2 * Real.sin (x ^ 2)| + |4 * x ^ 2 * Real.cos (x ^ 2)| := abs_sub _ _
                _ = 2 * |Real.sin (x ^ 2)| + 4 * x ^ 2 * |Real.cos (x ^ 2)| := by
                    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * x ^ 2)]
                _ ≤ 27 := by nlinarith
            exact mul_le_mul hA (R_global_le x) (R_nonneg x) (by norm_num)
          have ht2 : |2 * (-2 * x * Real.sin (x ^ 2)) * Rp x| ≤ 4 * (5 / 2) * (27 / 10) := by
            have : 2 * (-2 * x * Real.sin (x ^ 2)) * Rp x = -4 * x * Real.sin (x ^ 2) * Rp x := by ring
            rw [this, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have h1 := Rp_global_le x
            have h2 : 4 * |x| * |Real.sin (x ^ 2)| ≤ 4 * (5 / 2) := by nlinarith [abs_nonneg x]
            exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
          have ht3 : |Real.cos (x ^ 2) * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1)| ≤ 2 * (5 / 2) * (27 / 10) + 1 := by
            rw [abs_mul]
            have h1 : |2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1| ≤ 2 * (5 / 2) * (27 / 10) + 1 :=
              (abs_Rp_deriv_le x).trans (by linarith)
            exact (mul_le_mul hcc1 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
          linarith [abs_add_three ((-2 * Real.sin (x ^ 2) - 4 * x ^ 2 * Real.cos (x ^ 2)) * R x) (2 * (-2 * x * Real.sin (x ^ 2)) * Rp x) (Real.cos (x ^ 2) * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1))])
      rw [hm, hba] at hmid
      exact hmid.trans (by unfold Sn; norm_num)
    have hmid_sin : |(∫ u in a..b, Real.sin (u ^ 2) * R u) - (1 / 40) * (Real.sin (m ^ 2) * R m)| ≤ 93 / (Sn : ℝ) := by
      have hmid := abs_integral_midpoint_sub_le
        (g := fun u => Real.sin (u ^ 2) * R u)
        (g' := fun u => (2 * u * Real.cos (u ^ 2)) * R u + Real.sin (u ^ 2) * Rp u)
        (g'' := fun u => (2 * Real.cos (u ^ 2) - 4 * u ^ 2 * Real.sin (u ^ 2)) * R u +
          2 * (2 * u * Real.cos (u ^ 2)) * Rp u +
          Real.sin (u ^ 2) * (2 * u * (Complex.I * eI u * starRingEnd ℂ (F u)).re + 1))
        (a := a) (b := b) (M := 142) hab (by norm_num)
        (fun x _ => (hasDerivAt_sin_sq x).mul (hasDerivAt_R x))
        (fun x _ => by
          have h1 : HasDerivAt (fun u => 2 * u * Real.cos (u ^ 2)) (2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2)) x := by
            have ha' : HasDerivAt (fun u => 2 * u) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
            exact (ha'.mul (hasDerivAt_cos_sq x)).congr_deriv (by ring)
          exact ((h1.mul (hasDerivAt_R x)).add ((hasDerivAt_sin_sq x).mul (hasDerivAt_Rp x))).congr_deriv (by ring))
        (Continuous.continuousOn (by
          have hcontF : Continuous (fun u : ℝ => (Complex.I * eI u * starRingEnd ℂ (F u)).re) :=
            Complex.continuous_re.comp ((continuous_const.mul continuous_eI).mul (Complex.continuous_conj.comp continuous_F))
          have h1 : Continuous (fun u : ℝ => (2 * Real.cos (u ^ 2) - 4 * u ^ 2 * Real.sin (u ^ 2)) * R u) :=
            (((continuous_const.mul (Real.continuous_cos.comp (continuous_pow 2))).sub
              ((continuous_const.mul (continuous_pow 2)).mul (Real.continuous_sin.comp (continuous_pow 2)))).mul continuous_R)
          have h2 : Continuous (fun u : ℝ => 2 * (2 * u * Real.cos (u ^ 2)) * Rp u) :=
            (continuous_const.mul ((continuous_const.mul continuous_id).mul (Real.continuous_cos.comp (continuous_pow 2)))).mul continuous_Rp
          have h3 : Continuous (fun u : ℝ => Real.sin (u ^ 2) * (2 * u * (Complex.I * eI u * starRingEnd ℂ (F u)).re + 1)) :=
            (Real.continuous_sin.comp (continuous_pow 2)).mul (((continuous_const.mul continuous_id).mul hcontF).add continuous_const)
          exact (h1.add h2).add h3))
        (fun x hx => by
          have hxb : |x| ≤ 5 / 2 := by
            rw [abs_le]; constructor
            · have : -5 / 2 ≤ a := by simp only [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
              linarith [hx.1]
            · have : b ≤ 5 / 2 := by
                simp only [b]; have : ((k + 1 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast hk
                linarith
              linarith [hx.2]
          have hcs1 := Real.abs_sin_le_one (x ^ 2)
          have hcc1 := Real.abs_cos_le_one (x ^ 2)
          have hxsq : x ^ 2 ≤ 25 / 4 := by nlinarith [sq_abs x, abs_nonneg x]
          have ht1 : |(2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2)) * R x| ≤ 27 * (37 / 10) := by
            rw [abs_mul, abs_of_nonneg (R_nonneg x)]
            have hA : |2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2)| ≤ 27 := by
              calc _ ≤ |2 * Real.cos (x ^ 2)| + |4 * x ^ 2 * Real.sin (x ^ 2)| := abs_sub _ _
                _ = 2 * |Real.cos (x ^ 2)| + 4 * x ^ 2 * |Real.sin (x ^ 2)| := by
                    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * x ^ 2)]
                _ ≤ 27 := by nlinarith
            exact mul_le_mul hA (R_global_le x) (R_nonneg x) (by norm_num)
          have ht2 : |2 * (2 * x * Real.cos (x ^ 2)) * Rp x| ≤ 4 * (5 / 2) * (27 / 10) := by
            have : 2 * (2 * x * Real.cos (x ^ 2)) * Rp x = 4 * x * Real.cos (x ^ 2) * Rp x := by ring
            rw [this, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have h2 : 4 * |x| * |Real.cos (x ^ 2)| ≤ 4 * (5 / 2) := by nlinarith [abs_nonneg x]
            exact mul_le_mul h2 (Rp_global_le x) (abs_nonneg _) (by norm_num)
          have ht3 : |Real.sin (x ^ 2) * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1)| ≤ 2 * (5 / 2) * (27 / 10) + 1 := by
            rw [abs_mul]
            have h1 : |2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1| ≤ 2 * (5 / 2) * (27 / 10) + 1 :=
              (abs_Rp_deriv_le x).trans (by linarith)
            exact (mul_le_mul hcs1 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
          linarith [abs_add_three ((2 * Real.cos (x ^ 2) - 4 * x ^ 2 * Real.sin (x ^ 2)) * R x) (2 * (2 * x * Real.cos (x ^ 2)) * Rp x) (Real.sin (x ^ 2) * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1))])
      rw [hm, hba] at hmid
      exact hmid.trans (by unfold Sn; norm_num)
    have hRm := Encl_getR (j := 2 * k + 1) (by omega)
    have htm : (((2 * k + 1 : ℕ) : ℝ) - 200) / 80 = m := by simp only [m]; push_cast; ring
    rw [htm] at hRm
    set num := ((2 * (k : ℤ) - 199).natAbs) ^ 2
    have hnum_le : num ≤ 51200 := by
      have hle : (2 * (k : ℤ) - 199).natAbs ≤ 200 := by omega
      calc num ≤ 200 ^ 2 := Nat.pow_le_pow_left hle 2
        _ ≤ 51200 := by norm_num
    have hcs := Encl_cosSinIv (yNum := num) (yDen := 51200) (by norm_num) hnum_le
    have harg : 8 * ((num : ℝ) / (51200 : ℕ)) = m ^ 2 := by
      have hab : ((2 * (k : ℤ) - 199).natAbs : ℝ) ^ 2 = (2 * (k : ℝ) - 199) ^ 2 := by
        have h1 : ((2 * (k : ℤ) - 199).natAbs : ℝ) = |(2 * (k : ℝ) - 199)| := by
          have hcast : ((2 * (k : ℤ) - 199 : ℤ) : ℝ) = 2 * (k : ℝ) - 199 := by push_cast; ring
          rw [← hcast, abs_intCast_eq_natAbs]
        rw [h1, sq_abs]
      simp only [num, m]; push_cast; rw [hab]; ring
    rw [harg] at hcs
    set cs := cosSinIv num 51200
    set rm := getR (2 * k + 1)
    set cr := mulIv cs.1 cs.2.1 rm.1 rm.2
    set sr := mulIv cs.2.2.1 cs.2.2.2 rm.1 rm.2
    have hcr : Encl (Real.cos (m ^ 2) * R m) cr.1 cr.2 := Encl_mulIv hcs.1 hRm
    have hsr : Encl (Real.sin (m ^ 2) * R m) sr.1 sr.2 := Encl_mulIv hcs.2 hRm
    constructor
    · rw [hre_step]
      have hd := Encl_div_nat (Encl_weaken hcr (le_max_left cr.2 sr.2)) (d := 40) (by norm_num)
      have hdiv : Real.cos (m ^ 2) * R m / (40 : ℕ) = (1 / 40) * (Real.cos (m ^ 2) * R m) := by push_cast; ring
      rw [hdiv] at hd
      exact Encl_weaken (Encl_add ihx (Encl_pert hd hmid_cos)) (Nat.le_of_eq (by ring))
    · rw [him_step]
      have hd := Encl_div_nat (Encl_weaken hsr (le_max_right cr.2 sr.2)) (d := 40) (by norm_num)
      have hdiv : Real.sin (m ^ 2) * R m / (40 : ℕ) = (1 / 40) * (Real.sin (m ^ 2) * R m) := by push_cast; ring
      rw [hdiv] at hd
      exact Encl_weaken (Encl_sub ihy (Encl_pert hd hmid_sin)) (Nat.le_of_eq (by ring))

-- Check global bounds on [-5/2, 5/2] via decide on H1List & FPosList!
def checkH1Bound : Bool :=
  (List.range 201).all fun k =>
    let (hx, hy, he) := getH1 k
    hx.natAbs + hy.natAbs + 2 * he + 93000 ≤ 2500000

def getP2Grid (k : ℕ) : ℤ × ℕ :=
  let (fx, fy, fe) := getF (2 * k)
  let (rk, erk) := getR (2 * k)
  let (hx, hy, he) := getH1 k
  let (a1, ea1) := mulIv fx fe hx he
  let (a2, ea2) := mulIv fy fe hy he
  let (r2, er2) := mulIv rk erk rk erk
  (a1 - a2 - ed r2 2, ea1 + ea2 + cdiv er2 2 + 1)

def checkP2Bound : Bool :=
  (List.range 201).all fun k =>
    let (p, ep) := getP2Grid k
    p.natAbs + ep + 62500 ≤ 2000000

def stepRRp (i : ℕ) : ℤ :=
  let k := 100 + i
  let (rm, erm) := getR (2 * k + 1)
  let (q, eq) := getRpNegMid k
  let (prod, eprod) := mulIv rm erm q eq
  ed (prod - (eprod : ℤ)) 40 - 267

def sumRRpLb : ℤ :=
  (List.range 100).foldl (fun acc i => acc + stepRRp i) 0

def stepP3 (k : ℕ) : ℤ :=
  let (fx, fy, fe) := getF (2 * k + 1)
  let (rm, erm) := getR (2 * k + 1)
  let (hx0, hy0, he0) := getH1 k
  let (hx1, hy1, he1) := getH1 (k + 1)
  let hmx := ed (hx0 + hx1) 2
  let hmy := ed (hy0 + hy1) 2
  let ehm := cdiv (he0 + he1) 2 + 1720
  let (a1, ea1) := mulIv fx fe hmx ehm
  let (a2, ea2) := mulIv fy fe hmy ehm
  let (r2, er2) := mulIv rm erm rm erm
  let p2m := a1 - a2 - ed r2 2
  let ep2m := ea1 + ea2 + cdiv er2 2 + 1
  let (q, eq) := getRpNegMid k
  let (prod, eprod) := mulIv q eq p2m ep2m
  ed (prod + (eprod : ℤ) + 39) 40 + 178

def sumP3Ub : ℤ :=
  (List.range 200).foldl (fun acc k => acc + stepP3 k) 0

set_option maxRecDepth 200000 in
lemma getH1_200 : getH1 200 = (218241, -936929, 43270) := by decide

set_option maxRecDepth 200000 in
lemma checkH1Bound_true : checkH1Bound = true := by decide

set_option maxRecDepth 200000 in
lemma checkP2Bound_true : checkP2Bound = true := by decide

set_option maxRecDepth 200000 in
lemma p2Lb_pos : (0 : ℤ) < 2 * sumRRpLb - 154300 := by decide

set_option maxRecDepth 200000 in
lemma rhs_lt_lhs :
    sumP3Ub + 10800 + ((cdiv (1241710 * 4) 375 : ℤ) + 148000) <
      ed (973 * (2 * sumRRpLb - 154300)) 1000 := by decide

lemma norm_H1_on_box {u : ℝ} (hu : u ∈ Icc (-5 / 2 : ℝ) (5 / 2)) : ‖H1 u‖ ≤ 5 / 2 := by
  -- Pick k = min 199 floor(40 * (u + 5/2)) so t_k <= u <= t_{k+1}
  set k : ℕ := min 199 (Int.toNat ⌊40 * (u + 5 / 2)⌋)
  have hk200 : k ≤ 200 := by omega
  have htk : ((k : ℝ) - 100) / 40 ≤ u ∧ u ≤ ((k : ℝ) - 100) / 40 + 1 / 40 := by
    have hnn : 0 ≤ 40 * (u + 5 / 2) := by linarith [hu.1]
    have hle200 : 40 * (u + 5 / 2) ≤ 200 := by linarith [hu.2]
    have hfl_nn : 0 ≤ ⌊40 * (u + 5 / 2)⌋ := Int.floor_nonneg.mpr hnn
    have hfl_le : ⌊40 * (u + 5 / 2)⌋ ≤ 200 := Int.floor_le_iff.mpr (by linarith)
    by_cases h200 : Int.toNat ⌊40 * (u + 5 / 2)⌋ ≤ 199
    · have hk_eq : k = Int.toNat ⌊40 * (u + 5 / 2)⌋ := min_eq_right h200
      have hcast : (k : ℝ) = (⌊40 * (u + 5 / 2)⌋ : ℝ) := by
        rw [hk_eq]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
      rw [hcast]
      constructor <;> linarith [Int.floor_le (40 * (u + 5 / 2)), Int.lt_floor_add_one (40 * (u + 5 / 2))]
    · have hk_eq : k = 199 := min_eq_left (by omega)
      have hfl200 : ⌊40 * (u + 5 / 2)⌋ = 200 := by omega
      have hu52 : u = 5 / 2 := by
        have := Int.floor_le (40 * (u + 5 / 2)); rw [hfl200] at this; push_cast at this; linarith [hu.2]
      rw [hk_eq, hu52]; norm_num
  have hH := Encl_getH1 k hk200
  have hchk := List.all_eq_true.mp checkH1Bound_true k (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hchk
  set tk := ((k : ℝ) - 100) / 40
  have hstep : ‖H1 u - H1 tk‖ ≤ 93000 / (Sn : ℝ) := by
    have heq := H1_eq_add_integral tk u
    have hsub : H1 u - H1 tk = ∫ x in tk..u, starRingEnd ℂ (eI x) * (R x : ℂ) := by linear_combination heq
    rw [hsub]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 37 / 10)
      (f := fun x => starRingEnd ℂ (eI x) * (R x : ℂ)) (a := tk) (b := u) fun x _ => by
        rw [norm_mul, Complex.norm_conj, norm_eI, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (R_nonneg x)]
        exact R_global_le x
    rw [abs_of_nonneg (by linarith [htk.1])] at h
    exact h.trans (by unfold Sn; linarith [htk.2])
  have hHtk : ‖H1 tk‖ ≤ (((getH1 k).1.natAbs + (getH1 k).2.1.natAbs + 2 * (getH1 k).2.2 : ℕ) : ℝ) / (Sn : ℝ) := by
    have hre : |(H1 tk).re| ≤ ((getH1 k).1.natAbs : ℝ) / Sn + ((getH1 k).2.2 : ℝ) / Sn := by
      have h1 := hH.1; unfold Encl at h1
      have hab : |((getH1 k).1 : ℝ)| = ((getH1 k).1.natAbs : ℝ) := abs_intCast_eq_natAbs _
      have := abs_sub_abs_le_abs_sub (H1 tk).re (((getH1 k).1 : ℝ) / Sn)
      rw [abs_div, hab, abs_of_pos (by unfold Sn; norm_num : (0 : ℝ) < Sn)] at this
      linarith
    have him : |(H1 tk).im| ≤ ((getH1 k).2.1.natAbs : ℝ) / Sn + ((getH1 k).2.2 : ℝ) / Sn := by
      have h1 := hH.2; unfold Encl at h1
      have hab : |((getH1 k).2.1 : ℝ)| = ((getH1 k).2.1.natAbs : ℝ) := abs_intCast_eq_natAbs _
      have := abs_sub_abs_le_abs_sub (H1 tk).im (((getH1 k).2.1 : ℝ) / Sn)
      rw [abs_div, hab, abs_of_pos (by unfold Sn; norm_num : (0 : ℝ) < Sn)] at this
      linarith
    have hnorm := Complex.norm_le_abs_re_add_abs_im (H1 tk)
    rcases hst : getH1 k with ⟨hx, hy, he⟩
    rw [hst] at hre him; dsimp only at hre him ⊢
    push_cast; rw [add_div, add_div, mul_div_assoc]; linarith
  have hchkR : (((getH1 k).1.natAbs + (getH1 k).2.1.natAbs + 2 * (getH1 k).2.2 + 93000 : ℕ) : ℝ) / (Sn : ℝ) ≤ 5 / 2 := by
    rcases hst : getH1 k with ⟨hx, hy, he⟩
    rw [hst] at hchk; dsimp only at hchk ⊢
    have h1 : ((hx.natAbs + hy.natAbs + 2 * he + 93000 : ℕ) : ℝ) ≤ 2500000 := by exact_mod_cast hchk
    unfold Sn; linarith
  rcases hst : getH1 k with ⟨hx, hy, he⟩
  rw [hst] at hHtk hchkR; dsimp only at hHtk hchkR
  calc ‖H1 u‖ = ‖H1 tk + (H1 u - H1 tk)‖ := by ring_nf
    _ ≤ ‖H1 tk‖ + ‖H1 u - H1 tk‖ := norm_add_le _ _
    _ ≤ 5 / 2 := by
      have hsplit : ((hx.natAbs + hy.natAbs + 2 * he + 93000 : ℕ) : ℝ) / (Sn : ℝ) =
          ((hx.natAbs + hy.natAbs + 2 * he : ℕ) : ℝ) / (Sn : ℝ) + 93000 / (Sn : ℝ) := by
        push_cast; ring
      linarith

lemma abs_P2_on_box {u : ℝ} (hu : u ∈ Icc (-5 / 2 : ℝ) (5 / 2)) : |P2 u| ≤ 2 := by
  set k : ℕ := min 199 (Int.toNat ⌊40 * (u + 5 / 2)⌋)
  have hk200 : k ≤ 200 := by omega
  have htk : ((k : ℝ) - 100) / 40 ≤ u ∧ u ≤ ((k : ℝ) - 100) / 40 + 1 / 40 := by
    have hnn : 0 ≤ 40 * (u + 5 / 2) := by linarith [hu.1]
    have hfl_nn : 0 ≤ ⌊40 * (u + 5 / 2)⌋ := Int.floor_nonneg.mpr hnn
    have hfl_le : ⌊40 * (u + 5 / 2)⌋ ≤ 200 := Int.floor_le_iff.mpr (by linarith [hu.2])
    by_cases h200 : Int.toNat ⌊40 * (u + 5 / 2)⌋ ≤ 199
    · have hk_eq : k = Int.toNat ⌊40 * (u + 5 / 2)⌋ := min_eq_right h200
      have hcast : (k : ℝ) = (⌊40 * (u + 5 / 2)⌋ : ℝ) := by
        rw [hk_eq]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
      rw [hcast]
      constructor <;> linarith [Int.floor_le (40 * (u + 5 / 2)), Int.lt_floor_add_one (40 * (u + 5 / 2))]
    · have hk_eq : k = 199 := min_eq_left (by omega)
      have hfl200 : ⌊40 * (u + 5 / 2)⌋ = 200 := by omega
      have hu52 : u = 5 / 2 := by
        have := Int.floor_le (40 * (u + 5 / 2)); rw [hfl200] at this; push_cast at this; linarith [hu.2]
      rw [hk_eq, hu52]; norm_num
  set tk := ((k : ℝ) - 100) / 40
  have hP2k : Encl (P2 tk) (getP2Grid k).1 (getP2Grid k).2 := by
    unfold getP2Grid P2
    have hF := Encl_getF (j := 2 * k) (by omega)
    have hR := Encl_getR (j := 2 * k) (by omega)
    have hH := Encl_getH1 k hk200
    rcases hsf : getF (2 * k) with ⟨fx, fy, fe⟩
    rcases hsr : getR (2 * k) with ⟨rk, erk⟩
    rcases hsh : getH1 k with ⟨hx, hy, he⟩
    rw [hsf] at hF; rw [hsr] at hR; rw [hsh] at hH; dsimp only at hF hR hH ⊢
    have htk2 : (((2 * k : ℕ) : ℝ) - 200) / 80 = tk := by simp only [tk]; push_cast; ring
    rw [htk2] at hF hR
    have ha1 := Encl_mulIv hF.1 hH.1
    have ha2 := Encl_mulIv hF.2 hH.2
    have hr2 := Encl_div_nat (Encl_mulIv hR hR) (d := 2) (by norm_num)
    have hsub := Encl_sub (Encl_sub ha1 ha2) hr2
    have heq : (F tk).re * (H1 tk).re - (F tk).im * (H1 tk).im - R tk * R tk / (2 : ℕ) =
        (F tk * H1 tk).re - R tk ^ 2 / 2 := by simp [Complex.mul_re]; ring
    rw [heq] at hsub; exact hsub
  have hchk := List.all_eq_true.mp checkP2Bound_true k (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hchk
  have hstep : |P2 u - P2 tk| ≤ 62500 / (Sn : ℝ) := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := tk) (b := u)
      (fun x _ => hasDerivAt_P2 x)
      ((Complex.continuous_re.comp (continuous_eI.mul continuous_H1)).intervalIntegrable tk u)
    rw [← hft]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 / 2)
      (f := fun x => (eI x * H1 x).re) (a := tk) (b := u) fun x hx => by
        rw [Set.uIoc_of_le htk.1] at hx
        have hbox : x ∈ Icc (-5 / 2 : ℝ) (5 / 2) := ⟨by simp only [tk] at hx; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k], le_trans hx.2 hu.2⟩
        rw [Real.norm_eq_abs]
        calc |(eI x * H1 x).re| ≤ ‖eI x * H1 x‖ := Complex.abs_re_le_norm _
          _ = ‖H1 x‖ := by rw [norm_mul, norm_eI, one_mul]
          _ ≤ 5 / 2 := norm_H1_on_box hbox
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [htk.1] : 0 ≤ u - tk)] at h
    exact h.trans (by unfold Sn; simp only [tk] at *; linarith [htk.2])
  rcases hpg : getP2Grid k with ⟨pg, epg⟩
  rw [hpg] at hP2k hchk; dsimp only at hP2k hchk
  have hPtk_abs : |P2 tk| ≤ ((pg.natAbs + epg : ℕ) : ℝ) / (Sn : ℝ) := by
    unfold Encl at hP2k
    have hab : |(pg : ℝ)| = (pg.natAbs : ℝ) := abs_intCast_eq_natAbs _
    have := abs_sub_abs_le_abs_sub (P2 tk) ((pg : ℝ) / Sn)
    rw [abs_div, hab, abs_of_pos (by unfold Sn; norm_num : (0 : ℝ) < Sn)] at this
    push_cast; rw [add_div]; linarith
  have hchkR : ((pg.natAbs + epg + 62500 : ℕ) : ℝ) / (Sn : ℝ) ≤ 2 := by
    have h1 : ((pg.natAbs + epg + 62500 : ℕ) : ℝ) ≤ 2000000 := by exact_mod_cast hchk
    unfold Sn; linarith
  calc |P2 u| = |P2 tk + (P2 u - P2 tk)| := by ring_nf
    _ ≤ |P2 tk| + |P2 u - P2 tk| := abs_add_le _ _
    _ ≤ 2 := by
      have hsplit : ((pg.natAbs + epg + 62500 : ℕ) : ℝ) / (Sn : ℝ) =
          ((pg.natAbs + epg : ℕ) : ℝ) / (Sn : ℝ) + 62500 / (Sn : ℝ) := by
        push_cast; ring
      linarith

-- Helper second-derivative lemma for Rp(-u)
lemma hasDerivAt_Rp_neg (t : ℝ) :
    HasDerivAt (fun x => Rp (-x)) (2 * t * (Complex.I * eI t * starRingEnd ℂ (F (-t))).re - 1) t := by
  have h0 : HasDerivAt (Rp ∘ Neg.neg) ((2 * (-t) * (Complex.I * eI (-t) * starRingEnd ℂ (F (-t))).re + 1) * -1) t :=
    (hasDerivAt_Rp (-t)).comp t (hasDerivAt_neg t)
  exact h0.congr_deriv (by rw [eI_neg]; ring)

lemma hasDerivAt_Rp_neg_deriv (t : ℝ) :
    HasDerivAt (fun x => 2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1)
      (((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t))).re) t := by
  have hFn : HasDerivAt (fun x => starRingEnd ℂ (F (-x))) (-starRingEnd ℂ (eI t)) t := by
    have h1 : HasDerivAt (fun x => F (-x)) (-eI (-t)) t := hasDerivAt_F_neg t
    exact (hasDerivAt_conj h1).congr_deriv (by simp [eI_neg])
  have hprod : HasDerivAt (fun x : ℝ => 2 * (x : ℂ) * Complex.I * eI x * starRingEnd ℂ (F (-x)))
      ((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t)) - 2 * Complex.I * (t : ℂ)) t := by
    have hA : HasDerivAt (fun x : ℝ => 2 * (x : ℂ) * Complex.I) (2 * Complex.I) t := by
      have h0 : HasDerivAt (fun x : ℝ => (2 * Complex.I) * (x : ℂ)) (2 * Complex.I) t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Complex.I)).congr_deriv (by simp)
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)
    have hAe := hA.mul (hasDerivAt_eI t)
    have hAll := hAe.mul hFn
    refine hAll.congr_deriv ?_
    have he : eI t * starRingEnd ℂ (eI t) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, norm_eI]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    dsimp only [Pi.mul_apply]
    have hsub : ((2 * Complex.I * eI t + 2 * (t : ℂ) * Complex.I * (2 * Complex.I * (t : ℂ) * eI t)) * starRingEnd ℂ (F (-t)) +
        2 * (t : ℂ) * Complex.I * eI t * -starRingEnd ℂ (eI t)) -
        ((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t)) - 2 * Complex.I * (t : ℂ)) =
        4 * (t : ℂ) ^ 2 * eI t * starRingEnd ℂ (F (-t)) * (Complex.I ^ 2 + 1) -
        2 * Complex.I * (t : ℂ) * (eI t * starRingEnd ℂ (eI t) - 1) := by ring
    have h0 : 4 * (t : ℂ) ^ 2 * eI t * starRingEnd ℂ (F (-t)) * (Complex.I ^ 2 + 1) -
        2 * Complex.I * (t : ℂ) * (eI t * starRingEnd ℂ (eI t) - 1) = 0 := by
      rw [hI2, he]; ring
    rw [h0] at hsub
    exact sub_eq_zero.mp hsub
  have hre := (hasDerivAt_re hprod).sub_const 1
  have hre2 : HasDerivAt (fun x => 2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1)
      (((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t)) - 2 * Complex.I * (t : ℂ)).re) t :=
    hre.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      dsimp only
      have h1 : 2 * (x : ℂ) * Complex.I * eI x * starRingEnd ℂ (F (-x)) =
          ((2 * x : ℝ) : ℂ) * (Complex.I * eI x * starRingEnd ℂ (F (-x))) := by push_cast; ring
      rw [h1, Complex.re_ofReal_mul])
  exact hre2.congr_deriv (by simp [Complex.sub_re])

lemma abs_Rp_neg_deriv2_le {t : ℝ} (ht : |t| ≤ 5 / 2) :
    |((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t))).re| ≤ 78 := by
  calc _ ≤ ‖(2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t))‖ := Complex.abs_re_le_norm _
    _ = ‖2 * Complex.I - 4 * (t : ℂ) ^ 2‖ * ‖F (-t)‖ := by
        rw [norm_mul, norm_mul, norm_eI, mul_one, Complex.norm_conj]
    _ ≤ (2 + 4 * (5 / 2) ^ 2) * (27 / 10) := by
        have h1 : ‖2 * Complex.I - 4 * (t : ℂ) ^ 2‖ ≤ 2 + 4 * (5 / 2) ^ 2 := by
          calc _ ≤ ‖(2 : ℂ) * Complex.I‖ + ‖4 * (t : ℂ) ^ 2‖ := norm_sub_le _ _
            _ = 2 + 4 * |t| ^ 2 := by
                rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_mul,
                  Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 2 + 4 * (5 / 2) ^ 2 := by nlinarith [abs_nonneg t]
        exact mul_le_mul h1 (norm_F_global_le (-t)) (norm_nonneg _) (by norm_num)
    _ ≤ 78 := by norm_num

lemma integral_RRp_ge_sumRRpLb :
    (sumRRpLb : ℝ) / (Sn : ℝ) ≤ ∫ t in (0 : ℝ)..(5 / 2 : ℝ), R t * Rp (-t) := by
  have hsum : ∫ t in (0 : ℝ)..(5 / 2 : ℝ), R t * Rp (-t) =
      ∑ i ∈ Finset.range 100, ∫ t in ((i : ℝ) / 40)..(((i + 1 : ℕ) : ℝ) / 40), R t * Rp (-t) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := 100)
      (a := fun i : ℕ => (i : ℝ) / 40) (f := fun t => R t * Rp (-t))
      (fun i _ => (continuous_R.mul (continuous_Rp.comp continuous_neg)).intervalIntegrable (μ := volume) _ _)
    simpa [show (100 : ℝ) / 40 = 5 / 2 by norm_num] using h.symm
  rw [hsum]
  -- Prove foldl = sum!
  have hfold : ∀ n : ℕ, n ≤ 100 →
      (((List.range n).foldl (fun acc i => acc + stepRRp i) (0 : ℤ) : ℤ) : ℝ) / (Sn : ℝ) ≤
      ∑ i ∈ Finset.range n, ∫ t in ((i : ℝ) / 40)..(((i + 1 : ℕ) : ℝ) / 40), R t * Rp (-t) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      set k := 100 + n
      have hk : k < 200 := by omega
      have hih := ih (by omega)
      suffices hstep : (stepRRp n : ℝ) / Sn ≤
          ∫ t in ((n : ℝ) / 40)..(((n + 1 : ℕ) : ℝ) / 40), R t * Rp (-t) by
        rw [Int.cast_add, add_div]; linarith
      unfold stepRRp; dsimp only
      set a : ℝ := (n : ℝ) / 40
      set b : ℝ := ((n + 1 : ℕ) : ℝ) / 40
      set m : ℝ := (2 * (k : ℝ) - 199) / 80
      have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
      have hm : (a + b) / 2 = m := by simp only [a, b, m, k]; push_cast; ring
      have hba : b - a = 1 / 40 := by simp only [a, b]; push_cast; ring
      have hRm := Encl_getR (j := 2 * k + 1) (by omega)
      have htm : (((2 * k + 1 : ℕ) : ℝ) - 200) / 80 = m := by simp only [m]; push_cast; ring
      rw [htm] at hRm
      have hQm := Encl_getRpNegMid hk
      have hprod := Encl_mulIv hRm hQm
      have hmid : |(∫ t in a..b, R t * Rp (-t)) - (1 / 40) * (R m * Rp (-m))| ≤ 266 / (Sn : ℝ) := by
        have h := abs_integral_midpoint_sub_le
          (g := fun t => R t * Rp (-t))
          (g' := fun t => Rp t * Rp (-t) + R t * (2 * t * (Complex.I * eI t * starRingEnd ℂ (F (-t))).re - 1))
          (g'' := fun t => (2 * t * (Complex.I * eI t * starRingEnd ℂ (F t)).re + 1) * Rp (-t) +
            2 * Rp t * (2 * t * (Complex.I * eI t * starRingEnd ℂ (F (-t))).re - 1) +
            R t * (((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t))).re))
          (a := a) (b := b) (M := 407) hab (by norm_num)
          (fun x _ => (hasDerivAt_R x).mul (hasDerivAt_Rp_neg x))
          (fun x _ => (((hasDerivAt_Rp x).mul (hasDerivAt_Rp_neg x)).add ((hasDerivAt_R x).mul (hasDerivAt_Rp_neg_deriv x))).congr_deriv (by ring))
          (Continuous.continuousOn (by
            have hc1 : Continuous (fun t : ℝ => (Complex.I * eI t * starRingEnd ℂ (F t)).re) :=
              Complex.continuous_re.comp ((continuous_const.mul continuous_eI).mul (Complex.continuous_conj.comp continuous_F))
            have hc2 : Continuous (fun t : ℝ => (Complex.I * eI t * starRingEnd ℂ (F (-t))).re) :=
              Complex.continuous_re.comp ((continuous_const.mul continuous_eI).mul (Complex.continuous_conj.comp (continuous_F.comp continuous_neg)))
            have hc3 : Continuous (fun t : ℝ => ((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t))).re) :=
              Complex.continuous_re.comp ((((continuous_const.sub (continuous_const.mul ((Complex.continuous_ofReal).pow 2))).mul continuous_eI)).mul
                (Complex.continuous_conj.comp (continuous_F.comp continuous_neg)))
            exact ((((continuous_const.mul continuous_id).mul hc1).add continuous_const).mul (continuous_Rp.comp continuous_neg) |>.add
              ((continuous_const.mul continuous_Rp).mul (((continuous_const.mul continuous_id).mul hc2).sub continuous_const))).add
              (continuous_R.mul hc3)))
          (fun x hx => by
            have hxb : |x| ≤ 5 / 2 := by
              rw [abs_le]; constructor
              · linarith [hx.1, show (0 : ℝ) ≤ a by positivity]
              · have : b ≤ 5 / 2 := by
                  simp only [b]; have : ((n + 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast hn
                  linarith
                linarith [hx.2]
            have ht1 : |(2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1) * Rp (-x)| ≤ 14.5 * (27 / 10) := by
              rw [abs_mul]
              exact mul_le_mul ((abs_Rp_deriv_le x).trans (by nlinarith)) (Rp_global_le (-x)) (abs_nonneg _) (by norm_num)
            have ht2 : |2 * Rp x * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1)| ≤ 2 * (27 / 10) * 14.5 := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
              have hq1 : |2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1| ≤ 14.5 := by
                have hA := abs_Rp_deriv_le (-x)
                rw [abs_neg, eI_neg] at hA
                have heq : 2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1 =
                    -(2 * (-x) * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re + 1) := by ring
                rw [heq, abs_neg]; linarith
              exact mul_le_mul (mul_le_mul_of_nonneg_left (Rp_global_le x) (by norm_num)) hq1 (abs_nonneg _) (by norm_num)
            have ht3 : |R x * ((2 * Complex.I - 4 * (x : ℂ) ^ 2) * eI x * starRingEnd ℂ (F (-x))).re| ≤ (37 / 10) * 78 := by
              rw [abs_mul, abs_of_nonneg (R_nonneg x)]
              exact mul_le_mul (R_global_le x) (abs_Rp_neg_deriv2_le hxb) (abs_nonneg _) (by norm_num)
            linarith [abs_add_three ((2 * x * (Complex.I * eI x * starRingEnd ℂ (F x)).re + 1) * Rp (-x)) (2 * Rp x * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1)) (R x * ((2 * Complex.I - 4 * (x : ℂ) ^ 2) * eI x * starRingEnd ℂ (F (-x))).re)])
        rw [hm, hba] at h
        exact h.trans (by unfold Sn; norm_num)
      set pr := mulIv (getR (2 * k + 1)).1 (getR (2 * k + 1)).2 (getRpNegMid k).1 (getRpNegMid k).2
      have hpr_lo : ((pr.1 - (pr.2 : ℤ) : ℤ) : ℝ) / Sn ≤ R m * Rp (-m) := by
        unfold Encl at hprod; have := (abs_le.mp hprod).1; push_cast; rw [sub_div]; linarith
      have hed := ed_le (pr.1 - (pr.2 : ℤ)) (d := 40) (by norm_num)
      have hS : (0 : ℝ) < (Sn : ℝ) := by unfold Sn; norm_num
      have hdiv_lo : (ed (pr.1 - (pr.2 : ℤ)) 40 : ℝ) / Sn ≤ (1 / 40) * (R m * Rp (-m)) := by
        calc (ed (pr.1 - (pr.2 : ℤ)) 40 : ℝ) / Sn ≤ (((pr.1 - (pr.2 : ℤ) : ℤ) : ℝ) / 40) / Sn :=
              div_le_div_of_nonneg_right hed (le_of_lt hS)
          _ = (1 / 40) * (((pr.1 - (pr.2 : ℤ) : ℤ) : ℝ) / Sn) := by ring
          _ ≤ (1 / 40) * (R m * Rp (-m)) := by linarith
      have hm_lo := (abs_le.mp hmid).1
      push_cast; rw [sub_div]
      have : (266 : ℝ) / Sn ≤ (267 : ℝ) / Sn := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hS)
      linarith
  exact hfold 100 (le_refl 100)

lemma total_gProd_two_ge : ((2 * sumRRpLb - 154300 : ℤ) : ℝ) / (Sn : ℝ) ≤ total 2 (gProd 2) := by
  rw [total_gProd_two_symm]
  have hsub : ∫ t in (0 : ℝ)..(5 / 2 : ℝ), R t * Rp (-t) ≤ ∫ t in Ioi (0 : ℝ), R t * Rp (-t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (5 / 2) ∪ Ioi (5 / 2) := (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hi : IntegrableOn (fun t : ℝ => R t * Rp (-t)) (Ioi 0) :=
      integrable_Rp_neg_mul_R.integrableOn.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
    rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    have hnn : 0 ≤ ∫ t in Ioi (5 / 2 : ℝ), R t * Rp (-t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (R_nonneg t) (Rp_nonneg_of_nonpos (by linarith [ht.out]))
    linarith
  have hR0 : R 0 ^ 2 ≤ 154300 / (Sn : ℝ) := by
    rw [R_zero]; have hpi := Real.pi_lt_d4; have hpi0 := Real.pi_pos
    unfold Sn; nlinarith
  have h1 := integral_RRp_ge_sumRRpLb
  push_cast; rw [sub_div, mul_div_assoc]; linarith

lemma integral_P3_step {k : ℕ} (hk : k < 200) :
    ∫ t in (((k : ℝ) - 100) / 40)..((((k + 1 : ℕ) : ℝ) - 100) / 40), Rp (-t) * P2 t ≤
      (stepP3 k : ℝ) / (Sn : ℝ) := by
  unfold stepP3
  rcases hsf : getF (2 * k + 1) with ⟨fx, fy, fe⟩
  rcases hsr : getR (2 * k + 1) with ⟨rm, erm⟩
  rcases hsh0 : getH1 k with ⟨hx0, hy0, he0⟩
  rcases hsh1 : getH1 (k + 1) with ⟨hx1, hy1, he1⟩
  rcases hsq : getRpNegMid k with ⟨q, eq⟩
  dsimp only
  set a : ℝ := ((k : ℝ) - 100) / 40
  set b : ℝ := (((k + 1 : ℕ) : ℝ) - 100) / 40
  set m : ℝ := (2 * (k : ℝ) - 199) / 80
  have hab : a ≤ b := by simp only [a, b]; push_cast; linarith
  have hm : (a + b) / 2 = m := by simp only [a, b, m]; push_cast; ring
  have hba : b - a = 1 / 40 := by simp only [a, b]; push_cast; ring
  have hbox_sub : Icc a b ⊆ Icc (-5 / 2 : ℝ) (5 / 2) := fun x hx =>
    ⟨by simp only [a] at hx; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k],
     by
       simp only [b] at hx
       have hk1 : k + 1 ≤ 200 := by omega
       have hk1r : ((k + 1 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast hk1
       linarith [hx.2]⟩
  have hH0 := Encl_getH1 k (by omega)
  have hH1 := Encl_getH1 (k + 1) (by omega)
  rw [hsh0] at hH0; rw [hsh1] at hH1; dsimp only at hH0 hH1
  have hH1_mid_re : |(H1 m).re - ((H1 a).re + (H1 b).re) / 2| ≤ 1719 / (Sn : ℝ) := by
    have h := abs_midpoint_sub_avg_le (g := fun x => (H1 x).re)
      (g' := fun x => Real.cos (x ^ 2) * R x)
      (g'' := fun x => -2 * x * Real.sin (x ^ 2) * R x + Real.cos (x ^ 2) * Rp x)
      (a := a) (b := b) (M := 22) hab (by norm_num)
      (fun x _ => (hasDerivAt_re (hasDerivAt_H1 x)).congr_deriv (by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_eI]))
      (fun x _ => (hasDerivAt_cos_sq x).mul (hasDerivAt_R x))
      (Continuous.continuousOn (by
        exact (((continuous_const.mul continuous_id).mul (Real.continuous_sin.comp (continuous_pow 2))).mul continuous_R).add
          ((Real.continuous_cos.comp (continuous_pow 2)).mul continuous_Rp)))
      (fun x hx => by
        have hxb : |x| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [(hbox_sub hx).1], (hbox_sub hx).2⟩
        have ht1 : |-2 * x * Real.sin (x ^ 2) * R x| ≤ 2 * (5 / 2) * (37 / 10) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (R_nonneg x)]
          have h1 : 2 * |x| * |Real.sin (x ^ 2)| ≤ 2 * (5 / 2) := by
            nlinarith [Real.abs_sin_le_one (x ^ 2), abs_nonneg x]
          exact mul_le_mul h1 (R_global_le x) (R_nonneg x) (by norm_num)
        have ht2 : |Real.cos (x ^ 2) * Rp x| ≤ 27 / 10 := by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one (x ^ 2)) (Rp_global_le x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
        linarith [abs_add_le (-2 * x * Real.sin (x ^ 2) * R x) (Real.cos (x ^ 2) * Rp x)])
    rw [hm, hba] at h; exact h.trans (by unfold Sn; norm_num)
  have hH1_mid_im : |(H1 m).im - ((H1 a).im + (H1 b).im) / 2| ≤ 1719 / (Sn : ℝ) := by
    have h := abs_midpoint_sub_avg_le (g := fun x => (H1 x).im)
      (g' := fun x => -(Real.sin (x ^ 2) * R x))
      (g'' := fun x => -2 * x * Real.cos (x ^ 2) * R x - Real.sin (x ^ 2) * Rp x)
      (a := a) (b := b) (M := 22) hab (by norm_num)
      (fun x _ => (hasDerivAt_im (hasDerivAt_H1 x)).congr_deriv (by
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im, im_eI]))
      (fun x _ => (((hasDerivAt_sin_sq x).mul (hasDerivAt_R x)).neg).congr_deriv (by ring))
      (Continuous.continuousOn (by
        exact (((continuous_const.mul continuous_id).mul (Real.continuous_cos.comp (continuous_pow 2))).mul continuous_R).sub
          ((Real.continuous_sin.comp (continuous_pow 2)).mul continuous_Rp)))
      (fun x hx => by
        have hxb : |x| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [(hbox_sub hx).1], (hbox_sub hx).2⟩
        have ht1 : |-2 * x * Real.cos (x ^ 2) * R x| ≤ 2 * (5 / 2) * (37 / 10) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (R_nonneg x)]
          have h1 : 2 * |x| * |Real.cos (x ^ 2)| ≤ 2 * (5 / 2) := by
            nlinarith [Real.abs_cos_le_one (x ^ 2), abs_nonneg x]
          exact mul_le_mul h1 (R_global_le x) (R_nonneg x) (by norm_num)
        have ht2 : |Real.sin (x ^ 2) * Rp x| ≤ 27 / 10 := by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_sin_le_one (x ^ 2)) (Rp_global_le x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
        linarith [abs_sub (-2 * x * Real.cos (x ^ 2) * R x) (Real.sin (x ^ 2) * Rp x)])
    rw [hm, hba] at h; exact h.trans (by unfold Sn; norm_num)
  set hmx := ed (hx0 + hx1) 2
  set hmy := ed (hy0 + hy1) 2
  set ehm := cdiv (he0 + he1) 2 + 1720
  have hHmx : Encl (H1 m).re hmx ehm := by
    have havg := Encl_div_nat (Encl_add hH0.1 hH1.1) (d := 2) (by norm_num)
    exact Encl_weaken (Encl_pert havg (by simp only [Nat.cast_ofNat]; exact hH1_mid_re)) (Nat.le_of_eq (by ring))
  have hHmy : Encl (H1 m).im hmy ehm := by
    have havg := Encl_div_nat (Encl_add hH0.2 hH1.2) (d := 2) (by norm_num)
    exact Encl_weaken (Encl_pert havg (by simp only [Nat.cast_ofNat]; exact hH1_mid_im)) (Nat.le_of_eq (by ring))
  have hFm := Encl_getF (j := 2 * k + 1) (by omega)
  have hRm := Encl_getR (j := 2 * k + 1) (by omega)
  rw [hsf] at hFm; rw [hsr] at hRm; dsimp only at hFm hRm
  have htm : (((2 * k + 1 : ℕ) : ℝ) - 200) / 80 = m := by simp only [m]; push_cast; ring
  rw [htm] at hFm hRm
  rcases ha1 : mulIv fx fe hmx ehm with ⟨a1, ea1⟩
  rcases ha2 : mulIv fy fe hmy ehm with ⟨a2, ea2⟩
  rcases hr2 : mulIv rm erm rm erm with ⟨r2, er2⟩
  dsimp only
  have hP2m : Encl (P2 m) (a1 - a2 - ed r2 2) (ea1 + ea2 + cdiv er2 2 + 1) := by
    have h1 : Encl ((F m).re * (H1 m).re) a1 ea1 := by have h := Encl_mulIv hFm.1 hHmx; rwa [ha1] at h
    have h2 : Encl ((F m).im * (H1 m).im) a2 ea2 := by have h := Encl_mulIv hFm.2 hHmy; rwa [ha2] at h
    have h3 : Encl (R m * R m) r2 er2 := by have h := Encl_mulIv hRm hRm; rwa [hr2] at h
    have hsub := Encl_sub (Encl_sub h1 h2) (Encl_div_nat h3 (d := 2) (by norm_num))
    have heq : (F m).re * (H1 m).re - (F m).im * (H1 m).im - R m * R m / (2 : ℕ) = P2 m := by
      simp [P2, Complex.mul_re]; ring
    rw [heq] at hsub; exact Encl_weaken hsub (Nat.le_of_eq (by ring))
  have hQm := Encl_getRpNegMid hk
  rw [hsq] at hQm; dsimp only at hQm
  rcases hpr : mulIv q eq (a1 - a2 - ed r2 2) (ea1 + ea2 + cdiv er2 2 + 1) with ⟨prod, eprod⟩
  dsimp only
  have hprod : Encl (Rp (-m) * P2 m) prod eprod := by have h := Encl_mulIv hQm hP2m; rwa [hpr] at h
  have hmid : |(∫ t in a..b, Rp (-t) * P2 t) - (1 / 40) * (Rp (-m) * P2 m)| ≤ 178 / (Sn : ℝ) := by
    have hP2_d2 : ∀ x : ℝ, HasDerivAt (fun u => (eI u * H1 u).re)
        ((2 * Complex.I * (x : ℂ) * eI x * H1 x).re + R x) x := fun x => by
      have hd := hasDerivAt_re ((hasDerivAt_eI x).mul (hasDerivAt_H1 x))
      refine hd.congr_deriv ?_
      rw [Complex.add_re]
      have he : eI x * (starRingEnd ℂ (eI x) * (R x : ℂ)) = (R x : ℂ) := by
        have h1 : eI x * starRingEnd ℂ (eI x) = 1 := by
          rw [Complex.mul_conj, ← Complex.sq_norm, norm_eI]; norm_num
        linear_combination (R x : ℂ) * h1
      rw [he, Complex.ofReal_re]
    have h := abs_integral_midpoint_sub_le
      (g := fun t => Rp (-t) * P2 t)
      (g' := fun t => (2 * t * (Complex.I * eI t * starRingEnd ℂ (F (-t))).re - 1) * P2 t +
        Rp (-t) * (eI t * H1 t).re)
      (g'' := fun t => (((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t))).re) * P2 t +
        2 * (2 * t * (Complex.I * eI t * starRingEnd ℂ (F (-t))).re - 1) * (eI t * H1 t).re +
        Rp (-t) * ((2 * Complex.I * (t : ℂ) * eI t * H1 t).re + R t))
      (a := a) (b := b) (M := 273) hab (by norm_num)
      (fun x _ => (hasDerivAt_Rp_neg x).mul (hasDerivAt_P2 x))
      (fun x _ => (((hasDerivAt_Rp_neg_deriv x).mul (hasDerivAt_P2 x)).add
        ((hasDerivAt_Rp_neg x).mul (hP2_d2 x))).congr_deriv (by ring))
      (Continuous.continuousOn (by
        have hc2 : Continuous (fun t : ℝ => (Complex.I * eI t * starRingEnd ℂ (F (-t))).re) :=
          Complex.continuous_re.comp ((continuous_const.mul continuous_eI).mul (Complex.continuous_conj.comp (continuous_F.comp continuous_neg)))
        have hc3 : Continuous (fun t : ℝ => ((2 * Complex.I - 4 * (t : ℂ) ^ 2) * eI t * starRingEnd ℂ (F (-t))).re) :=
          Complex.continuous_re.comp ((((continuous_const.sub (continuous_const.mul ((Complex.continuous_ofReal).pow 2))).mul continuous_eI)).mul
            (Complex.continuous_conj.comp (continuous_F.comp continuous_neg)))
        have hc4 : Continuous (fun t : ℝ => (eI t * H1 t).re) :=
          Complex.continuous_re.comp (continuous_eI.mul continuous_H1)
        have hc5 : Continuous (fun t : ℝ => (2 * Complex.I * (t : ℂ) * eI t * H1 t).re) :=
          Complex.continuous_re.comp ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_eI)).mul continuous_H1)
        exact ((hc3.mul continuous_P2).add
          ((continuous_const.mul (((continuous_const.mul continuous_id).mul hc2).sub continuous_const)).mul hc4)).add
          ((continuous_Rp.comp continuous_neg).mul (hc5.add continuous_R))))
      (fun x hx => by
        have hbox := hbox_sub hx
        have hxb : |x| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [hbox.1], hbox.2⟩
        have hH := norm_H1_on_box hbox
        have hP := abs_P2_on_box hbox
        have ht1 : |(((2 * Complex.I - 4 * (x : ℂ) ^ 2) * eI x * starRingEnd ℂ (F (-x))).re) * P2 x| ≤ 78 * 2 := by
          rw [abs_mul]; exact mul_le_mul (abs_Rp_neg_deriv2_le hxb) hP (abs_nonneg _) (by norm_num)
        have ht2 : |2 * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1) * (eI x * H1 x).re| ≤ 2 * 14.5 * (5 / 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hq1 : |2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1| ≤ 14.5 := by
            have hA := abs_Rp_deriv_le (-x); rw [abs_neg, eI_neg] at hA
            have heq : 2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1 =
                -(2 * (-x) * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re + 1) := by ring
            rw [heq, abs_neg]; linarith
          have hp1 : |(eI x * H1 x).re| ≤ 5 / 2 := by
            calc _ ≤ ‖eI x * H1 x‖ := Complex.abs_re_le_norm _
              _ = ‖H1 x‖ := by rw [norm_mul, norm_eI, one_mul]
              _ ≤ 5 / 2 := hH
          exact mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by norm_num)) hp1 (abs_nonneg _) (by norm_num)
        have ht3 : |Rp (-x) * ((2 * Complex.I * (x : ℂ) * eI x * H1 x).re + R x)| ≤ (27 / 10) * (5 * (5 / 2) + 37 / 10) := by
          rw [abs_mul]
          have hp2 : |(2 * Complex.I * (x : ℂ) * eI x * H1 x).re + R x| ≤ 5 * (5 / 2) + 37 / 10 := by
            have hA : |(2 * Complex.I * (x : ℂ) * eI x * H1 x).re| ≤ 5 * (5 / 2) := by
              calc _ ≤ ‖2 * Complex.I * (x : ℂ) * eI x * H1 x‖ := Complex.abs_re_le_norm _
                _ = 2 * |x| * ‖H1 x‖ := by
                    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
                      mul_one, Complex.norm_real, Real.norm_eq_abs, norm_eI, mul_one]
                _ ≤ 2 * (5 / 2) * (5 / 2) := mul_le_mul (by linarith) hH (norm_nonneg _) (by norm_num)
                _ = 5 * (5 / 2) := by ring
            calc _ ≤ |(2 * Complex.I * (x : ℂ) * eI x * H1 x).re| + |R x| := abs_add_le _ _
              _ = |(2 * Complex.I * (x : ℂ) * eI x * H1 x).re| + R x := by rw [abs_of_nonneg (R_nonneg x)]
              _ ≤ 5 * (5 / 2) + 37 / 10 := by linarith [R_global_le x]
          exact mul_le_mul (Rp_global_le (-x)) hp2 (abs_nonneg _) (by norm_num)
        linarith [abs_add_three ((((2 * Complex.I - 4 * (x : ℂ) ^ 2) * eI x * starRingEnd ℂ (F (-x))).re) * P2 x) (2 * (2 * x * (Complex.I * eI x * starRingEnd ℂ (F (-x))).re - 1) * (eI x * H1 x).re) (Rp (-x) * ((2 * Complex.I * (x : ℂ) * eI x * H1 x).re + R x))])
    rw [hm, hba] at h; exact h.trans (by unfold Sn; norm_num)
  have hS : (0 : ℝ) < (Sn : ℝ) := by unfold Sn; norm_num
  have hle_div : ∀ z : ℤ, (z : ℝ) / 40 ≤ (ed (z + 39) 40 : ℝ) := fun z => by
    have h1 : (z + 39 : ℤ) < (ed (z + 39) 40 + 1) * 40 := by
      have := Int.mul_ediv_add_emod (z + 39) 40
      have := Int.emod_lt_of_pos (z + 39) (by norm_num : (0 : ℤ) < 40)
      unfold ed; omega
    have h2 : z ≤ ed (z + 39) 40 * 40 := by omega
    have h3 : (z : ℝ) ≤ (ed (z + 39) 40 : ℝ) * 40 := by exact_mod_cast h2
    linarith
  unfold Encl at hprod
  have hpr_hi : Rp (-m) * P2 m ≤ ((prod + (eprod : ℤ) : ℤ) : ℝ) / Sn := by
    have := (abs_le.mp hprod).2; push_cast; rw [add_div]; linarith
  have h1 := hle_div (prod + (eprod : ℤ))
  have hdiv_hi : (1 / 40) * (Rp (-m) * P2 m) ≤ (ed (prod + (eprod : ℤ) + 39) 40 : ℝ) / Sn := by
    calc (1 / 40) * (Rp (-m) * P2 m) ≤ (1 / 40) * (((prod + (eprod : ℤ) : ℤ) : ℝ) / Sn) := by linarith
      _ = (((prod + (eprod : ℤ) : ℤ) : ℝ) / 40) / Sn := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 (le_of_lt hS)
  have hm_hi := (abs_le.mp hmid).2
  push_cast; rw [add_div]; linarith

lemma integral_P3_le_sumP3Ub :
    ∫ t in (-5 / 2 : ℝ)..(5 / 2 : ℝ), Rp (-t) * P2 t ≤ (sumP3Ub : ℝ) / (Sn : ℝ) := by
  have hsum : ∫ t in (-5 / 2 : ℝ)..(5 / 2 : ℝ), Rp (-t) * P2 t =
      ∑ k ∈ Finset.range 200, ∫ t in (((k : ℝ) - 100) / 40)..((((k + 1 : ℕ) : ℝ) - 100) / 40), Rp (-t) * P2 t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := 200)
      (a := fun k : ℕ => ((k : ℝ) - 100) / 40) (f := fun t => Rp (-t) * P2 t)
      (fun k _ => ((continuous_Rp.comp continuous_neg).mul continuous_P2).intervalIntegrable (μ := volume) _ _)
    simpa [show (-100 : ℝ) / 40 = -5 / 2 by norm_num,
      show ((200 : ℝ) - 100) / 40 = 5 / 2 by norm_num] using h.symm
  rw [hsum]
  have hfold : ∀ n : ℕ, n ≤ 200 →
      ∑ k ∈ Finset.range n, ∫ t in (((k : ℝ) - 100) / 40)..((((k + 1 : ℕ) : ℝ) - 100) / 40), Rp (-t) * P2 t ≤
      (((List.range n).foldl (fun acc k => acc + stepP3 k) (0 : ℤ) : ℤ) : ℝ) / (Sn : ℝ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      have hih := ih (by omega)
      have hst := integral_P3_step (k := n) (by omega)
      rw [Int.cast_add, add_div]; linarith
  exact hfold 200 (le_refl 200)

end MO199031

open MO199031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199031.main) := by
  intro hmain
  have h2 : OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) =
      OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gAlt 2) := hmain 2 (by norm_num)
  have h3 : OMA.S_mo_199031.total 3 (OMA.S_mo_199031.gProd 3) =
      OMA.S_mo_199031.total 3 (OMA.S_mo_199031.gAlt 3) := hmain 3 (by norm_num)
  have heq : OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) =
      OMA.S_mo_199031.total 3 (OMA.S_mo_199031.gProd 3) := by
    rw [h2, h3, total_gAlt_two, total_gAlt_three]
  have hP2_lb := total_gProd_two_ge
  have hP3_ub := total_gProd_three_le_tails
  have hP3_int := integral_P3_le_sumP3Ub
  have hRnegT : R (-5 / 2) ≤ 27 / 1000 := by
    rw [R_eq_norm_sq]
    have hF := norm_F_le_neg (by norm_num : (-5 / 2 : ℝ) < 0)
    rw [abs_of_neg (by norm_num : (-5 / 2 : ℝ) < 0)] at hF
    have hF' : ‖F (-5 / 2)‖ ≤ 29 / 125 := by linarith
    have hnn : 0 ≤ ‖F (-5 / 2)‖ := norm_nonneg _
    nlinarith
  have hrhs_lt := rhs_lt_lhs
  have hH1T : ‖H1 (5 / 2)‖ ≤ (1241710 : ℝ) / (Sn : ℝ) := by
    have hH := Encl_getH1 200 (le_refl 200)
    rw [getH1_200] at hH; dsimp only at hH
    have ht : (((200 : ℕ) : ℝ) - 100) / 40 = 5 / 2 := by norm_num
    rw [ht] at hH
    have hre : |(H1 (5 / 2)).re| ≤ (218241 : ℝ) / Sn + (43270 : ℝ) / Sn := by
      have h1 := hH.1; unfold Encl at h1
      have := abs_sub_abs_le_abs_sub (H1 (5 / 2)).re ((218241 : ℝ) / Sn)
      rw [abs_div, abs_of_pos (by unfold Sn; norm_num : (0 : ℝ) < Sn)] at this
      norm_num at this h1 ⊢; linarith
    have him : |(H1 (5 / 2)).im| ≤ (936929 : ℝ) / Sn + (43270 : ℝ) / Sn := by
      have h1 := hH.2; unfold Encl at h1
      have := abs_sub_abs_le_abs_sub (H1 (5 / 2)).im ((-936929 : ℝ) / Sn)
      rw [abs_div, abs_of_pos (by unfold Sn; norm_num : (0 : ℝ) < Sn)] at this
      norm_num at this h1 ⊢; linarith
    have hnorm := Complex.norm_le_abs_re_add_abs_im (H1 (5 / 2))
    have hsum : (218241 : ℝ) / Sn + (43270 : ℝ) / Sn + ((936929 : ℝ) / Sn + (43270 : ℝ) / Sn) =
        (1241710 : ℝ) / (Sn : ℝ) := by ring
    linarith
  have hS : (0 : ℝ) < (Sn : ℝ) := by unfold Sn; norm_num
  have hP2_pos : 0 < OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) := by
    have h1 : (0 : ℝ) < ((2 * sumRRpLb - 154300 : ℤ) : ℝ) := by exact_mod_cast p2Lb_pos
    exact lt_of_lt_of_le (div_pos h1 hS) hP2_lb
  have h1 : (973 / 1000 : ℝ) * OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) ≤
      (1 - R (-5 / 2)) * OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hP2_pos)
  have h2' : (ed (973 * (2 * sumRRpLb - 154300)) 1000 : ℝ) / Sn ≤
      (973 / 1000 : ℝ) * OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) := by
    have hed := ed_le (973 * (2 * sumRRpLb - 154300)) (d := 1000) (by norm_num)
    calc (ed (973 * (2 * sumRRpLb - 154300)) 1000 : ℝ) / Sn
        ≤ (((973 * (2 * sumRRpLb - 154300) : ℤ) : ℝ) / 1000) / Sn := div_le_div_of_nonneg_right hed (le_of_lt hS)
      _ = (973 / 1000) * (((2 * sumRRpLb - 154300 : ℤ) : ℝ) / Sn) := by push_cast; ring
      _ ≤ (973 / 1000) * OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) := by linarith
  have h3' : ‖H1 (5 / 2)‖ * 4 / 375 ≤
      ((cdiv (1241710 * 4) 375 : ℤ) : ℝ) / Sn := by
    have hc := le_cdiv (1241710 * 4) (b := 375) (by norm_num)
    calc ‖H1 (5 / 2)‖ * 4 / 375
        ≤ ((1241710 : ℝ) / Sn) * 4 / 375 := by linarith
      _ = (((1241710 * 4 : ℕ) : ℝ) / 375) / Sn := by push_cast; ring
      _ ≤ _ := by
          rw [Nat.cast_ofNat] at hc
          have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hS)
          simpa only [Int.cast_natCast] using hdiv
  have hstrict : ((sumP3Ub + 10800 + ((cdiv (1241710 * 4) 375 : ℤ) + 148000) : ℤ) : ℝ) / Sn <
      (ed (973 * (2 * sumRRpLb - 154300)) 1000 : ℝ) / Sn :=
    div_lt_div_of_pos_right (by exact_mod_cast hrhs_lt) hS
  have h108 : (108 / 10000 : ℝ) = (10800 : ℝ) / Sn := by unfold Sn; norm_num
  have h148 : (148 / 1000 : ℝ) = (148000 : ℝ) / Sn := by unfold Sn; norm_num
  have hexp : (1 - R (-5 / 2)) * OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) =
      OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) -
        R (-5 / 2) * OMA.S_mo_199031.total 2 (OMA.S_mo_199031.gProd 2) := by ring
  push_cast at h3' hstrict
  rw [add_div, add_div, add_div] at hstrict
  linarith
