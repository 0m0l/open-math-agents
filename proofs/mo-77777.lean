import OMAStatements.S_mo_77777
import Mathlib
-- Credit: @pankajarm

-- ID: mo-77777
-- UTC: 2026-12-23T13:15:58Z
-- SHA: e1ef543d0214a218e076c71dabf00f1337f4cc46
-- Upstream main: da5784efab23e701b62ae30933e1bafecf99c49c
-- Model: GPT-6

open OMA.S_mo_77777 MeasureTheory Set Filter Topology

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  let I := Icc (0 : ℝ) 1
  have flip {x : ℝ} (h : x ∈ I) : 1 - x ∈ I :=
    ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have pw {x t : ℝ} (h : x ∈ I) (ht : 0 < t) : x ^ t ∈ I :=
    ⟨Real.rpow_nonneg h.1 _, Real.rpow_le_one h.1 h.2 ht.le⟩
  have stays {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      MapsTo (kumQuantile a b) I I := fun _ h =>
    pw (flip (pw (flip h) (inv_pos.mpr hb))) (inv_pos.mpr ha)
  have qc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
      Continuous (kumQuantile a b)^[n] := by
    apply Continuous.iterate
    unfold kumQuantile
    exact (Real.continuous_rpow_const (inv_pos.mpr ha).le).comp
      (continuous_const.sub ((Real.continuous_rpow_const (inv_pos.mpr hb).le).comp
        (continuous_const.sub continuous_id)))
  have moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
      rawMoment a b n p = ∫ x in I, (kumQuantile a b)^[n] x ^ p := by
    unfold rawMoment iterLaw
    exact integral_map (qc ha hb n).measurable.aemeasurable
      (continuous_id.pow p).aestronglyMeasurable
  have bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ)
      {x : ℝ} (hx : x ∈ I) : (kumQuantile a b)^[n] x ^ p ∈ I := by
    have h := (stays ha hb).iterate n hx
    exact ⟨pow_nonneg h.1 _, pow_le_one₀ h.1 h.2⟩
  have cdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {x : ℝ} (hx : x ∈ I) :
      (iterLaw a b n).real (Iic x) = (kumCDF a b)^[n] x := by
    have fs : MapsTo (kumCDF a b) I I := fun _ h => flip (pw (flip (pw h ha)) hb)
    have adj (k : ℕ) {u y : ℝ} (hu : u ∈ I) (hy : y ∈ I) :
        (kumQuantile a b)^[k] u ≤ y ↔ u ≤ (kumCDF a b)^[k] y := by
      induction k generalizing y with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← ih (fs hy)]
        have hv := (stays ha hb).iterate k hu
        rw [kumQuantile, kumCDF]
        rw [← Real.rpow_le_rpow_iff (pw (flip (pw (flip hv) (inv_pos.mpr hb)))
          (inv_pos.mpr ha)).1 hy.1 ha, Real.rpow_inv_rpow
          (flip (pw (flip hv) (inv_pos.mpr hb))).1 ha.ne', sub_le_comm,
          ← Real.rpow_le_rpow_iff (flip (pw hy ha)).1
            (pw (flip hv) (inv_pos.mpr hb)).1 hb,
          Real.rpow_inv_rpow (flip hv).1 hb.ne', le_sub_comm]
    have h := fs.iterate n hx
    have eq : ((kumQuantile a b)^[n] ⁻¹' Iic x) ∩ I = Icc 0 ((kumCDF a b)^[n] x) := by
      ext u
      exact ⟨fun ⟨l,m⟩ => ⟨m.1, (adj n m hx).mp l⟩, fun ⟨l,m⟩ =>
        let t : u ∈ I := ⟨l,m.trans h.2⟩
        ⟨(adj n t hx).mpr m,t⟩⟩
    unfold iterLaw Measure.real
    rw [Measure.map_apply (qc ha hb n).measurable measurableSet_Iic,
      Measure.restrict_apply ((qc ha hb n).measurable measurableSet_Iic)]
    change volume.real (_ ∩ I) = _
    rw [eq, Real.volume_real_Icc, sub_zero, max_eq_left h.1]
  have riemann (f : ℝ → ℝ) (hc : Continuous f) (hm : MonotoneOn f I)
      (hf : MapsTo f I I) (N : ℕ) (hN : 0 < N) :
      let S := (∑ i ∈ Finset.range N, f ((i : ℝ) / N)) / N
      S ∈ I ∧ S ≤ (∫ x in I, f x) ∧ (∫ x in I, f x) ≤ S + 1 / N := by
    let d (i : ℕ) := (i : ℝ) / N
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hd {i : ℕ} (hi : i ≤ N) : d i ∈ I :=
      ⟨by unfold d; positivity, (div_le_one hn).mpr (by exact_mod_cast hi)⟩
    have h0 : d 0 = 0 := by simp [d]
    have h1 : d N = 1 := div_self hn.ne'
    let J (i : ℕ) := ∫ x in d i..d (i+1), f x
    have hj : ∑ i ∈ Finset.range N, J i = ∫ x in I, f x := by
      unfold J I
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := d) (n := N) (fun _ _ => hc.intervalIntegrable _ _),
        h0, h1, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    have step (i : ℕ) (hi : i ∈ Finset.range N) :
        f (d i) / N ≤ J i ∧ J i ≤ f (d (i+1)) / N := by
      have t := Finset.mem_range.mp hi
      have l := hd t.le
      have r := hd (Nat.succ_le_of_lt t)
      have del : d (i+1) - d i = 1 / N := by unfold d; push_cast; ring
      have le : d i ≤ d (i+1) := sub_nonneg.mp (del.symm ▸ (by positivity : 0 ≤ 1 / (N : ℝ)))
      have subI : Icc (d i) (d (i+1)) ⊆ I := Icc_subset_Icc l.1 r.2
      have const (c : ℝ) : (∫ _ : ℝ in d i..d (i+1), c) = c / N := by
        rw [intervalIntegral.integral_const, del, smul_eq_mul]; ring
      unfold J
      rw [← const, ← const (f (d (i+1)))]
      exact ⟨intervalIntegral.integral_mono_on le intervalIntegrable_const
        (hc.intervalIntegrable _ _) (fun _ h => hm l (subI h) h.1),
        intervalIntegral.integral_mono_on le (hc.intervalIntegrable _ _)
          intervalIntegrable_const (fun _ h => hm (subI h) r h.2)⟩
    dsimp only
    refine ⟨⟨div_nonneg (Finset.sum_nonneg fun i hi =>
      (hf (hd (Finset.mem_range.mp hi).le)).1) hn.le, (div_le_one hn).mpr ?_⟩, ?_, ?_⟩
    · exact (Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
        (hf (hd (Finset.mem_range.mp hi).le)).2)).trans (by simp)
    · rw [Finset.sum_div, ← hj]
      exact Finset.sum_le_sum fun i hi => (step i hi).1
    · rw [← hj]
      refine (Finset.sum_le_sum fun i hi => (step i hi).2).trans ?_
      rw [← Finset.sum_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hn.le
      rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun i => f (d i))]
      exact (sub_le_self _ (hf (hd (Nat.zero_le N))).1).trans (hf (hd le_rfl)).2
  have formula {a : ℝ} (ha : 0 < a) (n p : ℕ) :
      rawMoment a 1 n p = a ^ n / (a ^ n + p) := by
    have it (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
        (kumQuantile a 1)^[k] x = x ^ ((a ^ k)⁻¹ : ℝ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, kumQuantile, inv_one, Real.rpow_one,
          sub_sub_cancel, ← Real.rpow_mul hx, pow_succ, mul_inv]
    let r : ℝ := (a ^ n)⁻¹ * p
    have hr : 0 < r + 1 := by unfold r; positivity
    rw [moment ha zero_lt_one]
    calc
      _ = ∫ x in (0 : ℝ)..1, x ^ r := by
        unfold I
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        dsimp only [r]
        rw [it n hx.1, Real.rpow_mul_natCast hx.1]
      _ = _ := by
        rw [integral_rpow (Or.inl (by linarith : -1 < r)),
          Real.one_rpow, Real.zero_rpow hr.ne']
        unfold r
        field_simp
        ring
  have vf {a : ℝ} (ha : 0 < a) (n : ℕ) :
      variance a 1 n = a ^ n / ((1 + a ^ n) ^ 2 * (2 + a ^ n)) := by
    rw [variance, formula ha, formula ha]
    norm_num
    field_simp
    ring
  let z₀ : ℝ × ℝ := (4/5, 1)
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, 0 < z.1 ∧ 0 < z.2 :=
    (continuousAt_fst.eventually (Ioi_mem_nhds (by norm_num [z₀] : 0 < z₀.1))).and
      (continuousAt_snd.eventually (Ioi_mem_nhds (by norm_num [z₀] : 0 < z₀.2)))
  have cm (n p : ℕ) : ContinuousAt (fun z : ℝ × ℝ => rawMoment z.1 z.2 n p) z₀ := by
    let F (z : ℝ × ℝ) (x : ℝ) := (kumQuantile z.1 z.2)^[n] x ^ p
    have cont : ContinuousAt (fun z => ∫ x in I, F z x) z₀ := by
      apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
      · filter_upwards [near] with z hz
        exact ((qc hz.1 hz.2 n).pow p).aestronglyMeasurable
      · filter_upwards [near] with z hz
        filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Icc)] with x hx
        have h := bounds hz.1 hz.2 n p hx
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F z x from h.1)]
        exact h.2
      · exact integrableOn_const (measure_Icc_lt_top.ne)
      · apply Eventually.of_forall
        intro x
        have t (k : ℕ) : ContinuousAt (fun z : ℝ × ℝ => (kumQuantile z.1 z.2)^[k] x) z₀ := by
          induction k with
          | zero => exact continuousAt_const
          | succ k ih =>
            simp only [Function.iterate_succ_apply', kumQuantile]
            exact (continuousAt_const.sub ((continuousAt_const.sub ih).rpow
              (continuousAt_snd.inv₀ (by norm_num [z₀])) (Or.inr (by norm_num [z₀])))).rpow
              (continuousAt_fst.inv₀ (by norm_num [z₀])) (Or.inr (by norm_num [z₀]))
        exact (t n).pow p
    apply cont.congr
    filter_upwards [near] with z hz
    exact (moment hz.1 hz.2 n p).symm
  have cv (n : ℕ) : ContinuousAt (fun z : ℝ × ℝ => variance z.1 z.2 n) z₀ :=
    (cm n 2).sub ((cm n 1).pow 2)
  have expcmp {x s t : ℝ} (hx : x ∈ I) (hs : 0 < s) (ht : 0 < t)
      (h : t ≤ s) : x ^ s ≤ x ^ t := by
    rcases hx.1.eq_or_lt with he|hp
    · rw [← he, Real.zero_rpow hs.ne', Real.zero_rpow ht.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hp hx.2 h
  have cmp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p m n : ℕ)
      (h : ∀ x ∈ I, (kumQuantile a b)^[m] x ≤ (kumQuantile a b)^[n] x) :
      rawMoment a b m p ≤ rawMoment a b n p := by
    rw [moment ha hb, moment ha hb]
    apply setIntegral_mono_on ((qc ha hb m).pow p).continuousOn.integrableOn_Icc
      ((qc ha hb n).pow p).continuousOn.integrableOn_Icc measurableSet_Icc
    exact fun x hx => pow_le_pow_left₀ ((stays ha hb).iterate m hx).1 (h x hx) p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb n
    refine ⟨⟨?_⟩, fun x hx => cdf ha hb n hx, ?_⟩
    · unfold iterLaw
      rw [Measure.map_apply (qc ha hb n).measurable MeasurableSet.univ]
      simp [Real.volume_Icc]
    intro N hN
    have monoQ : MonotoneOn (kumQuantile a b) I := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow (flip (pw (flip hx) (inv_pos.mpr hb))).1
        (sub_le_sub_left (Real.rpow_le_rpow (flip hy).1
          (sub_le_sub_left hxy _) (inv_pos.mpr hb).le) _) (inv_pos.mpr ha).le
    have mi (k : ℕ) : MonotoneOn (kumQuantile a b)^[k] I := by
      induction k with
      | zero => exact fun _ _ _ _ h => h
      | succ k ih =>
        intro x hx y hy hxy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact monoQ ((stays ha hb).iterate k hx) ((stays ha hb).iterate k hy) (ih hx hy hxy)
    have est (p : ℕ) : quantileSum a b n p N ∈ I ∧
        quantileSum a b n p N ≤ rawMoment a b n p ∧
        rawMoment a b n p ≤ quantileSum a b n p N + 1 / N := by
      rw [moment ha hb]
      apply riemann _ ((qc ha hb n).pow p) _ (fun _ hx => bounds ha hb n p hx) N hN
      intro x hx y hy hxy
      exact pow_le_pow_left₀ ((stays ha hb).iterate n hx).1
        (mi n hx hy hxy) p
    refine ⟨fun p => (est p).2, ?_⟩
    obtain ⟨⟨s0,s1⟩,l,u⟩ := est 1
    obtain ⟨_,l₂,u₂⟩ := est 2
    have m1 : rawMoment a b n 1 ≤ 1 := by
      rw [moment ha hb]
      calc
        _ ≤ ∫ _ in I, (1 : ℝ) := by
          apply setIntegral_mono_on ((qc ha hb n).pow 1).continuousOn.integrableOn_Icc
            (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
          exact fun x hx => (bounds ha hb n 1 hx).2
        _ = 1 := by simp [I, Real.volume_real_Icc]
    have hn : (0 : ℝ) ≤ 1 / N := by positivity
    unfold variance
    rw [show (2 : ℝ) / N = 2 * (1 / (N : ℝ)) by ring, abs_le]
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr l)
        (sub_nonneg.mpr (add_le_add m1 s1))]
    · linarith [pow_le_pow_left₀ s0 l 2]
  · intro a b ha hb la lb p
    apply antitone_nat_of_succ_le
    intro n
    apply cmp ha hb
    intro x hx
    rw [Function.iterate_succ_apply', kumQuantile]
    have h := (stays ha hb).iterate n hx
    have e := expcmp (flip h) zero_lt_one (inv_pos.mpr hb) (inv_le_one_of_one_le₀ lb)
    have t := expcmp (flip (pw (flip h) (inv_pos.mpr hb))) (inv_pos.mpr ha)
      zero_lt_one (one_le_inv₀ ha |>.mpr la)
    rw [Real.rpow_one] at e t
    exact t.trans (by linarith)
  · intro a b ha hb la lb p
    apply monotone_nat_of_le_succ
    intro n
    apply cmp ha hb
    intro x hx
    rw [Function.iterate_succ_apply', kumQuantile]
    have h := (stays ha hb).iterate n hx
    have e := expcmp (flip h) (inv_pos.mpr hb) zero_lt_one ((one_le_inv₀ hb).mpr lb)
    have t := expcmp (flip (pw (flip h) (inv_pos.mpr hb))) zero_lt_one
      (inv_pos.mpr ha) (inv_le_one_of_one_le₀ la)
    rw [Real.rpow_one] at e t
    exact le_trans (by linarith) t
  · intro a ha n
    refine ⟨formula ha n, vf ha n, ?_⟩
    rw [vf ha, vf ha, pow_succ a n, pow_succ a (2 * n), mul_comm 2 n, pow_mul,
      div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
    have eq : a ^ n * a * ((1 + a ^ n) ^ 2 * (2 + a ^ n)) -
        a ^ n * ((1 + a ^ n * a) ^ 2 * (2 + a ^ n * a)) =
        a ^ n * ((a - 1) * (2 - (a ^ n) ^ 2 * a * (4 + a ^ n * (1 + a)))) := by ring
    rw [eq, mul_nonneg_iff_of_pos_left (pow_pos ha n)]
  · have h : (0 : ℝ) < 4/5 := by norm_num
    have h₁ : variance z₀.1 z₀.2 1 < variance z₀.1 z₀.2 2 := by
      change variance (4/5) 1 1 < variance (4/5) 1 2
      rw [vf h, vf h]
      norm_num
    have h₂ : variance z₀.1 z₀.2 3 < variance z₀.1 z₀.2 2 := by
      change variance (4/5) 1 3 < variance (4/5) 1 2
      rw [vf h, vf h]
      norm_num
    exact (ContinuousAt.eventually_lt (cv 1) (cv 2) h₁).and
      (ContinuousAt.eventually_lt (cv 3) (cv 2) h₂)

