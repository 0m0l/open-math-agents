import OMAStatements.S_mo_338247

open OMA.S_mo_338247
open Filter MeasureTheory
open scoped BigOperators Topology Chebyshev ArithmeticFunction

namespace OMA.P_mo_338247

-- Section 1: Basic properties of primesThrough, primorial, and cutoff

lemma primesThrough_eq_primesLE (z : ℕ) : primesThrough z = Nat.primesLE z := by
  ext p
  simp [primesThrough, Nat.primesLE, Nat.mem_primesBelow]

lemma primorial_eq_mathlib (z : ℕ) : OMA.S_mo_338247.primorial z = _root_.primorial z := by
  simp [OMA.S_mo_338247.primorial, _root_.primorial, primesThrough]

lemma primorial_pos' (z : ℕ) : 0 < OMA.S_mo_338247.primorial z := by
  rw [primorial_eq_mathlib]
  exact primorial_pos z

lemma primorial_mono' {a b : ℕ} (h : a ≤ b) :
    OMA.S_mo_338247.primorial a ≤ OMA.S_mo_338247.primorial b := by
  rw [primorial_eq_mathlib, primorial_eq_mathlib]
  exact primorial_mono h

lemma primesThrough_card_eq_primeCounting (z : ℕ) :
    (primesThrough z).card = Nat.primeCounting z := by
  simp [primesThrough, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma cutoff_mem_filter {x : ℕ} (hx : 2 ≤ x) :
    cutoff x ∈ (primesThrough x).filter (fun p => OMA.S_mo_338247.primorial p ≤ x) := by
  have h2 : 2 ∈ (primesThrough x).filter (fun p => OMA.S_mo_338247.primorial p ≤ x) := by
    simp only [Finset.mem_filter, primesThrough, Finset.mem_range]
    refine ⟨⟨by omega, Nat.prime_two⟩, ?_⟩
    rw [primorial_eq_mathlib, primorial_two]
    exact hx
  have hne : ((primesThrough x).filter (fun p => OMA.S_mo_338247.primorial p ≤ x)).Nonempty :=
    ⟨2, h2⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
  simpa [cutoff, hmax] using hm

lemma cutoff_prime {x : ℕ} (hx : 2 ≤ x) : (cutoff x).Prime := by
  have h := cutoff_mem_filter hx
  simp only [Finset.mem_filter, primesThrough, Finset.mem_range] at h
  exact h.1.2

lemma two_le_cutoff {x : ℕ} (hx : 2 ≤ x) : 2 ≤ cutoff x :=
  (cutoff_prime hx).two_le

lemma primorial_cutoff_le {x : ℕ} (hx : 2 ≤ x) :
    OMA.S_mo_338247.primorial (cutoff x) ≤ x := by
  have h := cutoff_mem_filter hx
  simp only [Finset.mem_filter] at h
  exact h.2

lemma two_le_primorial_cutoff {x : ℕ} (hx : 2 ≤ x) :
    2 ≤ OMA.S_mo_338247.primorial (cutoff x) := by
  have h1 : OMA.S_mo_338247.primorial 2 ≤ OMA.S_mo_338247.primorial (cutoff x) :=
    primorial_mono' (two_le_cutoff hx)
  rw [primorial_eq_mathlib, primorial_two] at h1
  exact h1

lemma le_cutoff_of_prime_primorial_le {x p : ℕ} (hp : p.Prime)
    (hpx : OMA.S_mo_338247.primorial p ≤ x) : p ≤ cutoff x := by
  have hp_le : p ≤ x := by
    have : p ≤ OMA.S_mo_338247.primorial p := by
      rw [primorial_eq_mathlib]
      exact le_primorial_self
    exact this.trans hpx
  have hmem : p ∈ (primesThrough x).filter (fun q => OMA.S_mo_338247.primorial q ≤ x) := by
    simp only [Finset.mem_filter, primesThrough, Finset.mem_range]
    exact ⟨⟨by omega, hp⟩, hpx⟩
  exact Finset.le_sup (f := id) hmem

lemma lt_primorial_of_prime_gt_cutoff {x q : ℕ} (hq : q.Prime) (hgt : cutoff x < q) :
    x < OMA.S_mo_338247.primorial q := by
  by_contra hle
  push_neg at hle
  have := le_cutoff_of_prime_primorial_le hq hle
  omega

lemma cutoff_mono : Monotone cutoff := by
  intro a b hab
  unfold cutoff
  refine Finset.sup_mono ?_
  intro p hp
  simp only [Finset.mem_filter, primesThrough, Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, hp.1.2⟩, hp.2.trans hab⟩

lemma tendsto_cutoff_atTop : Tendsto cutoff atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes b
  refine ⟨OMA.S_mo_338247.primorial p, fun x hx => ?_⟩
  exact hbp.trans (le_cutoff_of_prime_primorial_le hp hx)

lemma exists_next_prime_gt_cutoff {x : ℕ} (hx : 2 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ cutoff x < q ∧ q ≤ 2 * cutoff x ∧
      x < OMA.S_mo_338247.primorial (cutoff x) * q := by
  have hne : cutoff x ≠ 0 := by have := two_le_cutoff hx; omega
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (cutoff x) hne
  have hS : ∃ r, r.Prime ∧ cutoff x < r := ⟨q, hq_prime, hq_gt⟩
  let q₀ := Nat.find hS
  have hq₀ : q₀.Prime ∧ cutoff x < q₀ := Nat.find_spec hS
  have hq₀_le : q₀ ≤ q := Nat.find_min' hS ⟨hq_prime, hq_gt⟩
  have hq₀_le2 : q₀ ≤ 2 * cutoff x := hq₀_le.trans hq_le
  have hprod : OMA.S_mo_338247.primorial q₀ = OMA.S_mo_338247.primorial (cutoff x) * q₀ := by
    have hset : primesThrough q₀ = insert q₀ (primesThrough (cutoff x)) := by
      ext r
      simp only [primesThrough, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hr1, hr2⟩
        by_cases hrc : r ≤ cutoff x
        · exact Or.inr ⟨by omega, hr2⟩
        · push_neg at hrc
          have hge : q₀ ≤ r := Nat.find_min' hS ⟨hr2, hrc⟩
          exact Or.inl (by omega)
      · rintro (rfl | ⟨hr1, hr2⟩)
        · exact ⟨by omega, hq₀.1⟩
        · exact ⟨by omega, hr2⟩
    have hnotmem : q₀ ∉ primesThrough (cutoff x) := by
      simp only [primesThrough, Finset.mem_filter, Finset.mem_range]
      omega
    rw [OMA.S_mo_338247.primorial, hset, Finset.prod_insert hnotmem, mul_comm]
    rfl
  refine ⟨q₀, hq₀.1, hq₀.2, hq₀_le2, ?_⟩
  rw [← hprod]
  exact lt_primorial_of_prime_gt_cutoff hq₀.1 hq₀.2

lemma theta_cutoff_le_log {x : ℕ} (hx : 2 ≤ x) :
    θ (cutoff x : ℝ) ≤ Real.log x := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, ← primorial_eq_mathlib]
  exact Real.log_le_log (by exact_mod_cast primorial_pos' (cutoff x))
    (by exact_mod_cast primorial_cutoff_le hx)

lemma log_lt_theta_cutoff_add {x : ℕ} (hx : 2 ≤ x) :
    Real.log x < θ (cutoff x : ℝ) + Real.log (2 * (cutoff x : ℝ)) := by
  obtain ⟨q, hq_prime, _, hq_le, hx_lt⟩ := exists_next_prime_gt_cutoff hx
  have h1 : Real.log (x : ℝ) < Real.log ((OMA.S_mo_338247.primorial (cutoff x) * q : ℕ) : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hx_lt)
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (primorial_pos' (cutoff x)).ne')
    (by exact_mod_cast hq_prime.ne_zero)] at h1
  have h2 : Real.log (OMA.S_mo_338247.primorial (cutoff x) : ℝ) = θ (cutoff x : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, ← primorial_eq_mathlib]
  have h3 : Real.log (q : ℝ) ≤ Real.log (2 * (cutoff x : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hq_prime.pos) (by exact_mod_cast hq_le)
  linarith

lemma eventually_cutoff_bounds :
    ∀ᶠ x : ℕ in atTop,
      (Real.log 2 / 2) * (cutoff x : ℝ) ≤ Real.log x ∧
      Real.log x ≤ (Real.log 4 + 1) * (cutoff x : ℝ) := by
  have hge_z : ∀ᶠ z : ℕ in atTop, (Real.log 2 / 2) * (z : ℝ) ≤ θ (z : ℝ) ∧
      Real.log (2 * (z : ℝ)) ≤ (z : ℝ) := by
    have h1 : Tendsto (fun z : ℕ => (Real.log (z + 1 : ℝ) + 2 * √(z : ℝ) * Real.log z) / (z : ℝ))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun z : ℕ => Real.log (z + 1 : ℝ) / (z : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hshift : Tendsto (fun t : ℝ => Real.log (t + 1) / (t + 1)) atTop (𝓝 0) :=
          h0.comp (tendsto_id.atTop_add tendsto_const_nhds)
        have hrat : Tendsto (fun t : ℝ => (t + 1) / t) atTop (𝓝 1) := by
          refine Tendsto.congr' (f₁ := fun t : ℝ => 1 + 1 / t) ?_ ?_
          · filter_upwards [eventually_gt_atTop 0] with t ht
            field_simp [ht.ne']
          · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
        have hmul := hshift.mul hrat
        simp only [zero_mul] at hmul
        have h' : Tendsto (fun t : ℝ => Real.log (t + 1) / t) atTop (𝓝 0) := by
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with t ht
          exact div_mul_div_cancel₀ (by linarith : t + 1 ≠ 0)
        exact h'.comp tendsto_natCast_atTop_atTop
      have hb : Tendsto (fun z : ℕ => 2 * √(z : ℝ) * Real.log z / (z : ℝ)) atTop (𝓝 0) := by
        have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
        have h2 := (h.const_mul 2).comp tendsto_natCast_atTop_atTop
        simp only [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with z hz
        have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
        simp only [Function.comp_apply]
        rw [Real.sqrt_eq_rpow]
        have hmul : (z : ℝ) ^ (1 / 2 : ℝ) * (z : ℝ) ^ (1 / 2 : ℝ) = (z : ℝ) := by
          rw [← Real.rpow_add hz']
          norm_num
        field_simp [hz'.ne', (Real.rpow_pos_of_pos hz' _).ne']
        rw [sq, hmul]
      have hab := ha.add hb
      simp only [add_zero] at hab
      refine hab.congr fun z => by ring
    have h2 : Tendsto (fun z : ℕ => Real.log (2 * (z : ℝ)) / (z : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h' := (h0.comp (Tendsto.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) tendsto_id)).const_mul 2
      simp only [mul_zero] at h'
      refine (h'.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with z hz
      have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
      simp only [Function.comp_apply, id_eq]
      field_simp [hz'.ne']
    have hlog2 : (0 : ℝ) < Real.log 2 / 2 := by positivity
    filter_upwards [eventually_ge_atTop 2, h1.eventually (gt_mem_nhds hlog2),
      h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with z hz h1z h2z
    have hz_pos : (0 : ℝ) < z := by positivity
    rw [div_lt_iff₀ hz_pos] at h1z h2z
    constructor
    · have hth := Chebyshev.theta_ge z
      linarith
    · linarith
  filter_upwards [eventually_ge_atTop 2, tendsto_cutoff_atTop.eventually hge_z] with x hx ⟨hl, hu⟩
  constructor
  · exact hl.trans (theta_cutoff_le_log hx)
  · have hth := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ cutoff x by positivity)
    have hlt := log_lt_theta_cutoff_add hx
    linarith

lemma tendsto_log_cutoff_div_log_log :
    Tendsto (fun x : ℕ => Real.log (cutoff x : ℝ) / Real.log (Real.log x)) atTop (𝓝 1) := by
  have hloglog : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  set C := max |Real.log (Real.log 2 / 2)| |Real.log (Real.log 4 + 1)|
  have hdiff : ∀ᶠ x : ℕ in atTop,
      |Real.log (cutoff x : ℝ) - Real.log (Real.log x)| ≤ C := by
    filter_upwards [eventually_ge_atTop 3, eventually_cutoff_bounds] with x hx ⟨hl, hu⟩
    have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hc_pos : 0 < (cutoff x : ℝ) := by
      have := two_le_cutoff (by omega : 2 ≤ x); positivity
    have hc1 : 0 < Real.log 2 / 2 := by positivity
    have hc2 : 0 < Real.log 4 + 1 := by positivity
    have h1 : Real.log (Real.log 2 / 2) + Real.log (cutoff x : ℝ) ≤ Real.log (Real.log x) := by
      rw [← Real.log_mul hc1.ne' hc_pos.ne']
      exact Real.log_le_log (by positivity) hl
    have h2 : Real.log (Real.log x) ≤ Real.log (Real.log 4 + 1) + Real.log (cutoff x : ℝ) := by
      rw [← Real.log_mul hc2.ne' hc_pos.ne']
      exact Real.log_le_log hlogx hu
    rw [abs_le]
    constructor
    · linarith [le_abs_self (Real.log (Real.log 4 + 1)),
        le_max_right |Real.log (Real.log 2 / 2)| |Real.log (Real.log 4 + 1)|]
    · linarith [neg_abs_le (Real.log (Real.log 2 / 2)),
        le_max_left |Real.log (Real.log 2 / 2)| |Real.log (Real.log 4 + 1)|]
  have h0 : Tendsto (fun x : ℕ => (Real.log (cutoff x : ℝ) - Real.log (Real.log x)) /
      Real.log (Real.log x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C).div_atTop hloglog)
    filter_upwards [hdiff, hloglog.eventually_gt_atTop 0] with x hx hpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hx hpos.le
  have h1 := h0.add (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hloglog.eventually_gt_atTop 0] with x hpos
  field_simp [hpos.ne']
  ring

lemma tendsto_theta_cutoff_div_log :
    Tendsto (fun x : ℕ => θ (cutoff x : ℝ) / Real.log x) atTop (𝓝 1) := by
  have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun x : ℕ => Real.log (2 * (cutoff x : ℝ)) / Real.log x) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun t : ℝ => Real.log (2 * (2 / Real.log 2) * t) / t) atTop (𝓝 0) := by
      have h0' : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      set c := 2 * (2 / Real.log 2)
      have hc : 0 < c := by positivity
      have h' := (h0'.comp (Tendsto.const_mul_atTop hc tendsto_id)).const_mul c
      simp only [mul_zero] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [Function.comp_apply, id_eq]
      field_simp [hc.ne', ht.ne']
    refine squeeze_zero' ?_ ?_ (hlog_div.comp hlogx)
    · filter_upwards [eventually_ge_atTop 3] with x hx
      have hc : (1 : ℝ) ≤ 2 * (cutoff x : ℝ) := by
        have := two_le_cutoff (by omega : 2 ≤ x)
        exact_mod_cast (by omega : 1 ≤ 2 * cutoff x)
      have hl : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
      exact div_nonneg (Real.log_nonneg hc) hl
    · filter_upwards [eventually_ge_atTop 3, eventually_cutoff_bounds] with x hx ⟨hl, _⟩
      have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
      have hc_pos : 0 < (cutoff x : ℝ) := by
        have := two_le_cutoff (by omega : 2 ≤ x); positivity
      have hc_le : (cutoff x : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        linarith
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by linarith)) hlog_pos.le
  have hlow : Tendsto (fun x : ℕ => 1 - Real.log (2 * (cutoff x : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with x hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    rw [sub_le_iff_le_add, ← add_div, one_le_div hlog_pos]
    exact (log_lt_theta_cutoff_add (by omega)).le
  · filter_upwards [eventually_ge_atTop 3] with x hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    rw [div_le_one hlog_pos]
    exact theta_cutoff_le_log (by omega)

lemma tendsto_card_primesThrough_cutoff :
    Tendsto (fun x : ℕ =>
      ((primesThrough (cutoff x)).card : ℝ) / (Real.log x / Real.log (Real.log x)))
      atTop (𝓝 1) := by
  have hbigO := Chebyshev.primeCounting_sub_theta_div_log_isBigO
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hC⟩ := hbigO
  have hcutoff_real : Tendsto (fun x : ℕ => (cutoff x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_cutoff_atTop
  have hlog_cutoff : Tendsto (fun x : ℕ => Real.log (cutoff x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcutoff_real
  have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogx
  have hmain : Tendsto (fun x : ℕ =>
      (θ (cutoff x : ℝ) / Real.log (cutoff x : ℝ)) / (Real.log x / Real.log (Real.log x)))
      atTop (𝓝 1) := by
    have h1 := tendsto_theta_cutoff_div_log.mul (tendsto_log_cutoff_div_log_log.inv₀ one_ne_zero)
    simp only [inv_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hlogx.eventually_gt_atTop 0, hloglog.eventually_gt_atTop 0,
      hlog_cutoff.eventually_gt_atTop 0] with x hx1 hx2 hx3
    field_simp [hx1.ne', hx2.ne', hx3.ne']
  have herr : Tendsto (fun x : ℕ =>
      (((primesThrough (cutoff x)).card : ℝ) - θ (cutoff x : ℝ) / Real.log (cutoff x : ℝ)) /
        (Real.log x / Real.log (Real.log x))) atTop (𝓝 0) := by
    have hbound : Tendsto (fun x : ℕ =>
        (|C| * (2 / Real.log 2)) * (Real.log (Real.log x) / Real.log (cutoff x : ℝ)) /
          Real.log (cutoff x : ℝ)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := |C| * (2 / Real.log 2))).mul
        (tendsto_log_cutoff_div_log_log.inv₀ one_ne_zero)
      have h2 := h1.div_atTop hlog_cutoff
      refine h2.congr' ?_
      filter_upwards [hloglog.eventually_gt_atTop 0, hlog_cutoff.eventually_gt_atTop 0] with x h1 h2
      field_simp [h1.ne', h2.ne']
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hcutoff_real.eventually hC, eventually_cutoff_bounds,
      hlogx.eventually_gt_atTop 0, hloglog.eventually_gt_atTop 0,
      hlog_cutoff.eventually_gt_atTop 0, eventually_ge_atTop 3] with x hCx ⟨hl, _⟩ hx1 hx2 hx3 hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (div_pos hx1 hx2)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.floor_natCast,
      ← primesThrough_card_eq_primeCounting] at hCx
    have hc_pos : 0 < (cutoff x : ℝ) := by
      have := two_le_cutoff (by omega : 2 ≤ x); positivity
    have hc_le : (cutoff x : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    rw [abs_of_pos (div_pos hc_pos (sq_pos_of_pos hx3))] at hCx
    calc |((primesThrough (cutoff x)).card : ℝ) - θ (cutoff x : ℝ) / Real.log (cutoff x : ℝ)| /
            (Real.log x / Real.log (Real.log x))
        ≤ (C * ((cutoff x : ℝ) / (Real.log (cutoff x : ℝ)) ^ 2)) /
            (Real.log x / Real.log (Real.log x)) :=
          div_le_div_of_nonneg_right hCx (div_pos hx1 hx2).le
      _ ≤ (|C| * (((2 / Real.log 2) * Real.log x) / (Real.log (cutoff x : ℝ)) ^ 2)) /
            (Real.log x / Real.log (Real.log x)) := by
          gcongr
          exact le_abs_self C
      _ = |C| * (2 / Real.log 2) * (Real.log (Real.log x) / Real.log (cutoff x : ℝ)) /
            Real.log (cutoff x : ℝ) := by
          field_simp [hx1.ne', hx2.ne', hx3.ne']
  have hsum := hmain.add herr
  simp only [add_zero] at hsum
  refine hsum.congr fun x => by ring

-- Section 2: Goldbach rough count and disproof of naive limit

noncomputable def goodZMod (n m : ℕ) [NeZero m] : Finset (ZMod m) :=
  letI := Classical.decPred (fun u : ZMod m => IsUnit u ∧ IsUnit ((n : ZMod m) - u))
  Finset.univ.filter fun u => IsUnit u ∧ IsUnit ((n : ZMod m) - u)

lemma goodZMod_one (n : ℕ) : (goodZMod n 1).card = 1 := by
  have : goodZMod n 1 = Finset.univ := by
    ext u
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro ⟨isUnit_of_subsingleton u, isUnit_of_subsingleton _⟩
  rw [this, Finset.card_univ, ZMod.card]

lemma goodZMod_mul_coprime (n : ℕ) {a b : ℕ} [NeZero a] [NeZero b] (hcop : a.Coprime b) :
    (goodZMod n (a * b)).card = (goodZMod n a).card * (goodZMod n b).card := by
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
    have h1 : IsUnit (e u) := hu.1.map e.toMonoidHom
    have h2 : IsUnit (e ((n : ZMod (a * b)) - u)) := hu.2.map e.toMonoidHom
    rw [map_sub, map_natCast] at h2
    rw [Prod.isUnit_iff] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · intro u₁ _ u₂ _ h
    exact e.injective h
  · intro ⟨u₁, u₂⟩ h
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h
    refine ⟨e.symm (u₁, u₂), ?_, e.apply_symm_apply (u₁, u₂)⟩
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : IsUnit (u₁, u₂) := Prod.isUnit_iff.mpr ⟨h.1.1, h.2.1⟩
    have h2 : IsUnit ((n : ZMod a) - u₁, (n : ZMod b) - u₂) := Prod.isUnit_iff.mpr ⟨h.1.2, h.2.2⟩
    refine ⟨h1.map e.symm.toMonoidHom, ?_⟩
    have heq : e.symm ((n : ZMod a) - u₁, (n : ZMod b) - u₂) = (n : ZMod (a * b)) - e.symm (u₁, u₂) := by
      apply e.injective
      simp only [RingEquiv.apply_symm_apply, map_sub, map_natCast]
      rfl
    rw [← heq]
    exact h2.map e.symm.toMonoidHom

lemma goodZMod_prime_cast (n p : ℕ) (hp : p.Prime) [NeZero p] :
    ((goodZMod n p).card : ℝ) = (p : ℝ) * (1 - (if p ∣ n then 1 else 2 : ℝ) / (p : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hset : goodZMod n p = Finset.univ \ ({0, (n : ZMod p)} : Finset (ZMod p)) := by
    ext u
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, isUnit_iff_ne_zero, sub_ne_zero, not_or]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Ne.symm h2⟩⟩
  rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hdiv : p ∣ n
  · have hzero : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdiv
    have hcard : ({0, (n : ZMod p)} : Finset (ZMod p)).card = 1 := by simp [hzero]
    rw [hcard, if_pos hdiv, Nat.cast_sub (by have := hp.two_le; omega)]
    push_cast
    field_simp [hp_pos.ne']
  · have hne : (n : ZMod p) ≠ 0 := by
      intro h; exact hdiv ((ZMod.natCast_eq_zero_iff n p).mp h)
    have hcard : ({0, (n : ZMod p)} : Finset (ZMod p)).card = 2 := by
      rw [Finset.card_pair hne.symm]
    rw [hcard, if_neg hdiv, Nat.cast_sub hp.two_le]
    push_cast
    field_simp [hp_pos.ne']

lemma goodZMod_card_congr {n m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂) :
    (goodZMod n m₁).card = (goodZMod n m₂).card := by
  subst h; rfl

lemma goodZMod_prod_primes (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ [NeZero (∏ p ∈ S, p)],
    ((goodZMod n (∏ p ∈ S, p)).card : ℝ) =
      ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, (1 - (if p ∣ n then 1 else 2 : ℝ) / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [goodZMod_one]
  | @insert p s hp hs =>
    intro _
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hs_prime q hq).ne_zero⟩
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun heq => hp (heq ▸ hq))
    have hprod_eq : ∏ q ∈ insert p s, q = p * ∏ q ∈ s, q := Finset.prod_insert hp
    have hcard_eq : (goodZMod n (∏ q ∈ insert p s, q)).card =
        (goodZMod n (p * ∏ q ∈ s, q)).card := goodZMod_card_congr hprod_eq
    rw [hcard_eq, goodZMod_mul_coprime n hcop, Nat.cast_mul,
      goodZMod_prime_cast n p hp_prime, hs hs_prime, hprod_eq, Nat.cast_mul, Finset.prod_insert hp]
    ring

lemma goldbachRough_eq_card_goodZMod {n : ℕ} (hn : 2 ≤ n)
    [NeZero (OMA.S_mo_338247.primorial (cutoff n))] :
    goldbachRough n = (goodZMod n (OMA.S_mo_338247.primorial (cutoff n))).card := by
  set M := OMA.S_mo_338247.primorial (cutoff n)
  have hM2 : 2 ≤ M := two_le_primorial_cutoff hn
  have hMn : M ≤ n := primorial_cutoff_le hn
  unfold goldbachRough
  dsimp only
  refine Finset.card_bij (fun a _ => (a : ZMod M)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(ZMod.isUnit_iff_coprime a M).mpr ha.2.2.1, ?_⟩
    rw [← Nat.cast_sub ha.2.1.le]
    exact (ZMod.isUnit_iff_coprime (n - a) M).mpr ha.2.2.2
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have ha₁_lt : a₁ < M := by
      rcases ha₁.1.2.lt_or_eq with h | rfl
      · exact h
      · have := ha₁.2.2.1; rw [Nat.coprime_self] at this; omega
    have ha₂_lt : a₂ < M := by
      rcases ha₂.1.2.lt_or_eq with h | rfl
      · exact h
      · have := ha₂.2.2.1; rw [Nat.coprime_self] at this; omega
    have h1 : ((a₁ : ZMod M).val) = a₁ := ZMod.val_natCast_of_lt ha₁_lt
    have h2 : ((a₂ : ZMod M).val) = a₂ := ZMod.val_natCast_of_lt ha₂_lt
    rw [← h1, ← h2, heq]
  · intro u hu
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hu_lt : u.val < M := ZMod.val_lt u
    have hu_pos : 1 ≤ u.val := by
      by_contra h
      have h0 : u.val = 0 := by omega
      have hu0 : u = 0 := by
        rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero]
      rw [hu0, isUnit_zero_iff] at hu
      have hcard : Fintype.card (ZMod M) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr (subsingleton_of_zero_eq_one hu.1)
      rw [ZMod.card] at hcard
      omega
    refine ⟨u.val, ?_, ZMod.natCast_zmod_val u⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hcop1 : Nat.Coprime u.val M := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hu.1
    have hcop2 : Nat.Coprime (n - u.val) M := by
      rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub (by omega : u.val ≤ n), ZMod.natCast_zmod_val]
      exact hu.2
    exact ⟨⟨hu_pos, hu_lt.le⟩, by omega, hcop1, hcop2⟩

lemma goldbach_exact (n : ℕ) (hn : 2 ≤ n) :
    (goldbachRough n : ℝ) = (OMA.S_mo_338247.primorial (cutoff n) : ℝ) * goldbachProduct n := by
  have : NeZero (∏ p ∈ primesThrough (cutoff n), p) := ⟨(primorial_pos' _).ne'⟩
  have : NeZero (OMA.S_mo_338247.primorial (cutoff n)) := ⟨(primorial_pos' _).ne'⟩
  rw [goldbachRough_eq_card_goodZMod hn]
  exact goodZMod_prod_primes n (primesThrough (cutoff n)) fun p hp => by
    simp only [primesThrough, Finset.mem_filter] at hp
    exact hp.2

lemma goldbachProduct_even_pos {x : ℕ} (hx : 1 ≤ x) : 0 < goldbachProduct (2 * x) := by
  unfold goldbachProduct
  refine Finset.prod_pos fun p hp => ?_
  simp only [primesThrough, Finset.mem_filter] at hp
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
  by_cases h2 : p = 2
  · subst h2
    have hdiv : 2 ∣ 2 * x := dvd_mul_right 2 x
    rw [if_pos hdiv]
    norm_num
  · have hp3 : (3 : ℝ) ≤ p := by
      have := hp.2.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    split_ifs <;> rw [sub_pos, div_lt_one hp_pos] <;> linarith

lemma not_tendsto_goldbach :
    ¬ Tendsto (fun x : ℕ =>
      (goldbachRough (2 * x) : ℝ) / (((2 * x : ℕ) : ℝ) * goldbachProduct (2 * x)))
      atTop (𝓝 1) := by
  intro hlim
  have hlt := hlim.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  rw [eventually_atTop] at hlt
  obtain ⟨N, hN⟩ := hlt
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N 2)
  set x := OMA.S_mo_338247.primorial p
  have hx_ge_p : p ≤ x := by
    rw [show x = _root_.primorial p from primorial_eq_mathlib p]
    exact le_primorial_self
  have hxN : N ≤ x := (le_max_left N 2).trans (hNp.trans hx_ge_p)
  have hx_pos : 1 ≤ x := by have := primorial_pos' p; omega
  have hcut : cutoff (2 * x) = p := by
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have hq_prime : (cutoff (2 * x)).Prime := cutoff_prime (by omega)
      have hq3 : 3 ≤ cutoff (2 * x) := by have := hp.two_le; omega
      have hle : OMA.S_mo_338247.primorial (cutoff (2 * x)) ≤ 2 * x :=
        primorial_cutoff_le (by omega)
      have hmul_le : OMA.S_mo_338247.primorial p * cutoff (2 * x) ≤
          OMA.S_mo_338247.primorial (cutoff (2 * x)) := by
        have hsub : insert (cutoff (2 * x)) (primesThrough p) ⊆ primesThrough (cutoff (2 * x)) := by
          intro r hr
          simp only [Finset.mem_insert, primesThrough, Finset.mem_filter, Finset.mem_range] at hr ⊢
          rcases hr with rfl | ⟨hr1, hr2⟩
          · exact ⟨by omega, hq_prime⟩
          · exact ⟨by omega, hr2⟩
        have hnotmem : cutoff (2 * x) ∉ primesThrough p := by
          simp only [primesThrough, Finset.mem_filter, Finset.mem_range]; omega
        calc OMA.S_mo_338247.primorial p * cutoff (2 * x)
            = ∏ r ∈ insert (cutoff (2 * x)) (primesThrough p), r := by
              rw [Finset.prod_insert hnotmem, mul_comm]; rfl
          _ ≤ ∏ r ∈ primesThrough (cutoff (2 * x)), r := by
              refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun r hr _ => ?_
              simp only [primesThrough, Finset.mem_filter] at hr
              exact hr.2.one_le
      have h3 : x * 3 ≤ 2 * x := le_trans (Nat.mul_le_mul_left x hq3) (hmul_le.trans hle)
      omega
    · exact le_cutoff_of_prime_primorial_le hp (by omega)
  have hval : (goldbachRough (2 * x) : ℝ) / (((2 * x : ℕ) : ℝ) * goldbachProduct (2 * x)) = 1 / 2 := by
    rw [goldbach_exact (2 * x) (by omega), hcut, show OMA.S_mo_338247.primorial p = x from rfl]
    have hgp : goldbachProduct (2 * x) ≠ 0 := (goldbachProduct_even_pos hx_pos).ne'
    have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    push_cast
    field_simp [hgp, hx_ne]
  have hlt_x := hN x hxN
  rw [hval] at hlt_x
  linarith

-- Section 3: Mertens First, Second, and Third Theorems

noncomputable def mertensSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesThrough n, Real.log p / p

noncomputable def recipSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesThrough n, (1 : ℝ) / p

lemma log_factorial_eq_sum_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ p ∈ primesThrough n, (n.factorial.factorization p : ℝ) * Real.log p := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) = ∏ p ∈ primesThrough n, (p : ℝ) ^ n.factorial.factorization p := by
    have h1 : n.factorial = ∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p :=
      (Nat.factorization_prod_pow_eq_self hne).symm
    have hsub : n.factorial.primeFactors ⊆ primesThrough n := by
      intro p hp
      simp only [Nat.mem_primeFactors, ne_eq] at hp
      simp only [primesThrough, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hp.1.dvd_factorial.mp hp.2.1), hp.1⟩
    have h2 : ∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p =
        ∏ p ∈ primesThrough n, p ^ n.factorial.factorization p := by
      refine Finset.prod_subset hsub fun p _ hp_not => ?_
      rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not),
        pow_zero]
    nth_rw 1 [h1, h2]
    push_cast
    rfl
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  · intro p hp
    simp only [primesThrough, Finset.mem_filter] at hp
    exact pow_ne_zero _ (by exact_mod_cast hp.2.ne_zero)

lemma abs_log_factorial_sub_mul_log_le (n : ℕ) (hn : 1 ≤ n) :
    |Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n| ≤ (n : ℝ) := by
  rw [abs_le]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  constructor
  · have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
      Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
    have hmul : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp hexp
    have hlog := Real.log_le_log (by positivity) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith
  · have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have hlog := Real.log_le_log hfac_pos hle
    rw [Real.log_pow] at hlog
    linarith

lemma summable_log_div_mul_sub_one :
    Summable (fun k : ℕ => if 2 ≤ k then Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) else 0) := by
  have hsum : Summable (fun k : ℕ => 4 * ((k : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    refine Summable.mul_left 4 ?_
    simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
  · split_ifs with hk
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
      have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      positivity
    · exact le_rfl
  · split_ifs with hk
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk_pos : (0 : ℝ) < k := by linarith
      have hlog : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log ((k : ℝ) ^ (1 / 2 : ℝ)) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        rw [Real.log_rpow hk_pos] at h1
        linarith
      have hden : (k : ℝ) ^ 2 / 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      calc Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
          ≤ (2 * (k : ℝ) ^ (1 / 2 : ℝ)) / ((k : ℝ) ^ 2 / 2) :=
            div_le_div₀ (by positivity) hlog (by positivity) hden
        _ = 4 * ((k : ℝ) ^ (1 / 2 : ℝ) / (k : ℝ) ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring
        _ = 4 * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_sub hk_pos]
            norm_num
    · positivity

lemma mertens_first : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |mertensSum n - Real.log n| ≤ C := by
  set C₀ := ∑' k : ℕ, if 2 ≤ k then Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) else 0
  have hC₀_nonneg : 0 ≤ C₀ := by
    refine tsum_nonneg fun k => ?_
    split_ifs with hk
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
      have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      positivity
    · exact le_rfl
  refine ⟨1 + Real.log 4 + C₀, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hstep : |Real.log (n.factorial : ℝ) - (n : ℝ) * mertensSum n| ≤
      θ (n : ℝ) + (n : ℝ) * C₀ := by
    rw [log_factorial_eq_sum_primes, mertensSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ primesThrough n,
            ((n.factorial.factorization p : ℝ) * Real.log p - (n : ℝ) * (Real.log p / p))|
        ≤ ∑ p ∈ primesThrough n,
            |(n.factorial.factorization p : ℝ) * Real.log p - (n : ℝ) * (Real.log p / p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ primesThrough n,
            (Real.log p + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [primesThrough, Finset.mem_filter, Finset.mem_range] at hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
          have hp_pos : (0 : ℝ) < p := by linarith
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          have hfac_le : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
            have h := Nat.sub_one_mul_factorization_factorial (n := n) hp.2
            have hle : (p - 1) * n.factorial.factorization p ≤ n := h ▸ Nat.sub_le _ _
            have hle' : ((p : ℝ) - 1) * (n.factorial.factorization p : ℝ) ≤ (n : ℝ) := by
              rw [← Nat.cast_one, ← Nat.cast_sub hp.2.one_le]
              exact_mod_cast hle
            exact (le_div_iff₀ (by linarith)).mpr (by linarith)
          have hfac_ge : (n : ℝ) / (p : ℝ) - 1 ≤ (n.factorial.factorization p : ℝ) := by
            have h1 : n / p ≤ n.factorial.factorization p := by
              rw [Nat.factorization_factorial hp.2 (Nat.lt_succ_self _)]
              have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
                simp only [Finset.mem_Ico]
                exact ⟨le_rfl, Nat.succ_le_succ (Nat.log_pos hp.2.one_lt (by omega))⟩
              simpa [pow_one] using Finset.single_le_sum (f := fun i => n / p ^ i)
                (fun _ _ => Nat.zero_le _) hmem
            have h2 : (n : ℝ) / (p : ℝ) - 1 ≤ (n / p : ℕ) := by
              have hdiv : n < (n / p + 1) * p := by
                have := Nat.div_add_mod n p
                have := Nat.mod_lt n hp.2.pos
                nlinarith
              have hdiv' : (n : ℝ) < ((n / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast hdiv
              rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
              linarith
            exact h2.trans (by exact_mod_cast h1)
          have hdiff : |(n.factorial.factorization p : ℝ) - (n : ℝ) / (p : ℝ)| ≤
              1 + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [abs_le]
            constructor
            · have : (0 : ℝ) ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
                positivity
              linarith
            · have heq : (n : ℝ) / ((p : ℝ) - 1) - (n : ℝ) / (p : ℝ) =
                  (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
                ring
              linarith
          have hmul_eq : (n.factorial.factorization p : ℝ) * Real.log p - (n : ℝ) * (Real.log p / p) =
              ((n.factorial.factorization p : ℝ) - (n : ℝ) / p) * Real.log p := by ring
          rw [hmul_eq, abs_mul, abs_of_nonneg hlogp]
          calc |(n.factorial.factorization p : ℝ) - (n : ℝ) / p| * Real.log p
              ≤ (1 + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p :=
                mul_le_mul_of_nonneg_right hdiff hlogp
            _ = Real.log p + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      _ = (∑ p ∈ primesThrough n, Real.log p) +
            (n : ℝ) * ∑ p ∈ primesThrough n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ θ (n : ℝ) + (n : ℝ) * C₀ := by
          have hth : ∑ p ∈ primesThrough n, Real.log p = θ (n : ℝ) := by
            rw [Chebyshev.theta_eq_sum_primesLE_log, primesThrough_eq_primesLE]
          rw [hth]
          gcongr
          have hsum_le : ∑ p ∈ primesThrough n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) =
              ∑ p ∈ primesThrough n, if 2 ≤ p then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            simp only [primesThrough, Finset.mem_filter] at hp
            rw [if_pos hp.2.two_le]
          rw [hsum_le]
          exact summable_log_div_mul_sub_one.sum_le_tsum _ (fun k _ => by
            split_ifs with hk
            · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
              have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
              have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
              positivity
            · exact le_rfl)
  have hth_le : θ (n : ℝ) ≤ Real.log 4 * (n : ℝ) := Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hfac := abs_log_factorial_sub_mul_log_le n hn
  have htri : |(n : ℝ) * (mertensSum n - Real.log n)| ≤ (1 + Real.log 4 + C₀) * (n : ℝ) := by
    have : (n : ℝ) * (mertensSum n - Real.log n) =
        -((Real.log (n.factorial : ℝ) - (n : ℝ) * mertensSum n)) +
        (Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n) := by ring
    rw [this]
    calc |-((Real.log (n.factorial : ℝ) - (n : ℝ) * mertensSum n)) +
            (Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n)|
        ≤ |Real.log (n.factorial : ℝ) - (n : ℝ) * mertensSum n| +
            |Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n| := by
          have h := abs_add_le
            (-(Real.log (n.factorial : ℝ) - (n : ℝ) * mertensSum n))
            (Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n)
          rwa [abs_neg] at h
      _ ≤ (θ (n : ℝ) + (n : ℝ) * C₀) + (n : ℝ) := add_le_add hstep hfac
      _ ≤ (1 + Real.log 4 + C₀) * (n : ℝ) := by linarith
  rw [abs_mul, abs_of_pos hn_pos, mul_comm (n : ℝ)] at htri
  exact le_of_mul_le_mul_right htri hn_pos

lemma integrableOn_inv_mul_log_sq (a : ℝ) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Ioi a) := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) (t * Real.log t ^ 2)⁻¹ t := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 := ((Real.hasDerivAt_log ht0).inv hlog0).neg
    have heq : (t * Real.log t ^ 2)⁻¹ = -(-t⁻¹ / Real.log t ^ 2) := by
      field_simp [ht0, hlog0]
    rw [heq]
    exact h1
  have hlim : Tendsto (fun u : ℝ => -(Real.log u)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun t ht => by
      have ht1 : 1 < t := ha.trans ht
      have := Real.log_pos ht1
      positivity)
    hlim

lemma integral_Ioi_inv_mul_log_sq (a : ℝ) (ha : 1 < a) :
    ∫ t in Set.Ioi a, (t * Real.log t ^ 2)⁻¹ = (Real.log a)⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) (t * Real.log t ^ 2)⁻¹ t := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 := ((Real.hasDerivAt_log ht0).inv hlog0).neg
    have heq : (t * Real.log t ^ 2)⁻¹ = -(-t⁻¹ / Real.log t ^ 2) := by
      field_simp [ht0, hlog0]
    rw [heq]
    exact h1
  have hlim : Tendsto (fun u : ℝ => -(Real.log u)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_inv_mul_log_sq a ha) hlim
  linarith

lemma Icc_zero_eq_range_succ (m : ℕ) : Finset.Icc 0 m = Finset.range (m + 1) := by
  ext k
  simp [Nat.lt_succ_iff]

lemma mertens_second :
    ∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |recipSum ⌊x⌋₊ - Real.log (Real.log x) - M| ≤ C / Real.log x := by
  obtain ⟨C₀, hC₀_nonneg, hM1⟩ := mertens_first
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k / k else 0
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = mertensSum ⌊t⌋₊ := by
    intro t
    simp only [c, mertensSum, primesThrough, Finset.sum_filter, Icc_zero_eq_range_succ]
  have hfc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (Real.log k)⁻¹ * c k = recipSum ⌊t⌋₊ := by
    intro t
    simp only [c, recipSum, primesThrough, Finset.sum_filter, Icc_zero_eq_range_succ]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hlog : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp [hlog]
    · simp
  let R : ℝ → ℝ := fun t => mertensSum ⌊t⌋₊ - Real.log t
  have hR_bound : ∀ t : ℝ, 2 ≤ t → |R t| ≤ C₀ + Real.log 2 := by
    intro t ht
    have hfl_ge : 1 ≤ ⌊t⌋₊ := by
      have : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
      omega
    have hfl_pos : (0 : ℝ) < ⌊t⌋₊ := by positivity
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have ht_le : t ≤ 2 * (⌊t⌋₊ : ℝ) := by
      have : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      have : (2 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor ht
      linarith
    have hlog_diff : |Real.log (⌊t⌋₊ : ℝ) - Real.log t| ≤ Real.log 2 := by
      rw [abs_le]
      have h1 : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log hfl_pos hfl_le
      have h2 : Real.log t ≤ Real.log (2 * (⌊t⌋₊ : ℝ)) := Real.log_le_log (by linarith) ht_le
      rw [Real.log_mul two_ne_zero hfl_pos.ne'] at h2
      constructor <;> linarith
    have h1 := hM1 ⌊t⌋₊ hfl_ge
    calc |mertensSum ⌊t⌋₊ - Real.log t|
        = |(mertensSum ⌊t⌋₊ - Real.log (⌊t⌋₊ : ℝ)) + (Real.log (⌊t⌋₊ : ℝ) - Real.log t)| := by
          ring_nf
      _ ≤ |mertensSum ⌊t⌋₊ - Real.log (⌊t⌋₊ : ℝ)| + |Real.log (⌊t⌋₊ : ℝ) - Real.log t| :=
          abs_add_le _ _
      _ ≤ C₀ + Real.log 2 := add_le_add h1 hlog_diff
  set C₁ := C₀ + Real.log 2
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hR_meas : AEStronglyMeasurable (fun t : ℝ => R t / (t * Real.log t ^ 2))
      (volume.restrict (Set.Ioi 2)) := by
    have h1 : Measurable (fun t : ℝ => mertensSum ⌊t⌋₊) :=
      (measurable_of_countable mertensSum).comp Nat.measurable_floor
    have h2 : Measurable (fun t : ℝ => (mertensSum ⌊t⌋₊ - Real.log t) / (t * Real.log t ^ 2)) :=
      (h1.sub Real.measurable_log).div (measurable_id.mul (Real.measurable_log.pow_const 2))
    exact h2.aestronglyMeasurable
  have hR_int : IntegrableOn (fun t : ℝ => R t / (t * Real.log t ^ 2)) (Set.Ioi 2) := by
    refine Integrable.mono' ((integrableOn_inv_mul_log_sq 2 one_lt_two).const_mul C₁) hR_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
    have ht1 : 1 < t := one_lt_two.trans ht
    have hden_pos : 0 < t * Real.log t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos ht1))
    rw [abs_of_pos hden_pos]
    exact mul_le_mul_of_nonneg_right (hR_bound t ht.le) (inv_nonneg.mpr hden_pos.le)
  set M := 1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, R t / (t * Real.log t ^ 2)
  refine ⟨M, 2 * C₁, by positivity, fun x hx => ?_⟩
  have hderiv_inv_log : ∀ t : ℝ, 1 < t →
      deriv (fun u : ℝ => (Real.log u)⁻¹) t = -(t * Real.log t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have h1 := ((Real.hasDerivAt_log ht0).inv hlog0).deriv
    change deriv (fun u : ℝ => (Real.log u)⁻¹) t = -t⁻¹ / Real.log t ^ 2 at h1
    rw [h1]
    field_simp [ht0, hlog0]
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (Real.log t)⁻¹)
    (by simp [c, Nat.not_prime_zero]) (by simp [c, Nat.not_prime_one]) x
    (fun t ⟨ht1, _⟩ => by
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      exact (Real.differentiableAt_log ht0).inv hlog0)
    (by
      have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 x) := by
        intro t ⟨ht1, _⟩
        have ht0 : t ≠ 0 := by linarith
        have hlog0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
        exact ContinuousAt.continuousWithinAt
          (((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
            (mul_ne_zero ht0 hlog0)).neg)
      exact hcont.integrableOn_Icc.congr_fun
        (fun t ht => (hderiv_inv_log t (by linarith [ht.1])).symm) measurableSet_Icc)
  rw [hfc_sum x, hc_sum x] at habel
  have hint_eq : ∫ t in Set.Ioc 2 x, deriv (fun u : ℝ => (Real.log u)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(∫ t in Set.Ioc 2 x, Real.log t / (t * Real.log t ^ 2)) -
      (∫ t in Set.Ioc 2 x, R t / (t * Real.log t ^ 2)) := by
    have hcongr : ∀ t ∈ Set.Ioc 2 x,
        deriv (fun u : ℝ => (Real.log u)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
          -(Real.log t / (t * Real.log t ^ 2) + R t / (t * Real.log t ^ 2)) := by
      intro t ht
      rw [hderiv_inv_log t (by linarith [ht.1]), hc_sum t]
      simp only [R]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_neg]
    have hint1 : IntegrableOn (fun t : ℝ => Real.log t / (t * Real.log t ^ 2)) (Set.Ioc 2 x) := by
      have hcont : ContinuousOn (fun t : ℝ => Real.log t / (t * Real.log t ^ 2)) (Set.Icc 2 x) := by
        intro t ⟨ht1, _⟩
        have ht0 : t ≠ 0 := by linarith
        have hlog0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
        exact ContinuousAt.continuousWithinAt ((Real.continuousAt_log ht0).div
          (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) (mul_ne_zero ht0 hlog0))
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun t : ℝ => R t / (t * Real.log t ^ 2)) (Set.Ioc 2 x) :=
      hR_int.mono_set Set.Ioc_subset_Ioi_self
    rw [integral_add hint1 hint2]
    ring
  have hloglog_int : ∫ t in Set.Ioc 2 x, Real.log t / (t * Real.log t ^ 2) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ t ∈ Set.uIcc 2 x,
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (Real.log t / (t * Real.log t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h1 := (Real.hasDerivAt_log hlog_pos.ne').comp t (Real.hasDerivAt_log ht0)
      have heq : Real.log t / (t * Real.log t ^ 2) = (Real.log t)⁻¹ * t⁻¹ := by
        field_simp [ht0, hlog_pos.ne']
      rw [heq]
      exact h1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact (Real.continuousAt_log ht0).div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) (mul_ne_zero ht0 hlog0)
  have hsplit : ∫ t in Set.Ioi 2, R t / (t * Real.log t ^ 2) =
      (∫ t in Set.Ioc 2 x, R t / (t * Real.log t ^ 2)) +
      (∫ t in Set.Ioi x, R t / (t * Real.log t ^ 2)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hR_int.mono_set Set.Ioc_subset_Ioi_self)
      (hR_int.mono_set (Set.Ioi_subset_Ioi hx)), Set.Ioc_union_Ioi_eq_Ioi hx]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hdiff_eq : recipSum ⌊x⌋₊ - Real.log (Real.log x) - M =
      R x / Real.log x - ∫ t in Set.Ioi x, R t / (t * Real.log t ^ 2) := by
    rw [habel, hint_eq, hloglog_int]
    simp only [M]
    rw [hsplit]
    have hmert : (Real.log x)⁻¹ * mertensSum ⌊x⌋₊ = 1 + R x / Real.log x := by
      simp only [R]
      field_simp [hlogx_pos.ne']
      ring
    linarith
  rw [hdiff_eq]
  have htail : |∫ t in Set.Ioi x, R t / (t * Real.log t ^ 2)| ≤ C₁ / Real.log x := by
    calc |∫ t in Set.Ioi x, R t / (t * Real.log t ^ 2)|
        ≤ ∫ t in Set.Ioi x, |R t / (t * Real.log t ^ 2)| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioi x, C₁ * (t * Real.log t ^ 2)⁻¹ := by
          refine setIntegral_mono_on (hR_int.mono_set (Set.Ioi_subset_Ioi hx)).abs
            ((integrableOn_inv_mul_log_sq x (by linarith)).const_mul C₁) measurableSet_Ioi ?_
          intro t ht
          have ht1 : 1 < t := by linarith [ht.out]
          have hden_pos : 0 < t * Real.log t ^ 2 :=
            mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos ht1))
          rw [abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hR_bound t (hx.trans ht.out.le))
            (inv_nonneg.mpr hden_pos.le)
      _ = C₁ * ∫ t in Set.Ioi x, (t * Real.log t ^ 2)⁻¹ := integral_const_mul _ _
      _ = C₁ / Real.log x := by
          rw [integral_Ioi_inv_mul_log_sq x (by linarith), div_eq_mul_inv]
  calc |R x / Real.log x - ∫ t in Set.Ioi x, R t / (t * Real.log t ^ 2)|
      ≤ |R x / Real.log x| + |∫ t in Set.Ioi x, R t / (t * Real.log t ^ 2)| := abs_sub _ _
    _ ≤ C₁ / Real.log x + C₁ / Real.log x := by
        refine add_le_add ?_ htail
        rw [abs_div, abs_of_pos hlogx_pos]
        exact div_le_div_of_nonneg_right (hR_bound x hx) hlogx_pos.le
    _ = 2 * C₁ / Real.log x := by ring

lemma integral_log_mul_exp_neg :
    ∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  have h1 : HasDerivAt Complex.GammaIntegral
      (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))) 1 :=
    Complex.hasDerivAt_GammaIntegral (by simp)
  have heq : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  have h2 : HasDerivAt Complex.Gamma
      (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))) 1 :=
    h1.congr_of_eventuallyEq heq
  have h3 := Complex.hasDerivAt_Gamma_one
  have huniq := h2.unique h3
  have hint_simp : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))) =
      ((∫ t : ℝ in Set.Ioi 0, Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
    calc (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t)))
        = ∫ t : ℝ in Set.Ioi 0, ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          simp [sub_self, Complex.cpow_zero]
      _ = ((∫ t : ℝ in Set.Ioi 0, Real.log t * Real.exp (-t) : ℝ) : ℂ) := integral_ofReal
  rw [hint_simp] at huniq
  have hre := congrArg Complex.re huniq
  simpa using hre

lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioc 0 1) := by
    have hrpow : IntegrableOn (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ))
        (r := -(1 / 2 : ℝ)) (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
      exact h.const_mul 2
    refine hrpow.mono' ?_ ?_
    · exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hu.1
      have hu_le : u ≤ 1 := hu.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonpos (Real.log_nonpos hu_pos.le hu_le)]
      have hlog_le : -Real.log u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
        have h1 : Real.log (u ^ (-(1 / 2 : ℝ))) ≤ u ^ (-(1 / 2 : ℝ)) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)).trans (by linarith)
        rw [Real.log_rpow hu_pos] at h1
        linarith
      calc (-Real.log u) * Real.exp (-u)
          ≤ (-Real.log u) * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
              (neg_nonneg.mpr (Real.log_nonpos hu_pos.le hu_le))
        _ = -Real.log u := mul_one _
        _ ≤ 2 * u ^ (-(1 / 2 : ℝ)) := hlog_le
  have h2 : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 1) := by
    have hexp : IntegrableOn (fun u : ℝ => Real.exp (-(u / 2))) (Set.Ioi 1) := by
      have := integrableOn_exp_mul_Ioi (show (-(1 / 2 : ℝ)) < 0 by norm_num) 1
      refine this.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
    refine hexp.mono' ?_ ?_
    · exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hu.out.le),
        abs_of_pos (Real.exp_pos _)]
      have hlog_le : Real.log u ≤ Real.exp (u / 2) := by
        have h1 : Real.log u ≤ u / 2 := by
          have : Real.log (u / 2) + Real.log 2 ≤ u / 2 := by
            have := Real.log_le_sub_one_of_pos (show 0 < u / 2 by linarith [hu.out])
            have : Real.log 2 < 1 := by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
            linarith
          rwa [← Real.log_mul (by linarith [hu.out]) two_ne_zero, div_mul_cancel₀ _ two_ne_zero] at this
        exact h1.trans (by linarith [Real.add_one_le_exp (u / 2)])
      calc Real.log u * Real.exp (-u)
          ≤ Real.exp (u / 2) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
        _ = Real.exp (-(u / 2)) := by rw [← Real.exp_add]; ring_nf
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

lemma not_prime_pow_ge_two {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (p ^ k).Prime := by
  intro hpr
  have h1 := hpr.eq_one_or_self_of_dvd p (dvd_pow_self _ (by omega))
  rcases h1 with h1 | h2
  · exact hp.ne_one h1
  · have hlt : p < p ^ k := lt_self_pow₀ hp.one_lt (by omega)
    omega

lemma nonprime_vonMangoldt_summable_one :
    Summable (fun n : ℕ => if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) * Real.log n)) := by
  have h2 : Summable (fun p : Nat.Primes => ∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 2) / (m + 2 : ℝ)) := by
    have hdom : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℝ) ^ 2)) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
        Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)
      have h1 := h0.comp_injective (show Function.Injective (fun p : Nat.Primes => (p : ℕ)) from
        Subtype.val_injective)
      exact h1.congr fun p => by simp [Function.comp_apply, one_div]
    refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun m => by positivity) (fun p => ?_)
      (hdom.mul_left 2)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hgeom : HasSum (fun m : ℕ => (1 / (p : ℝ)) ^ (m + 2))
        ((1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ))⁻¹) := by
      have h := (hasSum_geometric_of_lt_one (by positivity)
        (show 1 / (p : ℝ) < 1 by rw [div_lt_one (by linarith)]; linarith)).mul_left ((1 / (p : ℝ)) ^ 2)
      refine h.congr_fun fun m => ?_
      rw [pow_add, mul_comm]
    have hle : ∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 2) / (m + 2 : ℝ) ≤
        ∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 2) := by
      refine Summable.tsum_le_tsum (fun m => ?_) ?_ hgeom.summable
      · exact div_le_self (by positivity) (by linarith)
      · exact Summable.of_nonneg_of_le (fun m => by positivity)
          (fun m => div_le_self (by positivity) (by linarith)) hgeom.summable
    rw [hgeom.tsum_eq] at hle
    calc ∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 2) / (m + 2 : ℝ)
        ≤ (1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ))⁻¹ := hle
      _ ≤ (1 / (p : ℝ)) ^ 2 * 2 := by
          gcongr
          rw [inv_le_comm₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith) (by norm_num)]
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
      _ = 2 * (1 / (p : ℝ) ^ 2) := by ring
  have hprod : Summable (fun x : Nat.Primes × ℕ => (1 / (x.1 : ℝ)) ^ (x.2 + 2) / (x.2 + 2 : ℝ)) := by
    refine (summable_prod_of_nonneg (fun x => by positivity)).mpr ⟨fun p => ?_, h2⟩
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hgeom : Summable (fun m : ℕ => (1 / (p : ℝ)) ^ (m + 2)) := by
      have := (summable_geometric_of_lt_one (by positivity)
        (show 1 / (p : ℝ) < 1 by rw [div_lt_one (by linarith)]; linarith)).mul_left ((1 / (p : ℝ)) ^ 2)
      exact this.congr fun m => by rw [pow_add, mul_comm]
    exact Summable.of_nonneg_of_le (fun m => by positivity)
      (fun m => div_le_self (by positivity) (by linarith)) hgeom
  let emb : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2)
  have hemb_inj : Function.Injective emb := by
    intro ⟨p₁, m₁⟩ ⟨p₂, m₂⟩ h
    dsimp only [emb] at h
    have hp_eq : (p₁ : ℕ) = (p₂ : ℕ) := by
      have h1 : (p₁ : ℕ) ∣ (p₂ : ℕ) ^ (m₂ + 2) := h ▸ dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq p₁.2 p₂.2).mp (p₁.2.dvd_of_dvd_pow h1)
    have hp_sub : p₁ = p₂ := Subtype.ext hp_eq
    subst hp_sub
    have hm_eq : m₁ + 2 = m₂ + 2 := Nat.pow_right_injective p₁.2.two_le h
    exact Prod.ext rfl (by omega)
  rw [← Function.Injective.summable_iff (f := fun n : ℕ =>
      if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) * Real.log n)) hemb_inj]
  · refine hprod.congr fun ⟨p, m⟩ => ?_
    dsimp only [Function.comp_apply, emb]
    have hnp : ¬ ((p : ℕ) ^ (m + 2)).Prime := not_prime_pow_ge_two p.2 (by omega)
    rw [if_neg hnp, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime p.2, Nat.cast_pow, Real.log_pow]
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    push_cast
    rw [one_div_pow]
    field_simp [hlogp]
  · intro n hn
    by_cases hpr : n.Prime
    · simp [hpr]
    · rw [if_neg hpr]
      by_cases hpp : IsPrimePow n
      · exfalso
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, k, hp, hk, rfl⟩ := hpp
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          subst hk1
          exact hpr (by simpa using hp)
        exact hn ⟨⟨⟨p, hp⟩, k - 2⟩, by dsimp [emb]; congr 1; omega⟩
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
        simp

lemma tsum_nonprime_vonMangoldt_eq :
    (∑' n : ℕ, if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) * Real.log n)) =
      ∑' p : Nat.Primes, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) := by
  let emb : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2)
  have hemb_inj : Function.Injective emb := by
    intro ⟨p₁, m₁⟩ ⟨p₂, m₂⟩ h
    dsimp only [emb] at h
    have hp_eq : (p₁ : ℕ) = (p₂ : ℕ) := by
      have h1 : (p₁ : ℕ) ∣ (p₂ : ℕ) ^ (m₂ + 2) := h ▸ dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq p₁.2 p₂.2).mp (p₁.2.dvd_of_dvd_pow h1)
    have hp_sub : p₁ = p₂ := Subtype.ext hp_eq
    subst hp_sub
    have hm_eq : m₁ + 2 = m₂ + 2 := Nat.pow_right_injective p₁.2.two_le h
    exact Prod.ext rfl (by omega)
  have hterm_eq : ∀ x : Nat.Primes × ℕ,
      (if (emb x).Prime then (0 : ℝ) else Λ (emb x) / ((emb x : ℝ) * Real.log (emb x))) =
        (1 / (x.1 : ℝ)) ^ (x.2 + 2) / (x.2 + 2 : ℝ) := by
    rintro ⟨p, m⟩
    dsimp only [emb]
    have hnp : ¬ ((p : ℕ) ^ (m + 2)).Prime := not_prime_pow_ge_two p.2 (by omega)
    rw [if_neg hnp, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime p.2, Nat.cast_pow, Real.log_pow]
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    push_cast
    rw [one_div_pow]
    field_simp [hlogp]
  have hprod_sum : Summable (fun x : Nat.Primes × ℕ => (1 / (x.1 : ℝ)) ^ (x.2 + 2) / (x.2 + 2 : ℝ)) :=
    (nonprime_vonMangoldt_summable_one.comp_injective hemb_inj).congr hterm_eq
  have htsum_emb : (∑' n : ℕ, if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) * Real.log n)) =
      ∑' x : Nat.Primes × ℕ, (1 / (x.1 : ℝ)) ^ (x.2 + 2) / (x.2 + 2 : ℝ) := by
    have hhas : HasSum ((fun n : ℕ => if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) * Real.log n)) ∘ emb)
        (∑' x : Nat.Primes × ℕ, (1 / (x.1 : ℝ)) ^ (x.2 + 2) / (x.2 + 2 : ℝ)) := by
      refine hprod_sum.hasSum.congr_fun fun x => hterm_eq x
    have hhas' : HasSum (fun n : ℕ => if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) * Real.log n))
        (∑' x : Nat.Primes × ℕ, (1 / (x.1 : ℝ)) ^ (x.2 + 2) / (x.2 + 2 : ℝ)) := by
      refine (hemb_inj.hasSum_iff ?_).mp hhas
      intro n hn
      by_cases hpr : n.Prime
      · simp [hpr]
      · rw [if_neg hpr]
        by_cases hpp : IsPrimePow n
        · exfalso
          rw [isPrimePow_nat_iff] at hpp
          obtain ⟨p, k, hp, hk, rfl⟩ := hpp
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by omega
            subst hk1
            exact hpr (by simpa using hp)
          exact hn ⟨⟨⟨p, hp⟩, k - 2⟩, by dsimp [emb]; congr 1; omega⟩
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; simp
    exact hhas'.tsum_eq
  rw [htsum_emb]
  rw [Summable.tsum_prod' hprod_sum (fun p => hprod_sum.comp_injective (Prod.mk_right_injective p))]
  refine tsum_congr fun p => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  have habs : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by linarith)]
    linarith
  have hhas := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have htsum := hhas.tsum_eq
  rw [hhas.summable.tsum_eq_zero_add] at htsum
  simp only [zero_add, pow_one, Nat.cast_zero, div_one] at htsum
  have hshift : (∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 2) / (m + 2 : ℝ)) =
      ∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 1 + 1) / ((m + 1 : ℕ) + 1 : ℝ) := by
    refine tsum_congr fun m => by push_cast; ring
  rw [hshift]
  linarith

lemma summable_log_one_sub_sub_inv :
    Summable (fun p : Nat.Primes => -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) := by
  have h := nonprime_vonMangoldt_summable_one
  let emb : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2)
  have hemb_inj : Function.Injective emb := by
    intro ⟨p₁, m₁⟩ ⟨p₂, m₂⟩ heq
    dsimp only [emb] at heq
    have hp_eq : (p₁ : ℕ) = (p₂ : ℕ) := by
      have h1 : (p₁ : ℕ) ∣ (p₂ : ℕ) ^ (m₂ + 2) := heq ▸ dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq p₁.2 p₂.2).mp (p₁.2.dvd_of_dvd_pow h1)
    have hp_sub : p₁ = p₂ := Subtype.ext hp_eq
    subst hp_sub
    exact Prod.ext rfl (by have := Nat.pow_right_injective p₁.2.two_le heq; omega)
  have hprod : Summable (fun x : Nat.Primes × ℕ => (1 / (x.1 : ℝ)) ^ (x.2 + 2) / (x.2 + 2 : ℝ)) := by
    refine (h.comp_injective hemb_inj).congr fun ⟨p, m⟩ => ?_
    dsimp only [Function.comp_apply, emb]
    have hnp : ¬ ((p : ℕ) ^ (m + 2)).Prime := not_prime_pow_ge_two p.2 (by omega)
    rw [if_neg hnp, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime p.2, Nat.cast_pow, Real.log_pow]
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    push_cast; rw [one_div_pow]; field_simp [hlogp]
  have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hprod).2
  refine houter.congr fun p => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  have habs : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; linarith
  have hhas := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have htsum := hhas.tsum_eq
  rw [hhas.summable.tsum_eq_zero_add] at htsum
  simp only [zero_add, pow_one, Nat.cast_zero, div_one] at htsum
  have hshift : (∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 2) / (m + 2 : ℝ)) =
      ∑' m : ℕ, (1 / (p : ℝ)) ^ (m + 1 + 1) / ((m + 1 : ℕ) + 1 : ℝ) := by
    refine tsum_congr fun m => by push_cast; ring
  rw [hshift]; linarith

lemma tendsto_nonprime_vonMangoldt :
    Tendsto (fun δ : ℝ => ∑' n : ℕ,
      if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n))
      (𝓝[>] 0)
      (𝓝 (∑' p : Nat.Primes, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)))) := by
  rw [← tsum_nonprime_vonMangoldt_eq]
  refine tendsto_tsum_of_dominated_convergence nonprime_vonMangoldt_summable_one (fun n => ?_) ?_
  · by_cases hpr : n.Prime
    · simp [hpr]
    · simp only [if_neg hpr]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : (0 : ℝ) < n := by positivity
        have hcont : ContinuousAt (fun δ : ℝ => Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n)) 0 := by
          have hpow : ContinuousAt (fun δ : ℝ => (n : ℝ) ^ (1 + δ)) 0 :=
            ContinuousAt.rpow continuousAt_const (continuousAt_const.add continuousAt_id)
              (Or.inl hn_pos.ne')
          by_cases hlog : Real.log (n : ℝ) = 0
          · simp [hlog, continuousAt_const]
          · exact continuousAt_const.div (hpow.mul continuousAt_const)
              (mul_ne_zero (Real.rpow_pos_of_pos hn_pos _).ne' hlog)
        simpa [add_zero, Real.rpow_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ n
    rw [Real.norm_eq_abs]
    by_cases hpr : n.Prime
    · simp [hpr]
    · simp only [if_neg hpr]
      by_cases hn1 : n ≤ 1
      · interval_cases n <;> simp
      · have hn_gt : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
        have hΛ_nn : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hn_gt.le (show (1 : ℝ) ≤ 1 + δ by linarith [hδ.out])
        rw [abs_of_nonneg (div_nonneg hΛ_nn (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hlog_pos).le)]
        exact div_le_div_of_nonneg_left hΛ_nn (mul_pos (by linarith) hlog_pos)
          (mul_le_mul_of_nonneg_right hpow_ge hlog_pos.le)

lemma prime_rpow_tsum_eq_integral {δ : ℝ} (hδ : 0 < δ) :
    (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ))) =
      δ * ∫ t in Set.Ioi 2, (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ) := by
  let c : ℕ → ℝ := fun k => if k.Prime then (1 : ℝ) / k else 0
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = recipSum ⌊t⌋₊ := by
    intro t
    simp only [c, recipSum, primesThrough, Finset.sum_filter, Icc_zero_eq_range_succ]
  have hfc_sum : ∀ N : ℕ, ∑ k ∈ Finset.Icc 0 N, (k : ℝ) ^ (-δ) * c k =
      ∑ p ∈ primesThrough N, (p : ℝ) ^ (-(1 + δ)) := by
    intro N
    simp only [c, primesThrough, Finset.sum_filter, Icc_zero_eq_range_succ]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.pos
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]
      ring_nf
    · simp
  have hsum_p : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(1 + δ))) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (show 1 < 1 + δ by linarith)
    have h1 := h0.comp_injective (show Function.Injective (fun p : Nat.Primes => (p : ℕ)) from
      Subtype.val_injective)
    refine h1.congr fun p => ?_
    rw [Function.comp_apply, Real.rpow_neg (by positivity)]
  have hlim_lhs : Tendsto (fun N : ℕ => ∑ p ∈ primesThrough N, (p : ℝ) ^ (-(1 + δ)))
      atTop (𝓝 (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ)))) := by
    have hnat : Summable (fun n : ℕ => if n.Prime then (n : ℝ) ^ (-(1 + δ)) else 0) :=
      (Nat.Primes.summable_iff_summable_ite (f := fun n : ℕ => (n : ℝ) ^ (-(1 + δ)))).mp hsum_p
    have htsum_eq : (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ))) =
        ∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-(1 + δ)) else 0 :=
      Nat.Primes.tprod_eq_tprod_ite (f := fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) |>.symm |> fun _ =>
        (Nat.Primes.tsum_eq_tsum_ite (f := fun n : ℕ => (n : ℝ) ^ (-(1 + δ))))
    rw [htsum_eq]
    have h := hnat.hasSum.tendsto_sum_nat
    refine (h.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp [primesThrough, Finset.sum_filter]
  have hlim_bdry : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ) * recipSum N) atTop (𝓝 0) := by
    obtain ⟨M, C, hC, hM2⟩ := mertens_second
    have hlog_pow : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + |M| + C / Real.log 2) * (N : ℝ) ^ (-δ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ δ) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => (|M| + C / Real.log 2) / (N : ℝ) ^ δ) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)).comp tendsto_natCast_atTop_atTop
      have hsum := h1.add h2
      simp only [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by positivity
      rw [Real.rpow_neg hN'.le]
      field_simp
      ring
    refine squeeze_zero_norm' ?_ hlog_pow
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hrec_nn : 0 ≤ recipSum N := Finset.sum_nonneg fun p _ => by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hrec_nn, mul_comm]
    gcongr
    have h2 := hM2 N hN2
    rw [Nat.floor_natCast, abs_le] at h2
    have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      exact (Real.log_le_sub_one_of_pos hlogN).trans (by linarith)
    have hdiv : C / Real.log (N : ℝ) ≤ C / Real.log 2 :=
      div_le_div_of_nonneg_left hC (Real.log_pos one_lt_two) (Real.log_le_log (by norm_num) hN2)
    linarith [le_abs_self M]
  have hint_dom : IntegrableOn (fun t : ℝ => (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ)) (Set.Ioi 2) := by
    obtain ⟨M, C, hC, hM2⟩ := mertens_second
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ))
        (volume.restrict (Set.Ioi 2)) := by
      have h1 : Measurable (fun t : ℝ => recipSum ⌊t⌋₊) :=
        (measurable_of_countable recipSum).comp Nat.measurable_floor
      exact (h1.mul (measurable_id.pow_const (-1 - δ))).aestronglyMeasurable
    have hbound_int : IntegrableOn
        (fun t : ℝ => ((2 / δ) * t ^ (δ / 2) + (|M| + C / Real.log 2)) * t ^ (-1 - δ))
        (Set.Ioi 2) := by
      have hi1 : IntegrableOn (fun t : ℝ => (2 / δ) * t ^ (-1 - δ / 2)) (Set.Ioi 2) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
      have hi2 : IntegrableOn (fun t : ℝ => (|M| + C / Real.log 2) * t ^ (-1 - δ)) (Set.Ioi 2) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
      refine (hi1.add hi2).congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht_pos : 0 < t := by linarith [ht.out]
      simp only [Pi.add_apply]
      have hexp : t ^ (δ / 2) * t ^ (-1 - δ) = t ^ (-1 - δ / 2) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      rw [← hexp]
      ring
    refine hbound_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := ht.out.le
    have hrec_nn : 0 ≤ recipSum ⌊t⌋₊ := Finset.sum_nonneg fun p _ => by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrec_nn, abs_of_nonneg (by positivity)]
    gcongr
    have h2 := hM2 t ht2
    rw [abs_le] at h2
    have hll : Real.log (Real.log t) ≤ (2 / δ) * t ^ (δ / 2) := by
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
      have h1 : Real.log (Real.log t) ≤ Real.log t :=
        (Real.log_le_sub_one_of_pos hlogt).trans (by linarith)
      have hlog_rpow : Real.log (t ^ (δ / 2)) ≤ t ^ (δ / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
      rw [Real.log_rpow (by linarith)] at hlog_rpow
      have h2' : Real.log t ≤ (2 / δ) * t ^ (δ / 2) := by
        have := mul_le_mul_of_nonneg_left hlog_rpow (show 0 ≤ 2 / δ by positivity)
        have heq : (2 / δ) * (δ / 2 * Real.log t) = Real.log t := by field_simp [hδ.ne']
        linarith
      exact h1.trans h2'
    have hdiv : C / Real.log t ≤ C / Real.log 2 :=
      div_le_div_of_nonneg_left hC (Real.log_pos one_lt_two) (Real.log_le_log (by norm_num) ht2)
    linarith [le_abs_self M]
  have hlim_rhs : Tendsto (fun N : ℕ => ∑ p ∈ primesThrough N, (p : ℝ) ^ (-(1 + δ)))
      atTop (𝓝 (δ * ∫ t in Set.Ioi 2, (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ))) := by
    have hint_tendsto : Tendsto (fun N : ℕ => ∫ t in Set.Ioc (2 : ℝ) N, (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ))
        atTop (𝓝 (∫ t in Set.Ioi 2, (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ))) := by
      have h := intervalIntegral_tendsto_integral_Ioi (a := 2) hint_dom tendsto_natCast_atTop_atTop
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hN)]
    have hcomb := hlim_bdry.add (hint_tendsto.const_mul δ)
    simp only [zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => t ^ (-δ))
      (by simp [c, Nat.not_prime_zero]) (by simp [c, Nat.not_prime_one]) (N : ℝ)
      (fun t ⟨ht1, _⟩ => Real.differentiableAt_rpow_const_of_ne (-δ) (by linarith))
      (by
        refine ContinuousOn.integrableOn_Icc fun t ⟨ht1, _⟩ =>
          ContinuousWithinAt.congr ?_
            (fun u hu => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))).deriv)
            (Real.hasDerivAt_rpow_const (Or.inl (by linarith))).deriv
        exact ContinuousAt.continuousWithinAt
          (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith)))))
    have hhc := hc_sum (N : ℝ)
    rw [Nat.floor_natCast] at hhc habel
    rw [hfc_sum N, hhc] at habel
    rw [habel]
    have hderiv_int : ∫ t in Set.Ioc (2 : ℝ) N, deriv (fun u : ℝ => u ^ (-δ)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        -(δ * ∫ t in Set.Ioc (2 : ℝ) N, (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ)) := by
      rw [← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hc_sum t, (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).deriv]
      have : -δ - 1 = -1 - δ := by ring
      rw [this]
      ring
    rw [hderiv_int]
    ring
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

lemma integral_Ioi_rpow_neg_one_sub {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (2 : ℝ), t ^ (-1 - δ) = (2 : ℝ) ^ (-δ) / δ := by
  rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
  have h1 : -1 - δ + 1 = -δ := by ring
  rw [h1]
  ring

lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun δ : ℝ => δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 := (h0.comp tendsto_inv_nhdsGT_zero).neg
  simp only [neg_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ _
  simp only [Function.comp_apply, Real.log_inv, div_inv_eq_mul]
  ring

lemma integral_log_log_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    δ * ∫ t in Set.Ioi (2 : ℝ), Real.log (Real.log t) * t ^ (-1 - δ) =
      (∫ u in Set.Ioi (δ * Real.log 2), Real.log u * Real.exp (-u)) -
      Real.log δ * Real.exp (-(δ * Real.log 2)) := by
  let φ : ℝ → ℝ := fun u => Real.exp (u / δ)
  have hφ_inj : Set.InjOn φ (Set.Ioi (δ * Real.log 2)) :=
    fun _ _ _ _ h => by
      have h1 := Real.exp_injective h
      exact (div_left_inj' hδ.ne').mp h1
  have hφ_deriv : ∀ u ∈ Set.Ioi (δ * Real.log 2),
      HasDerivWithinAt φ (δ⁻¹ * Real.exp (u / δ)) (Set.Ioi (δ * Real.log 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x / δ) (1 / δ) u := (hasDerivAt_id u).div_const δ
    have h2 : HasDerivAt φ (Real.exp (u / δ) * (1 / δ)) u := h1.exp
    rw [show δ⁻¹ * Real.exp (u / δ) = Real.exp (u / δ) * (1 / δ) by ring]
    exact h2.hasDerivWithinAt
  have hφ_img : φ '' Set.Ioi (δ * Real.log 2) = Set.Ioi 2 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : Real.log 2 < u / δ := (lt_div_iff₀ hδ).mpr (by linarith)
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp (u / δ) := Real.exp_lt_exp.mpr h1
    · intro ht
      refine ⟨δ * Real.log t, ?_, ?_⟩
      · exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) ht) hδ
      · rw [mul_div_cancel_left₀ _ hδ.ne', Real.exp_log (by linarith)]
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
    (fun t : ℝ => Real.log (Real.log t) * t ^ (-1 - δ))
  rw [hφ_img] at hcov
  rw [hcov, ← integral_const_mul]
  have hcongr : ∀ u ∈ Set.Ioi (δ * Real.log 2),
      δ * (|δ⁻¹ * Real.exp (u / δ)| • (Real.log (Real.log (φ u)) * (φ u) ^ (-1 - δ))) =
        Real.log u * Real.exp (-u) - Real.log δ * Real.exp (-u) := by
    intro u hu
    have hu_pos : 0 < u := lt_trans (mul_pos hδ (Real.log_pos one_lt_two)) hu
    simp only [φ, smul_eq_mul]
    rw [abs_of_pos (by positivity), Real.log_exp, Real.log_div hu_pos.ne' hδ.ne',
      ← Real.exp_mul]
    have hexp_mul : Real.exp (u / δ) * Real.exp (u / δ * (-1 - δ)) = Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hδ.ne']
      ring
    calc δ * (δ⁻¹ * Real.exp (u / δ) * ((Real.log u - Real.log δ) * Real.exp (u / δ * (-1 - δ))))
        = (δ * δ⁻¹) * (Real.log u - Real.log δ) * (Real.exp (u / δ) * Real.exp (u / δ * (-1 - δ))) := by
          ring
      _ = (Real.log u - Real.log δ) * Real.exp (-u) := by
          rw [mul_inv_cancel₀ hδ.ne', one_mul, hexp_mul]
      _ = Real.log u * Real.exp (-u) - Real.log δ * Real.exp (-u) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint1 : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi (δ * Real.log 2)) :=
    integrableOn_log_mul_exp_neg.mono_set (Set.Ioi_subset_Ioi (mul_pos hδ (Real.log_pos one_lt_two)).le)
  have hint2 : IntegrableOn (fun u : ℝ => Real.log δ * Real.exp (-u)) (Set.Ioi (δ * Real.log 2)) :=
    (integrableOn_exp_neg_Ioi (δ * Real.log 2)).const_mul _
  rw [integral_sub hint1 hint2, integral_const_mul, integral_exp_neg_Ioi]

lemma tendsto_error_integral_zero {C : ℝ} (hC : 0 ≤ C) {r : ℝ → ℝ}
    (hr_meas : Measurable r)
    (hr_bound : ∀ t : ℝ, 2 ≤ t → |r t| ≤ C / Real.log t) :
    Tendsto (fun δ : ℝ => δ * ∫ t in Set.Ioi (2 : ℝ), r t * t ^ (-1 - δ)) (𝓝[>] 0) (𝓝 0) := by
  have hbound : Tendsto (fun δ : ℝ => C * δ * (-Real.log (δ * Real.log 2) + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => δ * Real.log δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_mul_log_nhdsGT_zero
    have h2 : Tendsto (fun δ : ℝ => δ * Real.log (Real.log 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
        (Real.log (Real.log 2))
    have h3 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have hcomb := ((h1.add h2).neg.add h3).const_mul C
    simp only [add_zero, neg_zero, mul_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [Real.log_mul hδ.out.ne' (Real.log_pos one_lt_two).ne']
    ring
  refine squeeze_zero_norm' ?_ hbound
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * Real.log 2 < 1 := by
    have hcont : Tendsto (fun δ : ℝ => δ * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const (Real.log 2)
    exact hcont.eventually (gt_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδ1
  have hδ_pos : 0 < δ := hδ.out
  have ha_pos : 0 < δ * Real.log 2 := mul_pos hδ_pos (Real.log_pos one_lt_two)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
  have hint_dom : IntegrableOn (fun t : ℝ => (C / Real.log t) * t ^ (-1 - δ)) (Set.Ioi 2) := by
    have h1 := (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ < -1) (by norm_num : (0 : ℝ) < 2)).const_mul
      (C / Real.log 2)
    refine h1.mono' ((measurable_const.div Real.measurable_log).mul
      (measurable_id.pow_const (-1 - δ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := ht.out.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hC (Real.log_pos (by linarith)).le),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    gcongr
  have hint_r : IntegrableOn (fun t : ℝ => r t * t ^ (-1 - δ)) (Set.Ioi 2) := by
    refine hint_dom.mono' (hr_meas.mul (measurable_id.pow_const (-1 - δ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.out]) _)]
    exact mul_le_mul_of_nonneg_right (hr_bound t ht.out.le) (Real.rpow_nonneg (by linarith [ht.out]) _)
  have hcov : ∫ t in Set.Ioi (2 : ℝ), (1 / Real.log t) * t ^ (-1 - δ) =
      ∫ u in Set.Ioi (δ * Real.log 2), Real.exp (-u) / u := by
    let φ : ℝ → ℝ := fun u => Real.exp (u / δ)
    have hφ_inj : Set.InjOn φ (Set.Ioi (δ * Real.log 2)) := fun _ _ _ _ h =>
      (div_left_inj' hδ_pos.ne').mp (Real.exp_injective h)
    have hφ_deriv : ∀ u ∈ Set.Ioi (δ * Real.log 2),
        HasDerivWithinAt φ (δ⁻¹ * Real.exp (u / δ)) (Set.Ioi (δ * Real.log 2)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => x / δ) (1 / δ) u := (hasDerivAt_id u).div_const δ
      rw [show δ⁻¹ * Real.exp (u / δ) = Real.exp (u / δ) * (1 / δ) by ring]
      exact h1.exp.hasDerivWithinAt
    have hφ_img : φ '' Set.Ioi (δ * Real.log 2) = Set.Ioi 2 := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi, φ]
      constructor
      · rintro ⟨u, hu, rfl⟩
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ < Real.exp (u / δ) := Real.exp_lt_exp.mpr ((lt_div_iff₀ hδ_pos).mpr (by linarith))
      · intro ht
        refine ⟨δ * Real.log t, mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) ht) hδ_pos, ?_⟩
        rw [mul_div_cancel_left₀ _ hδ_pos.ne', Real.exp_log (by linarith)]
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun t : ℝ => (1 / Real.log t) * t ^ (-1 - δ))
    rw [hφ_img] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := ha_pos.trans hu
    simp only [φ, smul_eq_mul]
    rw [abs_of_pos (by positivity), Real.log_exp, ← Real.exp_mul]
    have hexp_mul : Real.exp (u / δ) * Real.exp (u / δ * (-1 - δ)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; field_simp [hδ_pos.ne']; ring
    calc δ⁻¹ * Real.exp (u / δ) * (1 / (u / δ) * Real.exp (u / δ * (-1 - δ)))
        = (δ⁻¹ * (1 / (u / δ))) * (Real.exp (u / δ) * Real.exp (u / δ * (-1 - δ))) := by ring
      _ = Real.exp (-u) / u := by rw [hexp_mul]; field_simp [hδ_pos.ne', hu_pos.ne']
  have hint_u1 : IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioc (δ * Real.log 2) 1) := by
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Set.Icc (δ * Real.log 2) 1) := by
      intro u hu
      have hu0 : u ≠ 0 := by linarith [ha_pos, hu.1]
      exact ContinuousAt.continuousWithinAt ((Real.continuous_exp.comp continuous_neg).continuousAt.div
        continuousAt_id hu0)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_u2 : IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi 1) := by
    refine (integrableOn_exp_neg_Ioi 1).mono'
      ((Real.measurable_exp.comp measurable_neg).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (by linarith [hu.out]))]
    exact div_le_self (Real.exp_pos _).le hu.out.le
  have hu_le : ∫ u in Set.Ioi (δ * Real.log 2), Real.exp (-u) / u ≤ -Real.log (δ * Real.log 2) + 1 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hδ1.le, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_u1 hint_u2]
    have hb1 : ∫ u in Set.Ioc (δ * Real.log 2) 1, Real.exp (-u) / u ≤ -Real.log (δ * Real.log 2) := by
      have hint_inv : IntegrableOn (fun u : ℝ => u⁻¹) (Set.Ioc (δ * Real.log 2) 1) := by
        have hcont : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc (δ * Real.log 2) 1) := by
          intro u hu
          exact ContinuousAt.continuousWithinAt (continuousAt_inv₀ (by linarith [ha_pos, hu.1]))
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      calc ∫ u in Set.Ioc (δ * Real.log 2) 1, Real.exp (-u) / u
          ≤ ∫ u in Set.Ioc (δ * Real.log 2) 1, u⁻¹ := by
            refine setIntegral_mono_on hint_u1 hint_inv measurableSet_Ioc fun u hu => ?_
            rw [div_eq_mul_inv]
            exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith [ha_pos, hu.1]))
              (Real.exp_le_one_iff.mpr (by linarith [ha_pos, hu.1]))
        _ = ∫ u in (δ * Real.log 2)..(1 : ℝ), u⁻¹ := (intervalIntegral.integral_of_le hδ1.le).symm
        _ = Real.log (1 / (δ * Real.log 2)) := by
            rw [integral_inv_of_pos ha_pos one_pos]
        _ = -Real.log (δ * Real.log 2) := by rw [one_div, Real.log_inv]
    have hb2 : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u ≤ 1 := by
      calc ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u
          ≤ ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) := by
            refine setIntegral_mono_on hint_u2 (integrableOn_exp_neg_Ioi 1) measurableSet_Ioi fun u hu => ?_
            exact div_le_self (Real.exp_pos _).le hu.out.le
        _ = Real.exp (-1) := integral_exp_neg_Ioi 1
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  calc δ * |∫ t in Set.Ioi (2 : ℝ), r t * t ^ (-1 - δ)|
      ≤ δ * ∫ t in Set.Ioi (2 : ℝ), |r t * t ^ (-1 - δ)| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hδ_pos.le
    _ ≤ δ * ∫ t in Set.Ioi (2 : ℝ), (C / Real.log t) * t ^ (-1 - δ) := by
        refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
        refine setIntegral_mono_on hint_r.abs hint_dom measurableSet_Ioi fun t ht => ?_
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.out]) _)]
        exact mul_le_mul_of_nonneg_right (hr_bound t ht.out.le)
          (Real.rpow_nonneg (by linarith [ht.out]) _)
    _ = C * δ * ∫ t in Set.Ioi (2 : ℝ), (1 / Real.log t) * t ^ (-1 - δ) := by
        have hcongr : ∀ t ∈ Set.Ioi (2 : ℝ), (C / Real.log t) * t ^ (-1 - δ) =
            C * ((1 / Real.log t) * t ^ (-1 - δ)) := fun t _ => by ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
        ring
    _ = C * δ * ∫ u in Set.Ioi (δ * Real.log 2), Real.exp (-u) / u := by rw [hcov]
    _ ≤ C * δ * (-Real.log (δ * Real.log 2) + 1) := by
        exact mul_le_mul_of_nonneg_left hu_le (by positivity)

lemma mertens_constant_eq_gamma :
    ∃ M : ℝ, (Tendsto (fun z : ℕ => recipSum z - Real.log (Real.log z)) atTop (𝓝 M)) ∧
      M + (∑' p : Nat.Primes, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) =
        Real.eulerMascheroniConstant := by
  obtain ⟨M, C, hC, hM2⟩ := mertens_second
  refine ⟨M, ?_, ?_⟩
  · have h0 : Tendsto (fun z : ℕ => recipSum z - Real.log (Real.log z) - M) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_const_nhds (x := C).div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      filter_upwards [eventually_ge_atTop 2] with z hz
      simpa [Real.norm_eq_abs, Nat.floor_natCast] using hM2 (z : ℝ) (by exact_mod_cast hz)
    simpa using h0.add (tendsto_const_nhds (x := M))
  · set B := ∑' p : Nat.Primes, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
    have hzeta : Tendsto (fun δ : ℝ => Real.log (riemannZeta ((1 + δ : ℝ) : ℂ)).re + Real.log δ)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_div_nhds_zero
      simp only [div_one] at h1
      have hmap : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[>] 0) (𝓝[>] 1) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          simp [Set.mem_Ioi, hδ.out]
      have h2 := h1.comp hmap
      refine h2.congr fun δ => by simp [add_sub_cancel_left]
    have hsplit : ∀ δ : ℝ, 0 < δ →
        Real.log (riemannZeta ((1 + δ : ℝ) : ℂ)).re =
          (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ))) +
          (∑' n : ℕ, if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n)) := by
      intro δ hδ
      rw [log_riemannZeta_eq (by linarith)]
      have hsum_all : Summable (fun n : ℕ => Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n)) := by
        have hdom : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) := by
          simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)
        refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
        · by_cases hn1 : n ≤ 1
          · interval_cases n <;> simp
          · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
            have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (mul_pos (Real.rpow_pos_of_pos hn_pos _) hlog).le
        · by_cases hn1 : n ≤ 1
          · interval_cases n
            · simpa using Real.rpow_nonneg le_rfl (-(1 + δ))
            · simp
          · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
            have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            have hΛ : Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_inv, ← mul_assoc]
            calc Λ n * ((n : ℝ) ^ (1 + δ))⁻¹ * (Real.log (n : ℝ))⁻¹
                = (Λ n / Real.log (n : ℝ)) * ((n : ℝ) ^ (1 + δ))⁻¹ := by ring
              _ ≤ 1 * ((n : ℝ) ^ (1 + δ))⁻¹ := by
                  gcongr
                  exact (div_le_one hlog).mpr hΛ
              _ = ((n : ℝ) ^ (1 + δ))⁻¹ := one_mul _
      have hsum_pr : Summable (fun n : ℕ => if n.Prime then Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n) else 0) := by
        refine (hsum_all.indicator {n : ℕ | n.Prime}).congr fun n => ?_
        by_cases h : n.Prime <;> simp [Set.indicator, h]
      have hsum_np : Summable (fun n : ℕ => if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n)) := by
        have := hsum_all.indicator {n : ℕ | ¬ n.Prime}
        refine this.congr fun n => ?_
        by_cases h : n.Prime <;> simp [Set.indicator, h]
      have hadd := hsum_pr.tsum_add hsum_np
      have heq_all : (fun n : ℕ => Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n)) =
          fun n : ℕ => (if n.Prime then Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n) else 0) +
            (if n.Prime then (0 : ℝ) else Λ n / ((n : ℝ) ^ (1 + δ) * Real.log n)) := by
        ext n; by_cases h : n.Prime <;> simp [h]
      rw [heq_all, hadd]
      congr 1
      rw [Nat.Primes.tsum_eq_tsum_ite (f := fun n : ℕ => (n : ℝ) ^ (-(1 + δ)))]
      refine tsum_congr fun n => ?_
      by_cases h : n.Prime
      · rw [if_pos h, if_pos h, ArithmeticFunction.vonMangoldt_apply_prime h]
        have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast h.one_lt)).ne'
        rw [Real.rpow_neg (by positivity)]
        field_simp [hlog]
      · simp [h]
    let r : ℝ → ℝ := fun t => recipSum ⌊t⌋₊ - Real.log (Real.log t) - M
    have hr_meas : Measurable r :=
      (((measurable_of_countable recipSum).comp Nat.measurable_floor).sub
        (Real.measurable_log.comp Real.measurable_log)).sub measurable_const
    have hP_lim : Tendsto (fun δ : ℝ => (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ))) + Real.log δ)
        (𝓝[>] 0) (𝓝 (M - Real.eulerMascheroniConstant)) := by
      have hlim_M : Tendsto (fun δ : ℝ => M * (2 : ℝ) ^ (-δ)) (𝓝[>] 0) (𝓝 M) := by
        have hcont : ContinuousAt (fun δ : ℝ => M * (2 : ℝ) ^ (-δ)) 0 :=
          continuousAt_const.mul (continuousAt_const.rpow continuousAt_id.neg (Or.inl two_ne_zero))
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_r := tendsto_error_integral_zero hC hr_meas hM2
      have hlim_ll : Tendsto (fun δ : ℝ =>
          (∫ u in Set.Ioi (δ * Real.log 2), Real.log u * Real.exp (-u)) +
          Real.log δ * (1 - Real.exp (-(δ * Real.log 2))))
          (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
        have h1 : Tendsto (fun δ : ℝ => ∫ u in Set.Ioi (δ * Real.log 2), Real.log u * Real.exp (-u))
            (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
          rw [← integral_log_mul_exp_neg]
          let f : ℝ → ℝ := fun u => Real.log u * Real.exp (-u)
          have hconv : Tendsto (fun δ : ℝ => ∫ u in Set.Ioi (0 : ℝ),
              (Set.Ioi (δ * Real.log 2)).indicator f u) (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ), f u)) := by
            refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖) ?_ ?_ ?_ ?_
            · exact Eventually.of_forall fun δ =>
                (integrableOn_log_mul_exp_neg.aestronglyMeasurable.indicator measurableSet_Ioi)
            · exact Eventually.of_forall fun δ => ae_of_all _ fun u => by
                by_cases hu : u ∈ Set.Ioi (δ * Real.log 2)
                · simp [Set.indicator_of_mem hu]
                · simp [Set.indicator_of_notMem hu]
            · exact integrableOn_log_mul_exp_neg.norm
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ * Real.log 2 < u := by
                have hcont : Tendsto (fun δ : ℝ => δ * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
                  simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
                    (Real.log 2)
                exact hcont.eventually (gt_mem_nhds hu.out)
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hlt] with δ hδ
              exact (Set.indicator_of_mem hδ f).symm
          refine hconv.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hpos : 0 ≤ δ * Real.log 2 := (mul_pos hδ.out (Real.log_pos one_lt_two)).le
          rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hpos)]
        have h2 : Tendsto (fun δ : ℝ => Real.log δ * (1 - Real.exp (-(δ * Real.log 2))))
            (𝓝[>] 0) (𝓝 0) := by
          have hbound : Tendsto (fun δ : ℝ => Real.log 2 * |δ * Real.log δ|) (𝓝[>] 0) (𝓝 0) := by
            simpa using (tendsto_mul_log_nhdsGT_zero.abs).const_mul (Real.log 2)
          refine squeeze_zero_norm' ?_ hbound
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          have hδ_pos : 0 < δ := hδ.out
          have hexp_ge : 1 - δ * Real.log 2 ≤ Real.exp (-(δ * Real.log 2)) := by
            linarith [Real.add_one_le_exp (-(δ * Real.log 2))]
          have hexp_le : Real.exp (-(δ * Real.log 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [mul_pos hδ_pos (Real.log_pos one_lt_two)])
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hexp_le)]
          calc |Real.log δ| * (1 - Real.exp (-(δ * Real.log 2)))
              ≤ |Real.log δ| * (δ * Real.log 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ = Real.log 2 * |δ * Real.log δ| := by
                rw [abs_mul, abs_of_pos hδ_pos]; ring
        simpa using h1.add h2
      have hcomb := (hlim_ll.add hlim_M).add hlim_r
      simp only [add_zero] at hcomb
      have heq_lim : -Real.eulerMascheroniConstant + M = M - Real.eulerMascheroniConstant := by ring
      rw [heq_lim] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ_pos : 0 < δ := hδ.out
      rw [prime_rpow_tsum_eq_integral hδ_pos]
      have hdecomp : ∀ t ∈ Set.Ioi (2 : ℝ),
          (recipSum ⌊t⌋₊ : ℝ) * t ^ (-1 - δ) =
            (Real.log (Real.log t) * t ^ (-1 - δ) + M * t ^ (-1 - δ)) + r t * t ^ (-1 - δ) := by
        intro t _; simp only [r]; ring
      have hint_M : IntegrableOn (fun t : ℝ => M * t ^ (-1 - δ)) (Set.Ioi 2) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul M
      have hint_r : IntegrableOn (fun t : ℝ => r t * t ^ (-1 - δ)) (Set.Ioi 2) := by
        have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ < -1)
          (by norm_num : (0 : ℝ) < 2)).const_mul (C / Real.log 2)
        refine hdom.mono' (hr_meas.mul (measurable_id.pow_const (-1 - δ))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.out]) _)]
        have hle : |r t| ≤ C / Real.log 2 :=
          (hM2 t ht.out.le).trans (div_le_div_of_nonneg_left hC (Real.log_pos one_lt_two)
            (Real.log_le_log (by norm_num) ht.out.le))
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by linarith [ht.out]) _)
      have hint_ll : IntegrableOn (fun t : ℝ => Real.log (Real.log t) * t ^ (-1 - δ)) (Set.Ioi 2) := by
        have hbound_int : IntegrableOn (fun t : ℝ => (2 / δ) * t ^ (-1 - δ / 2) + |Real.log (Real.log 2)| * t ^ (-1 - δ))
            (Set.Ioi 2) :=
          ((integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _).add
            ((integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _)
        refine hbound_int.mono'
          ((Real.measurable_log.comp Real.measurable_log).mul
            (measurable_id.pow_const (-1 - δ))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht2 : 2 ≤ t := ht.out.le
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        have habs_ll : |Real.log (Real.log t)| ≤ (2 / δ) * t ^ (δ / 2) + |Real.log (Real.log 2)| := by
          rw [abs_le]
          have hup : Real.log (Real.log t) ≤ (2 / δ) * t ^ (δ / 2) := by
            have h1 : Real.log (Real.log t) ≤ Real.log t :=
              (Real.log_le_sub_one_of_pos hlogt).trans (by linarith)
            have h2 : Real.log (t ^ (δ / 2)) ≤ t ^ (δ / 2) :=
              (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
            rw [Real.log_rpow (by linarith)] at h2
            have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / δ by positivity)
            have heq : (2 / δ) * (δ / 2 * Real.log t) = Real.log t := by field_simp [hδ_pos.ne']
            linarith
          have hlo : Real.log (Real.log 2) ≤ Real.log (Real.log t) :=
            Real.log_le_log (Real.log_pos one_lt_two) (Real.log_le_log (by norm_num) ht2)
          constructor
          · linarith [neg_abs_le (Real.log (Real.log 2)),
              show (0 : ℝ) ≤ (2 / δ) * t ^ (δ / 2) by positivity]
          · linarith [abs_nonneg (Real.log (Real.log 2))]
        calc |Real.log (Real.log t)| * t ^ (-1 - δ)
            ≤ ((2 / δ) * t ^ (δ / 2) + |Real.log (Real.log 2)|) * t ^ (-1 - δ) :=
              mul_le_mul_of_nonneg_right habs_ll (by positivity)
          _ = (2 / δ) * t ^ (-1 - δ / 2) + |Real.log (Real.log 2)| * t ^ (-1 - δ) := by
              rw [add_mul, mul_assoc, ← Real.rpow_add (by linarith : 0 < t)]
              ring_nf
      have hint_llM : IntegrableOn
          (fun t : ℝ => Real.log (Real.log t) * t ^ (-1 - δ) + M * t ^ (-1 - δ)) (Set.Ioi 2) :=
        hint_ll.add hint_M
      rw [setIntegral_congr_fun measurableSet_Ioi hdecomp,
        integral_add hint_llM hint_r, integral_add hint_ll hint_M,
        mul_add, mul_add, integral_log_log_mul_rpow hδ_pos, integral_const_mul,
        integral_Ioi_rpow_neg_one_sub hδ_pos]
      have hM_simp : δ * (M * ((2 : ℝ) ^ (-δ) / δ)) = M * (2 : ℝ) ^ (-δ) := by
        field_simp [hδ_pos.ne']
      rw [hM_simp]
      ring
    have htotal : Tendsto (fun δ : ℝ => Real.log (riemannZeta ((1 + δ : ℝ) : ℂ)).re + Real.log δ)
        (𝓝[>] 0) (𝓝 ((M - Real.eulerMascheroniConstant) + B)) := by
      refine (hP_lim.add tendsto_nonprime_vonMangoldt).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [hsplit δ hδ.out]
      ring
    have heq := tendsto_nhds_unique hzeta htotal
    linarith

lemma mertens_third :
    Tendsto (fun z : ℕ =>
      (∏ p ∈ primesThrough z, (1 - 1 / (p : ℝ))) * Real.log z)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  obtain ⟨M, hM_lim, hMB⟩ := mertens_constant_eq_gamma
  set B := ∑' p : Nat.Primes, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
  have hB_lim : Tendsto (fun z : ℕ =>
      ∑ p ∈ primesThrough z, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)))
      atTop (𝓝 B) := by
    have hnat : Summable (fun n : ℕ =>
        if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0) :=
      (Nat.Primes.summable_iff_summable_ite
        (f := fun n : ℕ => -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ))).mp
        summable_log_one_sub_sub_inv
    have htsum_eq : B = ∑' n : ℕ,
        if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0 :=
      Nat.Primes.tsum_eq_tsum_ite (f := fun n : ℕ => -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ))
    rw [htsum_eq]
    refine (hnat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun z => ?_
    simp only [Function.comp_apply, primesThrough, Finset.sum_filter]
  have hlog_lim : Tendsto (fun z : ℕ =>
      (∑ p ∈ primesThrough z, Real.log (1 - 1 / (p : ℝ))) + Real.log (Real.log z))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h := (hM_lim.add hB_lim).neg
    rw [hMB] at h
    refine h.congr fun z => ?_
    simp only [recipSum]
    have hsum_eq : (∑ p ∈ primesThrough z, (1 : ℝ) / p) +
        (∑ p ∈ primesThrough z, (-Real.log (1 - 1 / (p : ℝ)) - 1 / p)) =
        -(∑ p ∈ primesThrough z, Real.log (1 - 1 / (p : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_lim
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with z hz
  simp only [Function.comp_apply]
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  rw [Real.exp_add, Real.exp_log hlogz_pos, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [primesThrough, Finset.mem_filter] at hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  rw [Real.exp_log]
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

-- Section 4: Singular series and Legendre sieve for roughCount

lemma residueCount_le_card {k : ℕ} (h : Fin k → ℕ) (p : ℕ) :
    residueCount h p ≤ k := by
  unfold residueCount
  exact (Finset.card_image_le).trans (by simp)

lemma residueCount_eq_of_gt_max {k : ℕ} (hk : 0 < k) (h : Fin k → ℕ) (hmono : StrictMono h)
    {p : ℕ} (hp : h ⟨k - 1, by omega⟩ < p) :
    residueCount h p = k := by
  unfold residueCount
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hi : h i < p := (hmono.monotone (show i ≤ ⟨k - 1, by omega⟩ by
      exact Nat.le_sub_one_of_lt i.isLt)).trans_lt hp
    have hj : h j < p := (hmono.monotone (show j ≤ ⟨k - 1, by omega⟩ by
      exact Nat.le_sub_one_of_lt j.isLt)).trans_lt hp
    dsimp only at hij
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
    exact hmono.injective hij

lemma singularSeries_pos_and_tendsto {k : ℕ} (hk : 0 < k) (h : Fin k → ℕ)
    (hmono : StrictMono h) (hadm : Admissible h) :
    0 < singularSeries h ∧
    Tendsto (fun z : ℕ =>
      ∏ p ∈ primesThrough z,
        ((1 - (residueCount h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k))
      atTop (𝓝 (singularSeries h)) := by
  let f : ℕ → ℝ := fun p =>
    if p.Prime then (1 - (residueCount h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k else 1
  have hf_pos : ∀ p : ℕ, 0 < f p := by
    intro p
    simp only [f]
    split_ifs with hp
    · have hrc : residueCount h p < p := hadm p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hnum : 0 < 1 - (residueCount h p : ℝ) / (p : ℝ) := by
        rw [sub_pos, div_lt_one hp_pos]
        exact_mod_cast hrc
      have hden : 0 < (1 - 1 / (p : ℝ)) ^ k := by
        refine pow_pos ?_ k
        rw [sub_pos, div_lt_one hp_pos]
        exact_mod_cast hp.one_lt
      exact div_pos hnum hden
    · exact one_pos
  have hsum_log : Summable (fun p : ℕ => Real.log (f p)) := by
    set N := max (h ⟨k - 1, by omega⟩) (2 * k + 2)
    have hdom : Summable (fun p : ℕ => ((2 * k ^ 2 + 2 * k : ℕ) : ℝ) * ((p : ℝ) ^ (2 : ℕ))⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).mul_left _
    refine Summable.of_norm_bounded_eventually (g := fun p : ℕ =>
      ((2 * k ^ 2 + 2 * k : ℕ) : ℝ) * ((p : ℝ) ^ (2 : ℕ))⁻¹) hdom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop N] with p hp
    rw [Real.norm_eq_abs]
    simp only [f]
    split_ifs with hpr
    · have hp_gt_max : h ⟨k - 1, by omega⟩ < p := (le_max_left _ _).trans_lt hp
      have hp_gt_k : 2 * k + 2 < p := (le_max_right _ _).trans_lt hp
      rw [residueCount_eq_of_gt_max hk h hmono hp_gt_max]
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hk_lt : (k : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_pos two_pos]
        have : (2 * k : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * k ≤ p by omega)
        linarith
      have h1_lt : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos hp_ge2
      have hlog_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → |Real.log (1 - u) + u| ≤ u ^ 2 := by
        intro u hu0 hu1
        have habs : |u| < 1 := by rw [abs_of_nonneg hu0]; linarith
        have hhas := Real.hasSum_pow_div_log_of_abs_lt_one habs
        have htsum := hhas.tsum_eq
        rw [hhas.summable.tsum_eq_zero_add] at htsum
        simp only [zero_add, pow_one, Nat.cast_zero, div_one] at htsum
        have hnn : 0 ≤ ∑' m : ℕ, u ^ (m + 1 + 1) / ((m + 1 : ℕ) + 1 : ℝ) :=
          tsum_nonneg fun m => by positivity
        have hgeom : HasSum (fun m : ℕ => u ^ (m + 2)) (u ^ 2 * (1 - u)⁻¹) := by
          have h0 := (hasSum_geometric_of_lt_one hu0 (by linarith)).mul_left (u ^ 2)
          exact h0.congr_fun fun m => by rw [pow_add, mul_comm]
        have hle : ∑' m : ℕ, u ^ (m + 1 + 1) / ((m + 1 : ℕ) + 1 : ℝ) ≤
            (1 / 2) * (u ^ 2 * (1 - u)⁻¹) := by
          rw [← hgeom.tsum_eq, ← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun m => ?_) ?_ (hgeom.summable.mul_left _)
          · have hm : (2 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
            rw [div_eq_mul_inv, mul_comm (1 / 2 : ℝ)]
            gcongr
            · rw [one_div]; exact inv_anti₀ two_pos hm
          · exact Summable.of_nonneg_of_le (fun m => by positivity)
              (fun m => by
                have hm : (2 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
                rw [div_eq_mul_inv, mul_comm (1 / 2 : ℝ)]
                gcongr
                rw [one_div]; exact inv_anti₀ two_pos hm)
              (hgeom.summable.mul_left _)
        have hinv : (1 - u)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        have hval : Real.log (1 - u) + u = -(∑' m : ℕ, u ^ (m + 1 + 1) / ((m + 1 : ℕ) + 1 : ℝ)) := by
          linarith
        rw [hval, abs_neg, abs_of_nonneg hnn]
        nlinarith [sq_nonneg u]
      have hb1 := hlog_bound ((k : ℝ) / p) (by positivity) hk_lt
      have hb2 := hlog_bound (1 / (p : ℝ)) (by positivity) h1_lt
      rw [Real.log_div (by linarith : 1 - (k : ℝ) / p ≠ 0)
        (pow_ne_zero k (by linarith : 1 - 1 / (p : ℝ) ≠ 0)), Real.log_pow]
      have hdecomp : Real.log (1 - (k : ℝ) / p) - (k : ℝ) * Real.log (1 - 1 / (p : ℝ)) =
          (Real.log (1 - (k : ℝ) / p) + (k : ℝ) / p) -
          (k : ℝ) * (Real.log (1 - 1 / (p : ℝ)) + 1 / p) := by ring
      rw [hdecomp]
      calc |(Real.log (1 - (k : ℝ) / p) + (k : ℝ) / p) -
              (k : ℝ) * (Real.log (1 - 1 / (p : ℝ)) + 1 / p)|
          ≤ |Real.log (1 - (k : ℝ) / p) + (k : ℝ) / p| +
              |(k : ℝ) * (Real.log (1 - 1 / (p : ℝ)) + 1 / p)| := abs_sub _ _
        _ ≤ ((k : ℝ) / p) ^ 2 + (k : ℝ) * (1 / (p : ℝ)) ^ 2 := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
            exact add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg (α := ℝ) k))
        _ = ((k ^ 2 + k : ℕ) : ℝ) * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by push_cast; ring
        _ ≤ ((2 * k ^ 2 + 2 * k : ℕ) : ℝ) * ((p : ℝ) ^ (2 : ℕ))⁻¹ := by
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show k ^ 2 + k ≤ 2 * k ^ 2 + 2 * k by omega)) (by positivity)
    · simp; positivity
  have hprod : HasProd f (Real.exp (∑' p : ℕ, Real.log (f p))) := by
    have h1 := hsum_log.hasSum.rexp
    refine h1.congr_fun fun p => (Real.exp_log (hf_pos p)).symm
  have hss_eq : singularSeries h = Real.exp (∑' p : ℕ, Real.log (f p)) := hprod.tprod_eq
  refine ⟨hss_eq ▸ Real.exp_pos _, ?_⟩
  have hlim_sum := hsum_log.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_exp := (Real.continuous_exp.tendsto _).comp hlim_sum
  rw [← hss_eq] at hlim_exp
  refine hlim_exp.congr fun z => ?_
  simp only [Function.comp_apply]
  rw [Real.exp_sum]
  have h1 : ∏ p ∈ Finset.range (z + 1), Real.exp (Real.log (f p)) =
      ∏ p ∈ Finset.range (z + 1), f p :=
    Finset.prod_congr rfl fun p _ => Real.exp_log (hf_pos p)
  rw [h1]
  simp only [f, primesThrough, Finset.prod_filter]

-- Legendre Inclusion-Exclusion for roughCount

def badResidues {k : ℕ} (h : Fin k → ℕ) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun u => ∀ p ∈ m.primeFactors, ∃ i : Fin k, (p : ℕ) ∣ (u.val + h i)

lemma badResidues_one {k : ℕ} (h : Fin k → ℕ) : (badResidues h 1).card = 1 := by
  have : badResidues h 1 = Finset.univ := by
    ext u; simp [badResidues]
  rw [this, Finset.card_univ, ZMod.card]

lemma badResidues_prime {k : ℕ} (h : Fin k → ℕ) {p : ℕ} (hp : p.Prime) [NeZero p] :
    (badResidues h p).card = residueCount h p := by
  have hpf : p.primeFactors = {p} := hp.primeFactors
  have hset : badResidues h p = Finset.univ.image (fun i : Fin k => -(h i : ZMod p)) := by
    ext u
    simp only [badResidues, hpf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, forall_eq, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h0 : ((u.val + h i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hi
      rw [Nat.cast_add, ZMod.natCast_zmod_val] at h0
      exact (eq_neg_of_add_eq_zero_left h0).symm
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
      simp
  rw [hset]
  unfold residueCount
  refine Finset.card_bij (fun u _ => ((-u).val : ℕ)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨i, rfl⟩ := hu
    refine ⟨i, ?_⟩
    rw [neg_neg, ZMod.val_natCast]
  · intro u₁ _ u₂ _ heq
    have h1 : (-u₁ : ZMod p) = (-u₂ : ZMod p) := by
      rw [← ZMod.natCast_zmod_val (-u₁), ← ZMod.natCast_zmod_val (-u₂), heq]
    exact neg_injective h1
  · intro r hr
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    refine ⟨-(h i : ZMod p), ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨i, rfl⟩
    · rw [neg_neg, ZMod.val_natCast]

lemma badResidues_mul_coprime {k : ℕ} (h : Fin k → ℕ) {a b : ℕ}
    [NeZero a] [NeZero b] (hcop : a.Coprime b) :
    (badResidues h (a * b)).card = (badResidues h a).card * (badResidues h b).card := by
  have ha : a ≠ 0 := NeZero.ne a
  have hb : b ≠ 0 := NeZero.ne b
  let e := ZMod.chineseRemainder hcop
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  have hmod_eq : ∀ (u : ZMod (a * b)) (p : ℕ) (i : Fin k), p ∣ a →
      (p ∣ u.val + h i ↔ p ∣ (e u).1.val + h i) := by
    intro u p i hpa
    have h2 : (u.val : ZMod a) = (e u).1 := by
      conv_rhs => rw [← ZMod.natCast_zmod_val u]
      rw [map_natCast]
      rfl
    have h3 : (e u).1.val % p = u.val % p := by
      have ha_mod : u.val % a = (e u).1.val := by
        rw [← ZMod.val_natCast, h2]
      rw [← ha_mod, Nat.mod_mod_of_dvd _ hpa]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod u.val, Nat.add_mod (e u).1.val, h3]
  have hmod_eq2 : ∀ (u : ZMod (a * b)) (p : ℕ) (i : Fin k), p ∣ b →
      (p ∣ u.val + h i ↔ p ∣ (e u).2.val + h i) := by
    intro u p i hpb
    have h2 : (u.val : ZMod b) = (e u).2 := by
      conv_rhs => rw [← ZMod.natCast_zmod_val u]
      rw [map_natCast]
      rfl
    have h3 : (e u).2.val % p = u.val % p := by
      have hb_mod : u.val % b = (e u).2.val := by
        rw [← ZMod.val_natCast, h2]
      rw [← hb_mod, Nat.mod_mod_of_dvd _ hpb]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod u.val, Nat.add_mod (e u).2.val, h3]
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu
    simp only [badResidues, hpf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_union] at hu ⊢
    constructor
    · intro p hp
      obtain ⟨i, hi⟩ := hu p (Or.inl hp)
      exact ⟨i, (hmod_eq u p i (Nat.dvd_of_mem_primeFactors hp)).mp hi⟩
    · intro p hp
      obtain ⟨i, hi⟩ := hu p (Or.inr hp)
      exact ⟨i, (hmod_eq2 u p i (Nat.dvd_of_mem_primeFactors hp)).mp hi⟩
  · intro u₁ _ u₂ _ heq
    exact e.injective heq
  · intro ⟨u₁, u₂⟩ hu
    simp only [badResidues, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨e.symm (u₁, u₂), ?_, e.apply_symm_apply (u₁, u₂)⟩
    simp only [badResidues, hpf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    intro p hp
    rcases hp with hpa | hpb
    · obtain ⟨i, hi⟩ := hu.1 p hpa
      have he1 : (e (e.symm (u₁, u₂))).1 = u₁ := by simp
      refine ⟨i, (hmod_eq (e.symm (u₁, u₂)) p i (Nat.dvd_of_mem_primeFactors hpa)).mpr ?_⟩
      rwa [he1]
    · obtain ⟨i, hi⟩ := hu.2 p hpb
      have he2 : (e (e.symm (u₁, u₂))).2 = u₂ := by simp
      refine ⟨i, (hmod_eq2 (e.symm (u₁, u₂)) p i (Nat.dvd_of_mem_primeFactors hpb)).mpr ?_⟩
      rwa [he2]

lemma badResidues_card_congr {k : ℕ} (h : Fin k → ℕ) {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (heq : m₁ = m₂) : (badResidues h m₁).card = (badResidues h m₂).card := by
  subst heq; rfl

lemma badResidues_prod_primes {k : ℕ} (h : Fin k → ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∀ [NeZero (∏ p ∈ T, p)],
    (badResidues h (∏ p ∈ T, p)).card = ∏ p ∈ T, residueCount h p := by
  induction T using Finset.induction_on with
  | empty => intro _; simp [badResidues_one]
  | @insert p s hp hs =>
    intro _
    have hp_pr : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp_pr.ne_zero⟩
    have : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hs_pr q hq).ne_zero⟩
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr (fun heq => hp (heq ▸ hq))
    have hcard_eq : (badResidues h (∏ q ∈ insert p s, q)).card =
        (badResidues h (p * ∏ q ∈ s, q)).card := badResidues_card_congr h (Finset.prod_insert hp)
    rw [hcard_eq, badResidues_mul_coprime h hcop, badResidues_prime h hp_pr, hs hs_pr,
      Finset.prod_insert hp]

lemma card_Icc_filter_periodic (P : ℕ → Prop) [DecidablePred P] {D : ℕ} (hD : 0 < D)
    (hper : ∀ a b, a % D = b % D → (P a ↔ P b)) (x : ℕ) :
    let ν := ((Finset.range D).filter P).card
    |(((Finset.Icc 1 x).filter P).card : ℝ) - (x : ℝ) * (ν : ℝ) / (D : ℝ)| ≤ (ν : ℝ) := by
  intro ν
  haveI : NeZero D := ⟨hD.ne'⟩
  have hblock : ∀ q : ℕ, ((Finset.Icc (q * D + 1) ((q + 1) * D)).filter P).card = ν := by
    intro q
    refine Finset.card_bij (fun n _ => n % D) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨Nat.mod_lt n hD, (hper n (n % D) (Nat.mod_mod n D).symm).mp hn.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have h1 : (n₁ - 1) / D = q := by
        have : q * D ≤ n₁ - 1 ∧ n₁ - 1 < (q + 1) * D := by omega
        exact Nat.div_eq_of_lt_le this.1 this.2
      have h2 : (n₂ - 1) / D = q := by
        have : q * D ≤ n₂ - 1 ∧ n₂ - 1 < (q + 1) * D := by omega
        exact Nat.div_eq_of_lt_le this.1 this.2
      by_cases hm1 : n₁ = (q + 1) * D
      · have hmod1 : n₁ % D = 0 := by rw [hm1, Nat.mul_mod_left]
        have hmod2 : n₂ % D = 0 := heq.symm.trans hmod1
        have hdvd2 : D ∣ n₂ := Nat.dvd_of_mod_eq_zero hmod2
        obtain ⟨c, rfl⟩ := hdvd2
        have : q < c ∧ c ≤ q + 1 := by
          constructor
          · nlinarith [hn₂.1.1]
          · nlinarith [hn₂.1.2]
        have hc : c = q + 1 := by omega
        rw [hm1, hc, mul_comm]
      · have hlt1 : n₁ < (q + 1) * D := by omega
        have hdiv1 : n₁ / D = q := Nat.div_eq_of_lt_le (by omega) hlt1
        have hm2 : n₂ ≠ (q + 1) * D := by
          intro h2eq
          have hmod2 : n₂ % D = 0 := by rw [h2eq, Nat.mul_mod_left]
          have hmod1 : n₁ % D = 0 := heq.trans hmod2
          have hdvd1 : D ∣ n₁ := Nat.dvd_of_mod_eq_zero hmod1
          obtain ⟨c, rfl⟩ := hdvd1
          have : q < c ∧ c < q + 1 := by
            constructor <;> nlinarith [hn₁.1.1, hlt1]
          omega
        have hdiv2 : n₂ / D = q := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hd1 := Nat.div_add_mod n₁ D
        have hd2 := Nat.div_add_mod n₂ D
        rw [hdiv1] at hd1
        rw [hdiv2] at hd2
        omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨(q + 1) * D, ?_, Nat.mul_mod_left _ _⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, le_rfl⟩, (hper 0 ((q + 1) * D) (by simp)).mp hr.2⟩
      · refine ⟨q * D + r, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by nlinarith⟩,
            (hper r (q * D + r) (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1])).mp hr.2⟩
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
  have hmult : ∀ m : ℕ, ((Finset.Icc 1 (m * D)).filter P).card = m * ν := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hunion : Finset.Icc 1 ((m + 1) * D) =
          Finset.Icc 1 (m * D) ∪ Finset.Icc (m * D + 1) ((m + 1) * D) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hmd : (m + 1) * D = m * D + D := by ring
        rw [hmd]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (m * D)) (Finset.Icc (m * D + 1) ((m + 1) * D)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)), ih, hblock m]
      ring
  set q := x / D
  have hq1 : q * D ≤ x := Nat.div_mul_le_self x D
  have hq2 : x ≤ (q + 1) * D := by
    have h1 : q * D + x % D = x := by
      have := Nat.div_add_mod x D
      rw [mul_comm] at this
      exact this
    have h2 := Nat.mod_lt x hD
    nlinarith
  have hlo : q * ν ≤ ((Finset.Icc 1 x).filter P).card := by
    rw [← hmult q]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hq1))
  have hhi : ((Finset.Icc 1 x).filter P).card ≤ (q + 1) * ν := by
    rw [← hmult (q + 1)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hq2))
  have hD_pos : (0 : ℝ) < D := by positivity
  have hlo_x : (q : ℝ) * (ν : ℝ) ≤ (x : ℝ) * (ν : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hD_pos]
    have : (q : ℝ) * (D : ℝ) ≤ (x : ℝ) := by exact_mod_cast hq1
    nlinarith [show (0 : ℝ) ≤ ν by positivity]
  have hhi_x : (x : ℝ) * (ν : ℝ) / (D : ℝ) ≤ ((q : ℝ) + 1) * (ν : ℝ) := by
    rw [div_le_iff₀ hD_pos]
    have : (x : ℝ) ≤ ((q : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hq2
    nlinarith [show (0 : ℝ) ≤ ν by positivity]
  have hlo' : (q : ℝ) * (ν : ℝ) ≤ (((Finset.Icc 1 x).filter P).card : ℝ) := by exact_mod_cast hlo
  have hhi' : (((Finset.Icc 1 x).filter P).card : ℝ) ≤ ((q : ℝ) + 1) * (ν : ℝ) := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

lemma roughCount_legendre_bound {k : ℕ} (h : Fin k → ℕ) (x : ℕ) :
    |(roughCount h x : ℝ) -
      (x : ℝ) * ∏ p ∈ primesThrough (cutoff x), (1 - (residueCount h p : ℝ) / (p : ℝ))| ≤
    ((k + 1 : ℕ) : ℝ) ^ (primesThrough (cutoff x)).card := by
  set S := primesThrough (cutoff x)
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => by
    simp only [S, primesThrough, Finset.mem_filter] at hp; exact hp.2
  have hrc_eq : (roughCount h x : ℝ) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
        (((Finset.Icc 1 x).filter fun b => ∀ p ∈ T, ∃ i : Fin k, p ∣ b + h i).card : ℝ) := by
    have hcop_iff : ∀ b : ℕ, (∀ i : Fin k, Nat.Coprime (b + h i) (OMA.S_mo_338247.primorial (cutoff x))) ↔
        ∀ p ∈ S, ¬ ∃ i : Fin k, p ∣ b + h i := by
      intro b
      simp only [not_exists]
      constructor
      · intro hcop p hp i hdvd
        have hpdvd : p ∣ OMA.S_mo_338247.primorial (cutoff x) := Finset.dvd_prod_of_mem _ hp
        have := Nat.dvd_gcd hdvd hpdvd
        rw [(hcop i).gcd_eq_one] at this
        exact (hS_pr p hp).not_dvd_one this
      · intro hnodvd i
        rw [OMA.S_mo_338247.primorial]
        refine Nat.Coprime.prod_right fun p hp => ?_
        exact (((hS_pr p hp).coprime_iff_not_dvd).mpr (hnodvd p hp i)).symm
    have h1 : (roughCount h x : ℝ) =
        ∑ b ∈ Finset.Icc 1 x, ∏ p ∈ S, (1 + (if ∃ i : Fin k, p ∣ b + h i then (-1 : ℝ) else 0)) := by
      unfold roughCount
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : ∀ i : Fin k, Nat.Coprime (b + h i) (OMA.S_mo_338247.primorial (cutoff x))
      · rw [if_pos hb, Nat.cast_one]
        have hno := (hcop_iff b).mp hb
        symm
        refine Finset.prod_eq_one fun p hp => ?_
        rw [if_neg (hno p hp), add_zero]
      · rw [if_neg hb, Nat.cast_zero]
        have hex : ∃ p ∈ S, ∃ i : Fin k, p ∣ b + h i := by
          by_contra hall; push_neg at hall
          exact hb ((hcop_iff b).mpr fun p hp ⟨i, hi⟩ => hall p hp i hi)
        obtain ⟨p, hpS, hi⟩ := hex
        symm
        refine Finset.prod_eq_zero hpS ?_
        rw [if_pos hi]; ring
    rw [h1]
    simp_rw [Finset.prod_one_add, Finset.sum_comm (s := Finset.Icc 1 x)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hT : ∀ p ∈ T, ∃ i : Fin k, p ∣ b + h i
    · rw [if_pos hT, Nat.cast_one, mul_one]
      have hprod : ∏ p ∈ T, (if ∃ i : Fin k, p ∣ b + h i then (-1 : ℝ) else 0) =
          ∏ _p ∈ T, (-1 : ℝ) := Finset.prod_congr rfl fun p hp => if_pos (hT p hp)
      rw [hprod, Finset.prod_const]
    · rw [if_neg hT, Nat.cast_zero, mul_zero]
      push_neg at hT
      obtain ⟨p, hpT, hno⟩ := hT
      exact Finset.prod_eq_zero hpT (if_neg (by push_neg; exact hno))
  have hmain_eq : (x : ℝ) * ∏ p ∈ S, (1 - (residueCount h p : ℝ) / (p : ℝ)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
        ((x : ℝ) * (∏ p ∈ T, (residueCount h p : ℝ)) / (∏ p ∈ T, (p : ℝ))) := by
    have hprod : ∏ p ∈ S, (1 - (residueCount h p : ℝ) / (p : ℝ)) =
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
          ((∏ p ∈ T, (residueCount h p : ℝ)) / (∏ p ∈ T, (p : ℝ))) := by
      have : ∏ p ∈ S, (1 - (residueCount h p : ℝ) / (p : ℝ)) =
          ∏ p ∈ S, (1 + (-((residueCount h p : ℝ) / (p : ℝ)))) :=
        Finset.prod_congr rfl fun p _ => by ring
      rw [this, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_neg, Finset.prod_div_distrib]
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hrc_eq, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ T ∈ S.powerset,
          ((-1 : ℝ) ^ T.card *
            (((Finset.Icc 1 x).filter fun b => ∀ p ∈ T, ∃ i : Fin k, p ∣ b + h i).card : ℝ) -
           (-1 : ℝ) ^ T.card *
            ((x : ℝ) * (∏ p ∈ T, (residueCount h p : ℝ)) / (∏ p ∈ T, (p : ℝ))))|
      ≤ ∑ T ∈ S.powerset,
          |(-1 : ℝ) ^ T.card *
            ((((Finset.Icc 1 x).filter fun b => ∀ p ∈ T, ∃ i : Fin k, p ∣ b + h i).card : ℝ) -
             (x : ℝ) * (∏ p ∈ T, (residueCount h p : ℝ)) / (∏ p ∈ T, (p : ℝ)))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun T _ => by ring_nf
    _ ≤ ∑ T ∈ S.powerset, ∏ p ∈ T, (residueCount h p : ℝ) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
        have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hS_pr p (hT_sub hp)
        set D := ∏ p ∈ T, p
        have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hT_pr p hp).pos
        haveI : NeZero D := ⟨hD_pos.ne'⟩
        have hpf_D : D.primeFactors = T := by
          ext p
          rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hp, hdvd, _⟩
            exact (hp.prime.dvd_finset_prod_iff _).mp hdvd |> fun ⟨q, hqT, hpq⟩ =>
              (Nat.prime_dvd_prime_iff_eq hp (hT_pr q hqT)).mp hpq ▸ hqT
          · intro hpT
            exact ⟨hT_pr p hpT, Finset.dvd_prod_of_mem _ hpT, hD_pos.ne'⟩
        have hper : ∀ a b, a % D = b % D →
            ((∀ p ∈ T, ∃ i : Fin k, p ∣ a + h i) ↔ (∀ p ∈ T, ∃ i : Fin k, p ∣ b + h i)) := by
          intro a b hab
          refine forall₂_congr fun p hpT => exists_congr fun i => ?_
          have hpd : p ∣ D := Finset.dvd_prod_of_mem _ hpT
          have hmod : a % p = b % p := by
            rw [← Nat.mod_mod_of_dvd a hpd, ← Nat.mod_mod_of_dvd b hpd, hab]
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod a, Nat.add_mod b, hmod]
        have hν_eq : ((Finset.range D).filter fun b => ∀ p ∈ T, ∃ i : Fin k, p ∣ b + h i).card =
            ∏ p ∈ T, residueCount h p := by
          rw [← badResidues_prod_primes h T hT_pr]
          refine Finset.card_bij (fun b _ => (b : ZMod D)) ?_ ?_ ?_
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_range] at hb
            simp only [badResidues, Finset.mem_filter, Finset.mem_univ, true_and,
              ZMod.val_natCast_of_lt hb.1]
            intro p hp
            exact hb.2 p (hpf_D ▸ hp)
          · intro b₁ hb₁ b₂ hb₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂
            rw [← ZMod.val_natCast_of_lt hb₁.1, ← ZMod.val_natCast_of_lt hb₂.1, heq]
          · intro u hu
            simp only [badResidues, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            refine ⟨u.val, ?_, ZMod.natCast_zmod_val u⟩
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨ZMod.val_lt u, fun p hp => hu p (hpf_D.symm ▸ hp)⟩
        have hbound := card_Icc_filter_periodic (fun b => ∀ p ∈ T, ∃ i : Fin k, p ∣ b + h i)
          hD_pos hper x
        dsimp only at hbound
        rw [hν_eq] at hbound
        simpa [D, Nat.cast_prod] using hbound
    _ = ∏ p ∈ S, (1 + (residueCount h p : ℝ)) := by
        rw [Finset.prod_one_add]
    _ ≤ ∏ _p ∈ S, ((k + 1 : ℕ) : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
        have hle : (residueCount h p : ℝ) ≤ (k : ℝ) := by exact_mod_cast residueCount_le_card h p
        push_cast; linarith
    _ = ((k + 1 : ℕ) : ℝ) ^ S.card := by rw [Finset.prod_const]

lemma pow_card_primesThrough_cutoff_le (k : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    ((k + 1 : ℕ) : ℝ) ^ (primesThrough (cutoff x)).card ≤
      ((k + 1 : ℕ) : ℝ) ^ ((k + 1) ^ 2) * √(x : ℝ) := by
  set A := (k + 1) ^ 2
  set S := primesThrough (cutoff x)
  set S₁ := S.filter (fun p => p < A)
  set S₂ := S.filter (fun p => A ≤ p)
  have hcard : S.card = S₁.card + S₂.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p < A)
    simp only [not_lt] at this
    exact this.symm
  have hS₁ : S₁.card ≤ A := by
    have hsub : S₁ ⊆ Finset.range A := fun p hp => by
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact hp.2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hS₂ : A ^ S₂.card ≤ x := by
    calc A ^ S₂.card
        = ∏ _p ∈ S₂, A := (Finset.prod_const A).symm
      _ ≤ ∏ p ∈ S₂, p := Finset.prod_le_prod' fun p hp => by
          simp only [S₂, Finset.mem_filter] at hp; exact hp.2
      _ ≤ ∏ p ∈ S, p := by
          refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun p hp _ => ?_
          simp only [S, primesThrough, Finset.mem_filter] at hp; exact hp.2.one_le
      _ = OMA.S_mo_338247.primorial (cutoff x) := rfl
      _ ≤ x := primorial_cutoff_le hx
  have hS₂_real : ((k + 1 : ℕ) : ℝ) ^ S₂.card ≤ √(x : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : (((k + 1 : ℕ) : ℝ) ^ S₂.card) ^ 2 = ((A ^ S₂.card : ℕ) : ℝ) := by
      simp only [A, Nat.cast_pow]
      ring
    rw [hsq]
    exact_mod_cast hS₂
  rw [hcard, pow_add]
  refine mul_le_mul ?_ hS₂_real (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k + 1 by omega)) hS₁

-- Section 5: Assemble Conjunct 1

lemma tendsto_roughCount_div_roughMain {k : ℕ} (hk : 0 < k) (h : Fin k → ℕ)
    (hmono : StrictMono h) (hadm : Admissible h) :
    let gamma := Real.eulerMascheroniConstant
    let roughMain := fun x : ℕ =>
      singularSeries h * Real.exp (-(k : ℝ) * gamma) * x / (Real.log (Real.log x)) ^ k
    Tendsto (fun x : ℕ => (roughCount h x : ℝ) / roughMain x) atTop (𝓝 1) := by
  intro gamma roughMain
  obtain ⟨hss_pos, hss_lim⟩ := singularSeries_pos_and_tendsto hk h hmono hadm
  have hss_lim_c := hss_lim.comp tendsto_cutoff_atTop
  have hm3_c := mertens_third.comp tendsto_cutoff_atTop
  have hlog_rat := tendsto_log_cutoff_div_log_log
  have hprod_lim : Tendsto (fun x : ℕ =>
      (∏ p ∈ primesThrough (cutoff x), (1 - (residueCount h p : ℝ) / (p : ℝ))) *
        (Real.log (Real.log x)) ^ k /
        (singularSeries h * Real.exp (-(k : ℝ) * gamma)))
      atTop (𝓝 1) := by
    have h1 := hss_lim_c.mul ((hm3_c.mul (hlog_rat.inv₀ one_ne_zero)).pow k)
    have hval : singularSeries h * (Real.exp (-gamma) * 1⁻¹) ^ k =
        singularSeries h * Real.exp (-(k : ℝ) * gamma) := by
      rw [inv_one, mul_one, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hval] at h1
    have hdiv := h1.div_const (singularSeries h * Real.exp (-(k : ℝ) * gamma))
    rw [div_self (mul_ne_zero hss_pos.ne' (Real.exp_pos _).ne')] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 3,
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_cutoff_atTop)).eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0]
      with x hx hlc hll
    have hprod_split : (∏ p ∈ primesThrough (cutoff x), (1 - (residueCount h p : ℝ) / (p : ℝ))) =
        (∏ p ∈ primesThrough (cutoff x),
          ((1 - (residueCount h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k)) *
        (∏ p ∈ primesThrough (cutoff x), (1 - 1 / (p : ℝ))) ^ k := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [primesThrough, Finset.mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      have hne : (1 - 1 / (p : ℝ)) ^ k ≠ 0 := by
        refine pow_ne_zero k ?_
        have hlt : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      exact (div_mul_cancel₀ _ hne).symm
    simp only [Function.comp_apply]
    rw [hprod_split]
    have hlc_ne : Real.log (cutoff x : ℝ) ≠ 0 := hlc.ne'
    have hll_ne : Real.log (Real.log (x : ℝ)) ≠ 0 := hll.ne'
    have hpow_eq : ((∏ p ∈ primesThrough (cutoff x), (1 - 1 / (p : ℝ))) * Real.log (cutoff x : ℝ) *
        (Real.log (cutoff x : ℝ) / Real.log (Real.log (x : ℝ)))⁻¹) ^ k =
        (∏ p ∈ primesThrough (cutoff x), (1 - 1 / (p : ℝ))) ^ k * (Real.log (Real.log (x : ℝ))) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp [hlc_ne, hll_ne]
    rw [hpow_eq]
    ring
  have herr_lim : Tendsto (fun x : ℕ =>
      ((roughCount h x : ℝ) -
        (x : ℝ) * ∏ p ∈ primesThrough (cutoff x), (1 - (residueCount h p : ℝ) / (p : ℝ))) /
        roughMain x) atTop (𝓝 0) := by
    set C := ((k + 1 : ℕ) : ℝ) ^ ((k + 1) ^ 2) / (singularSeries h * Real.exp (-(k : ℝ) * gamma))
    have hbound : Tendsto (fun x : ℕ =>
        C * ((Real.log (x : ℝ)) ^ k / (x : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (Real.log t / t ^ (1 / (2 * (k : ℝ)))) ^ k) atTop (𝓝 0) := by
        have h0 := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity)).tendsto_div_nhds_zero).pow k
        simpa [zero_pow hk.ne'] using h0
      have h2 := (h1.const_mul C).comp tendsto_natCast_atTop_atTop
      simp only [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hx_pos : (0 : ℝ) < x := by positivity
      simp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((x : ℝ) ^ (1 / (2 * (k : ℝ)))), ← Real.rpow_mul hx_pos.le]
      have hexp : 1 / (2 * (k : ℝ)) * (k : ℝ) = 1 / 2 := by
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk_ne]
      rw [hexp]
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop 3,
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0]
      with x hx hll
    have hx_pos : (0 : ℝ) < x := by positivity
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hrm_pos : 0 < roughMain x := by
      dsimp only [roughMain]
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hrm_pos]
    have hleg := roughCount_legendre_bound h x
    have hpow := pow_card_primesThrough_cutoff_le k (by omega : 2 ≤ x)
    have hll_le : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    calc |(roughCount h x : ℝ) -
            (x : ℝ) * ∏ p ∈ primesThrough (cutoff x), (1 - (residueCount h p : ℝ) / (p : ℝ))| /
          roughMain x
        ≤ (((k + 1 : ℕ) : ℝ) ^ ((k + 1) ^ 2) * √(x : ℝ)) / roughMain x :=
          div_le_div_of_nonneg_right (hleg.trans hpow) hrm_pos.le
      _ = C * ((Real.log (Real.log (x : ℝ))) ^ k / (x : ℝ) ^ (1 / 2 : ℝ)) := by
          dsimp only [roughMain, C]
          rw [Real.sqrt_eq_rpow]
          have hmul : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          have hss_ne : singularSeries h * Real.exp (-(k : ℝ) * gamma) ≠ 0 :=
            mul_ne_zero hss_pos.ne' (Real.exp_pos _).ne'
          field_simp [hss_ne, hx_pos.ne', (Real.rpow_pos_of_pos hx_pos _).ne']
          rw [sq, hmul]
      _ ≤ C * ((Real.log (x : ℝ)) ^ k / (x : ℝ) ^ (1 / 2 : ℝ)) := by
          gcongr
  have hsum := hprod_lim.add herr_lim
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0]
    with x hx hll
  have hx_pos : (0 : ℝ) < x := by positivity
  have hss_ne : singularSeries h * Real.exp (-(k : ℝ) * gamma) ≠ 0 :=
    mul_ne_zero hss_pos.ne' (Real.exp_pos _).ne'
  dsimp only [roughMain]
  field_simp [hss_ne, hx_pos.ne', (pow_pos hll k).ne']
  ring

lemma conjunct1 :
    ∀ (k : ℕ) (hk : 0 < k) (h : Fin k → ℕ),
      h ⟨0, hk⟩ = 0 → StrictMono h → Admissible h →
      let gamma := Real.eulerMascheroniConstant
      let roughMain := fun x : ℕ =>
        singularSeries h * Real.exp (-(k : ℝ) * gamma) * x / (Real.log (Real.log x)) ^ k
      let primeMain := fun x : ℕ => singularSeries h * x / (Real.log x) ^ k
      let factor := fun x : ℕ => ((primesThrough (cutoff x)).card * Real.exp (-gamma)) ^ k
      Tendsto (fun x : ℕ => (roughCount h x : ℝ) / roughMain x) atTop (𝓝 1) ∧
      (Tendsto (fun x : ℕ => (primeCount h x : ℝ) / ((roughCount h x : ℝ) / factor x))
          atTop (𝓝 1) ↔
        Tendsto (fun x : ℕ => (primeCount h x : ℝ) / primeMain x) atTop (𝓝 1)) := by
  intro k hk h _ hmono hadm gamma roughMain primeMain factor
  have hrough := tendsto_roughCount_div_roughMain hk h hmono hadm
  refine ⟨hrough, ?_⟩
  obtain ⟨hss_pos, _⟩ := singularSeries_pos_and_tendsto hk h hmono hadm
  have hratio : Tendsto (fun x : ℕ => ((roughCount h x : ℝ) / factor x) / primeMain x) atTop (𝓝 1) := by
    have hcard_pow := (tendsto_card_primesThrough_cutoff.inv₀ one_ne_zero).pow k
    simp only [inv_one, one_pow] at hcard_pow
    have h1 := hrough.mul hcard_pow
    simp only [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0,
      tendsto_cutoff_atTop.eventually_ge_atTop 2] with x hx hlx hll hc2
    have hx_pos : (0 : ℝ) < x := by positivity
    have hcard_pos : (0 : ℝ) < (primesThrough (cutoff x)).card := by
      have h2mem : 2 ∈ primesThrough (cutoff x) := by
        simp only [primesThrough, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Nat.prime_two⟩
      exact_mod_cast Finset.card_pos.mpr ⟨2, h2mem⟩
    have hexp_pow : (Real.exp (-gamma)) ^ k = Real.exp (-(k : ℝ) * gamma) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp only [roughMain, primeMain, factor]
    rw [mul_pow, hexp_pow]
    have hinv_pow : (((primesThrough (cutoff x)).card : ℝ) / (Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))⁻¹ ^ k =
        (Real.log (x : ℝ)) ^ k / (((primesThrough (cutoff x)).card : ℝ) ^ k * (Real.log (Real.log (x : ℝ))) ^ k) := by
      rw [inv_div, div_pow, div_pow, div_div, mul_comm]
    have hlx_pos : 0 < Real.log (x : ℝ) := hlx
    have hll_pos : 0 < Real.log (Real.log (x : ℝ)) := hll
    rw [hinv_pow]
    dsimp only [gamma]
    field_simp [hss_pos.ne', hx_pos.ne', hlx_pos.ne', hll_pos.ne', hcard_pos.ne', (Real.exp_pos _).ne']
  constructor
  · intro h1
    have h2 := h1.mul hratio
    simp only [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hratio.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop 3,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
      with x hpos hx hlx
    have hpm_pos : 0 < primeMain x := by dsimp only [primeMain]; positivity
    have hrf_pos : 0 < (roughCount h x : ℝ) / factor x :=
      (div_pos_iff_of_pos_right hpm_pos).mp hpos
    exact div_mul_div_cancel₀ hrf_pos.ne'
  · intro h1
    have h2 := h1.mul (hratio.inv₀ one_ne_zero)
    simp only [inv_one, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hratio.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop 3,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
      with x hpos hx hlx
    have hpm_pos : 0 < primeMain x := by dsimp only [primeMain]; positivity
    have hrf_pos : 0 < (roughCount h x : ℝ) / factor x :=
      (div_pos_iff_of_pos_right hpm_pos).mp hpos
    rw [inv_div]
    exact div_mul_div_cancel₀ hpm_pos.ne'

end OMA.P_mo_338247

theorem OMA.solution : type_of% @OMA.S_mo_338247.main :=
  ⟨OMA.P_mo_338247.conjunct1, OMA.P_mo_338247.goldbach_exact, OMA.P_mo_338247.not_tendsto_goldbach⟩

