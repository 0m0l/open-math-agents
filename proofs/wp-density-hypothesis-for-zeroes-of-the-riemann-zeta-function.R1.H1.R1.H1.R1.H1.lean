import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H1_R1

-- Credit: @longvvy
-- Adapted from @bigdegenenergy, proofs/mo-182088.lean (PR #239117, Apache-2.0).
-- The Euler summation estimates and the bound at 2 + it below are from that proof.
-- Here the two Jensen radii stay in the right half-plane, and we compare
-- the disk divisor directly with the requested finite sum of multiplicities.

namespace ZetaWindow

section Growth

open Complex Real Filter MeasureTheory Set Metric Topology Asymptotics
open scoped ComplexConjugate

noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (n : ℝ)..(n + 1 : ℝ), ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

lemma emTerm_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    emTerm n s = (((n + 1 : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) - (n + 1 : ℂ) ^ (-s)) / s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℂ := fun x =>
    ((x : ℂ) ^ (1 - s) / (1 - s) - ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-s)) / s
  have hF : ∀ x ∈ uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt F (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have hx_slit : (x : ℂ) ∈ slitPlane := Or.inl (by exact_mod_cast hx_pos)
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (1 - s - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) hx_slit).comp_ofReal
      simpa using hc
    have h1' : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      have hdiv := h1.div_const (1 - s)
      have hsimp : (1 - s) * (x : ℂ) ^ (1 - s - 1) / (1 - s) = (x : ℂ) ^ (-s) := by
        rw [show (1 - s - 1 : ℂ) = -s by ring_nf, mul_div_cancel_left₀ _ h1s]
      rwa [hsimp] at hdiv
    have h2 : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) 1 x := by
      have : (fun t : ℝ => ((t - n : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) - (n : ℂ) := by
        ext t; push_cast; rfl
      rw [this]
      simpa using hof.sub_const (n : ℂ)
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hx_slit).comp_ofReal
      simpa using hc
    have h23 : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-s))
        (1 * (x : ℂ) ^ (-s) + ((x - n : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1))) x :=
      h2.mul h3
    have hfinal := (h1'.sub h23).div_const s
    have hsimp2 : ((x : ℂ) ^ (-s) - (1 * (x : ℂ) ^ (-s) + ((x - n : ℝ) : ℂ) * (-s * (x : ℂ) ^ (-s - 1)))) / s =
        ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [show (-s - 1 : ℂ) = -(s + 1) by ring_nf]
      field_simp [hs0]
      ring_nf
    rwa [hsimp2] at hfinal
  have hint : IntervalIntegrable (fun x : ℝ => ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) volume n (n + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine ContinuousOn.integrableOn_Icc fun x hx => ?_
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have h1 : ContinuousAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) x := by fun_prop
    have h2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      (continuousAt_cpow_const (Or.inl (by exact_mod_cast hx_pos))).comp Complex.continuous_ofReal.continuousAt
    exact (h1.mul h2).continuousWithinAt
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [emTerm, heq]
  simp only [F]
  have hcast : ((n + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
  have hcastn : (((n : ℝ) : ℂ)) = (n : ℂ) := by push_cast; rfl
  rw [hcast, hcastn]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero,
    show ((n + 1 - (n : ℝ) : ℝ) : ℂ) = 1 by push_cast; ring_nf, one_mul]
  field_simp [hs0, h1s]
  ring_nf

lemma norm_emTerm_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
  rw [emTerm]
  have hle : ∀ x ∈ uIoc (n : ℝ) (n + 1 : ℝ),
      ‖((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hx_pos : (0 : ℝ) < x := lt_trans hn_pos hx.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1]),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, neg_re, add_re, one_re]
    calc (x - n) * x ^ (-(s.re + 1))
        ≤ 1 * x ^ (-(s.re + 1)) := by
          gcongr; linarith [hx.2]
      _ = x ^ (-(s.re + 1)) := one_mul _
      _ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hn_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
            (Real.rpow_le_rpow hn_pos.le hx.1.le (by linarith))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa [show |(n + 1 : ℝ) - n| = 1 by norm_num] using h

lemma riemannZeta₁_eq_emTerm_tsum {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta₁ s = s - s * (s - 1) * ∑' n : ℕ, emTerm (n + 1) s := by
  -- First prove for 1 < s.re
  have hgt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta₁ z = z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by subst h; simp at hz; linarith
    have hz1 : z ≠ 1 := fun h => by subst h; simp at hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsum_em : Summable (fun n : ℕ => emTerm (n + 1) z) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℝ) ^ (-(z.re + 1)))) ?_ ?_
      · have := (Real.summable_nat_rpow_inv.mpr (show 1 < z.re + 1 by linarith)).comp_injective
          Nat.succ_injective
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1)]
      · intro n; exact_mod_cast norm_emTerm_le (Nat.succ_le_succ (Nat.zero_le n)) (by linarith)
    -- Partial sums telescope
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, emTerm (n + 1) z =
        ((((N + 1 : ℂ) ^ (1 - z) - 1) / (1 - z)) - ∑ n ∈ Finset.range N, ((n + 2 : ℂ) ^ (-z))) / z := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, emTerm_eq (Nat.succ_le_succ (Nat.zero_le N)) hz0 hz1,
          Finset.sum_range_succ]
        push_cast
        ring_nf
    have hpow_lim : Tendsto (fun N : ℕ => ((N + 1 : ℂ) ^ (1 - z))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - z).re < 0 := by simp [sub_re]; linarith
      have : (fun N : ℕ => ‖((N + 1 : ℂ) ^ (1 - z))‖) = fun N : ℕ => ((N + 1 : ℝ) ^ (1 - z).re) := by
        ext N
        have hpos : (0 : ℝ) < N + 1 := by positivity
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos (1 - z)
      rw [this]
      have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      exact ((tendsto_rpow_neg_atTop (neg_pos.mpr hre)).comp hadd).congr fun N => by simp
    have hzeta_sum : HasSum (fun n : ℕ => ((n + 2 : ℂ) ^ (-z))) (riemannZeta z - 1) := by
      have h1 : HasSum (fun n : ℕ => 1 / (n + 1 : ℂ) ^ z) (riemannZeta z) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
        have hs' : Summable (fun n : ℕ => 1 / (n : ℂ) ^ z) := by
          rwa [Complex.summable_one_div_nat_cpow]
        have hs'' : Summable (fun n : ℕ => 1 / (n + 1 : ℂ) ^ z) :=
          (hs'.comp_injective Nat.succ_injective).congr fun n => by simp [Nat.succ_eq_add_one]
        exact hs''.hasSum
      have h2 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => 1 / (n + 1 : ℂ) ^ z)).mpr h1
      simpa [Finset.sum_range_one, Complex.cpow_neg, one_div, add_assoc, one_add_one_eq_two] using h2
    have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, emTerm (n + 1) z) atTop
        (𝓝 (∑' n : ℕ, emTerm (n + 1) z)) := hsum_em.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ =>
        ((((N + 1 : ℂ) ^ (1 - z) - 1) / (1 - z)) - ∑ n ∈ Finset.range N, ((n + 2 : ℂ) ^ (-z))) / z)
        atTop (𝓝 (((((0 : ℂ) - 1) / (1 - z)) - (riemannZeta z - 1)) / z)) :=
      (((hpow_lim.sub_const 1).div_const (1 - z)).sub hzeta_sum.tendsto_sum_nat).div_const z
    have heq := tendsto_nhds_unique hlim1 (hlim2.congr (fun N => (hpart N).symm))
    rw [heq]
    have hrz : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz1)]
    rw [hrz]
    field_simp [hz0, h1z, sub_ne_zero.mpr hz1]
    ring_nf
  -- Extend from 1 < z.re to {z | 0 < z.re ∧ z ≠ 1} by identity theorem!
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hU_conn : IsPreconnected U := by
    have hU_pc : IsPathConnected U := by
      refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, ?_⟩
      intro z hz
      by_cases him : z.im = 0
      · have h1 : JoinedIn U (2 : ℂ) (2 + I) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; linarith
          · intro h
            have := congrArg Complex.re h
            simp [Complex.add_re] at this
            linarith
        have h2 : JoinedIn U (2 + I) (z.re + I) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith [hz.1]
          · intro h
            have := congrArg Complex.im h
            simp [Complex.add_im] at this
            linarith
        have h3 : JoinedIn U (z.re + I) z := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; nlinarith [hz.1]
          · intro h
            have hre := congrArg Complex.re h
            have him' := congrArg Complex.im h
            simp [Complex.add_re, Complex.add_im, him] at hre him'
            have hzr : z.re = 1 := by nlinarith
            exact hz.2 (Complex.ext hzr him)
        exact (h1.trans h2).trans h3
      · have h1 : JoinedIn U (2 : ℂ) (2 + I * z.im) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; linarith
          · intro h
            have := congrArg Complex.re h
            simp [Complex.add_re] at this
            linarith
        have h2 : JoinedIn U (2 + I * z.im) z := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith [hz.1]
          · intro h
            have := congrArg Complex.im h
            simp [Complex.add_im] at this
            exact him (by nlinarith)
        exact h1.trans h2
    exact hU_pc.isConnected.isPreconnected
  have hRHS_diff : DifferentiableOn ℂ (fun z => z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z) U := by
    -- Show DifferentiableAt at each z₀ ∈ U by taking δ = z₀.re / 2
    intro z₀ hz₀
    apply DifferentiableAt.differentiableWithinAt
    set δ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀.1
    let V : Set ℂ := {z : ℂ | δ < z.re ∧ z ≠ 1}
    have hV_open : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    have hz₀_V : z₀ ∈ V := ⟨by simp only [δ]; linarith [hz₀.1], hz₀.2⟩
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' n : ℕ, emTerm (n + 1) z) V := by
      refine differentiableOn_tsum_of_summable_norm (u := fun n : ℕ => ((n + 1 : ℝ) ^ (-(δ + 1)))) ?_ ?_ hV_open ?_
      · have := (Real.summable_nat_rpow_inv.mpr (show 1 < δ + 1 by linarith)).comp_injective
          Nat.succ_injective
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1)]
      · intro n
        refine DifferentiableOn.congr (f := fun z =>
            (((n + 2 : ℂ) ^ (1 - z) - (n + 1 : ℂ) ^ (1 - z)) / (1 - z) - (n + 2 : ℂ) ^ (-z)) / z) ?_ ?_
        · intro z hz
          have hz0 : z ≠ 0 := fun h => by subst h; simp [V] at hz; linarith
          have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.symm
          have h1 : DifferentiableAt ℂ (fun w => (n + 2 : ℂ) ^ (1 - w)) z :=
            (hasDerivAt_const z (n + 2 : ℂ)).cpow ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          have h2 : DifferentiableAt ℂ (fun w => (n + 1 : ℂ) ^ (1 - w)) z :=
            (hasDerivAt_const z (n + 1 : ℂ)).cpow ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          have h3 : DifferentiableAt ℂ (fun w => (n + 2 : ℂ) ^ (-w)) z :=
            (hasDerivAt_const z (n + 2 : ℂ)).cpow (hasDerivAt_id z).neg
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          exact (((h1.sub h2).div ((differentiableAt_const 1).sub differentiableAt_id) h1z).sub h3).div
            differentiableAt_id hz0 |>.differentiableWithinAt
        · intro z hz
          have hz0 : z ≠ 0 := fun h => by subst h; simp [V] at hz; linarith
          rw [emTerm_eq (Nat.succ_le_succ (Nat.zero_le n)) hz0 hz.2]
          push_cast; ring_nf
      · intro n z hz
        calc ‖emTerm (n + 1) z‖
            ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) :=
              norm_emTerm_le (Nat.succ_le_succ (Nat.zero_le n)) (lt_trans hδ hz.1)
          _ = ((n + 1 : ℝ)) ^ (-(z.re + 1)) := by push_cast; rfl
          _ ≤ ((n + 1 : ℝ)) ^ (-(δ + 1)) := by
              have h1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hz.1])
    have hd := (htsum_diff z₀ hz₀_V).differentiableAt (hV_open.mem_nhds hz₀_V)
    exact differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hd)
  have heq : EqOn riemannZeta₁ (fun z => z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU_open)
      (hRHS_diff.analyticOnNhd hU_open) hU_conn (z₀ := (2 : ℂ)) ⟨by norm_num, by norm_num⟩ ?_
    refine eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) ?_
    intro z hz
    exact hgt1 z hz
  exact heq ⟨hs, hs1⟩

lemma norm_riemannZeta₁_le_of_pos_re {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, δ ≤ s.re → ‖riemannZeta₁ s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(δ + 1)))) := by
    have := (Real.summable_nat_rpow_inv.mpr (show 1 < δ + 1 by linarith)).comp_injective Nat.succ_injective
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1)]
  set S := ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(δ + 1)))
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨1 + S, by linarith, ?_⟩
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [riemannZeta₁_one, norm_one]
    have : (1 : ℝ) ≤ (1 + 1) ^ 2 := by norm_num
    nlinarith
  · rw [riemannZeta₁_eq_emTerm_tsum (lt_of_lt_of_le hδ hs) hs1]
    have hmajor (n : ℕ) : ‖emTerm (n + 1) s‖ ≤ (n + 1 : ℝ) ^ (-(δ + 1)) := by
      calc
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
          norm_emTerm_le (Nat.succ_pos n) (hδ.trans_le hs)
        _ = (n + 1 : ℝ) ^ (-(s.re + 1)) := by push_cast; rfl
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    have habs := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
    have htsum_norm : ‖∑' n : ℕ, emTerm (n + 1) s‖ ≤ S :=
      (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hmajor hsum)
    have hs1_le : ‖s - 1‖ ≤ 1 + ‖s‖ := by
      calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
        _ = 1 + ‖s‖ := by rw [norm_one, add_comm]
    calc ‖s - s * (s - 1) * ∑' n : ℕ, emTerm (n + 1) s‖
        ≤ ‖s‖ + ‖s * (s - 1) * ∑' n : ℕ, emTerm (n + 1) s‖ := norm_sub_le _ _
      _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖∑' n : ℕ, emTerm (n + 1) s‖ := by rw [norm_mul, norm_mul]
      _ ≤ (1 + ‖s‖) ^ 2 + (1 + ‖s‖) * (1 + ‖s‖) * S := by
          have h1 : ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
          have h2 : ‖s‖ * ‖s - 1‖ * ‖∑' n : ℕ, emTerm (n + 1) s‖ ≤ (1 + ‖s‖) * (1 + ‖s‖) * S := by
            gcongr; linarith [norm_nonneg s]
          linarith
      _ = (1 + S) * (1 + ‖s‖) ^ 2 := by ring_nf

end Growth

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Topology

lemma sum_inv_sq_tail_le : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) ≤ 3 / 4 := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by simp
    have h2 := h1.comp_injective (add_left_injective 2)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h2
  have hsplit : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) =
      (1 : ℝ) / ((0 + 2 : ℝ) ^ 2) + ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2) := by
    simpa [Nat.cast_add] using hsumm.tsum_eq_zero_add
  rw [hsplit]
  have htail : ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2) ≤ 1 / 2 := by
    have hsumm2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2)) := by
      have h := hsumm.comp_injective (add_left_injective 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc] using h
    refine hsumm2.tsum_le_of_sum_range_le (fun N => ?_)
    have htel : ∀ k : ℕ, (1 : ℝ) / ((k + 1 + 2 : ℝ) ^ 2) ≤
        (1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ) := by
      intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have heq : (1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ) =
          1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        field_simp; ring_nf
      rw [heq]
      have hle : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ ((k : ℝ) + 1 + 2) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hle
    calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 + 2 : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ)) :=
          Finset.sum_le_sum (fun k _ => htel k)
      _ = (1 : ℝ) / (0 + 2 : ℝ) - (1 : ℝ) / (N + 2 : ℝ) := by
          have h3 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 3) = (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 2) := by
            intro k; push_cast; ring_nf
          simp_rw [h3]
          simpa using Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) N
      _ ≤ 1 / 2 := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (N + 2 : ℝ) := by positivity
          linarith
  linarith

lemma norm_riemannZeta_two_add_I_ge (T : ℝ) : (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + (T : ℂ) * I)‖ := by
  set c : ℂ := 2 + (T : ℂ) * I
  have hre : 1 < c.re := by simp [c]
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hc0 : c ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [c] at this
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ c‖ = (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    cases n with
    | zero => simp [Complex.zero_cpow hc0]
    | succ m =>
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m)]
      have hcre : c.re = 2 := by simp [c]
      rw [hcre, Real.rpow_two]
  have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ c‖) := by
    simp_rw [hnorm_term]
    simp
  have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ c) := hsumm_norm.of_norm
  have h1 : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ c =
      (1 : ℂ) / ((0 : ℕ) : ℂ) ^ c + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c :=
    hsumm.tsum_eq_zero_add
  have hsumm1 : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c) :=
    hsumm.comp_injective (add_left_injective 1)
  have h2 : ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c =
      (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ c + ∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c := by
    simpa [add_assoc] using hsumm1.tsum_eq_zero_add
  have hzero : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ c = 0 := by simp [Complex.zero_cpow hc0]
  have hone : (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ c = 1 := by simp
  rw [h1, h2, hzero, hone, zero_add]
  have htail_norm : ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖ ≤ 3 / 4 := by
    have hsumm2 : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖) := by
      have h := hsumm_norm.comp_injective (add_left_injective 2)
      simpa [Function.comp_def] using h
    calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖ := norm_tsum_le_tsum_norm hsumm2
      _ = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) := by
          congr 1; ext n
          rw [hnorm_term (n + 2)]
          push_cast; rfl
      _ ≤ 3 / 4 := sum_inv_sq_tail_le
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c))
  simp only [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

lemma norm_riemannZeta₁_two_add_I_ge (T : ℝ) : (1 / 4 : ℝ) ≤ ‖riemannZeta₁ (2 + (T : ℂ) * I)‖ := by
  set c : ℂ := 2 + (T : ℂ) * I
  have hc1 : c ≠ 1 := by intro h; have := congr_arg Complex.re h; simp [c] at this
  have hrel : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hc1), one_mul]
  rw [hrel, norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have := Complex.abs_re_le_norm (c - 1)
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    rw [hre, abs_of_pos one_pos] at this
    exact this
  have h2 := norm_riemannZeta_two_add_I_ge T
  nlinarith

lemma analyticOrderAt_riemannZeta₁_ne_top (z : ℂ) : analyticOrderAt riemannZeta₁ z ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have han : AnalyticOnNhd ℂ riemannZeta₁ univ := fun w _ => differentiable_riemannZeta₁.analyticAt w
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) htop
  have h1 := heq (mem_univ (1 : ℂ))
  simp [riemannZeta₁_one] at h1

lemma divisor_riemannZeta₁_apply {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    MeromorphicOn.divisor riemannZeta₁ U z = ((analyticOrderAt riemannZeta₁ z).toNat : ℤ) := by
  have han : AnalyticOnNhd ℂ riemannZeta₁ U := fun w _ => differentiable_riemannZeta₁.analyticAt w
  rw [han.meromorphicOn.divisor_apply hz, (han z hz).meromorphicOrderAt_eq]
  have hne := analyticOrderAt_riemannZeta₁_ne_top z
  cases hord : analyticOrderAt riemannZeta₁ z with
  | top => exact absurd hord hne
  | coe n => simp

/-- Removing the pole has no effect on the order in the upper half-plane. -/
private lemma same_order {z : ℂ} (hz : 0 < z.im) :
    analyticOrderAt riemannZeta z = analyticOrderAt riemannZeta₁ z := by
  have h : z ≠ 1 := by rintro rfl; simp at hz
  let g : ℂ → ℂ := fun w => (w - 1)⁻¹
  have hg : AnalyticAt ℂ g z :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)
  have heq : riemannZeta =ᶠ[𝓝 z] g * riemannZeta₁ := by
    filter_upwards [isOpen_ne.mem_nhds h] with w hw
    exact riemannZeta_eq_inv_sub_mul hw
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hg (differentiable_riemannZeta₁.analyticAt z),
    hg.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr h)), zero_add]

/-- The finite set may contain nonzeros and omit other points of the disk. -/
private lemma mass_le_disk (c : ℂ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z ∈ closedBall c (37 / 20) ∧ 0 < z.im) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      ((∑ᶠ z, MeromorphicOn.divisor riemannZeta₁ (closedBall c (37 / 20)) z : ℤ) : ℝ) := by
  classical
  let D := MeromorphicOn.divisor riemannZeta₁ (closedBall c (37 / 20))
  have hf := D.finiteSupport (isCompact_closedBall ..)
  have han : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (37 / 20)) :=
    fun w _ => differentiable_riemannZeta₁.analyticAt w
  have hfull : (∑ᶠ z, D z) = ∑ z ∈ S ∪ hf.toFinset, D z := by
    apply finsum_eq_sum_of_support_subset
    intro z hz
    exact Finset.mem_union_right _ (hf.mem_toFinset.mpr hz)
  calc
    _ = ((∑ z ∈ S, D z : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [divisor_riemannZeta₁_apply (hS z hz).1, analyticOrderNatAt,
        same_order (hS z hz).2, Int.cast_natCast]
    _ ≤ ((∑ᶠ z, D z : ℤ) : ℝ) := by
      rw [hfull]
      exact Int.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left fun z _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg han z)

private lemma in_disk {z : ℂ} {t : ℝ} (hl : 1 / 2 ≤ z.re) (hu : z.re ≤ 1)
    (hi : |z.im - t| < 1) :
    z ∈ closedBall (2 + (t : ℂ) * I) (37 / 20) := by
  rw [mem_closedBall_iff_norm]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, re_ofNat, im_ofNat, mul_I_re, mul_I_im,
    ofReal_re, ofReal_im, neg_zero, add_zero, zero_add]
  obtain ⟨ha, hb⟩ := abs_lt.mp hi
  nlinarith [mul_nonneg (show 0 ≤ z.re - 1 / 2 by linarith)
    (show 0 ≤ 7 / 2 - z.re by linarith),
    mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb.le)]

/-- The outer circle stays in Re s ≥ 1/10. Its size is controlled by T whenever
the requested window contains at least one point. -/
private lemma circle_bound {C T t : ℝ} (hC : 0 < C)
    (hbound : ∀ z : ℂ, 1 / 10 ≤ z.re → ‖riemannZeta₁ z‖ ≤ C * (1 + ‖z‖) ^ 2)
    (hT : 2 ≤ T) (ht : |t| ≤ T + 1) :
    ∀ z ∈ sphere (2 + (t : ℂ) * I) |(19 / 10 : ℝ)|,
      ‖riemannZeta₁ z‖ ≤ max 1 (16 * C) * T ^ 2 := by
  let c : ℂ := 2 + (t : ℂ) * I
  have hc : ‖c‖ ≤ 2 + |t| := by
    simpa [norm_mul] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
  intro z hz
  rw [mem_sphere_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 10)] at hz
  have hreal : 1 / 10 ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - c)
    rw [show ‖z - c‖ = 19 / 10 from hz] at h
    have h' : |z.re - 2| ≤ 19 / 10 := by simpa [c] using h
    linarith [(abs_le.mp h').1]
  have hb : 1 + ‖z‖ ≤ 4 * T := by
    have h := norm_le_norm_sub_add z c
    rw [show ‖z - c‖ = 19 / 10 from hz] at h
    linarith
  calc
    _ ≤ C * (1 + ‖z‖) ^ 2 := hbound z hreal
    _ ≤ C * (4 * T) ^ 2 := by gcongr
    _ = 16 * C * T ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private lemma log_bound {K T y : ℝ} (hK : 1 ≤ K) (hT : 2 ≤ T) (hy : 1 / 4 ≤ y) :
    Real.log (K * T ^ 2 / y) ≤ (Real.log (4 * K) / Real.log 2 + 2) * Real.log T := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 ≤ Real.log (4 * K) := Real.log_nonneg (by linarith)
  have hlt := Real.log_le_log (by norm_num) hT
  have hstep : Real.log (4 * K) ≤ Real.log (4 * K) / Real.log 2 * Real.log T := by
    exact (div_mul_cancel₀ _ h2.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hlt (div_nonneg hk h2.le))
  have hdiv : K * T ^ 2 / y ≤ 4 * K * T ^ 2 := by
    calc
      _ ≤ K * T ^ 2 / (1 / 4) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ Real.log (4 * K * T ^ 2) := Real.log_le_log (by positivity) hdiv
    _ = Real.log (4 * K) + 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left hstep _

theorem window :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 2 ≤ T → ∀ (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧
        z.im ≤ T ∧ |z.im - t| < 1) →
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ A * Real.log T := by
  obtain ⟨C, hC, hg⟩ := norm_riemannZeta₁_le_of_pos_re (show (0 : ℝ) < 1 / 10 by norm_num)
  let K := max 1 (16 * C)
  have hK : 1 ≤ K := le_max_left _ _
  let L := Real.log ((19 / 10 : ℝ) / (37 / 20))
  have hL : 0 < L := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log (4 * K) := Real.log_nonneg (by linarith)
  let A := (Real.log (4 * K) / Real.log 2 + 2) / L
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro T hT t S hS
  obtain rfl | ⟨w, hw⟩ := S.eq_empty_or_nonempty
  · rw [Finset.sum_empty]
    exact mul_nonneg hA.le (Real.log_nonneg (by linarith))
  have ht : |t| ≤ T + 1 := by
    obtain ⟨_, _, hw0, hwT, hwt⟩ := hS w hw
    obtain ⟨hl, hu⟩ := abs_lt.mp hwt
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let c : ℂ := 2 + (t : ℂ) * I
  have hc : 1 / 4 ≤ ‖riemannZeta₁ c‖ := norm_riemannZeta₁_two_add_I_ge t
  have hne : riemannZeta₁ c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hM : 1 ≤ K * T ^ 2 := one_le_mul_of_one_le_of_one_le hK (by nlinarith)
  have hj := AnalyticOnNhd.sum_divisor_le (f := riemannZeta₁) (c := c)
    (r := 37 / 20) (R := 19 / 10) (by norm_num) (by norm_num) hM
    (fun z _ => differentiable_riemannZeta₁.analyticAt z) hne (circle_bound hC hg hT ht)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 37 / 20)] at hj
  have hsub : ∀ z ∈ S, z ∈ closedBall c (37 / 20) ∧ 0 < z.im := by
    intro z hz
    obtain ⟨hl, hu, hi, _, hd⟩ := hS z hz
    exact ⟨in_disk hl hu hd, hi⟩
  refine (mass_le_disk c S hsub).trans (hj.trans ?_)
  calc
    _ ≤ (Real.log (4 * K) / Real.log 2 + 2) * Real.log T / L :=
      div_le_div_of_nonneg_right (log_bound hK hT hc) hL.le
    _ = A * Real.log T := by unfold A; ring

end ZetaWindow

theorem OMA.solution : OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H1_R1.H1 :=
  ZetaWindow.window
