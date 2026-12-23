import OMAStatements.S_mo_142697

open MeasureTheory Filter Topology

namespace Mo142697Proof

private noncomputable def Si (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sinc t

private noncomputable def F (x : ℝ) : ℝ := Si x - Real.sin x

private lemma Si_hasDerivAt (x : ℝ) : HasDerivAt Si (Real.sinc x) x :=
  intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable _ _)
    (Real.continuous_sinc.stronglyMeasurableAtFilter _ _) Real.continuous_sinc.continuousAt

private lemma F_hasDerivAt (x : ℝ) : HasDerivAt F (Real.sinc x - Real.cos x) x :=
  (Si_hasDerivAt x).sub (Real.hasDerivAt_sin x)

private lemma F_zero : F 0 = 0 := by
  simp [F, Si]

private lemma sin_gt_mul_cos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 2) :
    t * Real.cos t < Real.sin t := by
  let g : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x * Real.sin x) x := fun x => by
    have h1 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
    exact h1.congr_deriv (by dsimp; ring)
  have hg_mono : StrictMonoOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hg_deriv x).deriv]
    exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))
  have hlt : g 0 < g t := hg_mono ⟨le_rfl, by positivity⟩ ⟨ht0.le, ht1⟩ ht0
  dsimp only [g] at hlt
  simp only [Real.sin_zero, zero_mul, sub_zero] at hlt
  linarith

private lemma F_pos_on_Ioc_pi {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi) : 0 < F x := by
  have hmono : StrictMonoOn F (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (F_hasDerivAt t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(F_hasDerivAt t).deriv, Real.sinc_of_ne_zero ht.1.ne']
    by_cases hle : t ≤ Real.pi / 2
    · have hgt := sin_gt_mul_cos ht.1 hle
      have : Real.cos t < Real.sin t / t := (lt_div_iff₀ ht.1).mpr (by linarith)
      linarith
    · push Not at hle
      have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      have hcos : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hle (by linarith [ht.2, Real.pi_pos])
      have hdiv : 0 < Real.sin t / t := div_pos hsin ht.1
      linarith
  have hlt := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, hx1⟩ hx0
  rwa [F_zero] at hlt

private lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let h : ℝ → ℝ := fun x => Real.sin x - x + x ^ 3 / 6
  have hh1 : ∀ x : ℝ, HasDerivAt h (Real.cos x - 1 + x ^ 2 / 2) x := fun x => by
    have h1 := ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6)
    exact h1.congr_deriv (by norm_num; ring)
  have hh2 : ∀ x : ℝ, HasDerivAt (fun y => Real.cos y - 1 + y ^ 2 / 2) (x - Real.sin x) x := fun x => by
    have h1 := ((Real.hasDerivAt_cos x).sub (hasDerivAt_const x (1 : ℝ))).add ((hasDerivAt_pow 2 x).div_const 2)
    exact h1.congr_deriv (by norm_num; ring)
  have hnonneg2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - 1 + x ^ 2 / 2 := fun x hx => by
    have hm : MonotoneOn (fun y => Real.cos y - 1 + y ^ 2 / 2) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hh2 y).continuousAt.continuousWithinAt)
        (fun y _ => (hh2 y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Ici] at hy
          rw [(hh2 y).deriv]
          linarith [Real.sin_le hy.le])
    have := hm (Set.mem_Ici.mpr le_rfl) hx hx
    simpa using this
  have hm1 : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hh1 y).continuousAt.continuousWithinAt)
      (fun y _ => (hh1 y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [interior_Ici] at hy; rw [(hh1 y).deriv]; exact hnonneg2 y hy.le)
  have := hm1 (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [h] at this
  simp only [Real.sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at this
  linarith

private lemma Si_two_pi_gt_one : 1 < Si (2 * Real.pi) := by
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h1 : (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sinc t) ≥
      Real.pi / 2 - (Real.pi / 2) ^ 3 / 18 := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 1 - t ^ 2 / 6 ≤ Real.sinc t := fun t ht => by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        rw [Real.sinc_of_ne_zero ht0, le_div_iff₀ hpos]
        have := sin_ge_sub_cube ht.1
        linarith
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      ((by fun_prop : Continuous (fun t : ℝ => 1 - t ^ 2 / 6)).intervalIntegrable (μ := volume) _ _)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) _ _) hpt
    have heval : (∫ t in (0 : ℝ)..(Real.pi / 2), (1 - t ^ 2 / 6)) =
        Real.pi / 2 - (Real.pi / 2) ^ 3 / 18 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun x : ℝ => x - x ^ 3 / 18) (1 - t ^ 2 / 6) t := fun t _ => by
        have h := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 18)
        exact h.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      norm_num
    linarith
  have h2 : (∫ t in (Real.pi / 2)..Real.pi, Real.sinc t) ≥ 1 / Real.pi := by
    have hpt : ∀ t ∈ Set.Icc (Real.pi / 2) Real.pi, Real.sin t / Real.pi ≤ Real.sinc t := fun t ht => by
      have hpos : 0 < t := by linarith [ht.1, Real.pi_pos]
      rw [Real.sinc_of_ne_zero hpos.ne']
      exact div_le_div_of_nonneg_left (Real.sin_nonneg_of_nonneg_of_le_pi hpos.le ht.2) hpos ht.2
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous (fun t : ℝ => Real.sin t / Real.pi)).intervalIntegrable (μ := volume) _ _)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) _ _) hpt
    have heval : (∫ t in (Real.pi / 2)..Real.pi, Real.sin t / Real.pi) = 1 / Real.pi := by
      rw [intervalIntegral.integral_div, integral_sin, Real.cos_pi_div_two, Real.cos_pi]
      ring
    linarith
  have h3 : (∫ t in Real.pi..(2 * Real.pi), Real.sinc t) ≥ -2 / Real.pi := by
    have hpt : ∀ t ∈ Set.Icc Real.pi (2 * Real.pi), Real.sin t / Real.pi ≤ Real.sinc t := fun t ht => by
      have hpos : 0 < t := by linarith [ht.1, Real.pi_pos]
      rw [Real.sinc_of_ne_zero hpos.ne']
      have hsin_le : Real.sin t ≤ 0 := by
        have h1 : Real.sin (t - Real.pi) = -Real.sin t := by rw [Real.sin_sub_pi]
        have h2 : 0 ≤ Real.sin (t - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
        linarith
      rw [div_le_div_iff₀ Real.pi_pos hpos]
      nlinarith [ht.1]
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous (fun t : ℝ => Real.sin t / Real.pi)).intervalIntegrable (μ := volume) _ _)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) _ _) hpt
    have heval : (∫ t in Real.pi..(2 * Real.pi), Real.sin t / Real.pi) = -2 / Real.pi := by
      rw [intervalIntegral.integral_div, integral_sin, Real.cos_pi, Real.cos_two_pi]
      ring
    linarith
  have hsplit1 : Si (2 * Real.pi) =
      (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sinc t) +
      (∫ t in (Real.pi / 2)..Real.pi, Real.sinc t) +
      (∫ t in Real.pi..(2 * Real.pi), Real.sinc t) := by
    dsimp only [Si]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable _ _)
      (Real.continuous_sinc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable _ _)
      (Real.continuous_sinc.intervalIntegrable _ _)]
  have hinv_lt : 1 / Real.pi < 0.32 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hinv_gt : 0.31 < 1 / Real.pi := by rw [lt_div_iff₀ Real.pi_pos]; linarith
  have hpi3 : (Real.pi / 2) ^ 3 / 18 < 0.22 := by
    have : Real.pi ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by norm_num)
    linarith
  have h2div : -2 / Real.pi = -2 * (1 / Real.pi) := by ring
  linarith

private lemma Si_bounds_ge_pi {x : ℝ} (hx : Real.pi ≤ x) :
    Si (2 * Real.pi) ≤ Si x ∧ Si x ≤ Real.pi := by
  -- Lobe integrals: lobe k = ∫ t in (k*π)..((k+1)*π), sinc t = (-1)^k * a_k
  let lobe : ℕ → ℝ := fun k => ∫ t in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), Real.sinc t
  have hlobe_eq : ∀ k : ℕ, 1 ≤ k →
      lobe k = (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..Real.pi, Real.sin u / ((k : ℝ) * Real.pi + u) := fun k hk => by
    dsimp only [lobe]
    have hcomp := intervalIntegral.integral_comp_add_left (fun t => Real.sinc t) ((k : ℝ) * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    have hrew : ((k : ℝ) * Real.pi + 0) = (k : ℝ) * Real.pi := add_zero _
    have hrew2 : ((k : ℝ) * Real.pi + Real.pi) = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [hrew, hrew2] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    have hpos : 0 < (k : ℝ) * Real.pi + u := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos, hu.1]
    rw [Real.sinc_of_ne_zero hpos.ne', add_comm ((k : ℝ) * Real.pi) u, Real.sin_add_nat_mul_pi]
    ring
  let a : ℕ → ℝ := fun k => ∫ u in (0 : ℝ)..Real.pi, Real.sin u / ((k : ℝ) * Real.pi + u)
  have ha_anti : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ a k := fun k hk => by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((ContinuousOn.intervalIntegrable ?_))
      ((ContinuousOn.intervalIntegrable ?_)) ?_
    · rw [Set.uIcc_of_le Real.pi_pos.le]
      refine Real.continuous_sin.continuousOn.div (by fun_prop) fun u hu => ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : 0 < ((k + 1 : ℕ) : ℝ) * Real.pi + u := by push_cast; nlinarith [Real.pi_pos, hu.1]
      exact this.ne'
    · rw [Set.uIcc_of_le Real.pi_pos.le]
      refine Real.continuous_sin.continuousOn.div (by fun_prop) fun u hu => ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : 0 < (k : ℝ) * Real.pi + u := by nlinarith [Real.pi_pos, hu.1]
      exact this.ne'
    · intro u hu
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hpos : 0 < (k : ℝ) * Real.pi + u := by nlinarith [Real.pi_pos, hu.1]
      refine div_le_div_of_nonneg_left (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2) hpos ?_
      push_cast; linarith [Real.pi_pos]
  have ha_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ a k := fun k hk => by
    refine intervalIntegral.integral_nonneg Real.pi_pos.le fun u hu => ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2) (by nlinarith [Real.pi_pos, hu.1])
  have hSi_pi_le : Si Real.pi ≤ Real.pi := by
    dsimp only [Si]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, Real.sinc t ≤ 1 := fun t _ => by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [Real.sinc_of_ne_zero ht0]
        have := Real.abs_sin_le_abs (x := t)
        have habs : |Real.sin t / t| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.mpr ht0)]; exact this
        exact (le_abs_self _).trans habs
    have := intervalIntegral.integral_mono_on Real.pi_pos.le
      (Real.continuous_sinc.intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
    simpa using this
  have hSi_nodes : ∀ m : ℕ, 1 ≤ m →
      Si (2 * Real.pi) ≤ Si ((m : ℝ) * Real.pi) ∧ Si ((m : ℝ) * Real.pi) ≤ Si Real.pi := by
    intro m hm
    have hsum : ∀ k : ℕ, Si (((k + 1 : ℕ) : ℝ) * Real.pi) =
        Si Real.pi + ∑ j ∈ Finset.range k, lobe (j + 1) := by
      intro k
      induction k with
      | zero => simp [Si]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        dsimp only [Si, lobe]
        rw [intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable _ _)
          (Real.continuous_sinc.intervalIntegrable _ _)]
    -- Alternating sum of decreasing positive terms: -a 1 ≤ ∑_{j < k} (-1)^(j+1) a (j+1) ≤ 0
    have halt : ∀ k : ℕ,
        -a 1 ≤ ∑ j ∈ Finset.range k, lobe (j + 1) ∧
        ∑ j ∈ Finset.range k, lobe (j + 1) ≤ 0 := by
      intro k
      have hpair : ∀ n : ℕ,
          -a 1 ≤ ∑ j ∈ Finset.range (2 * n), lobe (j + 1) ∧
          ∑ j ∈ Finset.range (2 * n), lobe (j + 1) ≤ 0 := by
        intro n
        induction n with
        | zero => simp [ha_nonneg 1 le_rfl]
        | succ n ih =>
          have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
          rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
          have h1 : lobe (2 * n + 1) = -a (2 * n + 1) := by
            rw [hlobe_eq (2 * n + 1) (by omega)]; simp [a, pow_succ]
          have h2' : lobe (2 * n + 1 + 1) = a (2 * n + 2) := by
            rw [hlobe_eq (2 * n + 1 + 1) (by omega)]
            have heven : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
              rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]; norm_num
            rw [heven, one_mul]
          have hstep_le : lobe (2 * n + 1) + lobe (2 * n + 1 + 1) ≤ 0 := by
            rw [h1, h2']; linarith [ha_anti (2 * n + 1) (by omega)]
          have hlow : -a 1 ≤ ∑ j ∈ Finset.range (2 * n + 2), lobe (j + 1) := by
            have hshift : ∀ r : ℕ,
                -a 1 ≤ ∑ j ∈ Finset.range (2 * r + 1), lobe (j + 1) := by
              intro r
              induction r with
              | zero =>
                simp [hlobe_eq 1 le_rfl, a]
              | succ r ihr =>
                rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega,
                  Finset.sum_range_succ, Finset.sum_range_succ]
                have hp1 : lobe (2 * r + 1 + 1) = a (2 * r + 2) := by
                  rw [hlobe_eq (2 * r + 1 + 1) (by omega)]
                  have : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
                    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
                  rw [this, one_mul]
                have hp2 : lobe (2 * r + 1 + 1 + 1) = -a (2 * r + 3) := by
                  rw [hlobe_eq (2 * r + 1 + 1 + 1) (by omega)]
                  have : (-1 : ℝ) ^ (2 * r + 1 + 1 + 1) = -1 := by
                    rw [show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
                  rw [this, neg_one_mul]
                linarith [ha_anti (2 * r + 2) (by omega)]
            have hodd := hshift n
            rw [Finset.sum_range_succ]
            rw [h2']
            linarith [ha_nonneg (2 * n + 2) (by omega)]
          rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hlow ⊢
          rw [Finset.sum_range_succ, Finset.sum_range_succ] at hlow
          exact ⟨hlow, by linarith [ih.2, hstep_le]⟩
      rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [← two_mul]; exact hpair n
      · rw [Finset.sum_range_succ]
        have hodd_lobe : lobe (2 * n + 1) = -a (2 * n + 1) := by
          rw [hlobe_eq (2 * n + 1) (by omega)]; simp [a, pow_succ]
        have hshift : ∀ r : ℕ, -a 1 ≤ ∑ j ∈ Finset.range (2 * r + 1), lobe (j + 1) := by
          intro r
          induction r with
          | zero => simp [hlobe_eq 1 le_rfl, a]
          | succ r ihr =>
            rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ]
            have hp1 : lobe (2 * r + 1 + 1) = a (2 * r + 2) := by
              rw [hlobe_eq (2 * r + 1 + 1) (by omega)]
              have : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
                rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
              rw [this, one_mul]
            have hp2 : lobe (2 * r + 1 + 1 + 1) = -a (2 * r + 3) := by
              rw [hlobe_eq (2 * r + 1 + 1 + 1) (by omega)]
              have : (-1 : ℝ) ^ (2 * r + 1 + 1 + 1) = -1 := by
                rw [show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
              rw [this, neg_one_mul]
            linarith [ha_anti (2 * r + 2) (by omega)]
        have hlow := hshift n
        rw [Finset.sum_range_succ] at hlow
        exact ⟨hlow, by rw [hodd_lobe]; linarith [(hpair n).2, ha_nonneg (2 * n + 1) (by omega)]⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h2pi : Si (2 * Real.pi) = Si Real.pi - a 1 := by
      have := hsum 1
      rw [Finset.sum_range_one, hlobe_eq 1 le_rfl] at this
      have hcast : (((1 + 1 : ℕ) : ℝ) * Real.pi) = 2 * Real.pi := by norm_num
      rw [hcast] at this
      simp only [pow_one, neg_mul, one_mul] at this
      dsimp only [a] at *
      linarith
    rw [hsum k, h2pi]
    have ⟨hlo, hhi⟩ := halt k
    exact ⟨by linarith, by linarith⟩
  -- Now locate x in [m * π, (m + 1) * π] with m = ⌊x / π⌋₊ ≥ 1
  generalize hm_def : ⌊x / Real.pi⌋₊ = m
  have hm1 : 1 ≤ m := by
    rw [← hm_def]
    exact Nat.le_floor (by exact_mod_cast (one_le_div Real.pi_pos).mpr hx)
  have hmx1 : (m : ℝ) * Real.pi ≤ x := by
    rw [← hm_def]
    have h0 : 0 ≤ x / Real.pi := div_nonneg (by linarith [Real.pi_pos, hx]) Real.pi_pos.le
    have := Nat.floor_le h0
    exact (le_div_iff₀ Real.pi_pos).mp this
  have hmx2 : x ≤ ((m + 1 : ℕ) : ℝ) * Real.pi := by
    rw [← hm_def]
    have := Nat.lt_floor_add_one (x / Real.pi)
    push_cast
    exact ((div_lt_iff₀ Real.pi_pos).mp this).le
  have ⟨hlo1, hhi1⟩ := hSi_nodes m hm1
  have ⟨hlo2, hhi2⟩ := hSi_nodes (m + 1) (by omega)
  -- On [m*π, (m+1)*π], sinc has constant sign (-1)^m, so Si is monotone between its endpoints
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k] at hm1 hmx1 hmx2 hlo1 hhi1 hlo2 hhi2
    have hnonneg : ∀ t ∈ Set.Icc ((2 * k : ℝ) * Real.pi) (((2 * k + 1 : ℕ) : ℝ) * Real.pi),
        0 ≤ Real.sinc t := fun t ht => by
      have ht_pos : 0 < t := by
        have : (1 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hm1
        nlinarith [Real.pi_pos, ht.1]
      rw [Real.sinc_of_ne_zero ht_pos.ne']
      refine div_nonneg ?_ ht_pos.le
      have hu : t - (2 * k : ℝ) * Real.pi ∈ Set.Icc 0 Real.pi := by
        push_cast at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsin : Real.sin t = Real.sin (t - (2 * k : ℝ) * Real.pi) := by
        have h := Real.sin_add_nat_mul_pi (t - (2 * k : ℝ) * Real.pi) (2 * k)
        have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
        rw [heven, one_mul] at h
        have heq : t - (2 * k : ℝ) * Real.pi + (2 * k : ℕ) * Real.pi = t := by push_cast; ring
        rw [heq] at h
        exact h
      rw [hsin]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2
    have hmx1' : (2 * k : ℝ) * Real.pi ≤ x := by push_cast at hmx1; exact hmx1
    have hmx2' : x ≤ ((2 * k + 1 : ℕ) : ℝ) * Real.pi := hmx2
    have hinc1 : Si ((2 * k : ℝ) * Real.pi) ≤ Si x := by
      dsimp only [Si]
      have hsplit : (∫ t in (0 : ℝ)..x, Real.sinc t) =
          (∫ t in (0 : ℝ)..((2 * k : ℝ) * Real.pi), Real.sinc t) +
          (∫ t in ((2 * k : ℝ) * Real.pi)..x, Real.sinc t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable _ _)
          (Real.continuous_sinc.intervalIntegrable _ _)).symm
      have hpos_int : 0 ≤ ∫ t in ((2 * k : ℝ) * Real.pi)..x, Real.sinc t :=
        intervalIntegral.integral_nonneg hmx1' fun t ht =>
          hnonneg t ⟨ht.1, ht.2.trans hmx2'⟩
      linarith
    have hinc2 : Si x ≤ Si (((2 * k + 1 : ℕ) : ℝ) * Real.pi) := by
      dsimp only [Si]
      have hsplit : (∫ t in (0 : ℝ)..(((2 * k + 1 : ℕ) : ℝ) * Real.pi), Real.sinc t) =
          (∫ t in (0 : ℝ)..x, Real.sinc t) + (∫ t in x..(((2 * k + 1 : ℕ) : ℝ) * Real.pi), Real.sinc t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable _ _)
          (Real.continuous_sinc.intervalIntegrable _ _)).symm
      have hpos_int : 0 ≤ ∫ t in x..(((2 * k + 1 : ℕ) : ℝ) * Real.pi), Real.sinc t :=
        intervalIntegral.integral_nonneg hmx2' fun t ht =>
          hnonneg t ⟨hmx1'.trans ht.1, ht.2⟩
      linarith
    have hlo1' : Si (2 * Real.pi) ≤ Si ((2 * k : ℝ) * Real.pi) := by push_cast at hlo1; exact hlo1
    exact ⟨hlo1'.trans hinc1, (hinc2.trans hhi2).trans hSi_pi_le⟩
  · have hnonpos : ∀ t ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) * Real.pi) (((2 * k + 2 : ℕ) : ℝ) * Real.pi),
        Real.sinc t ≤ 0 := fun t ht => by
      have ht_pos : 0 < t := by
        have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
        nlinarith [Real.pi_pos, ht.1]
      rw [Real.sinc_of_ne_zero ht_pos.ne']
      refine div_nonpos_of_nonpos_of_nonneg ?_ ht_pos.le
      have hu : t - ((2 * k + 1 : ℕ) : ℝ) * Real.pi ∈ Set.Icc 0 Real.pi := by
        have ht1 := ht.1; have ht2 := ht.2
        push_cast at ht1 ht2 ⊢
        exact ⟨by linarith, by linarith⟩
      have hsin : Real.sin t = -Real.sin (t - ((2 * k + 1 : ℕ) : ℝ) * Real.pi) := by
        have h := Real.sin_add_nat_mul_pi (t - ((2 * k + 1 : ℕ) : ℝ) * Real.pi) (2 * k + 1)
        have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hodd, neg_one_mul] at h
        have heq : t - ((2 * k + 1 : ℕ) : ℝ) * Real.pi + (2 * k + 1 : ℕ) * Real.pi = t := by ring
        rw [heq] at h
        exact h
      rw [hsin]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2]
    have hdec1 : Si x ≤ Si (((2 * k + 1 : ℕ) : ℝ) * Real.pi) := by
      dsimp only [Si]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable _ _)
        (Real.continuous_sinc.intervalIntegrable _ _)]
      have hneg_int : (∫ t in (((2 * k + 1 : ℕ) : ℝ) * Real.pi)..x, Real.sinc t) ≤ 0 := by
        have h1 := intervalIntegral.integral_mono_on hmx1
          (Real.continuous_sinc.intervalIntegrable (μ := volume) _ _)
          (continuous_const.intervalIntegrable (μ := volume) _ _)
          (fun t ht => hnonpos t ⟨ht.1, ht.2.trans hmx2⟩)
        simpa using h1
      linarith
    have hdec2 : Si (((2 * k + 2 : ℕ) : ℝ) * Real.pi) ≤ Si x := by
      dsimp only [Si]
      have hsplit : (∫ t in (0 : ℝ)..(((2 * k + 2 : ℕ) : ℝ) * Real.pi), Real.sinc t) =
          (∫ t in (0 : ℝ)..x, Real.sinc t) + (∫ t in x..(((2 * k + 2 : ℕ) : ℝ) * Real.pi), Real.sinc t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable _ _)
          (Real.continuous_sinc.intervalIntegrable _ _)).symm
      have hneg_int : (∫ t in x..(((2 * k + 2 : ℕ) : ℝ) * Real.pi), Real.sinc t) ≤ 0 := by
        have hmx2' : x ≤ ((2 * k + 2 : ℕ) : ℝ) * Real.pi := by
          have : (2 * k + 1 + 1 : ℕ) = 2 * k + 2 := by omega
          rwa [this] at hmx2
        have h1 := intervalIntegral.integral_mono_on hmx2'
          (Real.continuous_sinc.intervalIntegrable (μ := volume) _ _)
          (continuous_const.intervalIntegrable (μ := volume) _ _)
          (fun t ht => hnonpos t ⟨hmx1.trans ht.1, ht.2⟩)
        simpa using h1
      linarith
    exact ⟨hlo2.trans hdec2, (hdec1.trans hhi1).trans hSi_pi_le⟩

private lemma F_pos {x : ℝ} (hx : 0 < x) : 0 < F x := by
  by_cases hle : x ≤ Real.pi
  · exact F_pos_on_Ioc_pi hx hle
  · push Not at hle
    have ⟨hlo, _⟩ := Si_bounds_ge_pi hle.le
    have h1 := Si_two_pi_gt_one
    have hsin := Real.sin_le_one x
    dsimp only [F]
    linarith

private lemma F_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [F_zero]
  · exact (F_pos hlt).le

private lemma F_le {x : ℝ} (hx : 0 ≤ x) : F x ≤ Real.pi + 1 := by
  by_cases hle : x ≤ Real.pi
  · have hSi : Si x ≤ Real.pi := by
      dsimp only [Si]
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x, Real.sinc t ≤ 1 := fun t _ => by
        by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [Real.sinc_of_ne_zero ht0]
          have habs : |Real.sin t / t| ≤ 1 := by
            rw [abs_div, div_le_one (abs_pos.mpr ht0)]; exact Real.abs_sin_le_abs
          exact (le_abs_self _).trans habs
      have := intervalIntegral.integral_mono_on hx
        (Real.continuous_sinc.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this
      linarith
    have hsin := Real.neg_one_le_sin x
    dsimp only [F]
    linarith
  · push Not at hle
    have ⟨_, hhi⟩ := Si_bounds_ge_pi hle.le
    have hsin := Real.neg_one_le_sin x
    dsimp only [F]
    linarith

private lemma tau_sin_integral (u : ℝ) :
    (∫ τ in (-1 : ℝ)..1, τ * Real.sin (u * τ)) =
      if u = 0 then 0 else 2 * (Real.sin u - u * Real.cos u) / u ^ 2 := by
  split_ifs with hu
  · subst hu; simp
  · let Φ : ℝ → ℝ := fun τ => (Real.sin (u * τ) - u * τ * Real.cos (u * τ)) / u ^ 2
    have hderiv : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt Φ (τ * Real.sin (u * τ)) τ := fun τ _ => by
      have h1 : HasDerivAt (fun x : ℝ => Real.sin (u * x)) (Real.cos (u * τ) * (u * 1)) τ :=
        (Real.hasDerivAt_sin (u * τ)).comp τ ((hasDerivAt_id τ).const_mul u)
      have h2 : HasDerivAt (fun x : ℝ => Real.cos (u * x)) (-Real.sin (u * τ) * (u * 1)) τ :=
        (Real.hasDerivAt_cos (u * τ)).comp τ ((hasDerivAt_id τ).const_mul u)
      have h3 : HasDerivAt (fun x : ℝ => u * x) (u * 1) τ := (hasDerivAt_id τ).const_mul u
      have h4 := (h1.sub (h3.mul h2)).div_const (u ^ 2)
      exact h4.congr_deriv (by field_simp [hu]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun τ : ℝ => τ * Real.sin (u * τ))).intervalIntegrable _ _)]
    dsimp only [Φ]
    rw [mul_one, mul_neg, mul_one, Real.sin_neg, Real.cos_neg]
    ring

end Mo142697Proof

open Mo142697Proof in
theorem OMA.solution : type_of% @OMA.S_mo_142697.main := by
  intro r β α hr hβ hα0 hα1
  let p : ℝ := 2 / (1 - α)
  have hp_pos : 0 < p := div_pos (by norm_num) (by linarith)
  let w : ℝ → ℝ := fun k => (1 + β * k ^ α) ^ (-p)
  let wp : ℝ → ℝ := fun k => p * α * β * k ^ (α - 1) * (1 + β * k ^ α) ^ (-p - 1)
  have hw_pos : ∀ k : ℝ, 0 ≤ k → 0 < 1 + β * k ^ α := fun k hk => by
    have : 0 ≤ k ^ α := Real.rpow_nonneg hk α
    linarith [mul_nonneg hβ.le this]
  have hw_eq : ∀ k : ℝ, 0 ≤ k → w k = 1 / (1 + β * k ^ α) ^ p := fun k hk => by
    dsimp only [w]
    rw [Real.rpow_neg (hw_pos k hk).le, one_div]
  have hw_cont : ContinuousOn w (Set.Ici 0) := by
    refine ContinuousOn.rpow_const ?_ fun k hk => Or.inl (hw_pos k hk).ne'
    exact continuousOn_const.add (continuousOn_const.mul (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hα0.le))
  have hw_deriv : ∀ k : ℝ, 0 < k → HasDerivAt w (-wp k) k := fun k hk => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ α) (α * k ^ (α - 1)) k := Real.hasDerivAt_rpow_const (Or.inl hk.ne')
    have h2 : HasDerivAt (fun x : ℝ => 1 + β * x ^ α) (β * (α * k ^ (α - 1))) k :=
      ((hasDerivAt_const k (1 : ℝ)).add (h1.const_mul β)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => (1 + β * x ^ α) ^ (-p))
        ((-p) * (1 + β * k ^ α) ^ (-p - 1) * (β * (α * k ^ (α - 1)))) k :=
      (h2.rpow_const (p := -p) (Or.inl (hw_pos k hk.le).ne')).congr_deriv (by ring)
    exact h3.congr_deriv (by dsimp only [wp]; ring)
  have hwp_pos : ∀ k : ℝ, 0 < k → 0 < wp k := fun k hk => by
    dsimp only [wp]
    have h1 : 0 < k ^ (α - 1) := Real.rpow_pos_of_pos hk _
    have h2 : 0 < (1 + β * k ^ α) ^ (-p - 1) := Real.rpow_pos_of_pos (hw_pos k hk.le) _
    positivity
  have hwp_cont : ContinuousOn wp (Set.Ioi 0) := by
    refine (((continuousOn_const.mul (continuous_id.continuousOn.rpow_const fun k hk => Or.inl (ne_of_gt hk)))).mul ?_)
    refine ContinuousOn.rpow_const ?_ fun k hk => Or.inl (hw_pos k (le_of_lt hk)).ne'
    exact continuousOn_const.add (continuousOn_const.mul
      (continuous_id.continuousOn.rpow_const fun k hk => Or.inl (ne_of_gt hk)))
  have hw_tendsto_zero : Tendsto w atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ => k ^ α) atTop atTop := tendsto_rpow_atTop hα0
    have h2 : Tendsto (fun k : ℝ => (1 : ℝ) + β * k ^ α) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) (Filter.Tendsto.const_mul_atTop hβ h1)
    have h3 : Tendsto (fun k : ℝ => (1 + β * k ^ α) ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp_pos).comp h2
    have h4 : Tendsto (fun k : ℝ => 1 / (1 + β * k ^ α) ^ p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h3
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    exact (hw_eq k hk).symm
  -- Integrability of wp on (0, ∞) via monotone convergence on Ioc (1/(n+1)) (n+1)
  have hwp_int_Ioi : IntegrableOn wp (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable wp (volume.restrict (Set.Ioi 0)) :=
      hwp_cont.aestronglyMeasurable measurableSet_Ioi
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun k hk => (hwp_pos k hk).le)]
    let E : ℕ → Set ℝ := fun n => Set.Ioc (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
    have hmono : Monotone E := fun m n hmn k hk => by
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le hpos hle) hk.1, hk.2.trans hle⟩
    have hunion : (⋃ n, E n) = Set.Ioi (0 : ℝ) := by
      ext k
      simp only [Set.mem_iUnion, E, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨n, h1, _⟩; exact lt_trans (by positivity) h1
      · intro hk
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hk
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt k
        let n := max n₁ n₂
        refine ⟨n, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)) hn₁, ?_⟩
        have : (n₂ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right n₁ n₂) (Nat.le_succ n)
        linarith
    have hsup_eq : (∫⁻ k in ⋃ n, E n, ENNReal.ofReal (wp k)) = ⨆ n, ∫⁻ k in E n, ENNReal.ofReal (wp k) := by
      have hind_eq : Set.indicator (⋃ n, E n) (fun k => ENNReal.ofReal (wp k)) =
          fun k => ⨆ n, Set.indicator (E n) (fun k => ENNReal.ofReal (wp k)) k := by
        ext k
        by_cases hk : k ∈ ⋃ n, E n
        · rw [Set.indicator_of_mem hk]
          obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hk
          apply le_antisymm
          · exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
          · refine iSup_le fun n => ?_
            by_cases hn : k ∈ E n
            · rw [Set.indicator_of_mem hn]
            · rw [Set.indicator_of_notMem hn]; exact bot_le
        · rw [Set.indicator_of_notMem hk]
          exact le_antisymm bot_le (iSup_le fun n => by
            rw [Set.indicator_of_notMem (fun hn => hk (Set.mem_iUnion.mpr ⟨n, hn⟩))])
      have hmono_f : Monotone (fun n k => Set.indicator (E n) (fun k => ENNReal.ofReal (wp k)) k) :=
        fun m n hmn k => Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => bot_le) k
      have hmeas_f : ∀ n, Measurable (fun k => Set.indicator (E n) (fun k => ENNReal.ofReal (wp k)) k) := fun n => by
        refine Measurable.indicator ?_ measurableSet_Ioc
        exact ENNReal.measurable_ofReal.comp
          (by dsimp only [wp]; fun_prop)
      rw [← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc),
        hind_eq, lintegral_iSup hmeas_f hmono_f]
      congr 1; ext n
      rw [lintegral_indicator measurableSet_Ioc]
    rw [← hunion, hsup_eq]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := 1))
    have ha_pos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    have hab : 1 / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hcont_n : ContinuousOn wp (Set.uIcc (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hab]
      exact hwp_cont.mono fun k hk => lt_of_lt_of_le ha_pos hk.1
    have hftc : (∫ k in (1 / ((n + 1 : ℕ) : ℝ))..((n + 1 : ℕ) : ℝ), wp k) =
        w (1 / ((n + 1 : ℕ) : ℝ)) - w ((n + 1 : ℕ) : ℝ) := by
      have hd : ∀ k ∈ Set.uIcc (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ),
          HasDerivAt (fun x => -w x) (wp k) k := fun k hk => by
        rw [Set.uIcc_of_le hab] at hk
        exact ((hw_deriv k (lt_of_lt_of_le ha_pos hk.1)).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_n.intervalIntegrable]
      ring
    have hle1 : w (1 / ((n + 1 : ℕ) : ℝ)) - w ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      have h1 : w (1 / ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [hw_eq _ ha_pos.le, div_le_one (Real.rpow_pos_of_pos (hw_pos _ ha_pos.le) p)]
        exact Real.one_le_rpow (by linarith [mul_nonneg hβ.le (Real.rpow_nonneg ha_pos.le α)]) hp_pos.le
      have h2 : 0 ≤ w ((n + 1 : ℕ) : ℝ) := by
        rw [hw_eq _ (by positivity)]; exact div_nonneg zero_le_one (Real.rpow_pos_of_pos (hw_pos _ (by positivity)) p).le
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (by
        change IntegrableOn wp (Set.Ioc _ _) volume
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]; exact hcont_n.intervalIntegrable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun k hk => (hwp_pos k (lt_trans ha_pos hk.1)).le)]
    rw [← intervalIntegral.integral_of_le hab, hftc]
    exact ENNReal.ofReal_le_ofReal hle1
  -- Hence F(k*r) * wp(k) is integrable on (0, ∞)
  have hFwp_int : IntegrableOn (fun k => F (k * r) * wp k) (Set.Ioi 0) := by
    have hcont_F : Continuous (fun k : ℝ => F (k * r)) :=
      (continuous_iff_continuousAt.mpr fun x => (F_hasDerivAt x).continuousAt).comp
        (continuous_id.mul continuous_const)
    refine (hwp_int_Ioi.const_mul (Real.pi + 1)).mono'
      ((hcont_F.continuousOn.mul hwp_cont).aestronglyMeasurable measurableSet_Ioi) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F_nonneg (mul_pos hk hr).le),
        abs_of_pos (hwp_pos k hk)]
      exact mul_le_mul_of_nonneg_right (F_le (mul_pos hk hr).le) (hwp_pos k hk).le
  -- Define L = (2 / r^2) * ∫ k in Ioi 0, F(k*r) * wp k
  let L : ℝ := (2 / r ^ 2) * ∫ k in Set.Ioi (0 : ℝ), F (k * r) * wp k
  refine ⟨L, ?_, ?_⟩
  · -- L > 0
    have hcont_F : Continuous (fun k : ℝ => F (k * r)) :=
      (continuous_iff_continuousAt.mpr fun x => (F_hasDerivAt x).continuousAt).comp
        (continuous_id.mul continuous_const)
    have hcont_prod : ContinuousOn (fun k : ℝ => F (k * r) * wp k) (Set.Icc 1 2) :=
      hcont_F.continuousOn.mul (hwp_cont.mono fun k hk => lt_of_lt_of_le zero_lt_one hk.1)
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont_prod
    have hk₀_pos : 0 < F (k₀ * r) * wp k₀ :=
      mul_pos (F_pos (mul_pos (lt_of_lt_of_le zero_lt_one hk₀_mem.1) hr))
        (hwp_pos k₀ (lt_of_lt_of_le zero_lt_one hk₀_mem.1))
    have hsub : (∫ k in Set.Ioc (1 : ℝ) 2, F (k * r) * wp k) ≤
        ∫ k in Set.Ioi (0 : ℝ), F (k * r) * wp k :=
      setIntegral_mono_set hFwp_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun k hk =>
          mul_nonneg (F_nonneg (mul_pos hk hr).le) (hwp_pos k hk).le)
        (Filter.Eventually.of_forall fun k hk => lt_trans zero_lt_one hk.1)
    have hmin_int : F (k₀ * r) * wp k₀ ≤ ∫ k in Set.Ioc (1 : ℝ) 2, F (k * r) * wp k := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hFwp_int.mono_set fun k hk => lt_trans zero_lt_one hk.1) measurableSet_Ioc
        (fun k hk => hk₀_min ⟨hk.1.le, hk.2⟩)
      simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1)] at h1
      linarith
    have hint_pos : 0 < ∫ k in Set.Ioi (0 : ℝ), F (k * r) * wp k := by linarith
    exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos hr)) hint_pos
  · -- Tendsto I(R) → L
    have hI_eq : ∀ R : ℝ, 0 < R →
        (∫ τ in (-1 : ℝ)..1, τ *
          ∫ k in (0 : ℝ)..R, k * Real.sin (k * r * τ) / (1 + β * k ^ α) ^ (2 / (1 - α))) =
        (2 / r ^ 2) * (F (R * r) * w R + ∫ k in (0 : ℝ)..R, F (k * r) * wp k) := fun R hR => by
      -- Step 1: Fubini swap on [-1, 1] × [0, R]
      have hswap : (∫ τ in (-1 : ℝ)..1, τ *
          ∫ k in (0 : ℝ)..R, k * Real.sin (k * r * τ) / (1 + β * k ^ α) ^ (2 / (1 - α))) =
          ∫ k in (0 : ℝ)..R, (∫ τ in (-1 : ℝ)..1, τ * Real.sin (k * r * τ)) * k * w k := by
        have hrew : ∀ τ : ℝ, τ * (∫ k in (0 : ℝ)..R, k * Real.sin (k * r * τ) / (1 + β * k ^ α) ^ (2 / (1 - α))) =
            ∫ k in (0 : ℝ)..R, τ * Real.sin (k * r * τ) * k * w k := fun τ => by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun k hk => ?_
          rw [Set.uIcc_of_le hR.le] at hk
          change τ * (k * Real.sin (k * r * τ) / (1 + β * k ^ α) ^ p) = _
          rw [hw_eq k hk.1]
          ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        simp_rw [intervalIntegral.integral_of_le hR.le]
        have hint_prod : Integrable (fun q : ℝ × ℝ => q.1 * Real.sin (q.2 * r * q.1) * q.2 * w q.2)
            ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) R))) := by
          have hcont_rect : ContinuousOn (fun q : ℝ × ℝ => q.1 * Real.sin (q.2 * r * q.1) * q.2 * w q.2)
              (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) R) := by
            refine (((continuous_fst.mul (Real.continuous_sin.comp
              ((continuous_snd.mul continuous_const).mul continuous_fst))).mul continuous_snd).continuousOn).mul ?_
            exact hw_cont.comp continuous_snd.continuousOn fun q hq => hq.2.1
          have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) R) :=
            isCompact_Icc.prod isCompact_Icc
          have hint_cc := hcont_rect.integrableOn_compact (μ := volume.prod volume) hcomp
          rw [Measure.prod_restrict]
          exact hint_cc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        rw [integral_integral_swap hint_prod]
        refine setIntegral_congr_fun measurableSet_Ioc fun k _ => ?_
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have : (fun τ : ℝ => τ * Real.sin (k * r * τ) * k * w k) =
            fun τ => (τ * Real.sin (k * r * τ)) * (k * w k) := by ext τ; ring
        rw [this, intervalIntegral.integral_mul_const, mul_assoc]
      rw [hswap]
      -- Step 2: Evaluate inner τ-integral
      have hinner : (∫ k in (0 : ℝ)..R, (∫ τ in (-1 : ℝ)..1, τ * Real.sin (k * r * τ)) * k * w k) =
          (2 / r ^ 2) * ∫ k in (0 : ℝ)..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun k hk => ?_
        rw [tau_sin_integral (k * r)]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hkr : k * r ≠ 0 := mul_ne_zero hk0 hr.ne'
          rw [if_neg hkr, Real.sinc_of_ne_zero hkr]
          field_simp [hk0, hr.ne']
      rw [hinner]
      congr 1
      -- Step 3: Integration by parts on [ε, R] and let ε → 0⁺
      have hibp : ∀ ε : ℝ, 0 < ε → ε ≤ R →
          (∫ k in ε..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) =
          F (R * r) * w R - F (ε * r) * w ε + ∫ k in ε..R, F (k * r) * wp k := fun ε hε hεR => by
        have hd : ∀ k ∈ Set.uIcc ε R,
            HasDerivAt (fun x => F (x * r) * w x)
              (r * (Real.sinc (k * r) - Real.cos (k * r)) * w k - F (k * r) * wp k) k := fun k hk => by
          rw [Set.uIcc_of_le hεR] at hk
          have hk_pos : 0 < k := lt_of_lt_of_le hε hk.1
          have hmul : HasDerivAt (fun x : ℝ => x * r) (1 * r) k := (hasDerivAt_id k).mul_const r
          have hF : HasDerivAt (fun x => F (x * r)) ((Real.sinc (k * r) - Real.cos (k * r)) * r) k := by
            have h := (F_hasDerivAt (k * r)).comp k hmul
            exact h.congr_deriv (by ring)
          have hprod := hF.mul (hw_deriv k hk_pos)
          exact hprod.congr_deriv (by ring)
        have hcont1 : ContinuousOn (fun k => r * (Real.sinc (k * r) - Real.cos (k * r)) * w k)
            (Set.uIcc ε R) := by
          rw [Set.uIcc_of_le hεR]
          exact ((continuous_const.mul ((Real.continuous_sinc.comp (continuous_id.mul continuous_const)).sub
            (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).continuousOn).mul
            (hw_cont.mono fun k hk => (lt_of_lt_of_le hε hk.1).le)
        have hcont2 : ContinuousOn (fun k => F (k * r) * wp k) (Set.uIcc ε R) := by
          rw [Set.uIcc_of_le hεR]
          exact ((continuous_iff_continuousAt.mpr fun x => (F_hasDerivAt x).continuousAt).comp
            (continuous_id.mul continuous_const)).continuousOn.mul
            (hwp_cont.mono fun k hk => lt_of_lt_of_le hε hk.1)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hcont1.sub hcont2).intervalIntegrable
        rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
        linarith
      -- Take limit as ε → 0⁺ along 𝓝[>] 0
      have hLHS_lim : Tendsto (fun ε : ℝ => ∫ k in ε..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k)
          (𝓝[>] 0) (𝓝 (∫ k in (0 : ℝ)..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k)) := by
        have hcont_all : ContinuousOn (fun k => r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) (Set.Icc 0 R) :=
          ((continuous_const.mul ((Real.continuous_sinc.comp (continuous_id.mul continuous_const)).sub
            (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).continuousOn).mul
            (hw_cont.mono fun k hk => hk.1)
        have hint_0R : IntervalIntegrable (fun k => r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) volume 0 R := by
          rw [← Set.uIcc_of_le hR.le] at hcont_all
          exact hcont_all.intervalIntegrable
        have h1 := intervalIntegral.continuousOn_primitive_interval' hint_0R (Set.left_mem_uIcc)
        have h2 : ContinuousWithinAt (fun ε => ∫ k in ε..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k)
            (Set.Icc 0 R) 0 := by
          have heq : ∀ ε ∈ Set.Icc (0 : ℝ) R,
              (∫ k in ε..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) =
              (∫ k in (0 : ℝ)..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) -
              (∫ k in (0 : ℝ)..ε, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) := fun ε hε => by
            have := intervalIntegral.integral_add_adjacent_intervals
              (hint_0R.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hR.le]; exact hε)))
              (hint_0R.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hR.le]; exact hε) Set.right_mem_uIcc))
            linarith
          have hsub_cont : ContinuousWithinAt
              (fun ε => (∫ k in (0 : ℝ)..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) -
                (∫ k in (0 : ℝ)..ε, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k))
              (Set.Icc 0 R) 0 := by
            refine continuousWithinAt_const.sub ?_
            have h0 : (0 : ℝ) ∈ Set.uIcc 0 R := Set.left_mem_uIcc
            rw [Set.uIcc_of_le hR.le] at h1
            exact h1 0 ⟨le_rfl, hR.le⟩
          exact hsub_cont.congr heq (heq 0 ⟨le_rfl, hR.le⟩)
        exact h2.tendsto.mono_left (nhdsWithin_mono 0 (by intro x hx; exact hx) |>.trans (by
          rw [nhdsWithin_le_iff]; filter_upwards [Ioo_mem_nhdsGT hR] with x hx; exact ⟨hx.1.le, hx.2.le⟩))
      have hRHS_lim : Tendsto (fun ε : ℝ => F (R * r) * w R - F (ε * r) * w ε + ∫ k in ε..R, F (k * r) * wp k)
          (𝓝[>] 0) (𝓝 (F (R * r) * w R + ∫ k in (0 : ℝ)..R, F (k * r) * wp k)) := by
        have hF0 : Tendsto (fun ε : ℝ => F (ε * r)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun ε : ℝ => F (ε * r)) :=
            (continuous_iff_continuousAt.mpr fun x => (F_hasDerivAt x).continuousAt).comp
              (continuous_id.mul continuous_const)
          simpa [F_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hw0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) :=
          (hw_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        have hprod0 : Tendsto (fun ε : ℝ => F (ε * r) * w ε) (𝓝[>] 0) (𝓝 0) := by
          simpa using hF0.mul hw0
        have hint_lim : Tendsto (fun ε : ℝ => ∫ k in ε..R, F (k * r) * wp k)
            (𝓝[>] 0) (𝓝 (∫ k in (0 : ℝ)..R, F (k * r) * wp k)) := by
          have hint_0R : IntervalIntegrable (fun k => F (k * r) * wp k) volume 0 R := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
            exact hFwp_int.mono_set fun k hk => hk.1
          have h1 := intervalIntegral.continuousOn_primitive_interval' hint_0R Set.left_mem_uIcc
          rw [Set.uIcc_of_le hR.le] at h1
          have heq : ∀ ε ∈ Set.Icc (0 : ℝ) R,
              (∫ k in ε..R, F (k * r) * wp k) =
              (∫ k in (0 : ℝ)..R, F (k * r) * wp k) - (∫ k in (0 : ℝ)..ε, F (k * r) * wp k) := fun ε hε => by
            have := intervalIntegral.integral_add_adjacent_intervals
              (hint_0R.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hR.le]; exact hε)))
              (hint_0R.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hR.le]; exact hε) Set.right_mem_uIcc))
            linarith
          have h2 : ContinuousWithinAt (fun ε => ∫ k in ε..R, F (k * r) * wp k) (Set.Icc 0 R) 0 :=
            (continuousWithinAt_const.sub (h1 0 ⟨le_rfl, hR.le⟩)).congr heq (heq 0 ⟨le_rfl, hR.le⟩)
          exact h2.tendsto.mono_left (by
            rw [nhdsWithin_le_iff]; filter_upwards [Ioo_mem_nhdsGT hR] with x hx; exact ⟨hx.1.le, hx.2.le⟩)
        simpa using (tendsto_const_nhds.sub hprod0).add hint_lim
      have hev : (fun ε : ℝ => ∫ k in ε..R, r * (Real.sinc (k * r) - Real.cos (k * r)) * w k) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ => F (R * r) * w R - F (ε * r) * w ε + ∫ k in ε..R, F (k * r) * wp k) := by
        filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        exact hibp ε hε.1 hε.2.le
      exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hev.symm)
    -- Now take R → ∞
    have hFw_zero : Tendsto (fun R : ℝ => F (R * r) * w R) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ R : ℝ in atTop, ‖F (R * r) * w R‖ ≤ (Real.pi + 1) * w R := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F_nonneg (mul_nonneg hR hr.le)),
          abs_of_nonneg (by rw [hw_eq R hR]; exact div_nonneg zero_le_one (Real.rpow_pos_of_pos (hw_pos R hR) p).le)]
        exact mul_le_mul_of_nonneg_right (F_le (mul_nonneg hR hr.le))
          (by rw [hw_eq R hR]; exact div_nonneg zero_le_one (Real.rpow_pos_of_pos (hw_pos R hR) p).le)
      have h0 : Tendsto (fun R : ℝ => (Real.pi + 1) * w R) atTop (𝓝 0) := by
        simpa using hw_tendsto_zero.const_mul (Real.pi + 1)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound h0
    have hint_lim : Tendsto (fun R : ℝ => ∫ k in (0 : ℝ)..R, F (k * r) * wp k)
        atTop (𝓝 (∫ k in Set.Ioi (0 : ℝ), F (k * r) * wp k)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hFwp_int tendsto_id
    have hcomb : Tendsto (fun R : ℝ => (2 / r ^ 2) * (F (R * r) * w R + ∫ k in (0 : ℝ)..R, F (k * r) * wp k))
        atTop (𝓝 L) := by
      dsimp only [L]
      simpa using (hFw_zero.add hint_lim).const_mul (2 / r ^ 2)
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hI_eq R hR).symm
