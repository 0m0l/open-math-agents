import OMAStatements.S_mo_310267
import Mathlib

namespace OMA_H_S
open Real Filter Topology

lemma d2 (a L r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (fun r => Real.log (r / a) / L) (r⁻¹ * L⁻¹) r := by
  have h := (((hasDerivAt_id r).div_const a).log (div_pos hr ha).ne').div_const L
  refine h.congr_deriv ?_
  have := ha.ne'
  have := hr.ne'
  simp only [id]
  field_simp

lemma e2 (a R p : ℝ) (ha : 0 < a) (haR : a < R) (hp : 1 < p) (hp2 : p ≠ 2) :
    (∫ r in a..R, (deriv (fun r => Real.log (r / a) / Real.log (R / a)) r) ^ p * r) =
      (Real.log (R / a)) ^ (-p) * ((a ^ (2 - p) - R ^ (2 - p)) / (p - 2)) := by
  have hL : 0 < Real.log (R / a) := Real.log_pos ((one_lt_div ha).2 haR)
  have : (∫ r in a..R, (deriv (fun r => Real.log (r / a) / Real.log (R / a)) r) ^ p * r)
      = ∫ r in a..R, (Real.log (R / a)) ^ (-p) * r ^ (1 - p) := by
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [Set.uIcc_of_le haR.le] at hr
    have r0 : 0 < r := lt_of_lt_of_le ha hr.1
    rw [(d2 a _ r ha r0).deriv, mul_rpow (inv_nonneg.2 r0.le) (inv_nonneg.2 hL.le),
      inv_rpow r0.le, inv_rpow hL.le, ← rpow_neg r0.le, ← rpow_neg hL.le,
      show (1 : ℝ) - p = -p + 1 by ring, rpow_add r0, rpow_one]
    ring
  rw [this, intervalIntegral.integral_const_mul, integral_rpow]
  · congr 1
    rw [show (1 : ℝ) - p + 1 = 2 - p by ring]
    have h1 : (2 : ℝ) - p ≠ 0 := sub_ne_zero.2 (Ne.symm hp2)
    have h2 : p - 2 ≠ 0 := sub_ne_zero.2 hp2
    field_simp
    ring
  · right
    refine ⟨?_, ?_⟩
    · intro h; apply hp2; linarith
    · rw [Set.uIcc_of_le haR.le]
      exact fun h => absurd h.1 (not_le.2 ha)

lemma dd (d : ℕ) (a D r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => (a ^ (2 - (d : ℤ)) - r ^ (2 - (d : ℤ))) / D)
      (((d : ℝ) - 2) / D * r ^ (1 - (d : ℤ))) r := by
  have h := ((hasDerivAt_zpow (2 - (d : ℤ)) r (Or.inl hr.ne')).const_sub (a ^ (2 - (d : ℤ)))).div_const D
  refine h.congr_deriv ?_
  rw [show (2 : ℤ) - d - 1 = 1 - d by ring]
  push_cast
  ring

lemma Dpos (d : ℕ) (a R : ℝ) (hd : 3 ≤ d) (ha : 0 < a) (haR : a < R) :
    0 < a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)) := by
  have h : ∀ x : ℝ, x ^ (2 - (d : ℤ)) = (x ^ (d - 2))⁻¹ := by
    intro x
    rw [← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  rw [h, h, sub_pos]
  have : d - 2 ≠ 0 := by omega
  exact inv_strictAnti₀ (pow_pos ha _) (pow_lt_pow_left₀ haR ha.le this)

lemma ed (d : ℕ) (a R p : ℝ) (hd : 3 ≤ d) (ha : 0 < a) (haR : a < R) (hp : 2 ≤ p) :
    (∫ r in a..R, (deriv (fun r : ℝ => (a ^ (2 - (d : ℤ)) - r ^ (2 - (d : ℤ))) /
          (a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)))) r) ^ p * r ^ (d - 1)) =
      (((d : ℝ) - 2) / (a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)))) ^ p *
            ((a ^ ((d : ℝ) - p * ((d : ℝ) - 1)) - R ^ ((d : ℝ) - p * ((d : ℝ) - 1))) /
              (p * ((d : ℝ) - 1) - (d : ℝ))) := by
  have D0 := Dpos d a R hd ha haR
  set D := a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ)) with hD
  have d3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have c0 : 0 ≤ ((d : ℝ) - 2) / D := div_nonneg (by linarith) D0.le
  have he : p * ((d : ℝ) - 1) - (d : ℝ) > 0 := by nlinarith
  have : (∫ r in a..R, (deriv (fun r : ℝ => (a ^ (2 - (d : ℤ)) - r ^ (2 - (d : ℤ))) / D) r) ^ p * r ^ (d - 1))
      = ∫ r in a..R, (((d : ℝ) - 2) / D) ^ p * r ^ ((d : ℝ) - p * ((d : ℝ) - 1) - 1) := by
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [Set.uIcc_of_le haR.le] at hr
    have r0 : 0 < r := lt_of_lt_of_le ha hr.1
    rw [(dd d a D r r0).deriv, mul_rpow c0 (zpow_nonneg r0.le _), ← rpow_intCast, ← rpow_mul r0.le,
      ← rpow_natCast r (d - 1), mul_assoc, ← rpow_add r0]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  rw [this, intervalIntegral.integral_const_mul, integral_rpow]
  · congr 1
    rw [sub_add_cancel]
    have h1 : (d : ℝ) - p * ((d : ℝ) - 1) ≠ 0 := by intro h; linarith
    have h2 := he.ne'
    field_simp
    ring
  · right
    refine ⟨?_, ?_⟩
    · intro h; linarith
    · rw [Set.uIcc_of_le haR.le]
      exact fun h => absurd h.1 (not_le.2 ha)

lemma lim0 : Tendsto (fun e : ℝ => e ^ 2 * Real.log e) (𝓝[>] 0) (𝓝 0) := by
  have := tendsto_log_mul_rpow_nhdsGT_zero (r := 2) two_pos
  refine this.congr (fun x => ?_)
  rw [rpow_two, mul_comm]

lemma ev2 (C0 : ℝ) (h : 0 < C0) : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1 ∧ Real.exp (-C0 / e ^ 2) < e ∧
    Real.log (e / Real.exp (-C0 / e ^ 2)) = Real.log e + C0 / e ^ 2 ∧ 0 < e ^ 2 * Real.log e + C0 := by
  have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ^ 2 * Real.log e + C0 := by
    have := lim0.add_const C0
    rw [zero_add] at this
    exact this.eventually_const_lt h
  have h2 : ∀ᶠ e in 𝓝[>] (0:ℝ), e < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with e a b c
  have c' : 0 < e := c
  refine ⟨c', b, ?_, ?_, a⟩
  · rw [← Real.lt_log_iff_exp_lt c', div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [Real.log_div c'.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring

lemma ev3 (d : ℕ) (C0 : ℝ) (hd : 3 ≤ d) (h : 0 < C0) : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧
    C0 * e ^ ((d : ℝ) / ((d : ℝ) - 2)) < e ∧ 0 < C0 ^ (2 - (d : ℤ)) - e ^ 2 ∧
    (C0 * e ^ ((d : ℝ) / ((d : ℝ) - 2))) ^ (2 - (d : ℤ)) - e ^ (2 - (d : ℤ))
      = e ^ (-(d : ℝ)) * (C0 ^ (2 - (d : ℤ)) - e ^ 2) := by
  have d3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have d2 : (d : ℝ) - 2 ≠ 0 := by intro h; linarith
  have q : 0 < 2 / ((d : ℝ) - 2) := div_pos two_pos (by linarith)
  have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), C0 * e ^ (2 / ((d : ℝ) - 2)) < 1 := by
    have : Tendsto (fun e : ℝ => C0 * e ^ (2 / ((d : ℝ) - 2))) (𝓝 0) (𝓝 (C0 * 0 ^ (2 / ((d : ℝ) - 2)))) :=
      ((continuousAt_rpow_const 0 _ (Or.inr q.le)).tendsto).const_mul _
    rw [zero_rpow q.ne', mul_zero] at this
    exact nhdsWithin_le_nhds (this.eventually_lt_const one_pos)
  have h2 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < C0 ^ (2 - (d : ℤ)) - e ^ 2 := by
    have : Tendsto (fun e : ℝ => C0 ^ (2 - (d : ℤ)) - e ^ 2) (𝓝 0) (𝓝 (C0 ^ (2 - (d : ℤ)) - 0 ^ 2)) :=
      ((continuous_pow 2).tendsto (0:ℝ)).const_sub _
    rw [zero_pow two_ne_zero, sub_zero] at this
    exact nhdsWithin_le_nhds (this.eventually_const_lt (zpow_pos h _))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with e a b c
  have e0 : 0 < e := c
  refine ⟨e0, ?_, b, ?_⟩
  · have : (d : ℝ) / ((d : ℝ) - 2) = 2 / ((d : ℝ) - 2) + 1 := by field_simp; ring
    rw [this, rpow_add e0, rpow_one, ← mul_assoc]
    exact mul_lt_of_lt_one_left e0 a
  · have A : (e ^ ((d : ℝ) / ((d : ℝ) - 2))) ^ (2 - (d : ℤ)) = e ^ (-(d : ℝ)) := by
      rw [← rpow_intCast, ← rpow_mul e0.le]
      congr 1
      push_cast
      field_simp
      ring
    have B : e ^ (2 - (d : ℤ)) = e ^ (-(d : ℝ)) * e ^ 2 := by
      rw [rpow_neg e0.le, rpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ e0.ne']
      congr 1
      push_cast
      ring
    rw [mul_zpow, A, B]
    ring

end OMA_H_S

open Real Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_310267.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a R ha haR w
    have hL : 0 < Real.log (R / a) := Real.log_pos ((one_lt_div ha).2 haR)
    refine ⟨by simp [w, ha.ne'], div_self hL.ne', ?_, ?_⟩
    · intro r hr
      have h1 : deriv w =ᶠ[𝓝 r] fun x => x⁻¹ * (Real.log (R / a))⁻¹ := by
        filter_upwards [eventually_gt_nhds hr] with x hx
        exact (OMA_H_S.d2 a _ x ha hx).deriv
      rw [h1.deriv_eq, h1.self_of_nhds, ((hasDerivAt_inv hr.ne').mul_const _).deriv]
      have := hr.ne'
      field_simp
      ring
    · have : (∫ r in a..R, (deriv w r) ^ 2 * r) = ∫ r in a..R, (Real.log (R / a))⁻¹ ^ 2 * r⁻¹ := by
        refine intervalIntegral.integral_congr (fun r hr => ?_)
        rw [Set.uIcc_of_le haR.le] at hr
        have r0 : 0 < r := lt_of_lt_of_le ha hr.1
        rw [(OMA_H_S.d2 a _ r ha r0).deriv]
        have := r0.ne'
        field_simp
      rw [this, intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans haR)]
      have := hL.ne'
      field_simp
  · intro C0 hC
    have h : Tendsto (fun e : ℝ => 2 * Real.pi / (e ^ 2 * Real.log e + C0)) (𝓝[>] 0) (𝓝 (2 * Real.pi / C0)) := by
      have := OMA_H_S.lim0.add_const C0
      rw [zero_add] at this
      exact tendsto_const_nhds.div this hC.ne'
    refine h.congr' ?_
    filter_upwards [OMA_H_S.ev2 C0 hC] with e ⟨e0, _, _, hl, hpos⟩
    rw [hl, zpow_neg, zpow_two]
    have := e0.ne'
    have : Real.log e + C0 / e ^ 2 = (e ^ 2 * Real.log e + C0) / e ^ 2 := by field_simp
    rw [this]
    have := hpos.ne'
    field_simp
  · intro C0 p hC hp
    refine ⟨fun a R ha haR => OMA_H_S.e2 a R p ha haR (by linarith) (by linarith), ?_⟩
    have p2 : 0 < p - 2 := by linarith
    have ht : Tendsto (fun e : ℝ => (e ^ 2)⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun e : ℝ => e ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
        rw [zero_pow two_ne_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
        exact pow_pos he 2
    have g : Tendsto (fun t : ℝ => C0 ^ (-p) / (p - 2) * (Real.exp (C0 * (p - 2) * t) / t ^ (p - 1) + -(t ^ (-(p/2))))) atTop atTop := by
      refine Tendsto.const_mul_atTop (div_pos (rpow_pos_of_pos hC _) p2) ?_
      refine (tendsto_exp_mul_div_rpow_atTop (p - 1) _ (mul_pos hC p2)).atTop_add (C := -0) ?_
      exact (tendsto_rpow_neg_atTop (by linarith)).neg
    refine tendsto_atTop_mono' _ ?_ (g.comp ht)
    filter_upwards [OMA_H_S.ev2 C0 hC] with e ⟨e0, e1, hlt, hl, hpos⟩
    simp only [Function.comp]
    rw [OMA_H_S.e2 _ _ p (Real.exp_pos _) hlt (by linarith) (by linarith), hl]
    set t := (e ^ 2)⁻¹ with htd
    have t0 : 0 < t := by positivity
    have ee : e = t ^ (-(1/2) : ℝ) := by
      rw [htd, inv_rpow (by positivity), ← rpow_neg (by positivity), neg_neg, ← rpow_natCast e 2, ← rpow_mul e0.le]
      norm_num
    have z : e ^ (-2 : ℤ) = t := by
      rw [htd, zpow_neg]; rfl
    have A : Real.exp (-C0 / e ^ 2) ^ (2 - p) = Real.exp (C0 * (p - 2) * t) := by
      rw [← Real.exp_mul, htd]
      congr 1
      ring
    have B : e ^ (2 - p) = t ^ ((p - 2) / 2) := by
      conv_lhs => rw [ee]
      rw [← rpow_mul t0.le]
      congr 1
      ring
    have L0 : 0 < Real.log e + C0 / e ^ 2 := by
      have : Real.log e + C0 / e ^ 2 = (e ^ 2 * Real.log e + C0) / e ^ 2 := by
        have := e0.ne'
        field_simp
      rw [this]; exact div_pos hpos (by positivity)
    have L1 : Real.log e + C0 / e ^ 2 ≤ C0 * t := by
      have := Real.log_neg e0 e1
      rw [htd, ← div_eq_mul_inv]; linarith
    have L2 : (C0 * t) ^ (-p) ≤ (Real.log e + C0 / e ^ 2) ^ (-p) :=
      rpow_le_rpow_of_nonpos L0 L1 (by linarith)
    have N : 0 ≤ Real.exp (-C0 / e ^ 2) ^ (2 - p) - e ^ (2 - p) :=
      sub_nonneg.2 (rpow_le_rpow_of_nonpos (Real.exp_pos _) hlt.le (by linarith))
    rw [z]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 (div_nonneg N p2.le)) t0.le)
    rw [A, B, mul_rpow hC.le t0.le]
    have q1 : t / t ^ p = (t ^ (p - 1))⁻¹ := by
      rw [rpow_sub t0, rpow_one, inv_div]
    have q2 : t ^ (-(p/2)) = (t ^ (p - 1))⁻¹ * t ^ ((p - 2) / 2) := by
      rw [← rpow_neg t0.le, ← rpow_add t0]
      congr 1
      ring
    rw [q2, div_eq_mul_inv (Real.exp _), ← q1, rpow_neg t0.le]
    ring
  · intro d a R hd ha haR w
    have D0 := OMA_H_S.Dpos d a R hd ha haR
    have d3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨by simp [w], div_self D0.ne', ?_, ?_⟩
    · intro r hr
      have h1 : deriv w =ᶠ[𝓝 r] fun x => ((d : ℝ) - 2) / (a ^ (2 - (d : ℤ)) - R ^ (2 - (d : ℤ))) * x ^ (1 - (d : ℤ)) := by
        filter_upwards [eventually_gt_nhds hr] with x hx
        exact (OMA_H_S.dd d a _ x hx).deriv
      rw [h1.deriv_eq, h1.self_of_nhds, ((hasDerivAt_zpow (1 - (d : ℤ)) r (Or.inl hr.ne')).const_mul _).deriv]
      have k : r ^ (1 - (d : ℤ)) = r ^ (1 - (d : ℤ) - 1) * r := by
        rw [← zpow_add_one₀ hr.ne', sub_add_cancel]
      simp only [k]
      have := hr.ne'
      push_cast
      field_simp
      ring
    · have h := OMA_H_S.ed d a R 2 hd ha haR le_rfl
      simp only [rpow_two] at h
      refine h.trans ?_
      rw [show (d : ℝ) - 2 * ((d : ℝ) - 1) = ((2 - (d : ℤ) : ℤ) : ℝ) by push_cast; ring,
        rpow_intCast, rpow_intCast, show 2 * ((d : ℝ) - 1) - (d : ℝ) = (d : ℝ) - 2 by ring]
      have h1 := D0.ne'
      have h2 : (d : ℝ) - 2 ≠ 0 := by intro h; linarith
      field_simp
  · intro d C0 hd hC
    have d3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h : Tendsto (fun e : ℝ => ((d : ℝ) - 2) / (C0 ^ (2 - (d : ℤ)) - e ^ 2)) (𝓝[>] 0)
        (𝓝 (((d : ℝ) - 2) * C0 ^ (d - 2))) := by
      have : Tendsto (fun e : ℝ => C0 ^ (2 - (d : ℤ)) - e ^ 2) (𝓝 0) (𝓝 (C0 ^ (2 - (d : ℤ)) - 0 ^ 2)) :=
        ((continuous_pow 2).tendsto (0:ℝ)).const_sub _
      rw [zero_pow two_ne_zero, sub_zero] at this
      have := (tendsto_const_nhds (x := (d : ℝ) - 2)).div (this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) (zpow_pos hC _).ne'
      have q : ((d : ℝ) - 2) / C0 ^ (2 - (d : ℤ)) = ((d : ℝ) - 2) * C0 ^ (d - 2) := by
        rw [div_eq_mul_inv, ← zpow_neg, ← zpow_natCast C0 (d - 2)]
        congr 2
        omega
      rw [q] at this
      exact this
    refine h.congr' ?_
    filter_upwards [OMA_H_S.ev3 d C0 hd hC] with e ⟨e0, _, K0, hD⟩
    simp only
    rw [hD, rpow_neg e0.le, rpow_natCast, zpow_neg, zpow_natCast]
    have := e0.ne'
    have := K0.ne'
    field_simp
  · intro d C0 p hd hC hp
    refine ⟨fun a R ha haR => OMA_H_S.ed d a R p hd ha haR hp.le, ?_⟩
    have d3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have d2 : (d : ℝ) - 2 ≠ 0 := by intro h; linarith
    have he : 0 < p * ((d : ℝ) - 1) - (d : ℝ) := by nlinarith
    set E := (d : ℝ) - p * ((d : ℝ) - 1) with hE
    set q := (d : ℝ) * (p - 2) / ((d : ℝ) - 2) with hq
    have q0 : 0 < q := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have g1 : Tendsto (fun e : ℝ => (((d : ℝ) - 2) / (C0 ^ (2 - (d : ℤ)) - e ^ 2)) ^ p / (p * ((d : ℝ) - 1) - (d : ℝ)))
        (𝓝[>] 0) (𝓝 ((((d : ℝ) - 2) / C0 ^ (2 - (d : ℤ))) ^ p / (p * ((d : ℝ) - 1) - (d : ℝ)))) := by
      have : Tendsto (fun e : ℝ => C0 ^ (2 - (d : ℤ)) - e ^ 2) (𝓝 0) (𝓝 (C0 ^ (2 - (d : ℤ)) - 0 ^ 2)) :=
        ((continuous_pow 2).tendsto (0:ℝ)).const_sub _
      rw [zero_pow two_ne_zero, sub_zero] at this
      have := (tendsto_const_nhds (x := (d : ℝ) - 2)).div (this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) (zpow_pos hC _).ne'
      exact (this.rpow_const (Or.inr (by linarith))).div_const _
    have g2 : Tendsto (fun e : ℝ => C0 ^ E * e ^ (-q) + -(e ^ p)) (𝓝[>] 0) atTop := by
      have t1 : Tendsto (fun e : ℝ => C0 ^ E * e ^ (-q)) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (rpow_pos_of_pos hC _) (tendsto_rpow_neg_nhdsGT_zero (by linarith))
      have t2 : Tendsto (fun e : ℝ => e ^ p) (𝓝 0) (𝓝 (0 ^ p)) :=
        (continuousAt_rpow_const 0 _ (Or.inr (by linarith))).tendsto
      rw [zero_rpow (by linarith)] at t2
      exact t1.atTop_add (t2.mono_left nhdsWithin_le_nhds).neg
    have c0 : 0 < (((d : ℝ) - 2) / C0 ^ (2 - (d : ℤ))) ^ p / (p * ((d : ℝ) - 1) - (d : ℝ)) :=
      div_pos (rpow_pos_of_pos (div_pos (by linarith) (zpow_pos hC _)) _) he
    refine (g1.pos_mul_atTop c0 g2).congr' ?_
    filter_upwards [OMA_H_S.ev3 d C0 hd hC] with e ⟨e0, hlt, K0, hD⟩
    have a0 : 0 < C0 * e ^ ((d : ℝ) / ((d : ℝ) - 2)) := mul_pos hC (rpow_pos_of_pos e0 _)
    simp only
    rw [OMA_H_S.ed d _ e p hd a0 hlt hp.le, hD, ← hE]
    set K := C0 ^ (2 - (d : ℤ)) - e ^ 2
    have A : (((d : ℝ) - 2) / (e ^ (-(d : ℝ)) * K)) ^ p = (((d : ℝ) - 2) / K) ^ p * e ^ ((d : ℝ) * p) := by
      rw [rpow_mul e0.le, ← mul_rpow (div_nonneg (by linarith) K0.le) (rpow_nonneg e0.le _), rpow_neg e0.le]
      congr 1
      have := (rpow_pos_of_pos e0 (d : ℝ)).ne'
      have := K0.ne'
      field_simp
    have B : (C0 * e ^ ((d : ℝ) / ((d : ℝ) - 2))) ^ E = C0 ^ E * e ^ ((d : ℝ) / ((d : ℝ) - 2) * E) := by
      rw [mul_rpow hC.le (rpow_nonneg e0.le _), ← rpow_mul e0.le]
    have z : e ^ (-(d : ℤ)) = e ^ (-(d : ℝ)) := by
      rw [← rpow_intCast]; push_cast; rfl
    have P : e ^ (-q) = e ^ (-(d : ℝ)) * e ^ ((d : ℝ) * p) * e ^ ((d : ℝ) / ((d : ℝ) - 2) * E) := by
      rw [← rpow_add e0, ← rpow_add e0]
      congr 1
      rw [hq, hE]
      field_simp
      ring
    have Q : e ^ p = e ^ (-(d : ℝ)) * e ^ ((d : ℝ) * p) * e ^ E := by
      rw [← rpow_add e0, ← rpow_add e0]
      congr 1
      rw [hE]
      ring
    have E' : -E = p * ((d : ℝ) - 1) - (d : ℝ) := by rw [hE]; ring
    rw [A, B, z, P, Q]
    ring
