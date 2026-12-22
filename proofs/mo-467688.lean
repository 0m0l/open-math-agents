import OMAStatements.S_mo_467688
import Mathlib

namespace MO467688

open OMA.S_mo_467688 Set

variable {a d g c k : ℝ}

theorem W_pos (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + c * x := by nlinarith

theorem gain_nonneg (hc : 0 ≤ c) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gain c k x := by
  unfold gain
  have : (1 + c * x) ^ (-k) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
  linarith

theorem D_pos (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 < d + g * gain c k x := by
  have := gain_nonneg hc hk hx
  nlinarith

theorem hasDerivAt_gain (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (gain c k) (c * k * (1 + c * x) ^ (-k - 1)) x := by
  have h1 : HasDerivAt (fun y => 1 + c * y) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_add 1
  have h2 := (h1.rpow_const (p := -k) (Or.inl (W_pos hc hx).ne')).const_sub 1
  exact h2.congr_deriv (by ring)

theorem hasDerivAt_score (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k) {x : ℝ}
    (hx : 0 ≤ x) :
    HasDerivAt (score a d g c k) (-(OMA.S_mo_467688.residual a d g c k x) / (d + g * gain c k x) ^ 2) x := by
  have hG := hasDerivAt_gain (k := k) hc hx
  have hD := D_pos hd hg hc hk hx
  have h := ((hG.const_mul a).div ((hG.const_mul g).const_add d) hD.ne').sub (hasDerivAt_id' x)
  refine h.congr_deriv ?_
  unfold OMA.S_mo_467688.residual
  field_simp
  ring

theorem res_strict (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c) (hk : 0 < k)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    OMA.S_mo_467688.residual a d g c k x < OMA.S_mo_467688.residual a d g c k y := by
  have hy : 0 ≤ y := by linarith
  have hWx := W_pos hc.le hx
  have hWle : 1 + c * x < 1 + c * y := by nlinarith
  have g1 : (1 + c * y) ^ (-k) ≤ (1 + c * x) ^ (-k) :=
    Real.rpow_le_rpow_of_nonpos hWx hWle.le (by linarith)
  have hgain : gain c k x ≤ gain c k y := by unfold gain; linarith
  have hDx := D_pos hd hg hc.le hk hx
  have hDle : d + g * gain c k x ≤ d + g * gain c k y := by nlinarith
  have hsq : (d + g * gain c k x) ^ 2 ≤ (d + g * gain c k y) ^ 2 := by
    apply pow_le_pow_left₀ hDx.le hDle
  have g2 : (1 + c * y) ^ (-k - 1) < (1 + c * x) ^ (-k - 1) :=
    Real.rpow_lt_rpow_of_neg hWx hWle (by linarith)
  have hpos : 0 < a * d * c * k := by positivity
  unfold OMA.S_mo_467688.residual
  nlinarith [mul_lt_mul_of_pos_left g2 hpos]

theorem res_contAt (hc : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) : ContinuousAt (OMA.S_mo_467688.residual a d g c k) x := by
  have hW : ContinuousAt (fun y => 1 + c * y) x := by fun_prop
  have h1 : ContinuousAt (fun y => (1 + c * y) ^ (-k)) x := hW.rpow_const (Or.inl (W_pos hc hx).ne')
  have h2 : ContinuousAt (fun y => (1 + c * y) ^ (-k - 1)) x :=
    hW.rpow_const (Or.inl (W_pos hc hx).ne')
  unfold OMA.S_mo_467688.residual gain
  exact ((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub h1))).pow 2).sub
    (continuousAt_const.mul h2)

theorem res_zero (hc : 0 ≤ c) : OMA.S_mo_467688.residual a d g c k 0 = d ^ 2 - a * d * c * k := by
  simp [OMA.S_mo_467688.residual, gain]

theorem part1 (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c) (hk : 0 < k) (x : ℝ)
    (hx : 0 < x) :
    (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔ OMA.S_mo_467688.residual a d g c k x = 0 := by
  constructor
  · intro h
    have hloc : IsLocalMax (score a d g c k) x := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h y hy
    have := hloc.hasDerivAt_eq_zero (hasDerivAt_score (a := a) hd hg hc.le hk hx.le)
    have hD := D_pos hd hg hc.le hk hx.le
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · linarith
    · exact absurd h1 (pow_ne_zero 2 hD.ne')
  · intro hr y hy
    rcases le_or_gt y x with hyx | hyx
    · have hmono : MonotoneOn (score a d g c k) (Ioc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 x)
        · intro z hz
          exact (hasDerivAt_score (a := a) hd hg hc.le hk hz.1.le).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Ioc] at hz
          exact (hasDerivAt_score (a := a) hd hg hc.le hk hz.1.le).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Ioc] at hz
          rw [(hasDerivAt_score (a := a) hd hg hc.le hk hz.1.le).deriv]
          have := res_strict ha hd hg hc hk hz.1.le hz.2
          apply div_nonneg _ (sq_nonneg _)
          linarith
      exact hmono ⟨hy, hyx⟩ ⟨hx, le_refl x⟩ hyx
    · have hanti : AntitoneOn (score a d g c k) (Ici x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici x)
        · intro z hz
          exact (hasDerivAt_score (a := a) hd hg hc.le hk (le_trans hx.le hz)).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Ici] at hz
          exact (hasDerivAt_score (a := a) hd hg hc.le hk (by linarith [mem_Ioi.mp hz])).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Ici] at hz
          have hz' : x < z := hz
          rw [(hasDerivAt_score (a := a) hd hg hc.le hk (by linarith)).deriv]
          have := res_strict ha hd hg hc hk hx.le hz'
          apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
          linarith
      exact hanti (le_refl x) (mem_Ici.mpr hyx.le) hyx.le

theorem part2 (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c) (hk : 0 < k) :
    (∃! x : ℝ, 0 < x ∧ OMA.S_mo_467688.residual a d g c k x = 0) ↔ d < a * c * k := by
  constructor
  · rintro ⟨x, ⟨hx, hr⟩, _⟩
    have := res_strict ha hd hg hc hk (le_refl 0) hx
    rw [res_zero hc.le, hr] at this
    by_contra hlt
    push Not at hlt
    nlinarith
  · intro hlt
    set X := a * k / d with hXdef
    have hX : 0 < X := by positivity
    have hr0 : OMA.S_mo_467688.residual a d g c k 0 < 0 := by
      rw [res_zero hc.le]; nlinarith
    have hrX : 0 < OMA.S_mo_467688.residual a d g c k X := by
      have hW : 1 ≤ 1 + c * X := by nlinarith
      have hWpos : 0 < 1 + c * X := by linarith
      have hle : (1 + c * X) ^ (-k - 1) ≤ (1 + c * X) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hW (by linarith)
      rw [Real.rpow_neg_one] at hle
      have hD := D_pos hd hg hc.le hk hX.le
      have hDd : d ≤ d + g * gain c k X := by
        have := gain_nonneg hc.le hk hX.le; nlinarith
      have hsq : d ^ 2 ≤ (d + g * gain c k X) ^ 2 := pow_le_pow_left₀ hd.le hDd 2
      have hpos : 0 < a * d * c * k := by positivity
      have hkey : a * d * c * k * (1 + c * X)⁻¹ < d ^ 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hWpos, hXdef]
        field_simp
        nlinarith
      unfold OMA.S_mo_467688.residual
      nlinarith [mul_le_mul_of_nonneg_left hle hpos.le]
    have hcont : ContinuousOn (OMA.S_mo_467688.residual a d g c k) (Icc 0 X) := fun z hz =>
      (res_contAt hc.le hz.1).continuousWithinAt
    obtain ⟨x, hx, hxr⟩ := intermediate_value_Ioo hX.le hcont ⟨hr0, hrX⟩
    refine ⟨x, ⟨hx.1, hxr⟩, ?_⟩
    rintro y ⟨hy, hyr⟩
    rcases lt_trichotomy y x with h | h | h
    · have := res_strict ha hd hg hc hk hy.le h; linarith
    · exact h
    · have := res_strict ha hd hg hc hk hx.1.le h; linarith

theorem part3 (hc : 0 < c) (x : ℝ) (hx : 0 < x) :
    ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
      OMA.S_mo_467688.residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
      OMA.S_mo_467688.residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20 := by
  set w := 1 + c * x with hw
  have hw1 : 1 < w := by nlinarith
  have hw0 : 0 < w := by linarith
  refine ⟨w ^ (-(1 / 4 : ℝ)), ⟨Real.rpow_pos_of_pos hw0 _,
    Real.rpow_lt_one_of_one_lt_of_neg hw1 (by norm_num)⟩, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  · unfold OMA.S_mo_467688.residual gain
    rw [← hw]
    have e1 : w ^ (-(1 / 4 : ℝ) - 1) = (w ^ (-(1 / 4 : ℝ))) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
    rw [e1]
    ring
  · unfold OMA.S_mo_467688.residual gain
    rw [← hw]
    have e1 : w ^ (-(4 : ℝ) - 1) = (w ^ (-(1 / 4 : ℝ))) ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
    have e2 : w ^ (-(4 : ℝ)) = (w ^ (-(1 / 4 : ℝ))) ^ 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
    rw [e1, e2]

end MO467688

open OMA.S_mo_467688 in
theorem OMA.solution : type_of% @OMA.S_mo_467688.main := by
  intro a d g c k ha hd hg hc hk
  rcases hc.eq_or_lt with h0 | hc'
  · subst h0
    have hs : ∀ y, score a d g 0 k y = -y := by intro y; simp [score, gain]
    have hr : ∀ y, OMA.S_mo_467688.residual a d g 0 k y = d ^ 2 := by intro y; simp [OMA.S_mo_467688.residual, gain]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      constructor
      · intro h
        have := h (x / 2) (by linarith)
        rw [hs, hs] at this
        linarith
      · intro h
        rw [hr] at h
        nlinarith
    · constructor
      · rintro ⟨x, ⟨_, h⟩, _⟩
        rw [hr] at h; nlinarith
      · intro h; simp at h; linarith
    · intro h; exact absurd h (lt_irrefl 0)
  · exact ⟨MO467688.part1 ha hd hg hc' hk, MO467688.part2 ha hd hg hc' hk,
      fun _ x hx => MO467688.part3 hc' x hx⟩
