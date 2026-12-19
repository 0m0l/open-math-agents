import OMAReductions.R_mo_385193_R1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

/-!
Proof of `OMA.R_mo_385193_R1.H2`:
For `p > 2 + 1/64` when `threeCurveMaximum p x > (1/2)^p` for some `x ∈ [1/2, 1]`, we pick
the exact maximizer `y = (3p + 1 - √(p^2 + 6p + 1)) / (2p) ∈ (7/10, 1)` of `c2(x)` with value
`M = c2(y) > (1/2)^p`, construct the `C¹`-smooth 4-branch closed-form potential `φ` satisfying
exact budget equality `2 (t φ(t) + (1 - t) φ(1 - t)) = M` on `[0, 1]`, prove `Q_φ ≥ 0` on
`(1 - y, 1)` via unimodality, establish the three boundary inequalities `cond_y`, `E3`, `E4`,
and close `|s - t|^p ≤ φ(s) + φ(t)` on `[0, 1]^2` via compactness + Fermat's theorem.
-/

namespace MO385193H2

noncomputable section

/-! ### 1. Elementary calculus & rpow helpers -/

private lemma monoOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hfc
  · intro x hx
    rw [interior_Icc] at hx
    exact (hfd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x hx).deriv]
    exact hnn x hx

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfc
  intro x hx
  rw [interior_Icc] at hx
  rw [(hfd x hx).deriv]
  exact hpos x hx

private lemma antiOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  have hm : MonotoneOn (fun x => -f x) (Set.Icc a b) :=
    monoOn_of_hasDerivAt_nonneg hfc.neg (fun x hx => (hfd x hx).neg)
      (fun x hx => by linarith [hnp x hx])
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

private lemma strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioo a b, f' x < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  have hm : StrictMonoOn (fun x => -f x) (Set.Icc a b) :=
    strictMonoOn_of_hasDerivAt_pos hfc.neg (fun x hx => (hfd x hx).neg)
      (fun x hx => by linarith [hneg x hx])
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

private lemma hasDerivAt_const_div_pow (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  have h := (hasDerivAt_const x c).div (hasDerivAt_pow k x) (pow_ne_zero k hx)
  refine h.congr_deriv ?_
  have hpow : x ^ k ≠ 0 := pow_ne_zero k hx
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    field_simp [hx, hpow]
    ring

private lemma hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y) (-c / x ^ 2) x := by
  have h := hasDerivAt_const_div_pow c 1 hx
  simpa [pow_one] using h

private lemma rpow_mul_self_sub_one {x a : ℝ} (hx : 0 < x) :
    x * x ^ (a - 1) = x ^ a := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  ring_nf

private lemma rpow_half_sub_one (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 1) = 2 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  ring

private lemma rpow_half_sub_two (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 2) = 4 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  ring

private lemma glue_hasDerivAt {f fl fr : ℝ → ℝ} {a d : ℝ}
    (hl : HasDerivAt fl d a) (hr : HasDerivAt fr d a)
    (heql : f =ᶠ[nhdsWithin a (Set.Iic a)] fl)
    (heqr : f =ᶠ[nhdsWithin a (Set.Ici a)] fr)
    (hfa_l : f a = fl a) (hfa_r : f a = fr a) :
    HasDerivAt f d a := by
  have h1 : HasDerivWithinAt f d (Set.Iic a) a :=
    hl.hasDerivWithinAt.congr_of_eventuallyEq heql hfa_l
  have h2 : HasDerivWithinAt f d (Set.Ici a) a :=
    hr.hasDerivWithinAt.congr_of_eventuallyEq heqr hfa_r
  have hu : HasDerivWithinAt f d (Set.Iic a ∪ Set.Ici a) a := h1.union h2
  rw [Set.Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

/-! ### 2. Witness `y`, quadratic `P`, maximum `M = c2 y`, and `h < M` -/

private def c1 (p x : ℝ) : ℝ := 2 * (1 - x) * (2 * x - 1) ^ p
private def c2 (p x : ℝ) : ℝ := 2 * ((1 - x) / (2 - x)) * x ^ p
private def c3 (p x : ℝ) : ℝ := (1 - x) * x ^ p + x * (1 - x) ^ p
private def hVal (p : ℝ) : ℝ := (1 / 2 : ℝ) ^ p

private def yStar (p : ℝ) : ℝ :=
  (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p)

private def yOther (p : ℝ) : ℝ :=
  (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p)

private def MVal (p : ℝ) : ℝ := c2 p (yStar p)

private def PQuad (p t : ℝ) : ℝ := p * (1 - t) * (2 - t) - t

private lemma yOther_gt_two {p : ℝ} (hp2 : 2 < p) : 2 < yOther p := by
  unfold yOther
  have hΔ : 0 ≤ p ^ 2 + 6 * p + 1 := by nlinarith
  have hsq : (p - 1) ^ 2 < p ^ 2 + 6 * p + 1 := by nlinarith
  have hsqrt : p - 1 < Real.sqrt (p ^ 2 + 6 * p + 1) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ p - 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hp0 : 0 < 2 * p := by linarith
  rw [lt_div_iff₀ hp0]
  linarith

private lemma PQuad_factor {p : ℝ} (hp2 : 2 < p) (t : ℝ) :
    PQuad p t = p * (t - yStar p) * (t - yOther p) := by
  have hΔ : 0 ≤ p ^ 2 + 6 * p + 1 := by nlinarith
  have hsq : Real.sqrt (p ^ 2 + 6 * p + 1) ^ 2 = p ^ 2 + 6 * p + 1 := Real.sq_sqrt hΔ
  have hsum : yStar p + yOther p = (3 * p + 1) / p := by
    unfold yStar yOther
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0]; ring
  have hprod : yStar p * yOther p = 2 := by
    unfold yStar yOther
    have hp0 : p ≠ 0 := by linarith
    have hnum : (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) *
        (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) = 8 * p ^ 2 := by
      have : (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) *
          (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) =
          (3 * p + 1) ^ 2 - Real.sqrt (p ^ 2 + 6 * p + 1) ^ 2 := by ring
      rw [this, hsq]; ring
    calc (3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p) *
            ((3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1)) / (2 * p))
        = ((3 * p + 1 - Real.sqrt (p ^ 2 + 6 * p + 1)) *
            (3 * p + 1 + Real.sqrt (p ^ 2 + 6 * p + 1))) / (4 * p ^ 2) := by ring
      _ = (8 * p ^ 2) / (4 * p ^ 2) := by rw [hnum]
      _ = 2 := by field_simp [hp0]; ring
  unfold PQuad
  have hp0 : p ≠ 0 := by linarith
  calc p * (1 - t) * (2 - t) - t
      = p * (t ^ 2 - ((3 * p + 1) / p) * t + 2) := by field_simp [hp0]; ring
    _ = p * (t ^ 2 - (yStar p + yOther p) * t + yStar p * yOther p) := by rw [hsum, hprod]
    _ = p * (t - yStar p) * (t - yOther p) := by ring

private lemma yStar_eq {p : ℝ} (hp2 : 2 < p) :
    p * (1 - yStar p) * (2 - yStar p) = yStar p := by
  have h := PQuad_factor hp2 (yStar p)
  unfold PQuad at h
  linarith

private lemma lt_yStar_iff {p t : ℝ} (hp2 : 2 < p) (ht : t ≤ 2) :
    t < yStar p ↔ 0 < PQuad p t := by
  rw [PQuad_factor hp2 t]
  have h2 : p * (t - yOther p) < 0 := by nlinarith [yOther_gt_two hp2]
  have hfac : p * (t - yStar p) * (t - yOther p) = (p * (t - yOther p)) * (t - yStar p) := by ring
  rw [hfac]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private lemma yStar_lt_iff {p t : ℝ} (hp2 : 2 < p) (ht : t ≤ 2) :
    yStar p < t ↔ PQuad p t < 0 := by
  rw [PQuad_factor hp2 t]
  have h2 : p * (t - yOther p) < 0 := by nlinarith [yOther_gt_two hp2]
  have hfac : p * (t - yStar p) * (t - yOther p) = (p * (t - yOther p)) * (t - yStar p) := by ring
  rw [hfac]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private lemma yStar_gt_7_10 {p : ℝ} (hp2 : 2 < p) : 7 / 10 < yStar p := by
  rw [lt_yStar_iff hp2 (by norm_num)]
  unfold PQuad; linarith

private lemma yStar_lt_one {p : ℝ} (hp2 : 2 < p) : yStar p < 1 := by
  rw [yStar_lt_iff hp2 (by norm_num)]
  unfold PQuad; norm_num

private lemma MVal_pos {p : ℝ} (hp2 : 2 < p) : 0 < MVal p := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  unfold MVal c2
  have h1 : 0 < 1 - yStar p := by linarith
  have h2 : 0 < 2 - yStar p := by linarith
  have h3 : 0 < yStar p ^ p := Real.rpow_pos_of_pos (by linarith) p
  positivity

private lemma MVal_half_div_one_sub {p : ℝ} (hp2 : 2 < p) :
    MVal p / 2 / (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
  have hy1 := yStar_lt_one hp2
  have h1y : 1 - yStar p ≠ 0 := by linarith
  have h2y : 2 - yStar p ≠ 0 := by linarith
  unfold MVal c2
  field_simp [h1y, h2y]
  ring

private lemma c2_le_MVal {p x : ℝ} (hp2 : 2 < p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    c2 p x ≤ MVal p := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hderiv : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      HasDerivAt (c2 p) (2 * t ^ (p - 1) * PQuad p t / (2 - t) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun r : ℝ => (1 - r) / (2 - r)) (-1 / (2 - t) ^ 2) t := by
      have ha : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      have hb : HasDerivAt (fun r : ℝ => 2 - r) (-1) t :=
        ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      refine (ha.div hb h2t).congr_deriv ?_
      field_simp [h2t]; ring
    have hd2 := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht0.ne')
    have hmul := (hd1.const_mul 2).mul hd2
    have hfn : (fun r : ℝ => 2 * ((1 - r) / (2 - r)) * r ^ p) = c2 p := rfl
    refine hmul.congr_deriv ?_
    have hrp : t * t ^ (p - 1) = t ^ p := rpow_mul_self_sub_one ht0
    unfold PQuad
    calc 2 * (-1 / (2 - t) ^ 2) * t ^ p + 2 * ((1 - t) / (2 - t)) * (p * t ^ (p - 1))
        = 2 * (-1 / (2 - t) ^ 2) * (t * t ^ (p - 1)) +
            2 * ((1 - t) / (2 - t)) * (p * t ^ (p - 1)) := by rw [hrp]
      _ = 2 * t ^ (p - 1) * (p * (1 - t) * (2 - t) - t) / (2 - t) ^ 2 := by
            field_simp [h2t]; ring
  by_cases hxy : x ≤ yStar p
  · have hmono : MonotoneOn (c2 p) (Set.Icc (1 / 2) (yStar p)) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun t ht => (hderiv t ⟨ht.1, ht.2.trans hy1.le⟩).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨ht.1.le, ht.2.le.trans hy1.le⟩)
        (fun t ht => ?_)
      have hP : 0 < PQuad p t := (lt_yStar_iff hp2 (by linarith [ht.2, hy1])).mp ht.2
      have ht0 : 0 < t := by linarith [ht.1]
      have hrp : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht0 _
      have h2t : 0 < (2 - t) ^ 2 := by nlinarith [ht.2, hy1]
      positivity
    exact hmono ⟨hx.1, hxy⟩ ⟨by linarith, le_rfl⟩ hxy
  · push Not at hxy
    have hanti : AntitoneOn (c2 p) (Set.Icc (yStar p) 1) := by
      refine antiOn_of_hasDerivAt_nonpos
        (fun t ht => (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨by linarith [ht.1], ht.2.le⟩)
        (fun t ht => ?_)
      have hP : PQuad p t < 0 := (yStar_lt_iff hp2 (by linarith [ht.2])).mp ht.1
      have ht0 : 0 < t := by linarith [ht.1]
      have hrp : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht0 _
      have h2t : 0 < (2 - t) ^ 2 := by nlinarith [ht.2]
      have hnum : 2 * t ^ (p - 1) * PQuad p t ≤ 0 := by nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum h2t.le
    exact hanti ⟨le_rfl, hy1.le⟩ ⟨hxy.le, hx.2⟩ hxy.le

private lemma c1_core_le {p x : ℝ} (hp2 : 2 ≤ p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (2 - x) * (2 * x - 1) ^ p ≤ x ^ p := by
  have hx0 : 0 < x := by linarith [hx.1]
  by_cases hxh : x = 1 / 2
  · rw [hxh, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.zero_rpow (by linarith)]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    linarith
  · have h2x1 : 0 < 2 * x - 1 := by
      have : 1 / 2 < x := lt_of_le_of_ne hx.1 (Ne.symm hxh)
      linarith
    have hrat_pos : 0 < (2 * x - 1) / x := div_pos h2x1 hx0
    have hrat_le1 : (2 * x - 1) / x ≤ 1 := by
      rw [div_le_one hx0]; linarith [hx.2]
    have hpow : ((2 * x - 1) / x) ^ p ≤ ((2 * x - 1) / x) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hp2
    have hpow2 : ((2 * x - 1) / x) ^ (2 : ℝ) = (2 * x - 1) ^ 2 / x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    have hquad : (2 - x) * (2 * x - 1) ^ 2 ≤ x ^ 2 := by
      have hid : (2 - x) * (2 * x - 1) ^ 2 - x ^ 2 =
          (1 - x) * ((2 * x - 1) * (2 * x - 3) + (x - 1)) := by ring
      have hfac : (2 * x - 1) * (2 * x - 3) + (x - 1) ≤ 0 := by nlinarith [hx.1, hx.2]
      nlinarith [hx.2]
    have hrat_sq : (2 - x) * ((2 * x - 1) / x) ^ (2 : ℝ) ≤ 1 := by
      rw [hpow2]
      have hx2 : 0 < x ^ 2 := by positivity
      rw [mul_div_assoc', div_le_one hx2]
      exact hquad
    have h2x_pos : 0 < 2 - x := by linarith [hx.2]
    have h1 : (2 - x) * ((2 * x - 1) / x) ^ p ≤ 1 := by nlinarith
    have hdiv : ((2 * x - 1) / x) ^ p = (2 * x - 1) ^ p / x ^ p :=
      Real.div_rpow h2x1.le hx0.le p
    have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
    rw [hdiv, mul_div_assoc', div_le_one hxp_pos] at h1
    exact h1

private lemma c1_le_c2 {p x : ℝ} (hp2 : 2 ≤ p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    c1 p x ≤ c2 p x := by
  have hcore := c1_core_le hp2 hx
  have h2x : 0 < 2 - x := by linarith [hx.2]
  have hcoeff : 0 ≤ 2 * (1 - x) / (2 - x) := by
    have : 0 ≤ 1 - x := by linarith [hx.2]
    positivity
  unfold c1 c2
  have hmul := mul_le_mul_of_nonneg_left hcore hcoeff
  have hlhs : 2 * (1 - x) / (2 - x) * ((2 - x) * (2 * x - 1) ^ p) =
      2 * (1 - x) * (2 * x - 1) ^ p := by field_simp [h2x.ne']
  have hrhs : 2 * (1 - x) / (2 - x) * x ^ p = 2 * ((1 - x) / (2 - x)) * x ^ p := by ring
  linarith

private lemma c3_le_h {p x : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    c3 p x ≤ hVal p := by
  have hh_nn : 0 ≤ hVal p := Real.rpow_nonneg (by norm_num) p
  by_cases hx0 : x = 0
  · unfold c3; rw [hx0, Real.zero_rpow (by linarith)]; linarith
  · by_cases hx1 : x = 1
    · unfold c3; rw [hx1, sub_self, Real.zero_rpow (by linarith)]; linarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have h1x_pos : 0 < 1 - x := by have : x < 1 := lt_of_le_of_ne hx.2 hx1; linarith
      have hconv : ∀ a : ℝ, 0 < a → a ^ p ≤ (3 - p) * a ^ 2 + (p - 2) * a ^ 3 := by
        intro a ha
        have hcv := convexOn_exp.2 (Set.mem_univ (2 * Real.log a)) (Set.mem_univ (3 * Real.log a))
          (show 0 ≤ 3 - p by linarith) (show 0 ≤ p - 2 by linarith) (by ring)
        simp only [smul_eq_mul] at hcv
        have heq : (3 - p) * (2 * Real.log a) + (p - 2) * (3 * Real.log a) = p * Real.log a := by ring
        rw [heq] at hcv
        have hp_eq : a ^ p = Real.exp (p * Real.log a) := by
          rw [Real.rpow_def_of_pos ha]; ring_nf
        have h2_eq : a ^ 2 = Real.exp (2 * Real.log a) := by
          rw [show a ^ 2 = a ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            Real.rpow_def_of_pos ha]; push_cast; ring_nf
        have h3_eq : a ^ 3 = Real.exp (3 * Real.log a) := by
          rw [show a ^ 3 = a ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            Real.rpow_def_of_pos ha]; push_cast; ring_nf
        rw [hp_eq, h2_eq, h3_eq]
        exact hcv
      have ha := hconv (2 * x) (by linarith)
      have hb := hconv (2 * (1 - x)) (by linarith)
      have h2_le : (1 - x) * (2 * x) ^ 2 + x * (2 * (1 - x)) ^ 2 ≤ 1 := by
        have : (1 - x) * (2 * x) ^ 2 + x * (2 * (1 - x)) ^ 2 = 1 - (2 * x - 1) ^ 2 := by ring
        nlinarith
      have h3_le : (1 - x) * (2 * x) ^ 3 + x * (2 * (1 - x)) ^ 3 ≤ 1 := by
        have : (1 - x) * (2 * x) ^ 3 + x * (2 * (1 - x)) ^ 3 = 1 - (4 * x * (1 - x) - 1) ^ 2 := by ring
        nlinarith
      have hcomb : (1 - x) * (2 * x) ^ p + x * (2 * (1 - x)) ^ p ≤ 1 := by
        have hlin1 : (1 - x) * (2 * x) ^ p ≤ (1 - x) * ((3 - p) * (2 * x) ^ 2 + (p - 2) * (2 * x) ^ 3) :=
          mul_le_mul_of_nonneg_left ha h1x_pos.le
        have hlin2 : x * (2 * (1 - x)) ^ p ≤ x * ((3 - p) * (2 * (1 - x)) ^ 2 + (p - 2) * (2 * (1 - x)) ^ 3) :=
          mul_le_mul_of_nonneg_left hb hx_pos.le
        nlinarith
      have hmul : (1 / 2 : ℝ) ^ p * ((1 - x) * (2 * x) ^ p + x * (2 * (1 - x)) ^ p) = c3 p x := by
        unfold c3
        have s1 : (1 / 2 : ℝ) ^ p * (2 * x) ^ p = x ^ p := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ 2 * x)]
          congr 1; ring
        have s2 : (1 / 2 : ℝ) ^ p * (2 * (1 - x)) ^ p = (1 - x) ^ p := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ 2 * (1 - x))]
          congr 1; ring
        calc (1 / 2 : ℝ) ^ p * ((1 - x) * (2 * x) ^ p + x * (2 * (1 - x)) ^ p)
            = (1 - x) * ((1 / 2 : ℝ) ^ p * (2 * x) ^ p) +
                x * ((1 / 2 : ℝ) ^ p * (2 * (1 - x)) ^ p) := by ring
          _ = (1 - x) * x ^ p + x * (1 - x) ^ p := by rw [s1, s2]
      unfold hVal at hh_nn ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcomb hh_nn]

private lemma MVal_ge_c2_three_fourths {p : ℝ} (hp2 : 2 < p) :
    (2 / 5 : ℝ) * (3 / 2 : ℝ) ^ p * hVal p ≤ MVal p := by
  have h := c2_le_MVal hp2 (x := 3 / 4) (by norm_num)
  have h34 : (3 / 4 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * hVal p := by
    unfold hVal
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  unfold c2 at h
  rw [h34] at h
  have hc : 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) = 2 / 5 := by norm_num
  rw [hc] at h
  linarith

private lemma hVal_lt_MVal {p : ℝ} (hp2 : 2 < p)
    (hex : ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      hVal p < max (max (c1 p x) (c2 p x)) (c3 p x)) :
    hVal p < MVal p := by
  by_cases hp3 : p ≤ 3
  · obtain ⟨x, hx, hlt⟩ := hex
    have h1 := c1_le_c2 hp2.le hx
    have h2 := c2_le_MVal hp2 hx
    have h3 := c3_le_h hp2.le hp3 ⟨by linarith [hx.1], hx.2⟩
    rcases lt_max_iff.mp hlt with h12 | h3'
    · rcases lt_max_iff.mp h12 with h1' | h2'
      · linarith
      · linarith
    · linarith
  · push Not at hp3
    have hh_pos : 0 < hVal p := Real.rpow_pos_of_pos (by norm_num) p
    have h32 : (3 / 2 : ℝ) ^ (3 : ℝ) ≤ (3 / 2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hp3.le
    have h32' : (3 / 2 : ℝ) ^ (3 : ℝ) = 27 / 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hM := MVal_ge_c2_three_fourths hp2
    rw [h32'] at h32
    nlinarith

private lemma rpow_one_sub_y_lt_M_half {p : ℝ} (hp2 : 2 < p) :
    (1 - yStar p) ^ p < MVal p / 2 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have h1y : 0 < 1 - yStar p := by linarith
  have h2y : 0 < 2 - yStar p := by linarith
  have hrat : 2 < yStar p / (1 - yStar p) := by
    rw [lt_div_iff₀ h1y]; linarith
  have hpow : 2 < (yStar p / (1 - yStar p)) ^ (p - 1) := by
    have h2 : (yStar p / (1 - yStar p)) ^ (1 : ℝ) ≤ (yStar p / (1 - yStar p)) ^ (p - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h2
    linarith
  have hmul : 2 - yStar p < yStar p * (yStar p / (1 - yStar p)) ^ (p - 1) := by nlinarith
  have hdiv : (yStar p / (1 - yStar p)) ^ (p - 1) = yStar p ^ (p - 1) / (1 - yStar p) ^ (p - 1) :=
    Real.div_rpow (by linarith) h1y.le (p - 1)
  rw [hdiv] at hmul
  have hnum : yStar p * (yStar p ^ (p - 1) / (1 - yStar p) ^ (p - 1)) =
      yStar p ^ p / (1 - yStar p) ^ (p - 1) := by
    rw [← mul_div_assoc, rpow_mul_self_sub_one (by linarith)]
  rw [hnum] at hmul
  have hden : 0 < (1 - yStar p) ^ (p - 1) := Real.rpow_pos_of_pos h1y _
  rw [lt_div_iff₀ hden] at hmul
  have hstep : (2 - yStar p) * (1 - yStar p) ^ p < (1 - yStar p) * yStar p ^ p := by
    have hrp := rpow_mul_self_sub_one (a := p) h1y
    have := mul_lt_mul_of_pos_left hmul h1y
    calc (2 - yStar p) * (1 - yStar p) ^ p
        = (2 - yStar p) * ((1 - yStar p) * (1 - yStar p) ^ (p - 1)) := by rw [hrp]
      _ = (1 - yStar p) * ((2 - yStar p) * (1 - yStar p) ^ (p - 1)) := by ring
      _ < (1 - yStar p) * yStar p ^ p := this
  unfold MVal c2
  have : 2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2 =
      ((1 - yStar p) * yStar p ^ p) / (2 - yStar p) := by ring
  rw [this, lt_div_iff₀ h2y]
  linarith

/-! ### 3. The `C¹`-smooth 4-branch potential `φ`, budget equality, nonnegativity, and gluing -/

private def U (p x : ℝ) : ℝ :=
  MVal p / x - MVal p / 2 - x ^ (p - 1) + x ^ p

private def U1 (p x : ℝ) : ℝ :=
  -MVal p / x ^ 2 - (p - 1) * x ^ (p - 2) + p * x ^ (p - 1)

private def U2 (p x : ℝ) : ℝ :=
  2 * MVal p / x ^ 3 - (p - 1) * (p - 2) * x ^ (p - 3) + p * (p - 1) * x ^ (p - 2)

private def alpha (p : ℝ) : ℝ := (MVal p / 2) / U p (1 / 2)

private def phiL (p t : ℝ) : ℝ :=
  (1 - alpha p) * (MVal p / 2) / t + alpha p * ((1 - t) ^ p - MVal p / 2)

private def phiL1 (p t : ℝ) : ℝ :=
  -(1 - alpha p) * (MVal p / 2) / t ^ 2 - alpha p * p * (1 - t) ^ (p - 1)

private def phi (p t : ℝ) : ℝ :=
  if t ≤ 1 - yStar p then (1 - t) ^ p - MVal p / 2
  else if t ≤ 1 / 2 then phiL p t
  else if t ≤ yStar p then alpha p * U p t
  else U p t

private def phi1 (p t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then phiL1 p t
  else if t ≤ yStar p then alpha p * U1 p t
  else U1 p t

private lemma U_half (p : ℝ) : U p (1 / 2) = 3 / 2 * MVal p - hVal p := by
  unfold U hVal
  rw [rpow_half_sub_one p]
  ring

private lemma U1_half (p : ℝ) : U1 p (1 / 2) = -4 * MVal p - 2 * (p - 2) * hVal p := by
  unfold U1 hVal
  rw [rpow_half_sub_two p, rpow_half_sub_one p]
  ring

private lemma U_one (p : ℝ) : U p 1 = MVal p / 2 := by
  unfold U
  rw [Real.one_rpow, Real.one_rpow]
  ring

private lemma U_yStar {p : ℝ} (hp2 : 2 < p) : U p (yStar p) = 0 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y : 2 - yStar p ≠ 0 := by linarith
  have hmul : yStar p * yStar p ^ (p - 1) = yStar p ^ p := rpow_mul_self_sub_one hy_pos
  have hcalc : yStar p * U p (yStar p) = 0 := by
    unfold U MVal c2
    calc yStar p * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / yStar p -
            2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2 -
            yStar p ^ (p - 1) + yStar p ^ p)
        = (1 - yStar p) * yStar p ^ p - yStar p * yStar p ^ (p - 1) + yStar p * yStar p ^ p := by
            field_simp [hy_pos.ne', h2y]
      _ = 0 := by rw [hmul]; ring
  exact (mul_eq_zero.mp hcalc).resolve_left hy_pos.ne'

private lemma U1_yStar {p : ℝ} (hp2 : 2 < p) : U1 p (yStar p) = 0 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y : 2 - yStar p ≠ 0 := by linarith
  have hyq := yStar_eq hp2
  have hr1 : yStar p * yStar p ^ (p - 1) = yStar p ^ p := rpow_mul_self_sub_one hy_pos
  have hr2 : yStar p ^ 2 * yStar p ^ (p - 2) = yStar p ^ p := by
    have h1 : yStar p * yStar p ^ (p - 2) = yStar p ^ (p - 1) := by
      have := rpow_mul_self_sub_one (a := p - 1) hy_pos
      simpa [show p - 1 - 1 = p - 2 by ring] using this
    calc yStar p ^ 2 * yStar p ^ (p - 2) = yStar p * (yStar p * yStar p ^ (p - 2)) := by ring
      _ = yStar p * yStar p ^ (p - 1) := by rw [h1]
      _ = yStar p ^ p := hr1
  have hcalc : (2 - yStar p) * (yStar p ^ 2 * U1 p (yStar p)) = 0 := by
    unfold U1 MVal c2
    have hy2 : yStar p ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
    have hstep1 : yStar p ^ 2 * (-(2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) / yStar p ^ 2 -
          (p - 1) * yStar p ^ (p - 2) + p * yStar p ^ (p - 1)) =
        -(2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) -
          (p - 1) * (yStar p ^ 2 * yStar p ^ (p - 2)) +
          p * yStar p * (yStar p * yStar p ^ (p - 1)) := by
      field_simp [hy2]
    rw [hstep1, hr2, hr1]
    have hstep2 : (2 - yStar p) * (-(2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) -
          (p - 1) * yStar p ^ p + p * yStar p * yStar p ^ p) =
        yStar p ^ p * (yStar p - p * (1 - yStar p) * (2 - yStar p)) := by
      field_simp [h2y]; ring
    rw [hstep2, hyq]; ring
  have hprod : (2 - yStar p) * yStar p ^ 2 ≠ 0 := mul_ne_zero h2y (pow_ne_zero 2 hy_pos.ne')
  have : ((2 - yStar p) * yStar p ^ 2) * U1 p (yStar p) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hprod

private lemma U_nonneg {p x : ℝ} (hp2 : 2 < p) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 ≤ U p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have h2x_pos : 0 < 2 - x := by linarith [hx.2]
  have hc2 := c2_le_MVal hp2 hx
  have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx_pos
  have h1 : 2 * (1 - x) * x ^ p ≤ (2 - x) * MVal p := by
    unfold c2 at hc2
    have := mul_le_mul_of_nonneg_right hc2 h2x_pos.le
    have hlhs : 2 * ((1 - x) / (2 - x)) * x ^ p * (2 - x) = 2 * (1 - x) * x ^ p := by
      field_simp [h2x_pos.ne']
    linarith
  have h2 : 2 * x * U p x = (2 - x) * MVal p - 2 * (1 - x) * x ^ p := by
    unfold U
    have hne : x ≠ 0 := hx_pos.ne'
    calc 2 * x * (MVal p / x - MVal p / 2 - x ^ (p - 1) + x ^ p)
        = (2 - x) * MVal p - 2 * (x * x ^ (p - 1)) + 2 * x * x ^ p := by field_simp [hne]
      _ = (2 - x) * MVal p - 2 * (1 - x) * x ^ p := by rw [hmul]; ring
  nlinarith

private lemma U_half_bounds {p : ℝ} (_hp2 : 2 < p) (hhM : hVal p < MVal p) :
    MVal p / 2 < U p (1 / 2) ∧ U p (1 / 2) < 3 / 2 * MVal p := by
  have hh_pos : 0 < hVal p := Real.rpow_pos_of_pos (by norm_num) p
  rw [U_half]
  constructor <;> linarith

private lemma alpha_bounds {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    1 / 3 < alpha p ∧ alpha p < 1 := by
  have hM := MVal_pos hp2
  obtain ⟨h1, h2⟩ := U_half_bounds hp2 hhM
  have hUpos : 0 < U p (1 / 2) := by linarith
  unfold alpha
  constructor
  · rw [lt_div_iff₀ hUpos]; linarith
  · rw [div_lt_one hUpos]; exact h1

private lemma one_sub_alpha_mul_U_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    (1 - alpha p) * U p (1 / 2) = MVal p - hVal p := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  have ha : alpha p * U p (1 / 2) = MVal p / 2 := div_mul_cancel₀ _ hUpos.ne'
  have hU := U_half p
  linarith

private lemma phiL_one_sub_y {p : ℝ} (hp2 : 2 < p) :
    phiL p (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
  unfold phiL
  rw [show 1 - (1 - yStar p) = yStar p by ring]
  have h := MVal_half_div_one_sub hp2
  rw [mul_div_assoc, h]
  ring

private lemma phiL_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    phiL p (1 / 2) = MVal p / 2 := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  have ha : alpha p * U p (1 / 2) = MVal p / 2 := div_mul_cancel₀ _ hUpos.ne'
  have hU := U_half p
  unfold phiL
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  change (1 - alpha p) * (MVal p / 2) / (1 / 2) + alpha p * (hVal p - MVal p / 2) = MVal p / 2
  rw [hU] at ha
  linarith

private lemma alpha_mul_U_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    alpha p * U p (1 / 2) = MVal p / 2 := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  exact div_mul_cancel₀ _ hUpos.ne'

private lemma phiL1_half {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    phiL1 p (1 / 2) = alpha p * U1 p (1 / 2) := by
  have hUpos : 0 < U p (1 / 2) := by linarith [MVal_pos hp2, (U_half_bounds hp2 hhM).1]
  have ha1 := alpha_mul_U_half hp2 hhM
  have ha2 := one_sub_alpha_mul_U_half hp2 hhM
  have h1 : U p (1 / 2) * phiL1 p (1 / 2) = U p (1 / 2) * (alpha p * U1 p (1 / 2)) := by
    unfold phiL1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, rpow_half_sub_one p, U1_half p]
    change U p (1 / 2) * (-(1 - alpha p) * (MVal p / 2) / (1 / 2) ^ 2 -
        alpha p * p * (2 * hVal p)) =
      U p (1 / 2) * (alpha p * (-4 * MVal p - 2 * (p - 2) * hVal p))
    calc U p (1 / 2) * (-(1 - alpha p) * (MVal p / 2) / (1 / 2) ^ 2 -
            alpha p * p * (2 * hVal p))
        = -2 * ((1 - alpha p) * U p (1 / 2)) * MVal p -
            2 * p * hVal p * (alpha p * U p (1 / 2)) := by ring
      _ = -2 * (MVal p - hVal p) * MVal p - 2 * p * hVal p * (MVal p / 2) := by rw [ha2, ha1]
      _ = (MVal p / 2) * (-4 * MVal p - 2 * (p - 2) * hVal p) := by ring
      _ = (alpha p * U p (1 / 2)) * (-4 * MVal p - 2 * (p - 2) * hVal p) := by rw [ha1]
      _ = U p (1 / 2) * (alpha p * (-4 * MVal p - 2 * (p - 2) * hVal p)) := by ring
  exact mul_left_cancel₀ hUpos.ne' h1

private lemma hasDerivAt_U (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U p) (U1 p x) x := by
  have h1 := hasDerivAt_const_div (MVal p) hx.ne'
  have h2 := hasDerivAt_const x (MVal p / 2)
  have h3 := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')
  have h4 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
  refine (((h1.sub h2).sub h3).add h4).congr_deriv ?_
  unfold U1
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

private lemma hasDerivAt_U1 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U1 p) (U2 p x) x := by
  have h1 := hasDerivAt_const_div_pow (-MVal p) 2 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul (p - 1)
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
  refine ((h1.sub h2).add h3).congr_deriv ?_
  unfold U2
  rw [show p - 2 - 1 = p - 3 by ring, show p - 1 - 1 = p - 2 by ring]
  ring

private lemma hasDerivAt_phiL (p : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (phiL p) (phiL1 p t) t := by
  have h1 := hasDerivAt_const_div ((1 - alpha p) * (MVal p / 2)) ht0.ne'
  have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  have hrp := hsub.rpow_const (p := p) (Or.inl (sub_pos.mpr ht1).ne')
  have h2 := (hrp.sub (hasDerivAt_const t (MVal p / 2))).const_mul (alpha p)
  refine (h1.add h2).congr_deriv ?_
  dsimp [phiL1]
  ring

private lemma hasDerivAt_phi {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    {t : ℝ} (ht : t ∈ Set.Ioo (1 - yStar p) 1) :
    HasDerivAt (phi p) (phi1 p t) t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have ht0 : 0 < t := by linarith [ht.1]
  rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | heq | hgt
  · have h_eq : phi p =ᶠ[nhds t] phiL p := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 hlt) ?_
      intro r hr
      unfold phi
      rw [if_neg (by linarith [hr.1]), if_pos hr.2.le]
    have hd := (hasDerivAt_phiL p ht0 ht.2).congr_of_eventuallyEq h_eq
    unfold phi1; rw [if_pos hlt.le]; exact hd
  · subst heq
    have h1 : phi p =ᶠ[nhdsWithin (1 / 2 : ℝ) (Set.Iic (1 / 2))] phiL p := by
      have hmem : Set.Ioc (1 - yStar p) (1 / 2) ∈ nhdsWithin (1 / 2 : ℝ) (Set.Iic (1 / 2)) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin)
          (fun r hr => ⟨hr.1, hr.2⟩)
      refine Filter.eventually_of_mem hmem ?_
      intro r hr
      unfold phi; rw [if_neg (by linarith [hr.1]), if_pos hr.2]
    have h2 : phi p =ᶠ[nhdsWithin (1 / 2 : ℝ) (Set.Ici (1 / 2))] (fun r => alpha p * U p r) := by
      have hmem : Set.Ico (1 / 2 : ℝ) (yStar p) ∈ nhdsWithin (1 / 2 : ℝ) (Set.Ici (1 / 2)) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))) self_mem_nhdsWithin)
          (fun r hr => ⟨hr.2, hr.1⟩)
      refine Filter.eventually_of_mem hmem ?_
      intro r hr
      by_cases hr' : r = 1 / 2
      · rw [hr']; dsimp only; unfold phi
        rw [if_neg (by linarith), if_pos le_rfl, phiL_half hp2 hhM, alpha_mul_U_half hp2 hhM]
      · unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by have : 1 / 2 < r := lt_of_le_of_ne hr.1 (Ne.symm hr'); linarith),
          if_pos hr.2.le]
    have hfa_l : phi p (1 / 2) = phiL p (1 / 2) := by
      unfold phi; rw [if_neg (by linarith), if_pos le_rfl]
    have hfa_r : phi p (1 / 2) = alpha p * U p (1 / 2) := by
      rw [hfa_l, phiL_half hp2 hhM, alpha_mul_U_half hp2 hhM]
    have hdl := hasDerivAt_phiL p (t := 1 / 2) (by norm_num) (by norm_num)
    have hdr := (hasDerivAt_U p (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (alpha p)
    rw [← phiL1_half hp2 hhM] at hdr
    unfold phi1; rw [if_pos le_rfl]
    exact glue_hasDerivAt hdl hdr h1 h2 hfa_l hfa_r
  · rcases lt_trichotomy t (yStar p) with hty | hteq | hgt'
    · have h_eq : phi p =ᶠ[nhds t] (fun r => alpha p * U p r) := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hgt hty) ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_pos hr.2.le]
      have hd := ((hasDerivAt_U p ht0).const_mul (alpha p)).congr_of_eventuallyEq h_eq
      unfold phi1; rw [if_neg (by linarith), if_pos hty.le]; exact hd
    · subst hteq
      have h1 : phi p =ᶠ[nhdsWithin (yStar p) (Set.Iic (yStar p))] (fun r => alpha p * U p r) := by
        have hmem : Set.Ioc (1 / 2 : ℝ) (yStar p) ∈ nhdsWithin (yStar p) (Set.Iic (yStar p)) :=
          Filter.mem_of_superset
            (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin)
            (fun r hr => ⟨hr.1, hr.2⟩)
        refine Filter.eventually_of_mem hmem ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_pos hr.2]
      have h2 : phi p =ᶠ[nhdsWithin (yStar p) (Set.Ici (yStar p))] U p := by
        have hmem : Set.Ico (yStar p) 1 ∈ nhdsWithin (yStar p) (Set.Ici (yStar p)) :=
          Filter.mem_of_superset
            (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hy1)) self_mem_nhdsWithin)
            (fun r hr => ⟨hr.2, hr.1⟩)
        refine Filter.eventually_of_mem hmem ?_
        intro r hr
        by_cases hr' : r = yStar p
        · rw [hr']; unfold phi
          rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl, U_yStar hp2, mul_zero]
        · unfold phi
          rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]),
            if_neg (by have : yStar p < r := lt_of_le_of_ne hr.1 (Ne.symm hr'); linarith)]
      have hfa_l : phi p (yStar p) = alpha p * U p (yStar p) := by
        unfold phi; rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl]
      have hfa_r : phi p (yStar p) = U p (yStar p) := by
        rw [hfa_l, U_yStar hp2, mul_zero]
      have hdl := (hasDerivAt_U p ht0).const_mul (alpha p)
      have hdr := hasDerivAt_U p ht0
      rw [U1_yStar hp2, mul_zero] at hdl
      rw [U1_yStar hp2] at hdr
      unfold phi1; rw [if_neg (by linarith), if_pos le_rfl, U1_yStar hp2, mul_zero]
      exact glue_hasDerivAt hdl hdr h1 h2 hfa_l hfa_r
    · have h_eq : phi p =ᶠ[nhds t] U p := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hgt' ht.2) ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1])]
      have hd := (hasDerivAt_U p ht0).congr_of_eventuallyEq h_eq
      unfold phi1; rw [if_neg (by linarith), if_neg (by linarith)]; exact hd

private lemma continuousOn_phi {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    ContinuousOn (phi p) (Set.Icc (1 - yStar p) 1) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  intro t ht
  by_cases ht_l : t = 1 - yStar p
  · subst ht_l
    have h_eq : phi p =ᶠ[nhdsWithin (1 - yStar p) (Set.Icc (1 - yStar p) 1)] phiL p := by
      have hmem : Set.Ico (1 - yStar p) (1 / 2) ∈
          nhdsWithin (1 - yStar p) (Set.Icc (1 - yStar p) 1) := by
        have h1 : Set.Iio (1 / 2 : ℝ) ∈ nhds (1 - yStar p) := Iio_mem_nhds (by linarith)
        refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds h1) self_mem_nhdsWithin) ?_
        intro r hr; exact ⟨hr.2.1, hr.1⟩
      refine Filter.eventually_of_mem hmem ?_
      intro r hr
      by_cases hr' : r = 1 - yStar p
      · rw [hr']; unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring, phiL_one_sub_y hp2]
      · unfold phi
        rw [if_neg (by have : 1 - yStar p < r := lt_of_le_of_ne hr.1 (Ne.symm hr'); linarith),
          if_pos hr.2.le]
    exact ((hasDerivAt_phiL p (t := 1 - yStar p) (by linarith) (by linarith)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
      h_eq (by unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring, phiL_one_sub_y hp2])
  · by_cases ht_r : t = 1
    · subst ht_r
      have h_eq : phi p =ᶠ[nhdsWithin (1 : ℝ) (Set.Icc (1 - yStar p) 1)] U p := by
        have hmem : Set.Ioc (yStar p) 1 ∈ nhdsWithin (1 : ℝ) (Set.Icc (1 - yStar p) 1) := by
          have h1 : Set.Ioi (yStar p) ∈ nhds (1 : ℝ) := Ioi_mem_nhds hy1
          refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds h1) self_mem_nhdsWithin) ?_
          intro r hr; exact ⟨hr.1, hr.2.2⟩
        refine Filter.eventually_of_mem hmem ?_
        intro r hr
        unfold phi
        rw [if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1]), if_neg (by linarith [hr.1])]
      exact ((hasDerivAt_U p (by norm_num : (0 : ℝ) < 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
        h_eq (by unfold phi; rw [if_neg (by linarith), if_neg (by norm_num), if_neg (by linarith)])
    · exact (hasDerivAt_phi hp2 hhM
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht_l), lt_of_le_of_ne ht.2 ht_r⟩).continuousAt.continuousWithinAt

private lemma phi_nonneg {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ phi p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  unfold phi
  split_ifs with h1 h2 h3
  · have hpow : yStar p ^ p ≤ (1 - t) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hdiv := MVal_half_div_one_sub hp2
    have hpos : 0 < MVal p / 2 / (1 - yStar p) := div_pos (by linarith) (by linarith)
    linarith
  · have hanti : AntitoneOn (phiL p) (Set.Icc (1 - yStar p) (1 / 2)) := by
      refine antiOn_of_hasDerivAt_nonpos
        (fun r hr => (hasDerivAt_phiL p (by linarith [hr.1]) (by linarith [hr.2])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_phiL p (by linarith [hr.1]) (by linarith [hr.2]))
        (fun r hr => ?_)
      unfold phiL1
      have h1' : 0 ≤ (1 - alpha p) * (MVal p / 2) / r ^ 2 := by
        have : 0 < 1 - alpha p := by linarith
        have : 0 < r := by linarith [hr.1]
        positivity
      have h2' : 0 ≤ alpha p * p * (1 - r) ^ (p - 1) := by
        have : 0 < 1 - r := by linarith [hr.2]
        have : 0 < (1 - r) ^ (p - 1) := Real.rpow_pos_of_pos this _
        positivity
      have hneg : -(1 - alpha p) * (MVal p / 2) / r ^ 2 = -((1 - alpha p) * (MVal p / 2) / r ^ 2) := by ring
      linarith
    have hle := hanti ⟨by linarith, h2⟩ ⟨by linarith, le_rfl⟩ h2
    rw [phiL_half hp2 hhM] at hle
    linarith
  · have hU := U_nonneg hp2 ⟨by linarith, ht.2⟩
    nlinarith
  · exact U_nonneg hp2 ⟨by linarith, ht.2⟩

private lemma budget_eq {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * (t * phi p t + (1 - t) * phi p (1 - t)) = MVal p := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hU_id : ∀ x : ℝ, 0 < x → x * U p x + (1 - x) * (x ^ p - MVal p / 2) = MVal p / 2 := by
    intro x hx
    unfold U
    have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx
    calc x * (MVal p / x - MVal p / 2 - x ^ (p - 1) + x ^ p) + (1 - x) * (x ^ p - MVal p / 2)
        = MVal p - x * (MVal p / 2) - x * x ^ (p - 1) + x * x ^ p +
            (1 - x) * (x ^ p - MVal p / 2) := by field_simp [hx.ne']
      _ = MVal p / 2 := by rw [hmul]; ring
  have hright : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      2 * (x * phi p x + (1 - x) * phi p (1 - x)) = MVal p := by
    intro x hx
    by_cases hxh : x = 1 / 2
    · subst hxh
      have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h1]
      unfold phi
      rw [if_neg (by linarith), if_pos le_rfl, phiL_half hp2 hhM]
      ring
    · have hx_gt : 1 / 2 < x := lt_of_le_of_ne hx.1 (Ne.symm hxh)
      by_cases hxy : x ≤ yStar p
      · by_cases hxy_eq : x = yStar p
        · subst hxy_eq
          unfold phi
          rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl, if_pos le_rfl,
            show 1 - (1 - yStar p) = yStar p by ring, U_yStar hp2, mul_zero, mul_zero, zero_add]
          have h := MVal_half_div_one_sub hp2
          have h1y : 1 - yStar p ≠ 0 := by linarith
          calc 2 * ((1 - yStar p) * (yStar p ^ p - MVal p / 2))
              = 2 * ((1 - yStar p) * (MVal p / 2 / (1 - yStar p))) := by rw [← h]
            _ = MVal p := by field_simp [h1y]
        · have hx_lt : x < yStar p := lt_of_le_of_ne hxy hxy_eq
          have h1x_pos : 0 < 1 - x := by linarith
          unfold phi
          rw [if_neg (by linarith), if_neg (by linarith), if_pos hxy,
            if_neg (by linarith), if_pos (by linarith)]
          unfold phiL
          rw [show 1 - (1 - x) = x by ring]
          have hu := hU_id x (by linarith)
          calc 2 * (x * (alpha p * U p x) +
                  (1 - x) * ((1 - alpha p) * (MVal p / 2) / (1 - x) +
                    alpha p * (x ^ p - MVal p / 2)))
              = 2 * ((1 - alpha p) * (MVal p / 2) +
                  alpha p * (x * U p x + (1 - x) * (x ^ p - MVal p / 2))) := by
                  field_simp [h1x_pos.ne']; ring
            _ = 2 * ((1 - alpha p) * (MVal p / 2) + alpha p * (MVal p / 2)) := by rw [hu]
            _ = MVal p := by ring
      · push Not at hxy
        unfold phi
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_pos (by linarith), show 1 - (1 - x) = x by ring]
        have hu := hU_id x (by linarith)
        linarith
  by_cases ht' : 1 / 2 ≤ t
  · exact hright t ⟨ht', ht.2⟩
  · have h := hright (1 - t) ⟨by linarith, by linarith [ht.1]⟩
    rw [show 1 - (1 - t) = t by ring, add_comm] at h
    exact h


/-! ### 4. Master inequality `Q_φ(x) = p φ(x) - (x - y) φ'(x) ≥ 0` on `(1 - y, 1)` -/

private def QU (p x : ℝ) : ℝ := p * U p x - (x - yStar p) * U1 p x
private def QU1 (p x : ℝ) : ℝ := (p - 1) * U1 p x - (x - yStar p) * U2 p x

private def gU (p x : ℝ) : ℝ :=
  MVal p * (2 * yStar p - (p + 1) * x) * x ^ (-p) +
    (p - 1) * ((p * yStar p - 1) * x - (p - 2) * yStar p)

private def gU1 (p x : ℝ) : ℝ :=
  MVal p * ((p ^ 2 - 1) * x - 2 * p * yStar p) * x ^ (-p - 1) + (p - 1) * (p * yStar p - 1)

private def gU2 (p x : ℝ) : ℝ :=
  MVal p * p * (p + 1) * (2 * yStar p - (p - 1) * x) * x ^ (-p - 2)

private lemma hasDerivAt_QU (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (QU p) (QU1 p x) x := by
  have h1 := (hasDerivAt_U p hx).const_mul p
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x (yStar p))).mul (hasDerivAt_U1 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [QU1]; ring

private lemma hasDerivAt_gU (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gU p) (gU1 p x) x := by
  have hd_lin1 : HasDerivAt (fun r : ℝ => MVal p * (2 * yStar p - (p + 1) * r))
      (-(MVal p * (p + 1))) x := by
    have h1 := ((hasDerivAt_const x (2 * yStar p)).sub ((hasDerivAt_id x).const_mul (p + 1))).const_mul (MVal p)
    exact h1.congr_deriv (by ring)
  have hd_rp := Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx.ne')
  have hd_t1 := hd_lin1.mul hd_rp
  have hd_lin2 : HasDerivAt (fun r : ℝ => (p - 1) * ((p * yStar p - 1) * r - (p - 2) * yStar p))
      ((p - 1) * (p * yStar p - 1)) x := by
    have h1 := (((hasDerivAt_id x).const_mul (p * yStar p - 1)).sub
      (hasDerivAt_const x ((p - 2) * yStar p))).const_mul (p - 1)
    exact h1.congr_deriv (by ring)
  refine (hd_t1.add hd_lin2).congr_deriv ?_
  have hrp : x * x ^ (-p - 1) = x ^ (-p) := rpow_mul_self_sub_one hx
  dsimp [gU1]
  rw [← hrp]
  ring

private lemma hasDerivAt_gU1 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gU1 p) (gU2 p x) x := by
  have hd_lin1 : HasDerivAt (fun r : ℝ => MVal p * ((p ^ 2 - 1) * r - 2 * p * yStar p))
      (MVal p * (p ^ 2 - 1)) x := by
    have h1 := (((hasDerivAt_id x).const_mul (p ^ 2 - 1)).sub
      (hasDerivAt_const x (2 * p * yStar p))).const_mul (MVal p)
    exact h1.congr_deriv (by ring)
  have hd_rp := Real.hasDerivAt_rpow_const (p := -p - 1) (Or.inl hx.ne')
  have hd_t1 := hd_lin1.mul hd_rp
  have hd_c := hasDerivAt_const x ((p - 1) * (p * yStar p - 1))
  refine (hd_t1.add hd_c).congr_deriv ?_
  have hsub : -p - 1 - 1 = -p - 2 := by ring
  have hrp : x * x ^ (-p - 2) = x ^ (-p - 1) := by
    have := rpow_mul_self_sub_one (a := -p - 1) hx
    rwa [hsub] at this
  dsimp [gU2]
  rw [hsub, ← hrp]
  ring

private lemma QU1_mul_eq_gU (p : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 3 * QU1 p x = x ^ p * gU p x := by
  have hr0 : x ^ p * x ^ (-p) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have hr3 : x ^ 3 * x ^ (p - 3) = x ^ p := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx]; norm_num
  have hr2 : x ^ 3 * x ^ (p - 2) = x * x ^ p := by
    have h1 : x ^ 2 * x ^ (p - 2) = x ^ p := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; norm_num
    calc x ^ 3 * x ^ (p - 2) = x * (x ^ 2 * x ^ (p - 2)) := by ring
      _ = x * x ^ p := by rw [h1]
  have hr1 : x ^ 3 * x ^ (p - 1) = x ^ 2 * x ^ p := by
    have h1 : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx
    calc x ^ 3 * x ^ (p - 1) = x ^ 2 * (x * x ^ (p - 1)) := by ring
      _ = x ^ 2 * x ^ p := by rw [h1]
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx.ne'
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  unfold QU1 U1 U2 gU
  have hlhs : x ^ 3 * ((p - 1) * (-MVal p / x ^ 2 - (p - 1) * x ^ (p - 2) + p * x ^ (p - 1)) -
        (x - yStar p) * (2 * MVal p / x ^ 3 - (p - 1) * (p - 2) * x ^ (p - 3) +
          p * (p - 1) * x ^ (p - 2))) =
      MVal p * (2 * yStar p - (p + 1) * x) -
        (p - 1) ^ 2 * (x ^ 3 * x ^ (p - 2)) + p * (p - 1) * (x ^ 3 * x ^ (p - 1)) +
        (x - yStar p) * (p - 1) * (p - 2) * (x ^ 3 * x ^ (p - 3)) -
        (x - yStar p) * p * (p - 1) * (x ^ 3 * x ^ (p - 2)) := by
    field_simp [hx.ne', hx2, hx3]; ring
  rw [hlhs, hr3, hr2, hr1]
  calc MVal p * (2 * yStar p - (p + 1) * x) -
          (p - 1) ^ 2 * (x * x ^ p) + p * (p - 1) * (x ^ 2 * x ^ p) +
          (x - yStar p) * (p - 1) * (p - 2) * x ^ p -
          (x - yStar p) * p * (p - 1) * (x * x ^ p)
      = MVal p * (2 * yStar p - (p + 1) * x) * (x ^ p * x ^ (-p)) +
          x ^ p * ((p - 1) * ((p * yStar p - 1) * x - (p - 2) * yStar p)) := by rw [hr0]; ring
    _ = x ^ p * (MVal p * (2 * yStar p - (p + 1) * x) * x ^ (-p) +
          (p - 1) * ((p * yStar p - 1) * x - (p - 2) * yStar p)) := by ring

private lemma gU_yStar {p : ℝ} (hp2 : 2 < p) : gU p (yStar p) = 0 := by
  have hy0 : 0 < yStar p := by linarith [yStar_gt_7_10 hp2]
  have h := QU1_mul_eq_gU p hy0
  have hQU1 : QU1 p (yStar p) = 0 := by unfold QU1; rw [U1_yStar hp2]; ring
  rw [hQU1, mul_zero] at h
  have hyp : yStar p ^ p ≠ 0 := (Real.rpow_pos_of_pos hy0 p).ne'
  exact (mul_eq_zero.mp h.symm).resolve_left hyp

private lemma gU1_yStar_pos {p : ℝ} (hp2 : 2 < p) : 0 < gU1 p (yStar p) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y_pos : 0 < 2 - yStar p := by linarith
  have hyq := yStar_eq hp2
  have hrp : yStar p ^ p * yStar p ^ (-p) = 1 := by
    rw [← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero]
  have hrp1 : yStar p * yStar p ^ (-p - 1) = yStar p ^ (-p) := rpow_mul_self_sub_one hy_pos
  have hMyp : MVal p * yStar p ^ (-p) = 2 * (1 - yStar p) / (2 - yStar p) := by
    unfold MVal c2
    calc 2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p * yStar p ^ (-p)
        = 2 * ((1 - yStar p) / (2 - yStar p)) * (yStar p ^ p * yStar p ^ (-p)) := by ring
      _ = 2 * (1 - yStar p) / (2 - yStar p) := by rw [hrp]; ring
  have hid : (2 - yStar p) * gU1 p (yStar p) =
      (p - 2) * ((4 - 3 * yStar p) * p - yStar p) := by
    unfold gU1
    have h1 : MVal p * ((p ^ 2 - 1) * yStar p - 2 * p * yStar p) * yStar p ^ (-p - 1) =
        (MVal p * yStar p ^ (-p)) * (p ^ 2 - 2 * p - 1) := by
      rw [← hrp1]; ring
    rw [h1, hMyp]
    have h2 : (2 - yStar p) * (2 * (1 - yStar p) / (2 - yStar p) * (p ^ 2 - 2 * p - 1) +
          (p - 1) * (p * yStar p - 1)) =
        2 * (1 - yStar p) * (p ^ 2 - 2 * p - 1) + (2 - yStar p) * (p - 1) * (p * yStar p - 1) := by
      field_simp [h2y_pos.ne']
    rw [h2]
    nlinarith [hyq]
  have hfac : 0 < (4 - 3 * yStar p) * p - yStar p := by nlinarith
  have hrhs : 0 < (p - 2) * ((4 - 3 * yStar p) * p - yStar p) := by nlinarith
  nlinarith

private lemma gU_one_pos {p : ℝ} (hp2 : 2 < p) : 0 < gU p 1 := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hy_pos : 0 < yStar p := by linarith
  have h2y_pos : 0 < 2 - yStar p := by linarith
  have hyq := yStar_eq hp2
  have hg1 : gU p 1 = (p - 1) * (2 * yStar p - 1) - MVal p * (p + 1 - 2 * yStar p) := by
    unfold gU; rw [Real.one_rpow]; ring
  have hyp_lt : yStar p ^ p < yStar p ^ 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hy_pos hy1 hp2
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hM_lt : (2 - yStar p) * MVal p < 2 * (1 - yStar p) * yStar p ^ 2 := by
    unfold MVal c2
    have heq : (2 - yStar p) * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p) =
        2 * (1 - yStar p) * yStar p ^ p := by field_simp [h2y_pos.ne']
    rw [heq]
    nlinarith
  have hcoeff_pos : 0 < p + 1 - 2 * yStar p := by linarith
  have hbound : (2 - yStar p) * gU p 1 >
      (p - 2) * ((2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2) +
      ((2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2 * (3 - 2 * yStar p)) := by
    rw [hg1]
    have hmul : (2 - yStar p) * MVal p * (p + 1 - 2 * yStar p) <
        2 * (1 - yStar p) * yStar p ^ 2 * (p + 1 - 2 * yStar p) := by nlinarith
    linarith
  have hc1 : 0 < (2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2 := by
    have hid : (2 - yStar p) * (2 * yStar p - 1) - 2 * (1 - yStar p) * yStar p ^ 2 =
        2 * yStar p * (yStar p - 1) ^ 2 + (3 * yStar p - 2) := by ring
    rw [hid]
    have : 0 ≤ 2 * yStar p * (yStar p - 1) ^ 2 := by positivity
    linarith
  have hc2 : 0 < (2 - yStar p) * (2 * yStar p - 1) -
      2 * (1 - yStar p) * yStar p ^ 2 * (3 - 2 * yStar p) := by
    set z : ℝ := 1 - yStar p
    have hz0 : 0 < z := by dsimp [z]; linarith
    have hz1 : z < 1 := by dsimp [z]; linarith
    have hquad_z : 0 < 1 - 3 * z - 2 * z ^ 2 := by
      have h1 : 2 * z * (1 + z) < p * z * (1 + z) := by nlinarith
      have h2 : p * z * (1 + z) = 1 - z := by dsimp [z]; linarith [hyq]
      linarith
    have hid : (2 - yStar p) * (2 * yStar p - 1) -
        2 * (1 - yStar p) * yStar p ^ 2 * (3 - 2 * yStar p) =
        (1 - 3 * z - 2 * z ^ 2) + 2 * z ^ 3 * (3 - 2 * z) := by dsimp [z]; ring
    rw [hid]
    have : 0 < 2 * z ^ 3 * (3 - 2 * z) := by
      have : 0 < 3 - 2 * z := by linarith
      positivity
    linarith
  have htot : 0 < (2 - yStar p) * gU p 1 := by nlinarith
  nlinarith

private lemma QU_half_pos {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p) :
    0 < QU p (1 / 2) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hh_pos : 0 < hVal p := Real.rpow_pos_of_pos (by norm_num) p
  have hformula : QU p (1 / 2) =
      MVal p * (3 / 2 * p + 2 - 4 * yStar p) - hVal p * (2 + 2 * (p - 2) * yStar p) := by
    unfold QU; rw [U_half, U1_half]; ring
  rw [hformula]
  have hA_pos : 0 < 3 / 2 * p + 2 - 4 * yStar p := by linarith
  have hB_pos : 0 < 2 + 2 * (p - 2) * yStar p := by nlinarith
  by_cases hp1 : p ≤ 12 / 5
  · have hy34 : yStar p ≤ 3 / 4 := by
      by_contra hgt; push Not at hgt
      have hP := (lt_yStar_iff hp2 (by norm_num)).mp hgt
      unfold PQuad at hP; linarith
    have hAB : 2 + 2 * (p - 2) * yStar p ≤ 3 / 2 * p + 2 - 4 * yStar p := by nlinarith
    nlinarith
  · push Not at hp1
    by_cases hp3 : 3 ≤ p
    · have h43 : 3 * (2 + 2 * (p - 2) * yStar p) < 4 * (3 / 2 * p + 2 - 4 * yStar p) := by
        have h2y : 0 < 2 - yStar p := by linarith
        have hid : (2 - yStar p) * (4 * (3 / 2 * p + 2 - 4 * yStar p) -
              3 * (2 + 2 * (p - 2) * yStar p)) =
            3 + (2 * yStar p - 1) ^ 2 + 6 * (p * (1 - yStar p) * (2 - yStar p) - yStar p) := by ring
        rw [yStar_eq hp2, sub_self, mul_zero, add_zero] at hid
        nlinarith [sq_nonneg (2 * yStar p - 1)]
      have hM3 : (4 / 3 : ℝ) * hVal p < MVal p := by
        have h32 : (3 / 2 : ℝ) ^ (3 : ℝ) ≤ (3 / 2 : ℝ) ^ p :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hp3
        have h32' : (3 / 2 : ℝ) ^ (3 : ℝ) = 27 / 8 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        rw [h32'] at h32
        nlinarith [MVal_ge_c2_three_fourths hp2]
      nlinarith
    · push Not at hp3
      by_cases hp27 : p ≤ 27 / 10
      · have hy77 : yStar p < 77 / 100 := by
          rw [yStar_lt_iff hp2 (by norm_num)]
          unfold PQuad; linarith
        have hratio : 2 + 2 * (p - 2) * yStar p < (21 / 20 : ℝ) * (3 / 2 * p + 2 - 4 * yStar p) := by
          nlinarith
        have h32_125 : (21 / 8 : ℝ) < (3 / 2 : ℝ) ^ (12 / 5 : ℝ) := by
          by_contra hle; push Not at hle
          have h5 : ((3 / 2 : ℝ) ^ (12 / 5 : ℝ)) ^ (5 : ℕ) ≤ (21 / 8 : ℝ) ^ (5 : ℕ) :=
            pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 5
          have h5' : ((3 / 2 : ℝ) ^ (12 / 5 : ℝ)) ^ (5 : ℕ) = (3 / 2 : ℝ) ^ (12 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
              show (12 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h5'] at h5; norm_num at h5
        have h32_p : (21 / 8 : ℝ) < (3 / 2 : ℝ) ^ p :=
          h32_125.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1.le)
        have hM21 : (21 / 20 : ℝ) * hVal p < MVal p := by
          nlinarith [MVal_ge_c2_three_fourths hp2]
        nlinarith
      · push Not at hp27
        have hy45 : yStar p < 4 / 5 := by
          rw [yStar_lt_iff hp2 (by norm_num)]
          unfold PQuad; linarith
        have hratio : 2 + 2 * (p - 2) * yStar p < (29 / 25 : ℝ) * (3 / 2 * p + 2 - 4 * yStar p) := by
          nlinarith
        have h32_83 : (29 / 10 : ℝ) < (3 / 2 : ℝ) ^ (8 / 3 : ℝ) := by
          by_contra hle; push Not at hle
          have h3 : ((3 / 2 : ℝ) ^ (8 / 3 : ℝ)) ^ (3 : ℕ) ≤ (29 / 10 : ℝ) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 3
          have h3' : ((3 / 2 : ℝ) ^ (8 / 3 : ℝ)) ^ (3 : ℕ) = (3 / 2 : ℝ) ^ (8 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
              show (8 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h3'] at h3; norm_num at h3
        have h32_p : (29 / 10 : ℝ) < (3 / 2 : ℝ) ^ p :=
          h32_83.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have hM29 : (29 / 25 : ℝ) * hVal p < MVal p := by
          nlinarith [MVal_ge_c2_three_fourths hp2]
        nlinarith

private lemma gU1_strictMono_left {p a b : ℝ} (hp2 : 2 < p)
    (ha : 0 < a) (hb : b ≤ 2 * yStar p / (p - 1)) :
    StrictMonoOn (gU1 p) (Set.Icc a b) := by
  refine strictMonoOn_of_hasDerivAt_pos
    (fun r hr => (hasDerivAt_gU1 p (by linarith [hr.1])).continuousAt.continuousWithinAt)
    (fun r hr => hasDerivAt_gU1 p (by linarith [hr.1]))
    (fun r hr => ?_)
  have hr0 : 0 < r := by linarith [hr.1]
  have hM := MVal_pos hp2
  have hrp : 0 < r ^ (-p - 2) := Real.rpow_pos_of_pos hr0 _
  have hlin : 0 < 2 * yStar p - (p - 1) * r := by
    have hlt : r < 2 * yStar p / (p - 1) := lt_of_lt_of_le hr.2 hb
    have hp1 : 0 < p - 1 := by linarith
    rw [lt_div_iff₀ hp1] at hlt
    linarith
  unfold gU2
  positivity

private lemma gU1_strictAnti_right {p a b : ℝ} (hp2 : 2 < p)
    (ha : 2 * yStar p / (p - 1) ≤ a) :
    StrictAntiOn (gU1 p) (Set.Icc a b) := by
  have hc0 : 0 < 2 * yStar p / (p - 1) :=
    div_pos (by linarith [yStar_gt_7_10 hp2]) (by linarith)
  refine strictAntiOn_of_hasDerivAt_neg
    (fun r hr => (hasDerivAt_gU1 p (by linarith [hr.1])).continuousAt.continuousWithinAt)
    (fun r hr => hasDerivAt_gU1 p (by linarith [hr.1]))
    (fun r hr => ?_)
  have hr0 : 0 < r := by linarith [hr.1]
  have hM := MVal_pos hp2
  have hrp : 0 < r ^ (-p - 2) := Real.rpow_pos_of_pos hr0 _
  have hlin : 2 * yStar p - (p - 1) * r < 0 := by
    have hgt : 2 * yStar p / (p - 1) < r := lt_of_le_of_lt ha hr.1
    have hp1 : 0 < p - 1 := by linarith
    rw [div_lt_iff₀ hp1] at hgt
    linarith
  unfold gU2
  have hpos : 0 < MVal p * p * (p + 1) := by positivity
  have h1 : MVal p * p * (p + 1) * (2 * yStar p - (p - 1) * r) < 0 := by nlinarith
  nlinarith

private lemma gU1_pos_between {p a b t : ℝ} (hp2 : 2 < p) (ha : 0 < a)
    (ht : t ∈ Set.Ioo a b)
    (hend : (0 < gU1 p a ∧ 0 ≤ gU1 p b) ∨ (0 ≤ gU1 p a ∧ 0 < gU1 p b)) :
    0 < gU1 p t := by
  set c₀ : ℝ := 2 * yStar p / (p - 1)
  by_cases htc : t ≤ c₀
  · have hm := gU1_strictMono_left hp2 ha htc
    have hlt := hm ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · push Not at htc
    have hm := gU1_strictAnti_right hp2 (b := b) htc.le
    have hlt := hm ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith

private lemma QU_nonneg {p x : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : 0 ≤ QU p x := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hQU_y : QU p (yStar p) = 0 := by unfold QU; rw [U_yStar hp2]; ring
  by_cases hxy : yStar p ≤ x
  · -- Right side [y, 1]: show gU ≥ 0 on [y, 1], hence QU' ≥ 0, hence QU x ≥ QU y = 0
    have hg_nonneg : ∀ r ∈ Set.Icc (yStar p) 1, 0 ≤ gU p r := by
      have hg_cont : ContinuousOn (gU p) (Set.Icc (yStar p) 1) := fun r hr =>
        (hasDerivAt_gU p (by linarith [hr.1])).continuousAt.continuousWithinAt
      obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨yStar p, le_rfl, hy1.le⟩ hg_cont
      have hr₀_ge : 0 ≤ gU p r₀ := by
        by_cases hl : r₀ = yStar p
        · rw [hl, gU_yStar hp2]
        · by_cases hr : r₀ = 1
          · rw [hr]; exact (gU_one_pos hp2).le
          · exfalso
            have hoo : r₀ ∈ Set.Ioo (yStar p) 1 :=
              ⟨lt_of_le_of_ne hr₀_mem.1 (Ne.symm hl), lt_of_le_of_ne hr₀_mem.2 hr⟩
            have hloc : IsLocalMin (gU p) r₀ := hr₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
            have hg1_0 : gU1 p r₀ = 0 := hloc.hasDerivAt_eq_zero (hasDerivAt_gU p (by linarith [hoo.1]))
            have hmono : StrictMonoOn (gU p) (Set.Icc (yStar p) r₀) :=
              strictMonoOn_of_hasDerivAt_pos (hg_cont.mono (Set.Icc_subset_Icc le_rfl hr₀_mem.2))
                (fun r hr => hasDerivAt_gU p (by linarith [hr.1]))
                (fun r hr => gU1_pos_between hp2 (by linarith) hr
                  (Or.inl ⟨gU1_yStar_pos hp2, hg1_0.ge⟩))
            have hlt := hmono ⟨le_rfl, hoo.1.le⟩ ⟨hoo.1.le, le_rfl⟩ hoo.1
            have hle : gU p r₀ ≤ gU p (yStar p) := hr₀_min ⟨le_rfl, hy1.le⟩
            linarith
      intro r hr
      exact hr₀_ge.trans (hr₀_min hr)
    have hQU_mono : MonotoneOn (QU p) (Set.Icc (yStar p) 1) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun r hr => (hasDerivAt_QU p (by linarith [hr.1])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_QU p (by linarith [hr.1]))
        (fun r hr => ?_)
      have hr0 : 0 < r := by linarith [hr.1]
      have hmul := QU1_mul_eq_gU p hr0
      have hg := hg_nonneg r ⟨hr.1.le, hr.2.le⟩
      have hr3 : 0 < r ^ 3 := by positivity
      have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
      nlinarith
    have := hQU_mono ⟨le_rfl, hy1.le⟩ ⟨hxy, hx.2⟩ hxy
    linarith
  · -- Left side [1/2, y]: interior minimizer x₀ gives gU x₀ = 0 ⇒ gU ≤ 0 on [x₀, y] ⇒ QU y ≤ QU x₀
    push Not at hxy
    have hQU_cont : ContinuousOn (QU p) (Set.Icc (1 / 2) (yStar p)) := fun r hr =>
      (hasDerivAt_QU p (by linarith [hr.1])).continuousAt.continuousWithinAt
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨yStar p, by linarith, le_rfl⟩ hQU_cont
    have hx₀_ge : 0 ≤ QU p x₀ := by
      by_cases hl : x₀ = 1 / 2
      · rw [hl]; exact (QU_half_pos hp2 hhM).le
      · by_cases hr : x₀ = yStar p
        · rw [hr, hQU_y]
        · have hoo : x₀ ∈ Set.Ioo (1 / 2) (yStar p) :=
            ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hl), lt_of_le_of_ne hx₀_mem.2 hr⟩
          have hloc : IsLocalMin (QU p) x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
          have hQU1_0 : QU1 p x₀ = 0 := hloc.hasDerivAt_eq_zero (hasDerivAt_QU p (by linarith [hoo.1]))
          have hg_x₀ : gU p x₀ = 0 := by
            have h := QU1_mul_eq_gU p (x := x₀) (by linarith [hoo.1])
            rw [hQU1_0, mul_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (Real.rpow_pos_of_pos (by linarith [hoo.1]) p).ne'
          have hg_nonpos : ∀ r ∈ Set.Icc x₀ (yStar p), gU p r ≤ 0 := by
            have hg_cont : ContinuousOn (gU p) (Set.Icc x₀ (yStar p)) := fun r hr =>
              (hasDerivAt_gU p (by linarith [hr.1, hoo.1])).continuousAt.continuousWithinAt
            obtain ⟨z, hz_mem, hz_max⟩ :=
              isCompact_Icc.exists_isMaxOn ⟨x₀, le_rfl, hoo.2.le⟩ hg_cont
            have hz_le : gU p z ≤ 0 := by
              by_cases hzl : z = x₀
              · rw [hzl, hg_x₀]
              · by_cases hzr : z = yStar p
                · rw [hzr, gU_yStar hp2]
                · exfalso
                  have hzoo : z ∈ Set.Ioo x₀ (yStar p) :=
                    ⟨lt_of_le_of_ne hz_mem.1 (Ne.symm hzl), lt_of_le_of_ne hz_mem.2 hzr⟩
                  have hzloc : IsLocalMax (gU p) z := hz_max.isLocalMax (Icc_mem_nhds hzoo.1 hzoo.2)
                  have hg1_z : gU1 p z = 0 :=
                    hzloc.hasDerivAt_eq_zero (hasDerivAt_gU p (by linarith [hzoo.1, hoo.1]))
                  have hmono : StrictMonoOn (gU p) (Set.Icc z (yStar p)) :=
                    strictMonoOn_of_hasDerivAt_pos (hg_cont.mono (Set.Icc_subset_Icc hz_mem.1 le_rfl))
                      (fun r hr => hasDerivAt_gU p (by linarith [hr.1, hzoo.1, hoo.1]))
                      (fun r hr => gU1_pos_between hp2 (by linarith [hzoo.1, hoo.1]) hr
                        (Or.inr ⟨hg1_z.ge, gU1_yStar_pos hp2⟩))
                  have hlt := hmono ⟨le_rfl, hzoo.2.le⟩ ⟨hzoo.2.le, le_rfl⟩ hzoo.2
                  have hle : gU p (yStar p) ≤ gU p z := hz_max ⟨hoo.2.le, le_rfl⟩
                  linarith
            intro r hr
            exact (hz_max hr).trans hz_le
          have hanti : AntitoneOn (QU p) (Set.Icc x₀ (yStar p)) := by
            refine antiOn_of_hasDerivAt_nonpos
              (hQU_cont.mono (Set.Icc_subset_Icc hx₀_mem.1 le_rfl))
              (fun r hr => hasDerivAt_QU p (by linarith [hr.1, hoo.1]))
              (fun r hr => ?_)
            have hr0 : 0 < r := by linarith [hr.1, hoo.1]
            have hmul := QU1_mul_eq_gU p hr0
            have hg := hg_nonpos r ⟨hr.1.le, hr.2.le⟩
            have hr3 : 0 < r ^ 3 := by positivity
            have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
            nlinarith
          have hle := hanti ⟨le_rfl, hoo.2.le⟩ ⟨hoo.2.le, le_rfl⟩ hoo.2.le
          linarith
    exact hx₀_ge.trans (hx₀_min ⟨hx.1, hxy.le⟩)

/-! ### 4B. `Q_L(x) = p φL(x) - (x - y) φL'(x) ≥ 0` on `[1 - y, 1/2]` -/

private def QL (p x : ℝ) : ℝ := p * phiL p x - (x - yStar p) * phiL1 p x

private def QL1 (p x : ℝ) : ℝ :=
  (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * x) / x ^ 3 -
    alpha p * p * (p - 1) * (1 - yStar p) * (1 - x) ^ (p - 2)

private def psiL (p x : ℝ) : ℝ :=
  (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * x) -
    alpha p * p * (p - 1) * (1 - yStar p) * x ^ 3 * (1 - x) ^ (p - 2)

private lemma QL_eq (p : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    QL p x = (1 - alpha p) * (MVal p / 2) * ((p + 1) * x - yStar p) / x ^ 2 +
      alpha p * p * ((1 - yStar p) * (1 - x) ^ (p - 1) - MVal p / 2) := by
  have hrp : (1 - x) * (1 - x) ^ (p - 1) = (1 - x) ^ p :=
    rpow_mul_self_sub_one (sub_pos.mpr hx1)
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
  unfold QL phiL phiL1
  calc p * ((1 - alpha p) * (MVal p / 2) / x + alpha p * ((1 - x) ^ p - MVal p / 2)) -
          (x - yStar p) * (-(1 - alpha p) * (MVal p / 2) / x ^ 2 -
            alpha p * p * (1 - x) ^ (p - 1))
      = (1 - alpha p) * (MVal p / 2) * ((p + 1) * x - yStar p) / x ^ 2 +
          alpha p * p * ((1 - x) ^ p + (x - yStar p) * (1 - x) ^ (p - 1) - MVal p / 2) := by
            field_simp [hx0.ne', hx2]; ring
    _ = (1 - alpha p) * (MVal p / 2) * ((p + 1) * x - yStar p) / x ^ 2 +
          alpha p * p * ((1 - yStar p) * (1 - x) ^ (p - 1) - MVal p / 2) := by
            rw [← hrp]; ring

private lemma hasDerivAt_QL (p : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (QL p) (QL1 p x) x := by
  let f : ℝ → ℝ := fun r =>
    (1 - alpha p) * (MVal p / 2) * ((p + 1) / r - yStar p / r ^ 2) +
      alpha p * p * ((1 - yStar p) * (1 - r) ^ (p - 1) - MVal p / 2)
  have hfeq : QL p =ᶠ[nhds x] f := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) ?_
    intro r hr
    rw [QL_eq p hr.1 hr.2]
    dsimp [f]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
    field_simp [hr.1.ne', hr2]
  have hd1 := ((hasDerivAt_const_div (p + 1) hx0.ne').sub
    (hasDerivAt_const_div_pow (yStar p) 2 hx0.ne')).const_mul ((1 - alpha p) * (MVal p / 2))
  have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  have hd2 := (((hsub.rpow_const (p := p - 1) (Or.inl (sub_pos.mpr hx1).ne')).const_mul
    (1 - yStar p)).sub (hasDerivAt_const x (MVal p / 2))).const_mul (alpha p * p)
  have hfd : HasDerivAt f (QL1 p x) x := by
    refine (hd1.add hd2).congr_deriv ?_
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0.ne'
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    dsimp [QL1]
    rw [show p - 1 - 1 = p - 2 by ring]
    field_simp [hx0.ne', hx2, hx3]; ring
  exact hfd.congr_of_eventuallyEq hfeq

private lemma QL1_mul_eq_psiL (p : ℝ) {x : ℝ} (hx0 : 0 < x) :
    x ^ 3 * QL1 p x = psiL p x := by
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0.ne'
  unfold QL1 psiL
  field_simp [hx3]

private lemma QL_nonneg {p x : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (hx : x ∈ Set.Icc (1 - yStar p) (1 / 2)) : 0 ≤ QL p x := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  have hQL_cont : ContinuousOn (QL p) (Set.Icc (1 - yStar p) (1 / 2)) := fun r hr =>
    (hasDerivAt_QL p (by linarith [hr.1]) (by linarith [hr.2])).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1 / 2, by linarith, le_rfl⟩ hQL_cont
  have hx₀_ge : 0 ≤ QL p x₀ := by
    by_cases hr : x₀ = 1 / 2
    · rw [hr]
      have h1 : QL p (1 / 2) = alpha p * QU p (1 / 2) := by
        unfold QL QU
        rw [phiL_half hp2 hhM, ← alpha_mul_U_half hp2 hhM, phiL1_half hp2 hhM]
        ring
      rw [h1]
      have := QU_half_pos hp2 hhM
      nlinarith
    · by_cases hl : x₀ = 1 - yStar p
      · rw [hl, QL_eq p (by linarith) (by linarith)]
        have hyq := yStar_eq hp2
        have h1y_pos : 0 < 1 - yStar p := by linarith
        have h2y_pos : 0 < 2 - yStar p := by linarith
        have ht1_num : (2 - yStar p) * ((p + 1) * (1 - yStar p) - yStar p) =
            2 * (1 - yStar p) ^ 2 := by nlinarith [hyq]
        have ht1_pos : 0 < (p + 1) * (1 - yStar p) - yStar p := by nlinarith
        have hterm1 : 0 < (1 - alpha p) * (MVal p / 2) *
            ((p + 1) * (1 - yStar p) - yStar p) / (1 - yStar p) ^ 2 := by
          have : 0 < 1 - alpha p := by linarith
          positivity
        have ht2_pos : 0 < (1 - yStar p) * (1 - (1 - yStar p)) ^ (p - 1) - MVal p / 2 := by
          rw [show 1 - (1 - yStar p) = yStar p by ring]
          have hmul : yStar p * yStar p ^ (p - 1) = yStar p ^ p :=
            rpow_mul_self_sub_one (by linarith)
          have hM_eq : (2 - yStar p) * (MVal p / 2) = (1 - yStar p) * yStar p ^ p := by
            unfold MVal c2; field_simp [h2y_pos.ne']
          have hdiff : (2 - yStar p) * ((1 - yStar p) * yStar p ^ (p - 1) - MVal p / 2) =
              2 * (1 - yStar p) ^ 2 * yStar p ^ (p - 1) := by
            rw [mul_sub, hM_eq, ← hmul]; ring
          have hrhs : 0 < 2 * (1 - yStar p) ^ 2 * yStar p ^ (p - 1) := by
            have : 0 < yStar p ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
            positivity
          nlinarith
        have hterm2 : 0 < alpha p * p * ((1 - yStar p) * (1 - (1 - yStar p)) ^ (p - 1) - MVal p / 2) := by
          positivity
        linarith
      · exfalso
        have hoo : x₀ ∈ Set.Ioo (1 - yStar p) (1 / 2) :=
          ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hl), lt_of_le_of_ne hx₀_mem.2 hr⟩
        have hloc : IsLocalMin (QL p) x₀ := hx₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
        have hQL1_0 : QL1 p x₀ = 0 :=
          hloc.hasDerivAt_eq_zero (hasDerivAt_QL p (by linarith [hoo.1]) (by linarith [hoo.2]))
        have hpsi_0 : psiL p x₀ = 0 := by
          rw [← QL1_mul_eq_psiL p (by linarith [hoo.1]), hQL1_0, mul_zero]
        have hpsi_neg_of_ge : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 2 * yStar p / (p + 1) ≤ t → psiL p t < 0 := by
          intro t ht hge
          unfold psiL
          have h1 : 2 * yStar p - (p + 1) * t ≤ 0 := by
            rw [div_le_iff₀ (by linarith : 0 < p + 1)] at hge; linarith
          have hterm1 : (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * t) ≤ 0 := by
            have hpos : 0 < (1 - alpha p) * (MVal p / 2) := by
              have : 0 < 1 - alpha p := by linarith
              positivity
            nlinarith
          have hterm2 : 0 < alpha p * p * (p - 1) * (1 - yStar p) * t ^ 3 * (1 - t) ^ (p - 2) := by
            have : 0 < 1 - t := by linarith [ht.2]
            have : 0 < (1 - t) ^ (p - 2) := Real.rpow_pos_of_pos this _
            have : 0 < t := ht.1
            have : 0 < 1 - yStar p := by linarith
            have : 0 < p - 1 := by linarith
            positivity
          linarith
        have hx₀_lt_c : x₀ < 2 * yStar p / (p + 1) := by
          by_contra hge; push Not at hge
          linarith [hpsi_neg_of_ge x₀ ⟨by linarith [hoo.1], by linarith [hoo.2]⟩ hge]
        have hpsi_santi : ∀ b ≤ min (1 / 2) (2 * yStar p / (p + 1)),
            StrictAntiOn (psiL p) (Set.Icc x₀ b) := by
          intro b hb
          have hd_psi : ∀ r ∈ Set.Ioo x₀ b, HasDerivAt (psiL p)
              (-(1 - alpha p) * (MVal p / 2) * (p + 1) -
                alpha p * p * (p - 1) * (1 - yStar p) * r ^ 2 * (1 - r) ^ (p - 3) * (3 - (p + 1) * r)) r := by
            intro r hr
            have hr0 : 0 < r := by linarith [hr.1, hoo.1]
            have hr1 : r < 1 := by linarith [hr.2, le_trans hb (min_le_left _ _)]
            have hd1 : HasDerivAt (fun t : ℝ => (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * t))
                (-(1 - alpha p) * (MVal p / 2) * (p + 1)) r := by
              have h := ((hasDerivAt_const r (2 * yStar p)).sub
                ((hasDerivAt_id r).const_mul (p + 1))).const_mul ((1 - alpha p) * (MVal p / 2))
              exact h.congr_deriv (by ring)
            have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) r :=
              ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
            have hd_prod := ((hasDerivAt_pow 3 r).const_mul
              (alpha p * p * (p - 1) * (1 - yStar p))).mul
              (hsub.rpow_const (p := p - 2) (Or.inl (sub_pos.mpr hr1).ne'))
            refine (hd1.sub hd_prod).congr_deriv ?_
            have hsub_e : p - 2 - 1 = p - 3 := by ring
            have hrp : (1 - r) * (1 - r) ^ (p - 3) = (1 - r) ^ (p - 2) := by
              have := rpow_mul_self_sub_one (a := p - 2) (sub_pos.mpr hr1)
              rwa [hsub_e] at this
            rw [hsub_e, ← hrp]; ring
          have hcont_psi : ContinuousOn (psiL p) (Set.Icc x₀ b) := by
            intro r hr
            have hr0 : 0 < r := by linarith [hr.1, hoo.1]
            have hr1 : r < 1 := by linarith [hr.2, le_trans hb (min_le_left _ _)]
            have hc1 : ContinuousAt (fun t : ℝ => (1 - alpha p) * (MVal p / 2) * (2 * yStar p - (p + 1) * t)) r :=
              continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
            have hc2 : ContinuousAt (fun t : ℝ => alpha p * p * (p - 1) * (1 - yStar p) * t ^ 3 * (1 - t) ^ (p - 2)) r :=
              (continuousAt_const.mul (continuousAt_id.pow 3)).mul
                ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr hr1).ne'))
            exact (hc1.sub hc2).continuousWithinAt
          refine strictAntiOn_of_hasDerivAt_neg hcont_psi hd_psi (fun r hr => ?_)
          have hr0 : 0 < r := by linarith [hr.1, hoo.1]
          have hr1 : r < 1 := by linarith [hr.2, le_trans hb (min_le_left _ _)]
          have hrc : r < 2 * yStar p / (p + 1) := lt_of_lt_of_le hr.2 (le_trans hb (min_le_right _ _))
          have h3pos : 0 < 3 - (p + 1) * r := by
            rw [lt_div_iff₀ (by linarith : 0 < p + 1)] at hrc; linarith
          have ht1 : 0 < (1 - alpha p) * (MVal p / 2) * (p + 1) := by
            have : 0 < 1 - alpha p := by linarith
            positivity
          have ht2 : 0 < alpha p * p * (p - 1) * (1 - yStar p) * r ^ 2 *
              (1 - r) ^ (p - 3) * (3 - (p + 1) * r) := by
            have : 0 < 1 - yStar p := by linarith
            have : 0 < p - 1 := by linarith
            have : 0 < (1 - r) ^ (p - 3) := Real.rpow_pos_of_pos (sub_pos.mpr hr1) _
            positivity
          linarith
        have hQL1_neg : ∀ t ∈ Set.Ioo x₀ (1 / 2), QL1 p t < 0 := by
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1, hoo.1]
          have hpsi_t : psiL p t < 0 := by
            by_cases htc : t ≤ 2 * yStar p / (p + 1)
            · have hm := hpsi_santi t (le_min ht.2.le htc)
              have hlt := hm ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
              linarith
            · push Not at htc
              exact hpsi_neg_of_ge t ⟨ht0, by linarith [ht.2]⟩ htc.le
          have hmul := QL1_mul_eq_psiL p ht0
          have ht3 : 0 < t ^ 3 := by positivity
          nlinarith
        have hanti := strictAntiOn_of_hasDerivAt_neg
          (hQL_cont.mono (Set.Icc_subset_Icc hx₀_mem.1 le_rfl))
          (fun t ht => hasDerivAt_QL p (by linarith [ht.1, hoo.1]) (by linarith [ht.2]))
          hQL1_neg
        have hlt := hanti ⟨le_rfl, hoo.2.le⟩ ⟨hoo.2.le, le_rfl⟩ hoo.2
        have hle : QL p x₀ ≤ QL p (1 / 2) := hx₀_min ⟨by linarith, le_rfl⟩
        linarith
  exact hx₀_ge.trans (hx₀_min hx)

private lemma Q_phi_nonneg {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Ioo (1 - yStar p) 1) :
    0 ≤ p * phi p t - (t - yStar p) * phi1 p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  obtain ⟨ha0, _⟩ := alpha_bounds hp2 hhM
  unfold phi phi1
  rw [if_neg (by linarith [ht.1])]
  split_ifs with h1 h2
  · exact QL_nonneg hp2 hhM ⟨ht.1.le, h1⟩
  · have hQU := QU_nonneg hp2 hhM ⟨by linarith, ht.2.le⟩
    unfold QU at hQU
    have heq : p * (alpha p * U p t) - (t - yStar p) * (alpha p * U1 p t) =
        alpha p * (p * U p t - (t - yStar p) * U1 p t) := by ring
    rw [heq]; nlinarith
  · exact QU_nonneg hp2 hhM ⟨by linarith, ht.2.le⟩

/-! ### 5. Three elementary 1-variable boundary lemmas (`cond_y`, `E3`, `E4`) -/

private lemma cond_y {p s : ℝ} (hp2 : 2 < p) (hs : s ∈ Set.Icc (yStar p) 1) :
    (s + yStar p - 1) ^ p ≤ U p s + (yStar p ^ p - MVal p / 2) := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  let cy : ℝ → ℝ := fun r => U p r + yStar p ^ p - MVal p / 2 - (r + yStar p - 1) ^ p
  let cy1 : ℝ → ℝ := fun r => U1 p r - p * (r + yStar p - 1) ^ (p - 1)
  have hderiv : ∀ r ∈ Set.Icc (yStar p) 1, HasDerivAt cy (cy1 r) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hsy : 0 < r + yStar p - 1 := by linarith [hr.1]
    have h1 := ((hasDerivAt_U p hr0).add (hasDerivAt_const r (yStar p ^ p))).sub
      (hasDerivAt_const r (MVal p / 2))
    have hsub : HasDerivAt (fun t : ℝ => t + yStar p - 1) 1 r :=
      (((hasDerivAt_id r).add (hasDerivAt_const r (yStar p))).sub
        (hasDerivAt_const r (1 : ℝ))).congr_deriv (by norm_num)
    have h2 := hsub.rpow_const (p := p) (Or.inl hsy.ne')
    refine (h1.sub h2).congr_deriv ?_
    dsimp [cy1]; ring
  have hanti : AntitoneOn cy (Set.Icc (yStar p) 1) := by
    refine antiOn_of_hasDerivAt_nonpos
      (fun r hr => (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr => hderiv r ⟨hr.1.le, hr.2.le⟩)
      (fun r hr => ?_)
    have hr0 : 0 < r := by linarith [hr.1]
    have hsy0 : 0 < r + yStar p - 1 := by linarith [hr.1]
    have hlt_end : r + yStar p - 1 < r := by linarith
    have hmvt_cont : ContinuousOn (fun u : ℝ => u ^ (p - 1)) (Set.Icc (r + yStar p - 1) r) :=
      fun u hu => (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (by linarith [hu.1]))).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (p - 1))
      (fun u => (p - 1) * u ^ (p - 1 - 1)) hlt_end hmvt_cont
      (fun u hu => Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (by linarith [hu.1])))
    rw [show r - (r + yStar p - 1) = 1 - yStar p by ring, show p - 1 - 1 = p - 2 by ring] at hslope
    have hξ_le : ξ ^ (p - 2) ≤ r ^ (p - 2) :=
      Real.rpow_le_rpow (by linarith [hξ.1]) hξ.2.le (by linarith)
    have h1y_pos : 0 < 1 - yStar p := by linarith
    have hdiff : r ^ (p - 1) - (r + yStar p - 1) ^ (p - 1) ≤ (p - 1) * (1 - yStar p) * r ^ (p - 2) := by
      have heq := div_mul_cancel₀ (r ^ (p - 1) - (r + yStar p - 1) ^ (p - 1)) h1y_pos.ne'
      rw [← hslope] at heq
      have hpos : 0 < (p - 1) * (1 - yStar p) := by nlinarith
      nlinarith
    have hpy_lt : p * (1 - yStar p) < 1 := by
      have hyq := yStar_eq hp2
      have h2y : 0 < 2 - yStar p := by linarith
      nlinarith
    have hrp2 : 0 < r ^ (p - 2) := Real.rpow_pos_of_pos hr0 _
    have hMdiv : 0 < MVal p / r ^ 2 := by positivity
    have hstep1 : p * (r ^ (p - 1) - (r + yStar p - 1) ^ (p - 1)) ≤
        p * ((p - 1) * (1 - yStar p) * r ^ (p - 2)) := by nlinarith
    have hstep2 : (p - 1) * r ^ (p - 2) * (p * (1 - yStar p) - 1) ≤ 0 := by
      have hpos : 0 < (p - 1) * r ^ (p - 2) := by nlinarith
      nlinarith
    have hnegM : -MVal p / r ^ 2 = -(MVal p / r ^ 2) := by ring
    have hcomb : -(p - 1) * r ^ (p - 2) + p * ((p - 1) * (1 - yStar p) * r ^ (p - 2)) =
        (p - 1) * r ^ (p - 2) * (p * (1 - yStar p) - 1) := by ring
    dsimp [cy1]; unfold U1
    linarith
  have hle := hanti hs ⟨hy1.le, le_rfl⟩ hs.2
  have hcy1 : cy 1 = 0 := by dsimp [cy]; rw [U_one]; ring
  rw [hcy1] at hle
  dsimp [cy] at hle
  linarith

private lemma E3_bound {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (1 - yStar p) (1 / 2)) :
    (1 - t) ^ p ≤ MVal p / 2 + phiL p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  let e3 : ℝ → ℝ := fun r => MVal p / 2 * (1 + 1 / r) - (1 - r) ^ p
  let e3' : ℝ → ℝ := fun r => -(MVal p / 2) / r ^ 2 + p * (1 - r) ^ (p - 1)
  have hfact : MVal p / 2 + phiL p t - (1 - t) ^ p = (1 - alpha p) * e3 t := by
    unfold phiL; dsimp [e3]; ring
  suffices he3_nn : 0 ≤ e3 t by
    have : 0 < 1 - alpha p := by linarith
    nlinarith
  have hd_e3 : ∀ r ∈ Set.Icc (1 - yStar p) (1 / 2), HasDerivAt e3 (e3' r) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hr1 : r < 1 := by linarith [hr.2]
    have h1 := ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_const_div 1 hr0.ne')).const_mul (MVal p / 2)
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
    have h2 := hsub.rpow_const (p := p) (Or.inl (sub_pos.mpr hr1).ne')
    refine (h1.sub h2).congr_deriv ?_
    dsimp [e3']; ring
  have he3_cont : ContinuousOn e3 (Set.Icc (1 - yStar p) (1 / 2)) :=
    fun r hr => (hd_e3 r hr).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1 / 2, by linarith, le_rfl⟩ he3_cont
  have ht₀_ge : 0 ≤ e3 t₀ := by
    by_cases hl : t₀ = 1 - yStar p
    · rw [hl]; dsimp [e3]
      rw [show 1 - (1 - yStar p) = yStar p by ring]
      have h := MVal_half_div_one_sub hp2
      have h1y : 1 - yStar p ≠ 0 := by linarith
      have heq : MVal p / 2 * (1 + 1 / (1 - yStar p)) - yStar p ^ p = 0 := by
        calc MVal p / 2 * (1 + 1 / (1 - yStar p)) - yStar p ^ p
            = MVal p / 2 + MVal p / 2 / (1 - yStar p) - yStar p ^ p := by field_simp [h1y]
          _ = 0 := by rw [h]; ring
      linarith
    · by_cases hr : t₀ = 1 / 2
      · rw [hr]; dsimp [e3]
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        change 0 ≤ MVal p / 2 * (1 + 1 / (1 / 2)) - hVal p
        linarith
      · exfalso
        have hoo : t₀ ∈ Set.Ioo (1 - yStar p) (1 / 2) :=
          ⟨lt_of_le_of_ne ht₀_mem.1 (Ne.symm hl), lt_of_le_of_ne ht₀_mem.2 hr⟩
        have hloc : IsLocalMin e3 t₀ := ht₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
        have he3'_0 : e3' t₀ = 0 := hloc.hasDerivAt_eq_zero (hd_e3 t₀ ht₀_mem)
        let w : ℝ → ℝ := fun r => r ^ 2 * (1 - r) ^ (p - 1)
        let w' : ℝ → ℝ := fun r => r * (1 - r) ^ (p - 2) * (2 - (p + 1) * r)
        have hd_w : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (w' r) r := by
          intro r hr
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
            ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
          have h2 := hsub.rpow_const (p := p - 1) (Or.inl (sub_pos.mpr hr.2).ne')
          refine ((hasDerivAt_pow 2 r).mul h2).congr_deriv ?_
          have hse : p - 1 - 1 = p - 2 := by ring
          have hrp : (1 - r) * (1 - r) ^ (p - 2) = (1 - r) ^ (p - 1) := by
            have := rpow_mul_self_sub_one (a := p - 1) (sub_pos.mpr hr.2)
            rwa [hse] at this
          dsimp [w']; rw [hse, ← hrp]; ring
        have hw_eq : ∀ r : ℝ, 0 < r → r ^ 2 * e3' r = p * w r - MVal p / 2 := by
          intro r hr0; dsimp [e3', w]
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
          field_simp [hr2]; ring
        have hw_t₀ : p * w t₀ = MVal p / 2 := by
          have := hw_eq t₀ (by linarith [hoo.1])
          rw [he3'_0, mul_zero] at this; linarith
        have hw_1y : p * w (1 - yStar p) = MVal p / 2 := by
          dsimp [w]
          rw [show 1 - (1 - yStar p) = yStar p by ring]
          have hyq := yStar_eq hp2
          have h2y : 2 - yStar p ≠ 0 := by linarith
          have hrp : yStar p * yStar p ^ (p - 1) = yStar p ^ p :=
            rpow_mul_self_sub_one (by linarith)
          unfold MVal c2
          have hstep : (2 - yStar p) * (p * ((1 - yStar p) ^ 2 * yStar p ^ (p - 1))) =
              (2 - yStar p) * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2) := by
            have hlhs : (2 - yStar p) * (p * ((1 - yStar p) ^ 2 * yStar p ^ (p - 1))) =
                (p * (1 - yStar p) * (2 - yStar p)) * (1 - yStar p) * yStar p ^ (p - 1) := by ring
            have hrhs : (2 - yStar p) * (2 * ((1 - yStar p) / (2 - yStar p)) * yStar p ^ p / 2) =
                (1 - yStar p) * yStar p ^ p := by field_simp [h2y]
            rw [hlhs, hrhs, hyq, ← hrp]; ring
          exact mul_left_cancel₀ h2y hstep
        have ht₀_gt_peak : 2 / (p + 1) < t₀ := by
          by_contra hle; push Not at hle
          have hm : StrictMonoOn w (Set.Icc (1 - yStar p) t₀) := by
            refine strictMonoOn_of_hasDerivAt_pos
              (fun r hr => (hd_w r ⟨by linarith [hr.1], by linarith [hr.2, hoo.2]⟩).continuousAt.continuousWithinAt)
              (fun r hr => hd_w r ⟨by linarith [hr.1], by linarith [hr.2, hoo.2]⟩)
              (fun r hr => ?_)
            have hlin : 0 < 2 - (p + 1) * r := by
              have hlt : r < 2 / (p + 1) := lt_of_lt_of_le hr.2 hle
              rw [lt_div_iff₀ (by linarith : 0 < p + 1)] at hlt; linarith
            dsimp [w']
            have : 0 < r := by linarith [hr.1]
            have : 0 < (1 - r) ^ (p - 2) := Real.rpow_pos_of_pos (by linarith [hr.2, hoo.2]) _
            positivity
          have hlt := hm ⟨le_rfl, hoo.1.le⟩ ⟨hoo.1.le, le_rfl⟩ hoo.1
          nlinarith
        have hw_santi : StrictAntiOn w (Set.Icc t₀ (1 / 2)) := by
          refine strictAntiOn_of_hasDerivAt_neg
            (fun r hr => (hd_w r ⟨by linarith [hr.1, hoo.1], by linarith [hr.2]⟩).continuousAt.continuousWithinAt)
            (fun r hr => hd_w r ⟨by linarith [hr.1, hoo.1], by linarith [hr.2]⟩)
            (fun r hr => ?_)
          have hlin : 2 - (p + 1) * r < 0 := by
            have hgt : 2 / (p + 1) < r := lt_trans ht₀_gt_peak hr.1
            rw [div_lt_iff₀ (by linarith : 0 < p + 1)] at hgt; linarith
          dsimp [w']
          have hpos : 0 < r * (1 - r) ^ (p - 2) := by
            have : 0 < r := by linarith [hr.1, hoo.1]
            have : 0 < (1 - r) ^ (p - 2) := Real.rpow_pos_of_pos (by linarith [hr.2]) _
            positivity
          nlinarith
        have he3_santi : StrictAntiOn e3 (Set.Icc t₀ (1 / 2)) := by
          refine strictAntiOn_of_hasDerivAt_neg
            (he3_cont.mono (Set.Icc_subset_Icc ht₀_mem.1 le_rfl))
            (fun r hr => hd_e3 r ⟨by linarith [hr.1, hoo.1], hr.2.le⟩)
            (fun r hr => ?_)
          have hr0 : 0 < r := by linarith [hr.1, hoo.1]
          have hlt := hw_santi ⟨le_rfl, hoo.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
          have hmul := hw_eq r hr0
          have hr2 : 0 < r ^ 2 := by positivity
          nlinarith
        have hlt := he3_santi ⟨le_rfl, hoo.2.le⟩ ⟨hoo.2.le, le_rfl⟩ hoo.2
        have hle : e3 t₀ ≤ e3 (1 / 2) := ht₀_min ⟨by linarith, le_rfl⟩
        linarith
  exact ht₀_ge.trans (ht₀_min ht)

private lemma E4_bound {p t : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) (yStar p)) :
    (1 - t) ^ p ≤ MVal p / 2 + alpha p * U p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  have hM := MVal_pos hp2
  obtain ⟨ha0, ha1⟩ := alpha_bounds hp2 hhM
  by_cases hp3 : p ≤ 3
  · have hU2_pos : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (yStar p), 0 < U2 p r := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hrp : r ^ (p - 2) = r * r ^ (p - 3) := by
        rw [← rpow_mul_self_sub_one hr0]; congr 2; ring
      have hfac : U2 p r = 2 * MVal p / r ^ 3 +
          (p - 1) * r ^ (p - 3) * (p * r - (p - 2)) := by
        unfold U2; rw [hrp]; ring
      rw [hfac]
      have ht1 : 0 < 2 * MVal p / r ^ 3 := by positivity
      have hlin : 0 < p * r - (p - 2) := by nlinarith [hr.1]
      have hrp3 : 0 < r ^ (p - 3) := Real.rpow_pos_of_pos hr0 _
      have hp1 : 0 < p - 1 := by linarith
      have ht2 : 0 < (p - 1) * r ^ (p - 3) * (p * r - (p - 2)) := by positivity
      linarith
    have hU1_mono : MonotoneOn (U1 p) (Set.Icc (1 / 2) (yStar p)) :=
      monoOn_of_hasDerivAt_nonneg
        (fun r hr => (hasDerivAt_U1 p (by linarith [hr.1])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_U1 p (by linarith [hr.1]))
        (fun r hr => (hU2_pos r hr).le)
    have hU_anti : AntitoneOn (U p) (Set.Icc (1 / 2) (yStar p)) := by
      refine antiOn_of_hasDerivAt_nonpos
        (fun r hr => (hasDerivAt_U p (by linarith [hr.1])).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_U p (by linarith [hr.1]))
        (fun r hr => ?_)
      have := hU1_mono ⟨hr.1.le, hr.2.le⟩ ⟨by linarith, le_rfl⟩ hr.2.le
      linarith [U1_yStar hp2]
    have hU_le : U p t ≤ U p (1 / 2) := hU_anti ⟨le_rfl, by linarith⟩ ht ht.1
    have h1aU : (1 - alpha p) * U p t ≤ MVal p - hVal p := by
      have h1 : (1 - alpha p) * U p t ≤ (1 - alpha p) * U p (1 / 2) :=
        mul_le_mul_of_nonneg_left hU_le (by linarith)
      rwa [one_sub_alpha_mul_U_half hp2 hhM] at h1
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t < 1 := by linarith [ht.2]
    have hc3 := c3_le_h hp2.le hp3 ⟨by linarith, ht1.le⟩
    have hmul : t * t ^ (p - 1) = t ^ p := rpow_mul_self_sub_one ht0
    have hid : t * (MVal p / 2 + U p t - (1 - t) ^ p) = MVal p - c3 p t := by
      unfold U c3
      calc t * (MVal p / 2 + (MVal p / t - MVal p / 2 - t ^ (p - 1) + t ^ p) - (1 - t) ^ p)
          = MVal p - t * t ^ (p - 1) + t * t ^ p - t * (1 - t) ^ p := by field_simp [ht0.ne']; ring
        _ = MVal p - ((1 - t) * t ^ p + t * (1 - t) ^ p) := by rw [hmul]; ring
    have hte4 : t * (MVal p / 2 + alpha p * U p t - (1 - t) ^ p) =
        (MVal p - c3 p t) - t * ((1 - alpha p) * U p t) := by linarith
    have hnn : 0 ≤ t * (MVal p / 2 + alpha p * U p t - (1 - t) ^ p) := by nlinarith
    nlinarith
  · push Not at hp3
    have hy34 : 3 / 4 < yStar p := by
      rw [lt_yStar_iff hp2 (by norm_num)]
      unfold PQuad; linarith
    let e4 : ℝ → ℝ := fun r => MVal p / 2 + alpha p * U p r - (1 - r) ^ p
    let e4' : ℝ → ℝ := fun r => alpha p * U1 p r + p * (1 - r) ^ (p - 1)
    have hd_e4 : ∀ r ∈ Set.Icc (1 / 2 : ℝ) (yStar p), HasDerivAt e4 (e4' r) r := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hr1 : r < 1 := by linarith [hr.2]
      have h1 := (hasDerivAt_const r (MVal p / 2)).add ((hasDerivAt_U p hr0).const_mul (alpha p))
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
      have h2 := hsub.rpow_const (p := p) (Or.inl (sub_pos.mpr hr1).ne')
      refine (h1.sub h2).congr_deriv ?_
      dsimp [e4']; ring
    have he4_cont : ContinuousOn e4 (Set.Icc (1 / 2) (yStar p)) :=
      fun r hr => (hd_e4 r hr).continuousAt.continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨1 / 2, le_rfl, by linarith⟩ he4_cont
    have ht₀_ge : 0 ≤ e4 t₀ := by
      by_cases hl : t₀ = 1 / 2
      · rw [hl]; dsimp [e4]
        rw [alpha_mul_U_half hp2 hhM, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        change 0 ≤ MVal p / 2 + MVal p / 2 - hVal p
        linarith
      · by_cases hr : t₀ = yStar p
        · rw [hr]; dsimp [e4]; rw [U_yStar hp2, mul_zero, add_zero]
          exact sub_nonneg.mpr (rpow_one_sub_y_lt_M_half hp2).le
        · have hoo : t₀ ∈ Set.Ioo (1 / 2) (yStar p) :=
            ⟨lt_of_le_of_ne ht₀_mem.1 (Ne.symm hl), lt_of_le_of_ne ht₀_mem.2 hr⟩
          have hloc : IsLocalMin e4 t₀ := ht₀_min.isLocalMin (Icc_mem_nhds hoo.1 hoo.2)
          have he4'_0 : e4' t₀ = 0 := hloc.hasDerivAt_eq_zero (hd_e4 t₀ ht₀_mem)
          have haU1 : alpha p * U1 p t₀ = -p * (1 - t₀) ^ (p - 1) := by dsimp [e4'] at he4'_0; linarith
          have hQU := QU_nonneg hp2 hhM ⟨ht₀_mem.1, ht₀_mem.2.trans hy1.le⟩
          have hrp : (1 - t₀) * (1 - t₀) ^ (p - 1) = (1 - t₀) ^ p :=
            rpow_mul_self_sub_one (by linarith [hoo.2])
          have hident : p * e4 t₀ = alpha p * QU p t₀ +
              p * (MVal p / 2 - (1 - yStar p) * (1 - t₀) ^ (p - 1)) := by
            dsimp [e4]; unfold QU
            calc p * (MVal p / 2 + alpha p * U p t₀ - (1 - t₀) ^ p)
                = alpha p * (p * U p t₀ - (t₀ - yStar p) * U1 p t₀) +
                    (t₀ - yStar p) * (alpha p * U1 p t₀) + p * (MVal p / 2) - p * (1 - t₀) ^ p := by ring
              _ = alpha p * (p * U p t₀ - (t₀ - yStar p) * U1 p t₀) +
                    (t₀ - yStar p) * (-p * (1 - t₀) ^ (p - 1)) + p * (MVal p / 2) -
                    p * ((1 - t₀) * (1 - t₀) ^ (p - 1)) := by rw [haU1, hrp]
              _ = alpha p * (p * U p t₀ - (t₀ - yStar p) * U1 p t₀) +
                    p * (MVal p / 2 - (1 - yStar p) * (1 - t₀) ^ (p - 1)) := by ring
          have hpow_le : (1 - t₀) ^ (p - 1) ≤ 2 * hVal p := by
            unfold hVal; rw [← rpow_half_sub_one p]
            exact Real.rpow_le_rpow (by linarith [hoo.2]) (by linarith [hoo.1]) (by linarith)
          have h1y_lt : 1 - yStar p < 1 / 4 := by linarith
          have hpow_nn : 0 ≤ (1 - t₀) ^ (p - 1) := Real.rpow_nonneg (by linarith [hoo.2]) _
          have hrem : 0 < MVal p / 2 - (1 - yStar p) * (1 - t₀) ^ (p - 1) := by nlinarith
          nlinarith
    have := ht₀_ge.trans (ht₀_min ht)
    dsimp [e4] at this; linarith

/-! ### 6. Full majorization `|s - t|^p ≤ φ s + φ t` on `[0, 1]^2` -/

private lemma major_triangle {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    {t s : ℝ} (ht : 1 - yStar p ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    (s - t) ^ p ≤ phi p s + phi p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  let T : Set (ℝ × ℝ) := {q | 1 - yStar p ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}
  let H : ℝ × ℝ → ℝ := fun q => (q.2 - q.1) ^ p - phi p q.2 - phi p q.1
  have hT_sub : T ⊆ Set.Icc (1 - yStar p) 1 ×ˢ Set.Icc (1 - yStar p) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hab, hb⟩
    exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩
  have hT_closed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hT_compact : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hT_closed hT_sub
  have hT_ne : T.Nonempty := ⟨(1, 1), by linarith, le_rfl, le_rfl⟩
  have hphi_cont := continuousOn_phi hp2 hhM
  have hH_cont : ContinuousOn H T := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (q.2 - q.1) ^ p) T := fun q _ =>
      ((continuousAt_snd.sub continuousAt_fst).rpow_const (Or.inr (by linarith))).continuousWithinAt
    have h2 : ContinuousOn (fun q : ℝ × ℝ => phi p q.2) T :=
      hphi_cont.comp continuousOn_snd (fun q hq => (hT_sub hq).2)
    have h3 : ContinuousOn (fun q : ℝ × ℝ => phi p q.1) T :=
      hphi_cont.comp continuousOn_fst (fun q hq => (hT_sub hq).1)
    exact (h1.sub h2).sub h3
  obtain ⟨⟨t₀, s₀⟩, hq₀_mem, hq₀_max⟩ := hT_compact.exists_isMaxOn hT_ne hH_cont
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq₀_mem.1], hq₀_mem.2.1.trans hq₀_mem.2.2⟩
  have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq₀_mem.1, hq₀_mem.2.1], hq₀_mem.2.2⟩
  have hH_le : H (t₀, s₀) ≤ 0 := by
    by_cases heq : t₀ = s₀
    · dsimp [H]; rw [heq, sub_self, Real.zero_rpow (by linarith)]
      have := phi_nonneg hp2 hhM hs₀_Icc; linarith
    · by_cases ht_l : t₀ = 1 - yStar p
      · dsimp [H]; rw [ht_l]
        have hphi_1y : phi p (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
          unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring]
        rw [hphi_1y]
        by_cases hsy : yStar p ≤ s₀
        · have hphi_s : phi p s₀ = U p s₀ := by
            by_cases hsy_eq : s₀ = yStar p
            · rw [hsy_eq]; unfold phi
              rw [if_neg (by linarith), if_neg (by linarith), if_pos le_rfl, U_yStar hp2, mul_zero]
            · unfold phi
              rw [if_neg (by linarith), if_neg (by linarith),
                if_neg (by have : yStar p < s₀ := lt_of_le_of_ne hsy (Ne.symm hsy_eq); linarith)]
          rw [hphi_s, show s₀ - (1 - yStar p) = s₀ + yStar p - 1 by ring]
          linarith [cond_y hp2 ⟨hsy, hs₀_Icc.2⟩]
        · push Not at hsy
          have hpow1 : (s₀ - (1 - yStar p)) ^ p ≤ (2 * yStar p - 1) ^ p :=
            Real.rpow_le_rpow (by linarith [hq₀_mem.2.1, ht_l]) (by linarith) (by linarith)
          have hcore := c1_core_le hp2.le (x := yStar p) ⟨by linarith, hy1.le⟩
          have h2y_pos : 0 < 2 - yStar p := by linarith
          have hdiv : (2 * yStar p - 1) ^ p ≤ yStar p ^ p - MVal p / 2 := by
            have hid : (2 - yStar p) * (yStar p ^ p - MVal p / 2) = yStar p ^ p := by
              unfold MVal c2; field_simp [h2y_pos.ne']; ring
            nlinarith
          have hphi_nn := phi_nonneg hp2 hhM hs₀_Icc
          linarith
      · by_cases hs_r : s₀ = 1
        · dsimp [H]; rw [hs_r]
          have hphi_1 : phi p 1 = MVal p / 2 := by
            unfold phi; rw [if_neg (by linarith), if_neg (by norm_num), if_neg (by linarith), U_one]
          rw [hphi_1]
          by_cases ht_half : t₀ ≤ 1 / 2
          · have hphi_t : phi p t₀ = phiL p t₀ := by
              unfold phi; rw [if_neg (by have : 1 - yStar p < t₀ := lt_of_le_of_ne hq₀_mem.1 (Ne.symm ht_l); linarith),
                if_pos ht_half]
            rw [hphi_t]
            linarith [E3_bound hp2 hhM ⟨hq₀_mem.1, ht_half⟩]
          · push Not at ht_half
            by_cases ht_y : t₀ ≤ yStar p
            · have hphi_t : phi p t₀ = alpha p * U p t₀ := by
                unfold phi; rw [if_neg (by linarith), if_neg (by linarith), if_pos ht_y]
              rw [hphi_t]
              linarith [E4_bound hp2 hhM ⟨ht_half.le, ht_y⟩]
            · push Not at ht_y
              have hpow : (1 - t₀) ^ p ≤ (1 - yStar p) ^ p :=
                Real.rpow_le_rpow (by linarith [ht₀_Icc.2]) (by linarith) (by linarith)
              have hlt := rpow_one_sub_y_lt_M_half hp2
              have hnn := phi_nonneg hp2 hhM ht₀_Icc
              linarith
        · have ht_gt : 1 - yStar p < t₀ := lt_of_le_of_ne hq₀_mem.1 (Ne.symm ht_l)
          have hts_lt : t₀ < s₀ := lt_of_le_of_ne hq₀_mem.2.1 heq
          have hs_lt : s₀ < 1 := lt_of_le_of_ne hq₀_mem.2.2 hs_r
          have hdiff_pos : 0 < s₀ - t₀ := by linarith
          let gt : ℝ → ℝ := fun r => H (r, s₀)
          have hgt_loc : IsLocalMax gt t₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds ht_gt hts_lt) ?_
            intro r hr
            exact hq₀_max ⟨hr.1.le, hr.2.le, hs₀_Icc.2⟩
          have hgt_deriv : HasDerivAt gt (-p * (s₀ - t₀) ^ (p - 1) - phi1 p t₀) t₀ := by
            have hsub : HasDerivAt (fun r : ℝ => s₀ - r) (-1) t₀ :=
              ((hasDerivAt_const t₀ s₀).sub (hasDerivAt_id t₀)).congr_deriv (by norm_num)
            have h1 := hsub.rpow_const (p := p) (Or.inl hdiff_pos.ne')
            have h2 := hasDerivAt_const t₀ (phi p s₀)
            have h3 := hasDerivAt_phi hp2 hhM ⟨ht_gt, hts_lt.trans hs_lt⟩
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hphi1_t₀ : phi1 p t₀ = -p * (s₀ - t₀) ^ (p - 1) := by
            linarith [hgt_loc.hasDerivAt_eq_zero hgt_deriv]
          let gs : ℝ → ℝ := fun r => H (t₀, r)
          have hgs_loc : IsLocalMax gs s₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds hts_lt hs_lt) ?_
            intro r hr
            exact hq₀_max ⟨hq₀_mem.1, hr.1.le, hr.2.le⟩
          have hgs_deriv : HasDerivAt gs (p * (s₀ - t₀) ^ (p - 1) - phi1 p s₀) s₀ := by
            have hsub : HasDerivAt (fun r : ℝ => r - t₀) 1 s₀ :=
              ((hasDerivAt_id s₀).sub (hasDerivAt_const s₀ t₀)).congr_deriv (by norm_num)
            have h1 := hsub.rpow_const (p := p) (Or.inl hdiff_pos.ne')
            have h2 := hasDerivAt_phi hp2 hhM ⟨ht_gt.trans hts_lt, hs_lt⟩
            have h3 := hasDerivAt_const s₀ (phi p t₀)
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hphi1_s₀ : phi1 p s₀ = p * (s₀ - t₀) ^ (p - 1) := by
            linarith [hgs_loc.hasDerivAt_eq_zero hgs_deriv]
          have hQt := Q_phi_nonneg hp2 hhM ⟨ht_gt, hts_lt.trans hs_lt⟩
          have hQs := Q_phi_nonneg hp2 hhM ⟨ht_gt.trans hts_lt, hs_lt⟩
          have hpow : (s₀ - t₀) * (s₀ - t₀) ^ (p - 1) = (s₀ - t₀) ^ p :=
            rpow_mul_self_sub_one hdiff_pos
          have hcomb : (p * phi p t₀ - (t₀ - yStar p) * phi1 p t₀) +
              (p * phi p s₀ - (s₀ - yStar p) * phi1 p s₀) = p * (-H (t₀, s₀)) := by
            dsimp [H]; rw [hphi1_t₀, hphi1_s₀]
            calc p * phi p t₀ - (t₀ - yStar p) * (-p * (s₀ - t₀) ^ (p - 1)) +
                    (p * phi p s₀ - (s₀ - yStar p) * (p * (s₀ - t₀) ^ (p - 1)))
                = p * (phi p t₀ + phi p s₀) - p * ((s₀ - t₀) * (s₀ - t₀) ^ (p - 1)) := by ring
              _ = p * (-((s₀ - t₀) ^ p - phi p s₀ - phi p t₀)) := by rw [hpow]; ring
          nlinarith
  have hle : H (t, s) ≤ H (t₀, s₀) := hq₀_max ⟨ht, hts, hs⟩
  dsimp [H] at hle
  linarith

private lemma major_le {p : ℝ} (hp2 : 2 < p) (hhM : hVal p < MVal p)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hts : t ≤ s) :
    (s - t) ^ p ≤ phi p s + phi p t := by
  have hy0 := yStar_gt_7_10 hp2
  have hy1 := yStar_lt_one hp2
  by_cases ht1y : 1 - yStar p ≤ t
  · exact major_triangle hp2 hhM ht1y hts hs.2
  · push Not at ht1y
    by_cases hs1y : s ≤ 1 - yStar p
    · have hpow : (s - t) ^ p ≤ (1 - yStar p) ^ p :=
        Real.rpow_le_rpow (by linarith) (by linarith [ht.1]) (by linarith)
      have hM_half := rpow_one_sub_y_lt_M_half hp2
      have hM_div : MVal p / 2 ≤ MVal p / 2 / (1 - yStar p) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 - yStar p)]
        nlinarith [MVal_pos hp2]
      have hpow_t : yStar p ^ p ≤ (1 - t) ^ p :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hphi_t : phi p t = (1 - t) ^ p - MVal p / 2 := by unfold phi; rw [if_pos ht1y.le]
      have hphi_s_nn := phi_nonneg hp2 hhM hs
      linarith [MVal_half_div_one_sub hp2]
    · push Not at hs1y
      let g : ℝ → ℝ := fun r => (1 - r) ^ p - (s - r) ^ p
      let g' : ℝ → ℝ := fun r => -p * (1 - r) ^ (p - 1) + p * (s - r) ^ (p - 1)
      have hcont : ContinuousOn g (Set.Icc 0 (1 - yStar p)) := fun r _ =>
        (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))).sub
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith)))).continuousWithinAt
      have hanti : AntitoneOn g (Set.Icc 0 (1 - yStar p)) := by
        refine antiOn_of_hasDerivAt_nonpos (f' := g') hcont (fun r hr => ?_) (fun r hr => ?_)
        · have hsub1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) r :=
            ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
          have hsub2 : HasDerivAt (fun u : ℝ => s - u) (-1) r :=
            ((hasDerivAt_const r s).sub (hasDerivAt_id r)).congr_deriv (by norm_num)
          have h1 := hsub1.rpow_const (p := p) (Or.inl (by linarith [hr.2]))
          have h2 := hsub2.rpow_const (p := p) (Or.inl (by linarith [hr.2]))
          refine (h1.sub h2).congr_deriv ?_
          dsimp [g']; ring
        · have hrp : (s - r) ^ (p - 1) ≤ (1 - r) ^ (p - 1) :=
            Real.rpow_le_rpow (by linarith [hr.2]) (by linarith [hs.2]) (by linarith)
          dsimp [g']; nlinarith
      have hge := hanti ⟨ht.1, ht1y.le⟩ ⟨by linarith, le_rfl⟩ ht1y.le
      have htri := major_triangle hp2 hhM (t := 1 - yStar p) (s := s) le_rfl hs1y.le hs.2
      have hphi_1y : phi p (1 - yStar p) = yStar p ^ p - MVal p / 2 := by
        unfold phi; rw [if_pos le_rfl, show 1 - (1 - yStar p) = yStar p by ring]
      have hphi_t : phi p t = (1 - t) ^ p - MVal p / 2 := by
        unfold phi; rw [if_pos ht1y.le]
      dsimp [g] at hge
      rw [show 1 - (1 - yStar p) = yStar p by ring] at hge
      rw [hphi_1y] at htri
      rw [hphi_t]
      linarith

private lemma solve_H2 : OMA.R_mo_385193_R1.H2 := by
  intro p hp0 hex
  have hp2 : 2 < p := by linarith
  have hhM : hVal p < MVal p := hVal_lt_MVal hp2 hex
  have hy_mem : yStar p ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨by linarith [yStar_gt_7_10 hp2], (yStar_lt_one hp2).le⟩
  refine ⟨yStar p, hy_mem, phi p, ?_, ?_⟩
  · intro s hs t ht
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact major_le hp2 hhM ht hs hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), add_comm]
      exact major_le hp2 hhM hs ht hst
  · intro t ht
    rw [budget_eq hp2 hhM ht]
    exact le_max_of_le_left (le_max_right _ _)

end

end MO385193H2

theorem OMA.solution : OMA.R_mo_385193_R1.H2 := MO385193H2.solve_H2
