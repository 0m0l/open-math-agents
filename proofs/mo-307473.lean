import OMAStatements.S_mo_307473
import Mathlib

-- === MO307473/FreeHeat.lean ===

namespace MO307473

open Set Filter Topology

/-- Moving boundary `b(t) = (1 - t)^(1/4)`. -/
noncomputable def b (t : ℝ) : ℝ := (1 - t) ^ (1 / 4 : ℝ)

/-- First derivative `b'(t) = -(1/4) (1 - t)^(-3/4)`. -/
noncomputable def b' (t : ℝ) : ℝ := -(1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ)

/-- Second derivative `b''(t) = -(3/16) (1 - t)^(-7/4)`. -/
noncomputable def b'' (t : ℝ) : ℝ := -(3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ)

lemma b_eq_boundary (t : ℝ) : b t = OMA.S_mo_307473.boundary (1 / 4) t := rfl

lemma b_zero : b 0 = 1 := by
  simp [b]

lemma b_pos {t : ℝ} (ht : t < 1) : 0 < b t :=
  Real.rpow_pos_of_pos (by linarith) _

lemma b'_neg {t : ℝ} (ht : t < 1) : b' t < 0 := by
  dsimp [b']
  have hpos : 0 < (1 - t) ^ (-3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  linarith

lemma hasDerivAt_b {t : ℝ} (ht : t < 1) : HasDerivAt b (b' t) t := by
  have h1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h2 := h1.rpow_const (p := (1 / 4 : ℝ)) (Or.inl (by linarith : 1 - t ≠ 0))
  refine h2.congr_deriv ?_
  dsimp [b']
  norm_num

lemma hasDerivAt_b' {t : ℝ} (ht : t < 1) : HasDerivAt b' (b'' t) t := by
  have h1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h2 := (h1.rpow_const (p := (-3 / 4 : ℝ)) (Or.inl (by linarith : 1 - t ≠ 0))).const_mul (-(1 / 4 : ℝ))
  refine h2.congr_deriv ?_
  dsimp [b'']
  norm_num
  ring

lemma continuousOn_b : ContinuousOn b (Iio 1) := fun _ ht =>
  (hasDerivAt_b ht).continuousAt.continuousWithinAt

lemma continuousOn_b' : ContinuousOn b' (Iio 1) := fun _ ht =>
  (hasDerivAt_b' ht).continuousAt.continuousWithinAt

lemma continuousOn_b'' : ContinuousOn b'' (Iio 1) := by
  intro t ht
  rw [mem_Iio] at ht
  have h1 : ContinuousAt (fun τ : ℝ => 1 - τ) t := continuousAt_const.sub continuousAt_id
  have h2 : ContinuousAt (fun τ : ℝ => (1 - τ) ^ (-7 / 4 : ℝ)) t :=
    h1.rpow_const (Or.inl (by linarith : 1 - t ≠ 0))
  exact (continuousAt_const.mul h2).continuousWithinAt

lemma strictAntiOn_b : StrictAntiOn b (Iio 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Iio 1) continuousOn_b
  intro t ht
  rw [interior_Iio] at ht
  rw [(hasDerivAt_b ht).deriv]
  exact b'_neg ht

lemma b_le_b_of_le {s t : ℝ} (hst : s ≤ t) (ht : t < 1) : b t ≤ b s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (strictAntiOn_b (lt_trans hlt ht) ht hlt)

lemma b_sub_b_le {T s t : ℝ} (hT : T < 1) (_hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    b s - b t ≤ (-b' T) * (t - s) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hcont : ContinuousOn b (Icc s t) :=
      continuousOn_b.mono fun r hr => lt_of_le_of_lt (hr.2.trans htT) hT
    have hdiff : ∀ r ∈ Ioo s t, HasDerivAt b (b' r) r := fun r hr =>
      hasDerivAt_b (lt_trans hr.2 (lt_of_le_of_lt htT hT))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope b b' hlt hcont hdiff
    have hEq : b s - b t = (-b' c) * (t - s) := by
      have hne : t - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have := (eq_div_iff hne).mp hslope
      linarith
    rw [hEq]
    have hle : -b' c ≤ -b' T := by
      dsimp [b']
      have h1 : 1 - T ≤ 1 - c := by linarith [hc.2]
      have h2 : 0 < 1 - T := by linarith
      have hr : (1 - c) ^ (-3 / 4 : ℝ) ≤ (1 - T) ^ (-3 / 4 : ℝ) := by
        rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_neg (le_of_lt h2)]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2 _)
          (Real.rpow_le_rpow (le_of_lt h2) h1 (by norm_num))
      linarith
    exact mul_le_mul_of_nonneg_right hle (by linarith)

/-- Degree-4 Hermite heat polynomial giving `u0(0, x) = x^2 (1 - x)^2 exp(-x^2 / 2)`. -/
def P_poly (s x : ℝ) : ℝ :=
  x ^ 4 - 2 * s * x ^ 3 + s * (7 * s - 6) * x ^ 2 +
    6 * s ^ 2 * (1 - s) * x + s ^ 2 * (4 * s ^ 2 - 7 * s + 3)

/-- Explicit exact global solution of `u_t = (1/2) u_xx` on `t > -1`. -/
noncomputable def u0 (t x : ℝ) : ℝ :=
  (t + 1) ^ (-9 / 2 : ℝ) * Real.exp (-x ^ 2 / (2 * (t + 1))) * P_poly (t + 1) x

/-- Initial data `f0(x) = u0(0, x) = x^2 (1 - x)^2 exp(-x^2 / 2)`. -/
noncomputable def f0 (x : ℝ) : ℝ := u0 0 x

lemma f0_eq (x : ℝ) : f0 x = x ^ 2 * (1 - x) ^ 2 * Real.exp (-x ^ 2 / 2) := by
  dsimp [f0, u0, P_poly]
  norm_num
  ring

lemma f0_nonneg (x : ℝ) : 0 ≤ f0 x := by
  rw [f0_eq]
  positivity

lemma f0_le_sixteen (x : ℝ) : f0 x ≤ 16 := by
  rw [f0_eq]
  have hpoly : x ^ 2 * (1 - x) ^ 2 ≤ 16 * (1 + x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2) := by
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x + 1)]
  have hexp : 1 + x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ x ^ 2 / 2 by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hmul : x ^ 2 * (1 - x) ^ 2 ≤ 16 * Real.exp (x ^ 2 / 2) := by linarith
  have hinv : Real.exp (-x ^ 2 / 2) = (Real.exp (x ^ 2 / 2))⁻¹ := by
    rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg]
  rw [hinv]
  calc
    x ^ 2 * (1 - x) ^ 2 * (Real.exp (x ^ 2 / 2))⁻¹
        ≤ (16 * Real.exp (x ^ 2 / 2)) * (Real.exp (x ^ 2 / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (le_of_lt hpos))
    _ = 16 := by field_simp [ne_of_gt hpos]

lemma isInitialData_f0 : OMA.S_mo_307473.IsInitialData f0 := by
  refine ⟨?_, ?_, ?_, ⟨16, by norm_num, fun x _ => ⟨f0_nonneg x, f0_le_sixteen x⟩⟩, ?_⟩
  · have hEq : f0 = fun x : ℝ => x ^ 2 * (1 - x) ^ 2 * Real.exp (-x ^ 2 / 2) := funext f0_eq
    rw [hEq]
    have hsmooth : ContDiff ℝ 2 (fun x : ℝ => x ^ 2 * (1 - x) ^ 2 * Real.exp (-x ^ 2 / 2)) := by
      fun_prop
    exact hsmooth.contDiffOn
  · simp [f0_eq]
  · simp [f0_eq]
  · refine ⟨-1, by norm_num, ?_⟩
    rw [f0_eq]
    positivity

lemma u0_zero_one : u0 0 1 = 0 := by
  change f0 1 = 0
  simp [f0_eq]

lemma u0_contDiff : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u0 p.1 p.2) {p | -1 < p.1} := by
  intro p hp
  have hp' : -1 < p.1 := hp
  have hs : p.1 + 1 ≠ 0 := by linarith
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (q.1 + 1) ^ (-9 / 2 : ℝ)) p :=
    (contDiffAt_fst.add contDiffAt_const).rpow_const_of_ne hs
  have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.exp (-q.2 ^ 2 / (2 * (q.1 + 1)))) p := by
    have hden : 2 * (p.1 + 1) ≠ 0 := by linarith
    have hnum : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => -q.2 ^ 2) p := (contDiffAt_snd.pow 2).neg
    have hdenom : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => 2 * (q.1 + 1)) p :=
      contDiffAt_const.mul (contDiffAt_fst.add contDiffAt_const)
    exact (hnum.div hdenom hden).exp
  have h3 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => P_poly (q.1 + 1) q.2) p := by
    unfold P_poly
    fun_prop
  exact ((h1.mul h2).mul h3).contDiffWithinAt

lemma u0_hasDerivAt_t {t x : ℝ} (ht : -1 < t) :
    HasDerivAt (fun τ => u0 τ x)
      ((t + 1) ^ (-11 / 2 : ℝ) * Real.exp (-x ^ 2 / (2 * (t + 1))) *
        (((-9 / 2 : ℝ) + x ^ 2 / (2 * (t + 1))) * P_poly (t + 1) x +
          (t + 1) * (-2 * x ^ 3 + (14 * (t + 1) - 6) * x ^ 2 +
            (12 * (t + 1) - 18 * (t + 1) ^ 2) * x +
            (16 * (t + 1) ^ 3 - 21 * (t + 1) ^ 2 + 6 * (t + 1))))) t := by
  have hs : 0 < t + 1 := by linarith
  have hsne : t + 1 ≠ 0 := ne_of_gt hs
  have h_s : HasDerivAt (fun τ : ℝ => τ + 1) 1 t := (hasDerivAt_id' t).add_const 1
  have h_pow : HasDerivAt (fun τ : ℝ => (τ + 1) ^ (-9 / 2 : ℝ))
      ((-9 / 2 : ℝ) * (t + 1) ^ (-11 / 2 : ℝ)) t := by
    have h := h_s.rpow_const (p := (-9 / 2 : ℝ)) (Or.inl hsne)
    refine h.congr_deriv ?_
    norm_num
  have h_arg : HasDerivAt (fun τ : ℝ => -x ^ 2 / (2 * (τ + 1)))
      (x ^ 2 / (2 * (t + 1) ^ 2)) t := by
    have hden : HasDerivAt (fun τ : ℝ => 2 * (τ + 1)) 2 t := by
      simpa using h_s.const_mul 2
    have hq := (hasDerivAt_const t (-x ^ 2)).div hden (by positivity)
    refine hq.congr_deriv ?_
    field_simp [hsne]
    ring
  have h_exp : HasDerivAt (fun τ : ℝ => Real.exp (-x ^ 2 / (2 * (τ + 1))))
      (Real.exp (-x ^ 2 / (2 * (t + 1))) * (x ^ 2 / (2 * (t + 1) ^ 2))) t := h_arg.exp
  have h_P : HasDerivAt (fun τ : ℝ => P_poly (τ + 1) x)
      (-2 * x ^ 3 + (14 * (t + 1) - 6) * x ^ 2 + (12 * (t + 1) - 18 * (t + 1) ^ 2) * x +
        (16 * (t + 1) ^ 3 - 21 * (t + 1) ^ 2 + 6 * (t + 1))) t := by
    have h1 := (hasDerivAt_const t (x ^ 4)).sub ((h_s.const_mul 2).mul_const (x ^ 3))
    have h2 := (h_s.mul ((h_s.const_mul 7).sub (hasDerivAt_const t 6))).mul_const (x ^ 2)
    have h3 := (((h_s.pow 2).const_mul 6).mul ((hasDerivAt_const t 1).sub h_s)).mul_const x
    have h4 := (h_s.pow 2).mul ((((h_s.pow 2).const_mul 4).sub (h_s.const_mul 7)).add (hasDerivAt_const t 3))
    have hall := (((h1.add h2).add h3).add h4)
    refine hall.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have hprod := (h_pow.mul h_exp).mul h_P
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply]
  have hrpow : (t + 1) ^ (-9 / 2 : ℝ) = (t + 1) ^ (-11 / 2 : ℝ) * (t + 1) := by
    rw [← Real.rpow_add_one hsne]
    norm_num
  rw [hrpow]
  field_simp [hsne]

lemma u0_hasDerivAt_x {t x : ℝ} (ht : -1 < t) :
    HasDerivAt (u0 t)
      ((t + 1) ^ (-11 / 2 : ℝ) * Real.exp (-x ^ 2 / (2 * (t + 1))) *
        (-x * P_poly (t + 1) x +
          (t + 1) * (4 * x ^ 3 - 6 * (t + 1) * x ^ 2 +
            2 * (t + 1) * (7 * (t + 1) - 6) * x + 6 * (t + 1) ^ 2 * (1 - (t + 1))))) x := by
  have hs : 0 < t + 1 := by linarith
  have hsne : t + 1 ≠ 0 := ne_of_gt hs
  have h_exp : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / (2 * (t + 1))))
      (Real.exp (-x ^ 2 / (2 * (t + 1))) * (-x / (t + 1))) x := by
    have harg : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * (t + 1))) (-x / (t + 1)) x := by
      have h := (((hasDerivAt_id' x).pow 2).neg).div_const (2 * (t + 1))
      refine h.congr_deriv ?_
      field_simp [hsne]
      ring
    exact harg.exp
  have h_P : HasDerivAt (fun y : ℝ => P_poly (t + 1) y)
      (4 * x ^ 3 - 6 * (t + 1) * x ^ 2 + 2 * (t + 1) * (7 * (t + 1) - 6) * x +
        6 * (t + 1) ^ 2 * (1 - (t + 1))) x := by
    have h1 := ((hasDerivAt_id' x).pow 4).sub (((hasDerivAt_id' x).pow 3).const_mul (2 * (t + 1)))
    have h2 := ((hasDerivAt_id' x).pow 2).const_mul ((t + 1) * (7 * (t + 1) - 6))
    have h3 := (hasDerivAt_id' x).const_mul (6 * (t + 1) ^ 2 * (1 - (t + 1)))
    have h4 := hasDerivAt_const x ((t + 1) ^ 2 * (4 * (t + 1) ^ 2 - 7 * (t + 1) + 3))
    have hall := (((h1.add h2).add h3).add h4)
    refine hall.congr_deriv ?_
    ring
  have hfull := (h_exp.const_mul ((t + 1) ^ (-9 / 2 : ℝ))).mul h_P
  refine hfull.congr_deriv ?_
  have hrpow : (t + 1) ^ (-9 / 2 : ℝ) = (t + 1) ^ (-11 / 2 : ℝ) * (t + 1) := by
    rw [← Real.rpow_add_one hsne]
    norm_num
  rw [hrpow]
  field_simp [hsne]

lemma u0_heat {t x : ℝ} (ht : -1 < t) :
    deriv (fun τ => u0 τ x) t = (1 / 2) * deriv (deriv (u0 t)) x := by
  have hs : 0 < t + 1 := by linarith
  have hsne : t + 1 ≠ 0 := ne_of_gt hs
  let Q : ℝ → ℝ := fun y =>
    -y * P_poly (t + 1) y + (t + 1) * (4 * y ^ 3 - 6 * (t + 1) * y ^ 2 +
      2 * (t + 1) * (7 * (t + 1) - 6) * y + 6 * (t + 1) ^ 2 * (1 - (t + 1)))
  have hdx_eq : deriv (u0 t) = fun y =>
      (t + 1) ^ (-11 / 2 : ℝ) * Real.exp (-y ^ 2 / (2 * (t + 1))) * Q y := by
    funext y
    rw [(u0_hasDerivAt_x ht).deriv]
  have h_exp : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / (2 * (t + 1))))
      (Real.exp (-x ^ 2 / (2 * (t + 1))) * (-x / (t + 1))) x := by
    have harg : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * (t + 1))) (-x / (t + 1)) x := by
      have h := (((hasDerivAt_id' x).pow 2).neg).div_const (2 * (t + 1))
      refine h.congr_deriv ?_
      field_simp [hsne]
      ring
    exact harg.exp
  have h_P : HasDerivAt (fun y : ℝ => P_poly (t + 1) y)
      (4 * x ^ 3 - 6 * (t + 1) * x ^ 2 + 2 * (t + 1) * (7 * (t + 1) - 6) * x +
        6 * (t + 1) ^ 2 * (1 - (t + 1))) x := by
    have h1 := ((hasDerivAt_id' x).pow 4).sub (((hasDerivAt_id' x).pow 3).const_mul (2 * (t + 1)))
    have h2 := ((hasDerivAt_id' x).pow 2).const_mul ((t + 1) * (7 * (t + 1) - 6))
    have h3 := (hasDerivAt_id' x).const_mul (6 * (t + 1) ^ 2 * (1 - (t + 1)))
    have h4 := hasDerivAt_const x ((t + 1) ^ 2 * (4 * (t + 1) ^ 2 - 7 * (t + 1) + 3))
    have hall := (((h1.add h2).add h3).add h4)
    refine hall.congr_deriv ?_
    ring
  have h_Q : HasDerivAt Q
      (-P_poly (t + 1) x - x * (4 * x ^ 3 - 6 * (t + 1) * x ^ 2 +
        2 * (t + 1) * (7 * (t + 1) - 6) * x + 6 * (t + 1) ^ 2 * (1 - (t + 1))) +
        (t + 1) * (12 * x ^ 2 - 12 * (t + 1) * x + 2 * (t + 1) * (7 * (t + 1) - 6))) x := by
    dsimp [Q]
    have h1 := ((hasDerivAt_id' x).neg).mul h_P
    have h2 : HasDerivAt (fun y : ℝ => 4 * y ^ 3 - 6 * (t + 1) * y ^ 2 +
        2 * (t + 1) * (7 * (t + 1) - 6) * y + 6 * (t + 1) ^ 2 * (1 - (t + 1)))
        (12 * x ^ 2 - 12 * (t + 1) * x + 2 * (t + 1) * (7 * (t + 1) - 6)) x := by
      have ha := (((hasDerivAt_id' x).pow 3).const_mul 4).sub (((hasDerivAt_id' x).pow 2).const_mul (6 * (t + 1)))
      have hb := (hasDerivAt_id' x).const_mul (2 * (t + 1) * (7 * (t + 1) - 6))
      have hc := hasDerivAt_const x (6 * (t + 1) ^ 2 * (1 - (t + 1)))
      have hall := ((ha.add hb).add hc)
      refine hall.congr_deriv ?_
      ring
    have hall := h1.add (h2.const_mul (t + 1))
    refine hall.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hdxx : HasDerivAt (deriv (u0 t))
      ((t + 1) ^ (-11 / 2 : ℝ) * (Real.exp (-x ^ 2 / (2 * (t + 1))) * (-x / (t + 1))) * Q x +
        (t + 1) ^ (-11 / 2 : ℝ) * Real.exp (-x ^ 2 / (2 * (t + 1))) *
          (-P_poly (t + 1) x - x * (4 * x ^ 3 - 6 * (t + 1) * x ^ 2 +
            2 * (t + 1) * (7 * (t + 1) - 6) * x + 6 * (t + 1) ^ 2 * (1 - (t + 1))) +
            (t + 1) * (12 * x ^ 2 - 12 * (t + 1) * x + 2 * (t + 1) * (7 * (t + 1) - 6)))) x := by
    rw [hdx_eq]
    exact (h_exp.const_mul ((t + 1) ^ (-11 / 2 : ℝ))).mul h_Q
  rw [(u0_hasDerivAt_t ht).deriv, hdxx.deriv]
  dsimp [Q, P_poly]
  field_simp [hsne]
  ring

lemma u0_tendsto_zero_atBot (T : ℝ) (_hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ≤ -R, |u0 t x| < ε := by
  intro ε hε
  let R : ℝ := max 2 (200000 / ε)
  refine ⟨R, fun t ht x hx => ?_⟩
  have hxR : R ≤ -x := by linarith
  have hx2 : (2 : ℝ) ≤ -x := (le_max_left _ _).trans hxR
  have hxabs : |x| = -x := abs_of_nonpos (by linarith)
  have hs1 : (1 : ℝ) ≤ t + 1 := by linarith [ht.1]
  have hs2 : t + 1 ≤ 2 := by linarith [ht.2, hT1]
  have hrpow : (t + 1) ^ (-9 / 2 : ℝ) ≤ 1 := by
    rw [show (-9 / 2 : ℝ) = -(9 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hs1 (by norm_num))
  have hP : |P_poly (t + 1) x| ≤ 100 * x ^ 4 := by
    dsimp [P_poly]
    have hxsq : (4 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx4 : (1 : ℝ) ≤ x ^ 4 := by nlinarith
    have hx1 : |x| ≤ x ^ 4 := by rw [hxabs]; nlinarith
    have hx2' : x ^ 2 ≤ x ^ 4 := by nlinarith
    have hx3 : |x ^ 3| ≤ x ^ 4 := by
      rw [abs_pow, hxabs]
      nlinarith
    have htri : |x ^ 4 - 2 * (t + 1) * x ^ 3 + (t + 1) * (7 * (t + 1) - 6) * x ^ 2 +
        6 * (t + 1) ^ 2 * (1 - (t + 1)) * x + (t + 1) ^ 2 * (4 * (t + 1) ^ 2 - 7 * (t + 1) + 3)| ≤
        |x ^ 4| + |2 * (t + 1) * x ^ 3| + |(t + 1) * (7 * (t + 1) - 6) * x ^ 2| +
        |6 * (t + 1) ^ 2 * (1 - (t + 1)) * x| + |(t + 1) ^ 2 * (4 * (t + 1) ^ 2 - 7 * (t + 1) + 3)| := by
      have hsub := abs_sub (x ^ 4) (2 * (t + 1) * x ^ 3)
      have h1 := abs_add_le (x ^ 4 - 2 * (t + 1) * x ^ 3) ((t + 1) * (7 * (t + 1) - 6) * x ^ 2)
      have h2 := abs_add_le (x ^ 4 - 2 * (t + 1) * x ^ 3 + (t + 1) * (7 * (t + 1) - 6) * x ^ 2)
        (6 * (t + 1) ^ 2 * (1 - (t + 1)) * x)
      have h3 := abs_add_le (x ^ 4 - 2 * (t + 1) * x ^ 3 + (t + 1) * (7 * (t + 1) - 6) * x ^ 2 +
        6 * (t + 1) ^ 2 * (1 - (t + 1)) * x) ((t + 1) ^ 2 * (4 * (t + 1) ^ 2 - 7 * (t + 1) + 3))
      linarith
    have hb1 : |x ^ 4| = x ^ 4 := abs_of_nonneg (by positivity)
    have hb2 : |2 * (t + 1) * x ^ 3| ≤ 4 * x ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      nlinarith
    have hb3 : |(t + 1) * (7 * (t + 1) - 6) * x ^ 2| ≤ 16 * x ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by nlinarith), abs_of_nonneg (by positivity)]
      have hc : (t + 1) * (7 * (t + 1) - 6) ≤ 16 := by nlinarith
      nlinarith [sq_nonneg x]
    have hb4 : |6 * (t + 1) ^ 2 * (1 - (t + 1)) * x| ≤ 24 * x ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      have h1s : |1 - (t + 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hc : 6 * (t + 1) ^ 2 ≤ 24 := by nlinarith
      have hprod1 : 6 * (t + 1) ^ 2 * |1 - (t + 1)| ≤ 24 := by nlinarith [abs_nonneg (1 - (t + 1))]
      nlinarith [abs_nonneg x]
    have hb5 : |(t + 1) ^ 2 * (4 * (t + 1) ^ 2 - 7 * (t + 1) + 3)| ≤ 20 * x ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hq : |4 * (t + 1) ^ 2 - 7 * (t + 1) + 3| ≤ 5 := by
        rw [abs_le]; constructor <;> nlinarith
      have hc : (t + 1) ^ 2 ≤ 4 := by nlinarith
      nlinarith [abs_nonneg (4 * (t + 1) ^ 2 - 7 * (t + 1) + 3)]
    linarith
  have hexp : Real.exp (-x ^ 2 / (2 * (t + 1))) ≤ 1536 / (-x) ^ 6 := by
    have harg : -x ^ 2 / (2 * (t + 1)) ≤ -(x ^ 2 / 4) := by
      have h1 : x ^ 2 / 4 ≤ x ^ 2 / (2 * (t + 1)) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) (by linarith)
      rw [neg_div]
      linarith
    have h1 : Real.exp (-x ^ 2 / (2 * (t + 1))) ≤ Real.exp (-(x ^ 2 / 4)) :=
      Real.exp_le_exp.mpr harg
    rw [Real.exp_neg] at h1
    have hlow : (x ^ 2 / 4) ^ 3 / 6 ≤ Real.exp (x ^ 2 / 4) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ x ^ 2 / 4 by positivity) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum
      nlinarith [sq_nonneg x]
    have hxsq_pos : 0 < x ^ 2 := by nlinarith
    have hpos_low : 0 < (x ^ 2 / 4) ^ 3 / 6 := by positivity
    have h2 : (Real.exp (x ^ 2 / 4))⁻¹ ≤ ((x ^ 2 / 4) ^ 3 / 6)⁻¹ := inv_anti₀ hpos_low hlow
    have heq : ((x ^ 2 / 4) ^ 3 / 6)⁻¹ = 384 / (-x) ^ 6 := by
      have hxne : -x ≠ 0 := by linarith
      field_simp [hxne]
      ring
    have h384 : 384 / (-x) ^ 6 ≤ 1536 / (-x) ^ 6 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [h1.trans h2]
  have hval : |u0 t x| ≤ 153600 / (-x) ^ 2 := by
    dsimp [u0]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      abs_of_pos (Real.exp_pos _)]
    have h1 : (t + 1) ^ (-9 / 2 : ℝ) * Real.exp (-x ^ 2 / (2 * (t + 1))) ≤
        1 * (1536 / (-x) ^ 6) :=
      mul_le_mul hrpow hexp (le_of_lt (Real.exp_pos _)) zero_le_one
    have h2 : (t + 1) ^ (-9 / 2 : ℝ) * Real.exp (-x ^ 2 / (2 * (t + 1))) *
        |P_poly (t + 1) x| ≤ (1536 / (-x) ^ 6) * (100 * x ^ 4) := by
      have := mul_le_mul h1 hP (abs_nonneg _) (by positivity)
      simpa using this
    have heq : (1536 / (-x) ^ 6) * (100 * x ^ 4) = 153600 / (-x) ^ 2 := by
      have hxne : -x ≠ 0 := by linarith
      field_simp [hxne]
      ring
    linarith
  have hlt : 153600 / (-x) ^ 2 < ε := by
    have hR2 : 200000 / ε ≤ -x := (le_max_right _ _).trans hxR
    have hmul : 200000 ≤ (-x) * ε := (div_le_iff₀ hε).mp hR2
    have hsq : (-x) ≤ (-x) ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Parabolic maximum principle on `{ (t, x) | t₀ ≤ t ≤ T, a t ≤ x ≤ b t }`. -/
lemma parabolic_max_principle {t₀ T : ℝ} (_ht₀T : t₀ < T)
    {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc t₀ T)) (hb : ContinuousOn b (Icc t₀ T))
    (_hab : ∀ t ∈ Icc t₀ T, a t < b t)
    {w : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2)
      {p | p.1 ∈ Icc t₀ T ∧ p.2 ∈ Icc (a p.1) (b p.1)})
    (hdiff_t : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo (a t) (b t),
      DifferentiableAt ℝ (fun τ => w τ x) t)
    (hdiff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo (a t) (b t),
      DifferentiableAt ℝ (w t) x ∧ DifferentiableAt ℝ (deriv (w t)) x)
    (hpde : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo (a t) (b t),
      deriv (fun τ => w τ x) t - (1 / 2) * deriv (deriv (w t)) x ≤ 0)
    (hbot : ∀ x ∈ Icc (a t₀) (b t₀), w t₀ x ≤ 0)
    (hleft : ∀ t ∈ Icc t₀ T, w t (a t) ≤ 0)
    (hright : ∀ t ∈ Icc t₀ T, w t (b t) ≤ 0) :
    ∀ t ∈ Icc t₀ T, ∀ x ∈ Icc (a t) (b t), w t x ≤ 0 := by
  let K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc t₀ T ∧ p.2 ∈ Icc (a p.1) (b p.1)}
  have hK_comp : IsCompact K := by
    have hK_sub : K ⊆ Icc t₀ T ×ˢ Icc (sInf (a '' Icc t₀ T)) (sSup (b '' Icc t₀ T)) := by
      rintro ⟨t, x⟩ ⟨ht, hx1, hx2⟩
      refine ⟨ht, ?_, ?_⟩
      · have hbdd : BddBelow (a '' Icc t₀ T) := (isCompact_Icc.image_of_continuousOn ha).bddBelow
        exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans hx1
      · have hbdd : BddAbove (b '' Icc t₀ T) := (isCompact_Icc.image_of_continuousOn hb).bddAbove
        exact hx2.trans (le_csSup hbdd ⟨t, ht, rfl⟩)
    have hK_cl : IsClosed K := by
      have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc t₀ T} := isClosed_Icc.preimage continuous_fst
      have h2 : ContinuousOn (fun p : ℝ × ℝ => p.2 - a p.1) {p | p.1 ∈ Icc t₀ T} :=
        continuous_snd.continuousOn.sub (ha.comp continuous_fst.continuousOn fun p hp => hp)
      have h3 : ContinuousOn (fun p : ℝ × ℝ => b p.1 - p.2) {p | p.1 ∈ Icc t₀ T} :=
        (hb.comp continuous_fst.continuousOn fun p hp => hp).sub continuous_snd.continuousOn
      have hEq : K = ({p : ℝ × ℝ | p.1 ∈ Icc t₀ T} ∩ {p | 0 ≤ p.2 - a p.1}) ∩
          ({p : ℝ × ℝ | p.1 ∈ Icc t₀ T} ∩ {p | 0 ≤ b p.1 - p.2}) := by
        ext ⟨t, x⟩
        simp only [K, mem_inter_iff, mem_ofPred_eq, mem_Icc, sub_nonneg]
        tauto
      rw [hEq]
      exact (h2.preimage_isClosed_of_isClosed h1 isClosed_Ici).inter
        (h3.preimage_isClosed_of_isClosed h1 isClosed_Ici)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_cl hK_sub
  intro t ht x hx
  suffices hε : ∀ ε : ℝ, 0 < ε → w t x ≤ ε * (t - t₀) by
    by_contra hpos
    push Not at hpos
    by_cases ht0 : t = t₀
    · subst ht0
      linarith [hbot x hx]
    · have hdt : 0 < t - t₀ := sub_pos.mpr (lt_of_le_of_ne ht.1 (Ne.symm ht0))
      have hlt := hε (w t x / (2 * (t - t₀))) (by positivity)
      have heq : w t x / (2 * (t - t₀)) * (t - t₀) = w t x / 2 := by
        field_simp [ne_of_gt hdt]
      linarith
  intro ε hε
  let g : ℝ × ℝ → ℝ := fun p => w p.1 p.2 - ε * (p.1 - t₀)
  have hg_cont : ContinuousOn g K :=
    hcont.sub ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
  have hK_ne : K.Nonempty := ⟨(t, x), ht, hx⟩
  obtain ⟨⟨ts, xs⟩, hmem_s, hmax_s⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
  have hle : g (t, x) ≤ g (ts, xs) := hmax_s ⟨ht, hx⟩
  suffices hstar : g (ts, xs) ≤ 0 by
    dsimp [g] at hle
    linarith
  rcases hmem_s with ⟨hts, hxs1, hxs2⟩
  by_cases ht0 : ts = t₀
  · dsimp [g]
    rw [ht0, sub_self, mul_zero, sub_zero]
    exact hbot xs (ht0 ▸ ⟨hxs1, hxs2⟩)
  · by_cases hxa : xs = a ts
    · dsimp [g]
      rw [hxa]
      have : 0 ≤ ε * (ts - t₀) := mul_nonneg (le_of_lt hε) (by linarith [hts.1])
      linarith [hleft ts hts]
    · by_cases hxb : xs = b ts
      · dsimp [g]
        rw [hxb]
        have : 0 ≤ ε * (ts - t₀) := mul_nonneg (le_of_lt hε) (by linarith [hts.1])
        linarith [hright ts hts]
      · exfalso
        have ht_ioc : ts ∈ Ioc t₀ T := ⟨lt_of_le_of_ne hts.1 (Ne.symm ht0), hts.2⟩
        have hx_ioo : xs ∈ Ioo (a ts) (b ts) :=
          ⟨lt_of_le_of_ne hxs1 (Ne.symm hxa), lt_of_le_of_ne hxs2 hxb⟩
        have hdt_ge : ε ≤ deriv (fun τ => w τ xs) ts := by
          have ha_cont := ha ts hts
          have hb_cont := hb ts hts
          have ha_ev : ∀ᶠ τ in 𝓝[Icc t₀ T] ts, a τ < xs :=
            ha_cont.eventually (Iio_mem_nhds hx_ioo.1)
          have hb_ev : ∀ᶠ τ in 𝓝[Icc t₀ T] ts, xs < b τ :=
            hb_cont.eventually (Ioi_mem_nhds hx_ioo.2)
          have hboth : ∀ᶠ τ in 𝓝[<] ts, τ ∈ Icc t₀ T ∧ a τ < xs ∧ xs < b τ := by
            have hmem_icc : ∀ᶠ τ in 𝓝[<] ts, τ ∈ Icc t₀ T := by
              filter_upwards [Ioo_mem_nhdsLT ht_ioc.1] with τ hτ
              exact ⟨le_of_lt hτ.1, (le_of_lt hτ.2).trans ht_ioc.2⟩
            have h1 := (ha_ev.and hb_ev).filter_mono
              (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem_icc))
            exact hmem_icc.and h1
          have hslope : Tendsto (fun τ => (w τ xs - ε * (τ - t₀) - (w ts xs - ε * (ts - t₀))) / (τ - ts))
              (𝓝[<] ts) (𝓝 (deriv (fun τ => w τ xs) ts - ε)) := by
            have hdg : HasDerivAt (fun τ => w τ xs - ε * (τ - t₀)) (deriv (fun τ => w τ xs) ts - ε) ts := by
              have h1 := (hdiff_t ts ht_ioc xs hx_ioo).hasDerivAt
              have h2 : HasDerivAt (fun τ => ε * (τ - t₀)) ε ts := by
                have h := ((hasDerivAt_id' ts).sub (hasDerivAt_const ts t₀)).const_mul ε
                simpa using h
              exact h1.sub h2
            have h := hdg.tendsto_slope
            have hlt : 𝓝[<] ts ≤ 𝓝[≠] ts := nhdsWithin_mono ts (fun _ h => ne_of_lt h)
            refine (h.mono_left hlt).congr fun τ => ?_
            simp [slope_def_field]
          have hnonneg : ∀ᶠ τ in 𝓝[<] ts,
              0 ≤ (w τ xs - ε * (τ - t₀) - (w ts xs - ε * (ts - t₀))) / (τ - ts) := by
            filter_upwards [hboth, self_mem_nhdsWithin] with τ ⟨hτ_icc, haτ, hbτ⟩ hτlt
            rw [mem_Iio] at hτlt
            have hmaxτ : g (τ, xs) ≤ g (ts, xs) := hmax_s ⟨hτ_icc, le_of_lt haτ, le_of_lt hbτ⟩
            dsimp [g] at hmaxτ
            exact div_nonneg_of_nonpos (by linarith) (by linarith)
          have hge0 : 0 ≤ deriv (fun τ => w τ xs) ts - ε :=
            ge_of_tendsto hslope hnonneg
          linarith
        have hdxx_le : deriv (deriv (w ts)) xs ≤ 0 := by
          have hx_max : IsLocalMax (w ts) xs := by
            filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
            have hle_y : g (ts, y) ≤ g (ts, xs) := hmax_s ⟨hts, le_of_lt hy.1, le_of_lt hy.2⟩
            dsimp [g] at hle_y
            linarith
          have hd0 : deriv (w ts) xs = 0 := hx_max.hasDerivAt_eq_zero (hdiff_x ts ht_ioc xs hx_ioo).1.hasDerivAt
          by_contra hpos
          push Not at hpos
          have hlim := (hdiff_x ts ht_ioc xs hx_ioo).2.hasDerivAt.tendsto_slope_zero_right
          have hev_dpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < deriv (w ts) (xs + h) := by
            filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with h hh hpos'
            rw [mem_Ioi] at hpos'
            rw [smul_eq_mul, hd0, sub_zero] at hh
            have := mul_pos hpos' hh
            rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos'), one_mul] at this
          have hadd_lim : Tendsto (fun h : ℝ => xs + h) (𝓝[>] 0) (𝓝 xs) := by
            have h1 : Tendsto (fun h : ℝ => xs + h) (𝓝 0) (𝓝 (xs + 0)) :=
              tendsto_const_nhds.add tendsto_id
            rw [add_zero] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          have hev_ioo : ∀ᶠ h in 𝓝[>] (0 : ℝ), xs + h ∈ Ioo (a ts) (b ts) :=
            hadd_lim.eventually (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)
          have hev_max : ∀ᶠ h in 𝓝[>] (0 : ℝ), w ts (xs + h) ≤ w ts xs :=
            hadd_lim.eventually hx_max
          have hall_ev := hev_dpos.and (hev_ioo.and hev_max)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall_ev
          rcases hall_ev with ⟨δ, hδ, hall'⟩
          have hall : ∀ {h : ℝ}, 0 < h → h < δ →
              0 < deriv (w ts) (xs + h) ∧ xs + h ∈ Ioo (a ts) (b ts) ∧ w ts (xs + h) ≤ w ts xs :=
            fun h0 hlt => hall' (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact hlt) h0
          have hlt_x : xs < xs + δ / 2 := by linarith
          have hcont_seg : ContinuousOn (w ts) (Icc xs (xs + δ / 2)) := by
            intro y hy
            have hy_ioo : y ∈ Ioo (a ts) (b ts) := by
              by_cases hy0 : y = xs
              · rwa [hy0]
              · have hpos_y : 0 < y - xs := lt_of_le_of_ne (by linarith [hy.1]) (Ne.symm (sub_ne_zero.mpr hy0))
                have hlt_δ : y - xs < δ := by linarith [hy.2]
                simpa [add_sub_cancel] using (hall hpos_y hlt_δ).2.1
            exact (hdiff_x ts ht_ioc y hy_ioo).1.continuousAt.continuousWithinAt
          have hdiff_seg : ∀ y ∈ Ioo xs (xs + δ / 2), HasDerivAt (w ts) (deriv (w ts) y) y := by
            intro y hy
            have hpos_y : 0 < y - xs := by linarith [hy.1]
            have hlt_δ : y - xs < δ := by linarith [hy.2]
            have hy_ioo : y ∈ Ioo (a ts) (b ts) := by
              simpa [add_sub_cancel] using (hall hpos_y hlt_δ).2.1
            exact (hdiff_x ts ht_ioc y hy_ioo).1.hasDerivAt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (w ts) (deriv (w ts)) hlt_x hcont_seg hdiff_seg
          have hc_pos : 0 < c - xs := by linarith [hc.1]
          have hc_lt : c - xs < δ := by linarith [hc.2]
          have hdc_pos : 0 < deriv (w ts) c := by
            simpa [add_sub_cancel] using (hall hc_pos hc_lt).1
          have hmax_end : w ts (xs + δ / 2) ≤ w ts xs :=
            (hall (by linarith) (by linarith)).2.2
          have hslope_le : (w ts (xs + δ / 2) - w ts xs) / ((xs + δ / 2) - xs) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          linarith
        have hp := hpde ts ht_ioc xs hx_ioo
        linarith

end MO307473

-- === MO307473/VolterraC1.lean ===

namespace MO307473

open Set Filter Topology MeasureTheory intervalIntegral

/-- Standard 1D heat kernel `G(τ, z) = (2π τ)^(-1/2) exp(-z^2 / (2 τ))` for `τ > 0`. -/
noncomputable def G (τ z : ℝ) : ℝ :=
  if 0 < τ then (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-z ^ 2 / (2 * τ)) else 0

/-- Double-layer heat kernel `K(τ, z) = -∂_z G(τ, z) = z / (√(2π) τ^(3/2)) exp(-z^2 / (2 τ))` for `τ > 0`. -/
noncomputable def K (τ z : ℝ) : ℝ :=
  if 0 < τ then
    z / (Real.sqrt (2 * Real.pi) * τ ^ (3 / 2 : ℝ)) * Real.exp (-z ^ 2 / (2 * τ))
  else 0

lemma G_nonneg (τ z : ℝ) : 0 ≤ G τ z := by
  dsimp [G]
  split_ifs
  · positivity
  · exact le_rfl

lemma K_nonneg {τ z : ℝ} (hz : 0 ≤ z) : 0 ≤ K τ z := by
  dsimp [K]
  split_ifs
  · positivity
  · exact le_rfl

lemma K_pos {τ z : ℝ} (hτ : 0 < τ) (hz : 0 < z) : 0 < K τ z := by
  dsimp [K]
  rw [if_pos hτ]
  positivity

/-- Quotient `q(t, r) = (b(t - r) - b(t)) / r = ∫ θ in 0..1, -b'(t - θ r)`. -/
noncomputable def qSlope (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, -b' (t - θ * r)

/-- Time derivative `∂_t q(t, r) = ∫ θ in 0..1, -b''(t - θ r)`. -/
noncomputable def qSlope_t (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, -b'' (t - θ * r)

lemma qSlope_mul_eq {t r : ℝ} (ht : t < 1) (hr0 : 0 ≤ r) :
    r * qSlope t r = b (t - r) - b t := by
  by_cases hr : r = 0
  · simp [hr]
  · have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => b (t - u * r)) (r * (-b' (t - θ * r))) θ := by
      intro θ hθ
      rw [uIcc_of_le zero_le_one] at hθ
      have harg_lt : t - θ * r < 1 := by nlinarith [hθ.1]
      have hlin : HasDerivAt (fun u : ℝ => t - u * r) (-r) θ := by
        have h := ((hasDerivAt_id' θ).mul_const r).const_sub t
        refine h.congr_deriv ?_
        ring
      have hcomp := (hasDerivAt_b harg_lt).comp θ hlin
      refine hcomp.congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun θ => r * (-b' (t - θ * r))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      intro θ hθ
      have harg_lt : t - θ * r < 1 := by nlinarith [hθ.1]
      have hcont_b' : ContinuousAt b' (t - θ * r) := (hasDerivAt_b' harg_lt).continuousAt
      have hcont_arg : ContinuousAt (fun u : ℝ => t - u * r) θ := by fun_prop
      exact (continuousAt_const.mul (ContinuousAt.comp (g := b') (f := fun u => t - u * r) hcont_b' hcont_arg).neg).continuousWithinAt
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
    dsimp [qSlope]
    rw [← intervalIntegral.integral_const_mul]
    simpa using hftc

lemma qSlope_nonneg {t r : ℝ} (ht : t < 1) (hr : 0 ≤ r) : 0 ≤ qSlope t r := by
  dsimp [qSlope]
  apply integral_nonneg zero_le_one
  intro θ hθ
  have harg : t - θ * r < 1 := by nlinarith [hθ.1]
  linarith [b'_neg harg]

lemma qSlope_le {T t r : ℝ} (hT : T < 1) (htT : t ≤ T) (hr0 : 0 ≤ r) :
    qSlope t r ≤ -b' T := by
  dsimp [qSlope]
  have h1 : ∫ _θ in (0 : ℝ)..1, (-b' T) = -b' T := by simp
  rw [← h1]
  apply integral_mono_on zero_le_one
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro θ hθ
    have harg : t - θ * r < 1 := by nlinarith [hθ.1]
    have hcont_b' : ContinuousAt b' (t - θ * r) := (hasDerivAt_b' harg).continuousAt
    exact ((ContinuousAt.comp (g := b') (f := fun u : ℝ => t - u * r) hcont_b' (by fun_prop)).neg).continuousWithinAt
  · exact intervalIntegrable_const
  · intro θ hθ
    have hle : t - θ * r ≤ T := by nlinarith [hθ.1]
    dsimp [b']
    have h1' : 1 - T ≤ 1 - (t - θ * r) := by linarith
    have h2' : 0 < 1 - T := by linarith
    have hrpow : (1 - (t - θ * r)) ^ (-3 / 4 : ℝ) ≤ (1 - T) ^ (-3 / 4 : ℝ) := by
      rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_neg (le_of_lt h2')]
      exact inv_anti₀ (Real.rpow_pos_of_pos h2' _)
        (Real.rpow_le_rpow (le_of_lt h2') h1' (by norm_num))
    linarith

lemma qSlope_t_nonneg {t r : ℝ} (ht : t < 1) (hr : 0 ≤ r) : 0 ≤ qSlope_t t r := by
  dsimp [qSlope_t]
  apply integral_nonneg zero_le_one
  intro θ hθ
  have harg : t - θ * r < 1 := by nlinarith [hθ.1]
  dsimp [b'']
  have hpos : 0 < (1 - (t - θ * r)) ^ (-7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  linarith

lemma qSlope_t_le {T t r : ℝ} (hT : T < 1) (htT : t ≤ T) (hr0 : 0 ≤ r) :
    qSlope_t t r ≤ -b'' T := by
  dsimp [qSlope_t]
  have h1 : ∫ _θ in (0 : ℝ)..1, (-b'' T) = -b'' T := by simp
  rw [← h1]
  apply integral_mono_on zero_le_one
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro θ hθ
    have harg : t - θ * r < 1 := by nlinarith [hθ.1]
    have hcont : ContinuousAt b'' (t - θ * r) := by
      have h1' : ContinuousAt (fun τ : ℝ => 1 - τ) (t - θ * r) := by fun_prop
      exact continuousAt_const.mul (h1'.rpow_const (Or.inl (by linarith : 1 - (t - θ * r) ≠ 0)))
    exact ((ContinuousAt.comp (g := b'') (f := fun u : ℝ => t - u * r) hcont (by fun_prop)).neg).continuousWithinAt
  · exact intervalIntegrable_const
  · intro θ hθ
    have hle : t - θ * r ≤ T := by nlinarith [hθ.1]
    dsimp [b'']
    have h1' : 1 - T ≤ 1 - (t - θ * r) := by linarith
    have h2' : 0 < 1 - T := by linarith
    have hrpow : (1 - (t - θ * r)) ^ (-7 / 4 : ℝ) ≤ (1 - T) ^ (-7 / 4 : ℝ) := by
      rw [show (-7 / 4 : ℝ) = -(7 / 4 : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_neg (le_of_lt h2')]
      exact inv_anti₀ (Real.rpow_pos_of_pos h2' _)
        (Real.rpow_le_rpow (le_of_lt h2') h1' (by norm_num))
    linarith

lemma hasDerivAt_qSlope_left {t r : ℝ} (ht : t < 1) (hr0 : 0 ≤ r) :
    HasDerivAt (fun τ => qSlope τ r) (qSlope_t t r) t := by
  let T1 : ℝ := (t + 1) / 2
  have hT1 : T1 < 1 := by dsimp [T1]; linarith
  have hε : 0 < (1 - t) / 2 := by linarith
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (s := Metric.ball t ((1 - t) / 2))
    (F := fun τ θ => -b' (τ - θ * r))
    (F' := fun τ θ => -b'' (τ - θ * r))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := t)
    (bound := fun _ => -b'' T1)
    (Metric.ball_mem_nhds t hε)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hmain.2
  · filter_upwards [Metric.ball_mem_nhds t hε] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hτT1 : τ < T1 := by dsimp [T1]; linarith [(abs_lt.mp hτ).2]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    rw [uIoc_of_le zero_le_one]
    intro θ hθ
    have harg : τ - θ * r < 1 := by nlinarith [hθ.1]
    exact ((ContinuousAt.comp (g := b') (f := fun u : ℝ => τ - u * r)
      (hasDerivAt_b' harg).continuousAt (by fun_prop)).neg).continuousWithinAt
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro θ hθ
    have harg : t - θ * r < 1 := by nlinarith [hθ.1]
    have hcont_b' : ContinuousAt b' (t - θ * r) := (hasDerivAt_b' harg).continuousAt
    exact ((ContinuousAt.comp (g := b') (f := fun u : ℝ => t - u * r) hcont_b' (by fun_prop)).neg).continuousWithinAt
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    rw [uIoc_of_le zero_le_one]
    intro θ hθ
    have harg : t - θ * r < 1 := by nlinarith [hθ.1]
    have hcont : ContinuousAt b'' (t - θ * r) := by
      have h1' : ContinuousAt (fun u : ℝ => 1 - u) (t - θ * r) := by fun_prop
      exact continuousAt_const.mul (h1'.rpow_const (Or.inl (by linarith : 1 - (t - θ * r) ≠ 0)))
    exact ((ContinuousAt.comp (g := b'') (f := fun u : ℝ => t - u * r) hcont (by fun_prop)).neg).continuousWithinAt
  · refine ae_of_all _ fun θ hθ => ?_
    rw [uIoc_of_le zero_le_one] at hθ
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hτT1 : τ < T1 := by dsimp [T1]; linarith [(abs_lt.mp hτ).2]
    have hle : τ - θ * r ≤ T1 := by nlinarith [hθ.1]
    have hlt1 : τ - θ * r < 1 := lt_of_le_of_lt hle hT1
    rw [Real.norm_eq_abs, abs_neg]
    have hneg : b'' (τ - θ * r) < 0 := by
      dsimp [b'']
      have hpos : 0 < (1 - (τ - θ * r)) ^ (-7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      linarith
    rw [abs_of_neg hneg]
    dsimp [b'']
    have h1' : 1 - T1 ≤ 1 - (τ - θ * r) := by linarith
    have h2' : 0 < 1 - T1 := by linarith
    have hrpow : (1 - (τ - θ * r)) ^ (-7 / 4 : ℝ) ≤ (1 - T1) ^ (-7 / 4 : ℝ) := by
      rw [show (-7 / 4 : ℝ) = -(7 / 4 : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_neg (le_of_lt h2')]
      exact inv_anti₀ (Real.rpow_pos_of_pos h2' _)
        (Real.rpow_le_rpow (le_of_lt h2') h1' (by norm_num))
    linarith
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun θ hθ => ?_
    rw [uIoc_of_le zero_le_one] at hθ
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hτT1 : τ < T1 := by dsimp [T1]; linarith [(abs_lt.mp hτ).2]
    have harg : τ - θ * r < 1 := by nlinarith [hθ.1]
    have hlin : HasDerivAt (fun u : ℝ => u - θ * r) 1 τ := (hasDerivAt_id' τ).sub_const (θ * r)
    have hcomp := ((hasDerivAt_b' harg).comp τ hlin).neg
    refine hcomp.congr_deriv ?_
    ring

lemma continuousOn_qSlope {T : ℝ} (hT : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ => qSlope p.1 p.2) {p | p.1 ≤ T ∧ 0 ≤ p.2} := by
  intro p hp
  rw [ContinuousWithinAt]
  have h1 : ∀ᶠ q in 𝓝[{q : ℝ × ℝ | q.1 ≤ T ∧ 0 ≤ q.2}] p,
      ContinuousOn (fun θ : ℝ => -b' (q.1 - θ * q.2)) (Icc 0 1) := by
    filter_upwards [self_mem_nhdsWithin] with q hq θ hθ
    have harg : q.1 - θ * q.2 < 1 := by nlinarith [hq.1, hq.2, hθ.1]
    exact ((ContinuousAt.comp (g := b') (f := fun u : ℝ => q.1 - u * q.2)
      (hasDerivAt_b' harg).continuousAt (by fun_prop)).neg).continuousWithinAt
  have hlim : Tendsto (fun q : ℝ × ℝ => ∫ θ in Ioc (0 : ℝ) 1, -b' (q.1 - θ * q.2))
      (𝓝[{q : ℝ × ℝ | q.1 ≤ T ∧ 0 ≤ q.2}] p) (𝓝 (∫ θ in Ioc (0 : ℝ) 1, -b' (p.1 - θ * p.2))) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => -b' T)
    · filter_upwards [h1] with q hq
      exact (hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with q hq
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
      have hle : q.1 - θ * q.2 ≤ T := by nlinarith [hq.1, hq.2, hθ.1]
      have hlt : q.1 - θ * q.2 < 1 := lt_of_le_of_lt hle hT
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [b'_neg hlt])]
      dsimp [b']
      have h1' : 1 - T ≤ 1 - (q.1 - θ * q.2) := by linarith
      have h2' : 0 < 1 - T := by linarith
      have hrpow : (1 - (q.1 - θ * q.2)) ^ (-3 / 4 : ℝ) ≤ (1 - T) ^ (-3 / 4 : ℝ) := by
        rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_neg (le_of_lt h2')]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2' _)
          (Real.rpow_le_rpow (le_of_lt h2') h1' (by norm_num))
      linarith
    · exact continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
      have harg : p.1 - θ * p.2 < 1 := by nlinarith [hp.1, hp.2, hθ.1]
      have hcont : ContinuousAt (fun q : ℝ × ℝ => -b' (q.1 - θ * q.2)) p :=
        (ContinuousAt.comp (g := b') (f := fun q : ℝ × ℝ => q.1 - θ * q.2)
          (hasDerivAt_b' harg).continuousAt (by fun_prop)).neg
      exact hcont.continuousWithinAt
  simpa only [qSlope, integral_of_le zero_le_one] using hlim

lemma continuousOn_qSlope_t {T : ℝ} (hT : T < 1) :
    ContinuousOn (fun p : ℝ × ℝ => qSlope_t p.1 p.2) {p | p.1 ≤ T ∧ 0 ≤ p.2} := by
  intro p hp
  rw [ContinuousWithinAt]
  have hlim : Tendsto (fun q : ℝ × ℝ => ∫ θ in Ioc (0 : ℝ) 1, -b'' (q.1 - θ * q.2))
      (𝓝[{q : ℝ × ℝ | q.1 ≤ T ∧ 0 ≤ q.2}] p) (𝓝 (∫ θ in Ioc (0 : ℝ) 1, -b'' (p.1 - θ * p.2))) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => -b'' T)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hcont : ContinuousOn (fun θ : ℝ => -b'' (q.1 - θ * q.2)) (Icc 0 1) := by
        intro θ hθ
        have harg : q.1 - θ * q.2 < 1 := by nlinarith [hq.1, hq.2, hθ.1]
        have hb2 : ContinuousAt b'' (q.1 - θ * q.2) := by
          have h1' : ContinuousAt (fun u : ℝ => 1 - u) (q.1 - θ * q.2) := by fun_prop
          exact continuousAt_const.mul (h1'.rpow_const (Or.inl (by linarith : 1 - (q.1 - θ * q.2) ≠ 0)))
        exact ((ContinuousAt.comp (g := b'') (f := fun u : ℝ => q.1 - u * q.2) hb2 (by fun_prop)).neg).continuousWithinAt
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with q hq
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
      have hle : q.1 - θ * q.2 ≤ T := by nlinarith [hq.1, hq.2, hθ.1]
      have hlt : q.1 - θ * q.2 < 1 := lt_of_le_of_lt hle hT
      have hneg : b'' (q.1 - θ * q.2) < 0 := by
        dsimp [b'']
        have hpos : 0 < (1 - (q.1 - θ * q.2)) ^ (-7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        linarith
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      dsimp [b'']
      have h1' : 1 - T ≤ 1 - (q.1 - θ * q.2) := by linarith
      have h2' : 0 < 1 - T := by linarith
      have hrpow : (1 - (q.1 - θ * q.2)) ^ (-7 / 4 : ℝ) ≤ (1 - T) ^ (-7 / 4 : ℝ) := by
        rw [show (-7 / 4 : ℝ) = -(7 / 4 : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_neg (le_of_lt h2')]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2' _)
          (Real.rpow_le_rpow (le_of_lt h2') h1' (by norm_num))
      linarith
    · exact continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
      have harg : p.1 - θ * p.2 < 1 := by nlinarith [hp.1, hp.2, hθ.1]
      have hb2 : ContinuousAt b'' (p.1 - θ * p.2) := by
        have h1' : ContinuousAt (fun u : ℝ => 1 - u) (p.1 - θ * p.2) := by fun_prop
        exact continuousAt_const.mul (h1'.rpow_const (Or.inl (by linarith : 1 - (p.1 - θ * p.2) ≠ 0)))
      exact ((ContinuousAt.comp (g := b'') (f := fun q : ℝ × ℝ => q.1 - θ * q.2) hb2 (by fun_prop)).neg).continuousWithinAt
  simpa only [qSlope_t, integral_of_le zero_le_one] using hlim

/-- Smooth factor `Fker t r = (2π)^(-1/2) q(t, r) exp(-(r/2) q(t, r)^2)` of `K(r, b(t-r) - b(t))`. -/
noncomputable def Fker (t r : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * qSlope t r * Real.exp (-(r / 2) * (qSlope t r) ^ 2)

/-- Time derivative `∂_t Fker t r`. -/
noncomputable def Fker_t (t r : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * qSlope_t t r * (1 - r * (qSlope t r) ^ 2) *
    Real.exp (-(r / 2) * (qSlope t r) ^ 2)

lemma Fker_eq_K {t r : ℝ} (ht : t < 1) (hr : 0 < r) :
    r ^ (-1 / 2 : ℝ) * Fker t r = K r (b (t - r) - b t) := by
  dsimp [Fker, K]
  rw [if_pos hr, ← qSlope_mul_eq ht (le_of_lt hr)]
  have hexp : -(r * qSlope t r) ^ 2 / (2 * r) = -(r / 2) * (qSlope t r) ^ 2 := by
    field_simp [ne_of_gt hr]
  rw [hexp]
  have hrpow : r / r ^ (3 / 2 : ℝ) = r ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hr), ← Real.rpow_one_add' (le_of_lt hr) (by norm_num)]
    norm_num
  have hfac : r * qSlope t r / (Real.sqrt (2 * Real.pi) * r ^ (3 / 2 : ℝ)) =
      r ^ (-1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * qSlope t r) := by
    rw [← hrpow]
    ring
  rw [hfac]
  ring

lemma hasDerivAt_Fker_left {t r : ℝ} (ht : t < 1) (hr0 : 0 ≤ r) :
    HasDerivAt (fun τ => Fker τ r) (Fker_t t r) t := by
  have hq := hasDerivAt_qSlope_left ht hr0
  have harg : HasDerivAt (fun τ => -(r / 2) * (qSlope τ r) ^ 2)
      (-r * qSlope t r * qSlope_t t r) t := by
    have h := (hq.pow 2).const_mul (-(r / 2))
    refine h.congr_deriv ?_
    ring
  have hexp := harg.exp
  have hprod := (hq.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mul hexp
  refine hprod.congr_deriv ?_
  dsimp [Fker_t]
  ring

lemma Fker_bound {T t r : ℝ} (hT : T < 1) (htT : t ≤ T) (hr0 : 0 ≤ r) :
    |Fker t r| ≤ -b' T := by
  have hq0 := qSlope_nonneg (lt_of_le_of_lt htT hT) hr0
  have hqle := qSlope_le hT htT hr0
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : Real.exp (-(r / 2) * (qSlope t r) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (qSlope t r)])
  dsimp [Fker]
  rw [abs_of_nonneg (by positivity)]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * qSlope t r ≤ 1 * (-b' T) :=
    mul_le_mul hinv hqle hq0 zero_le_one
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * qSlope t r * Real.exp (-(r / 2) * (qSlope t r) ^ 2) ≤
      (-b' T) * 1 :=
    mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by linarith)
  linarith

lemma Fker_t_bound {T t r : ℝ} (hT : T < 1) (htT : t ≤ T) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |Fker_t t r| ≤ (-b'' T) * (1 + (-b' T) ^ 2) := by
  have hq0 := qSlope_nonneg (lt_of_le_of_lt htT hT) hr0
  have hqle := qSlope_le hT htT hr0
  have hqt0 := qSlope_t_nonneg (lt_of_le_of_lt htT hT) hr0
  have hqtle := qSlope_t_le hT htT hr0
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : Real.exp (-(r / 2) * (qSlope t r) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (qSlope t r)])
  have h1m : |1 - r * (qSlope t r) ^ 2| ≤ 1 + (-b' T) ^ 2 := by
    rw [abs_le]
    have hsq : r * (qSlope t r) ^ 2 ≤ (-b' T) ^ 2 := by
      have hqsq : (qSlope t r) ^ 2 ≤ (-b' T) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (qSlope t r)]
    constructor <;> nlinarith [sq_nonneg (qSlope t r)]
  dsimp [Fker_t]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hqt0,
    abs_of_pos (Real.exp_pos _)]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * qSlope_t t r ≤ -b'' T := by
    have := mul_le_mul hinv hqtle hqt0 zero_le_one
    linarith
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * qSlope_t t r * |1 - r * (qSlope t r) ^ 2| ≤
      (-b'' T) * (1 + (-b' T) ^ 2) :=
    mul_le_mul h1 h1m (abs_nonneg _) (by linarith)
  have h3 : (Real.sqrt (2 * Real.pi))⁻¹ * qSlope_t t r * |1 - r * (qSlope t r) ^ 2| *
      Real.exp (-(r / 2) * (qSlope t r) ^ 2) ≤ ((-b'' T) * (1 + (-b' T) ^ 2)) * 1 := by
    have hb2nn : 0 ≤ -b'' T := by
      dsimp [b'']
      have hpos : 0 < (1 - T) ^ (-7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      linarith
    exact mul_le_mul h2 hexp (le_of_lt (Real.exp_pos _)) (by positivity)
  linarith

/-- Boundary trace `gFun(t) = u0(t, b(t))` and its derivative `gFun'(t)`. -/
noncomputable def gFun (t : ℝ) : ℝ := u0 t (b t)

noncomputable def gFun' (t : ℝ) : ℝ :=
  (t + 1) ^ (-11 / 2 : ℝ) * Real.exp (-(b t) ^ 2 / (2 * (t + 1))) *
    ((((-9 / 2 : ℝ) + (b t) ^ 2 / (2 * (t + 1))) * P_poly (t + 1) (b t) +
      (t + 1) * (-2 * (b t) ^ 3 + (14 * (t + 1) - 6) * (b t) ^ 2 +
        (12 * (t + 1) - 18 * (t + 1) ^ 2) * (b t) +
        (16 * (t + 1) ^ 3 - 21 * (t + 1) ^ 2 + 6 * (t + 1)))) +
    (-b t * P_poly (t + 1) (b t) +
      (t + 1) * (4 * (b t) ^ 3 - 6 * (t + 1) * (b t) ^ 2 +
        2 * (t + 1) * (7 * (t + 1) - 6) * (b t) +
        6 * (t + 1) ^ 2 * (1 - (t + 1)))) * b' t)

lemma gFun_zero : gFun 0 = 0 := by
  dsimp [gFun]
  rw [b_zero, u0_zero_one]

lemma hasDerivAt_gFun {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) : HasDerivAt gFun (gFun' t) t := by
  -- Use chain rule for `t ↦ u0 t (b t)` via `HasFDerivAt.comp_hasDerivAt`!
  have hu_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => u0 p.1 p.2) (t, b t) :=
    u0_contDiff.contDiffAt (isOpen_lt continuous_const continuous_fst |>.mem_nhds ht0)
  have hu_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => u0 p.1 p.2) (t, b t) :=
    hu_cd.differentiableAt (by norm_num)
  have hpair : HasDerivAt (fun τ : ℝ => (τ, b τ)) (1, b' t) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_b ht1)
  have hcomp := hu_diff.hasFDerivAt.comp_hasDerivAt t hpair
  -- Evaluate `fderiv (u0) (t, b t) (1, b' t) = ∂_t u0 * 1 + ∂_x u0 * b' t`!
  have hf1 : fderiv ℝ (fun p : ℝ × ℝ => u0 p.1 p.2) (t, b t) (1, 0) =
      deriv (fun τ => u0 τ (b t)) t := by
    have hline : HasDerivAt (fun τ : ℝ => (τ, b t)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t (b t))
    exact (hu_diff.hasFDerivAt.comp_hasDerivAt t hline).deriv.symm
  have hf2 : fderiv ℝ (fun p : ℝ × ℝ => u0 p.1 p.2) (t, b t) (0, 1) =
      deriv (u0 t) (b t) := by
    have hline : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) (b t) :=
      (hasDerivAt_const (b t) t).prodMk (hasDerivAt_id' (b t))
    exact (hu_diff.hasFDerivAt.comp_hasDerivAt (b t) hline).deriv.symm
  refine hcomp.congr_deriv ?_
  have hsplit : ((1 : ℝ), b' t) = (1, 0) + b' t • (0, 1) := by ext <;> simp
  rw [hsplit, map_add, map_smul, hf1, hf2, smul_eq_mul,
    (u0_hasDerivAt_t ht0).deriv, (u0_hasDerivAt_x ht0).deriv]
  dsimp [gFun']
  ring

lemma continuousOn_gFun' : ContinuousOn gFun' (Ico 0 1) := by
  intro t ht
  have ht0 : -1 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2
  have hb : ContinuousAt b t := (hasDerivAt_b ht1).continuousAt
  have hb' : ContinuousAt b' t := (hasDerivAt_b' ht1).continuousAt
  have h1 : ContinuousAt (fun τ : ℝ => (τ + 1) ^ (-11 / 2 : ℝ)) t :=
    (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by linarith : t + 1 ≠ 0))
  have h2 : ContinuousAt (fun τ : ℝ => Real.exp (-(b τ) ^ 2 / (2 * (τ + 1)))) t := by
    have hnum : ContinuousAt (fun τ : ℝ => -(b τ) ^ 2) t := (hb.pow 2).neg
    have hden : ContinuousAt (fun τ : ℝ => 2 * (τ + 1)) t :=
      continuousAt_const.mul (continuousAt_id.add continuousAt_const)
    exact Real.continuous_exp.continuousAt.comp (hnum.div hden (by linarith))
  have hP : ContinuousAt (fun τ : ℝ => P_poly (τ + 1) (b τ)) t := by
    unfold P_poly
    fun_prop (disch := positivity)
  have hrest : ContinuousAt (fun τ : ℝ =>
      ((((-9 / 2 : ℝ) + (b τ) ^ 2 / (2 * (τ + 1))) * P_poly (τ + 1) (b τ) +
        (τ + 1) * (-2 * (b τ) ^ 3 + (14 * (τ + 1) - 6) * (b τ) ^ 2 +
          (12 * (τ + 1) - 18 * (τ + 1) ^ 2) * (b τ) +
          (16 * (τ + 1) ^ 3 - 21 * (τ + 1) ^ 2 + 6 * (τ + 1)))) +
      (-b τ * P_poly (τ + 1) (b τ) +
        (τ + 1) * (4 * (b τ) ^ 3 - 6 * (τ + 1) * (b τ) ^ 2 +
          2 * (τ + 1) * (7 * (τ + 1) - 6) * (b τ) +
          6 * (τ + 1) ^ 2 * (1 - (τ + 1)))) * b' τ)) t := by
    have hdiv : ContinuousAt (fun τ : ℝ => (b τ) ^ 2 / (2 * (τ + 1))) t :=
      (hb.pow 2).div (continuousAt_const.mul (continuousAt_id.add continuousAt_const)) (by linarith)
    have hp1 : ContinuousAt (fun τ : ℝ => (-9 / 2 : ℝ) + (b τ) ^ 2 / (2 * (τ + 1))) t :=
      continuousAt_const.add hdiv
    have hp2 : ContinuousAt (fun τ : ℝ => (τ + 1) * (-2 * (b τ) ^ 3 + (14 * (τ + 1) - 6) * (b τ) ^ 2 +
        (12 * (τ + 1) - 18 * (τ + 1) ^ 2) * (b τ) +
        (16 * (τ + 1) ^ 3 - 21 * (τ + 1) ^ 2 + 6 * (τ + 1)))) t := by
      have ha : ContinuousAt (fun τ : ℝ => τ + 1) t := continuousAt_id.add continuousAt_const
      exact ha.mul (((((continuousAt_const.mul (hb.pow 3)).add
        (((continuousAt_const.mul ha).sub continuousAt_const).mul (hb.pow 2))).add
        (((continuousAt_const.mul ha).sub (continuousAt_const.mul (ha.pow 2))).mul hb)).add
        (((continuousAt_const.mul (ha.pow 3)).sub (continuousAt_const.mul (ha.pow 2))).add
          (continuousAt_const.mul ha))))
    have hp3 : ContinuousAt (fun τ : ℝ => (-b τ * P_poly (τ + 1) (b τ) +
        (τ + 1) * (4 * (b τ) ^ 3 - 6 * (τ + 1) * (b τ) ^ 2 +
          2 * (τ + 1) * (7 * (τ + 1) - 6) * (b τ) +
          6 * (τ + 1) ^ 2 * (1 - (τ + 1)))) * b' τ) t := by
      have ha : ContinuousAt (fun τ : ℝ => τ + 1) t := continuousAt_id.add continuousAt_const
      have hterm2 : ContinuousAt (fun τ : ℝ => (τ + 1) * (4 * (b τ) ^ 3 - 6 * (τ + 1) * (b τ) ^ 2 +
          2 * (τ + 1) * (7 * (τ + 1) - 6) * (b τ) + 6 * (τ + 1) ^ 2 * (1 - (τ + 1)))) t :=
        ha.mul (((((continuousAt_const.mul (hb.pow 3)).sub
          ((continuousAt_const.mul ha).mul (hb.pow 2))).add
          (((continuousAt_const.mul ha).mul ((continuousAt_const.mul ha).sub continuousAt_const)).mul hb)).add
          ((continuousAt_const.mul (ha.pow 2)).mul (continuousAt_const.sub ha))))
      exact ((hb.neg.mul hP).add hterm2).mul hb'
    exact ((hp1.mul hP).add hp2).add hp3
  exact ((h1.mul h2).mul hrest).continuousWithinAt

/-- Elementary bound `∫_0^t e^(-λ r) r^(-1/2) dr ≤ 4 / √λ` for `λ > 0` and `t ≥ 0`. -/
lemma integral_exp_mul_rpow_neg_half_le {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤ 4 / Real.sqrt lam := by
  have hint_rpow : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun r : ℝ => r ^ (-1 / 2 : ℝ)) volume a b := by
    intro a b ha hab
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_full : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun r : ℝ => Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ)) volume a b := by
    intro a b ha hab
    have hcont : ContinuousOn (fun r : ℝ => Real.exp (-lam * r)) (uIcc a b) := by fun_prop
    exact (hint_rpow a b ha hab).continuousOn_mul hcont
  by_cases htl : t ≤ lam⁻¹
  · have h1 : ∫ r in (0 : ℝ)..t, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤
        ∫ r in (0 : ℝ)..t, r ^ (-1 / 2 : ℝ) := by
      apply integral_mono_on ht (hint_full 0 t le_rfl ht) (hint_rpow 0 t le_rfl ht)
      intro r hr
      have hexp : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
      have hrp : 0 ≤ r ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hr.1 _
      nlinarith
    have h2 : ∫ r in (0 : ℝ)..t, r ^ (-1 / 2 : ℝ) = 2 * t ^ (1 / 2 : ℝ) := by
      rw [integral_rpow (Or.inl (by norm_num))]
      rw [Real.zero_rpow (by norm_num)]
      norm_num
      ring
    have h3 : t ^ (1 / 2 : ℝ) ≤ (lam⁻¹) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ht htl (by norm_num)
    have h4 : (lam⁻¹) ^ (1 / 2 : ℝ) = (Real.sqrt lam)⁻¹ := by
      rw [Real.inv_rpow (le_of_lt hlam), Real.sqrt_eq_rpow]
    have h5 : 2 * (Real.sqrt lam)⁻¹ ≤ 4 / Real.sqrt lam := by
      rw [div_eq_mul_inv]
      have : 0 ≤ (Real.sqrt lam)⁻¹ := by positivity
      linarith
    linarith
  · push Not at htl
    have hsplit := (integral_add_adjacent_intervals
      (hint_full 0 lam⁻¹ le_rfl (inv_nonneg.mpr (le_of_lt hlam)))
      (hint_full lam⁻¹ t (inv_nonneg.mpr (le_of_lt hlam)) (le_of_lt htl))).symm
    rw [hsplit]
    -- Part 1: on `[0, 1/λ]`, `≤ 2 / √λ`.
    have hpart1 : ∫ r in (0 : ℝ)..lam⁻¹, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤
        2 / Real.sqrt lam := by
      have h1 : ∫ r in (0 : ℝ)..lam⁻¹, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤
          ∫ r in (0 : ℝ)..lam⁻¹, r ^ (-1 / 2 : ℝ) := by
        apply integral_mono_on (inv_nonneg.mpr (le_of_lt hlam))
          (hint_full 0 lam⁻¹ le_rfl (inv_nonneg.mpr (le_of_lt hlam)))
          (hint_rpow 0 lam⁻¹ le_rfl (inv_nonneg.mpr (le_of_lt hlam)))
        intro r hr
        have hexp : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
        have hrp : 0 ≤ r ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hr.1 _
        nlinarith
      have h2 : ∫ r in (0 : ℝ)..lam⁻¹, r ^ (-1 / 2 : ℝ) = 2 / Real.sqrt lam := by
        rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
        rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.inv_rpow (le_of_lt hlam),
          ← Real.sqrt_eq_rpow]
        ring
      linarith
    -- Part 2: on `[1/λ, t]`, `e^(-λ r) ≤ (λ r)⁻¹`, so integrand `≤ λ⁻¹ r^(-3/2)`, integral `≤ 2 / √λ`.
    have hpart2 : ∫ r in lam⁻¹..t, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤
        2 / Real.sqrt lam := by
      have hint2 : IntervalIntegrable (fun r : ℝ => lam⁻¹ * r ^ (-3 / 2 : ℝ)) volume lam⁻¹ t := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (le_of_lt htl)]
        intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le (inv_pos.mpr hlam) hr.1
        exact (continuousAt_const.mul
          (continuousAt_id.rpow_const (Or.inl (ne_of_gt hrpos)))).continuousWithinAt
      have h1 : ∫ r in lam⁻¹..t, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤
          ∫ r in lam⁻¹..t, lam⁻¹ * r ^ (-3 / 2 : ℝ) := by
        apply integral_mono_on (le_of_lt htl)
          (hint_full lam⁻¹ t (inv_nonneg.mpr (le_of_lt hlam)) (le_of_lt htl)) hint2
        intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le (inv_pos.mpr hlam) hr.1
        have hexp : Real.exp (-lam * r) ≤ (lam * r)⁻¹ := by
          rw [show -lam * r = -(lam * r) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (lam * r)])
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (le_of_lt hrpos) (-1 / 2 : ℝ))
        have hrpow : (lam * r)⁻¹ * r ^ (-1 / 2 : ℝ) = lam⁻¹ * r ^ (-3 / 2 : ℝ) := by
          rw [mul_inv, mul_assoc, ← Real.rpow_neg_one r, ← Real.rpow_add hrpos]
          norm_num
        linarith
      have h2 : ∫ r in lam⁻¹..t, lam⁻¹ * r ^ (-3 / 2 : ℝ) =
          2 / Real.sqrt lam - 2 * lam⁻¹ * t ^ (-1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_const_mul]
        have hnot : (0 : ℝ) ∉ uIcc lam⁻¹ t := by
          rw [uIcc_of_le (le_of_lt htl)]
          intro h0
          linarith [h0.1, inv_pos.mpr hlam]
        rw [integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]
        rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
        have hinv : (lam⁻¹) ^ (-1 / 2 : ℝ) = Real.sqrt lam := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (inv_nonneg.mpr (le_of_lt hlam)),
            Real.inv_rpow (le_of_lt hlam), inv_inv, Real.sqrt_eq_rpow]
        rw [hinv]
        have hsq : lam⁻¹ * Real.sqrt lam = (Real.sqrt lam)⁻¹ := by
          have hpos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
          field_simp [ne_of_gt hpos, ne_of_gt hlam]
          exact Real.sq_sqrt (le_of_lt hlam)
        have hcalc : lam⁻¹ * ((t ^ (-1 / 2 : ℝ) - Real.sqrt lam) / (-1 / 2 : ℝ)) =
            2 * (lam⁻¹ * Real.sqrt lam) - 2 * lam⁻¹ * t ^ (-1 / 2 : ℝ) := by ring
        rw [hcalc, hsq, show 2 * (Real.sqrt lam)⁻¹ = 2 / Real.sqrt lam by rw [div_eq_mul_inv]]
      have hnonneg : 0 ≤ 2 * lam⁻¹ * t ^ (-1 / 2 : ℝ) := by positivity
      linarith
    have hsum4 : 2 / Real.sqrt lam + 2 / Real.sqrt lam = 4 / Real.sqrt lam := by ring
    linarith

/-- Weighted integral `I_λ ν (t) = ∫_0^t e^(λ s) ν(proj s) ds`. -/
noncomputable def intExp {T : ℝ} (hT0 : 0 ≤ T) (lam : ℝ)
    (ν : C(Icc (0 : ℝ) T, ℝ)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * ν (Set.projIcc 0 T hT0 s)

lemma intExp_zero {T : ℝ} (hT0 : 0 ≤ T) (lam : ℝ) (ν : C(Icc (0 : ℝ) T, ℝ)) :
    intExp hT0 lam ν 0 = 0 := by
  simp [intExp]

lemma hasDerivAt_intExp {T : ℝ} (hT0 : 0 ≤ T) (lam : ℝ) (ν : C(Icc (0 : ℝ) T, ℝ)) (t : ℝ) :
    HasDerivAt (intExp hT0 lam ν) (Real.exp (lam * t) * ν (Set.projIcc 0 T hT0 t)) t := by
  have hcont : Continuous (fun s : ℝ => Real.exp (lam * s) * ν (Set.projIcc 0 T hT0 s)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ν.continuous.comp continuous_projIcc)
  exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

lemma exp_neg_mul_intExp_sub_le {T : ℝ} (hT0 : 0 ≤ T) {lam : ℝ} (hlam : 1 ≤ lam)
    (ν₁ ν₂ : C(Icc (0 : ℝ) T, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-lam * t) * (intExp hT0 lam ν₁ t - intExp hT0 lam ν₂ t)| ≤ ‖ν₁ - ν₂‖ := by
  have hcont : ∀ ν : C(Icc (0 : ℝ) T, ℝ),
      Continuous (fun s : ℝ => Real.exp (lam * s) * ν (Set.projIcc 0 T hT0 s)) := fun ν =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ν.continuous.comp continuous_projIcc)
  have hdiff : intExp hT0 lam ν₁ t - intExp hT0 lam ν₂ t =
      ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * (ν₁ (Set.projIcc 0 T hT0 s) - ν₂ (Set.projIcc 0 T hT0 s)) := by
    dsimp [intExp]
    rw [← intervalIntegral.integral_sub ((hcont ν₁).intervalIntegrable 0 t) ((hcont ν₂).intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s _ => by ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hnorm : |∫ s in (0 : ℝ)..t, Real.exp (lam * s) *
      (ν₁ (Set.projIcc 0 T hT0 s) - ν₂ (Set.projIcc 0 T hT0 s))| ≤
      ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * ‖ν₁ - ν₂‖ := by
    calc
      |∫ s in (0 : ℝ)..t, Real.exp (lam * s) *
          (ν₁ (Set.projIcc 0 T hT0 s) - ν₂ (Set.projIcc 0 T hT0 s))|
          ≤ ∫ s in (0 : ℝ)..t, |Real.exp (lam * s) *
              (ν₁ (Set.projIcc 0 T hT0 s) - ν₂ (Set.projIcc 0 T hT0 s))| :=
            abs_integral_le_integral_abs ht
      _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * ‖ν₁ - ν₂‖ := by
            apply integral_mono_on ht
            · exact ((hcont ν₁).sub (hcont ν₂) |> fun _ =>
                ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                  ((ν₁.continuous.comp continuous_projIcc).sub (ν₂.continuous.comp continuous_projIcc))).abs).intervalIntegrable 0 t
            · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
                continuous_const).intervalIntegrable 0 t
            · intro s _
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have hpt : |ν₁ (Set.projIcc 0 T hT0 s) - ν₂ (Set.projIcc 0 T hT0 s)| ≤ ‖ν₁ - ν₂‖ := by
                have h := ContinuousMap.norm_coe_le_norm (ν₁ - ν₂) (Set.projIcc 0 T hT0 s)
                simpa [Real.norm_eq_abs] using h
              exact mul_le_mul_of_nonneg_left hpt (le_of_lt (Real.exp_pos _))
  have hint_exp : ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * ‖ν₁ - ν₂‖ =
      ‖ν₁ - ν₂‖ * ((Real.exp (lam * t) - 1) / lam) := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
    congr 1
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u => Real.exp (lam * u) / lam) (Real.exp (lam * s)) s := by
      intro s _
      have h := ((hasDerivAt_id' s).const_mul lam).exp.div_const lam
      refine h.congr_deriv ?_
      field_simp [show lam ≠ 0 by linarith]
    have hftc := integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
    simpa [sub_div] using hftc
  have hbound : Real.exp (-lam * t) * ((Real.exp (lam * t) - 1) / lam) ≤ 1 := by
    have h1 : Real.exp (-lam * t) * (Real.exp (lam * t) - 1) = 1 - Real.exp (-lam * t) := by
      rw [mul_sub, ← Real.exp_add]
      simp
    have h2 : Real.exp (-lam * t) * ((Real.exp (lam * t) - 1) / lam) =
        (1 - Real.exp (-lam * t)) / lam := by
      rw [mul_div_assoc', h1]
    rw [h2, div_le_one (by linarith)]
    linarith [Real.exp_pos (-lam * t)]
  calc
    Real.exp (-lam * t) * |∫ s in (0 : ℝ)..t, Real.exp (lam * s) *
        (ν₁ (Set.projIcc 0 T hT0 s) - ν₂ (Set.projIcc 0 T hT0 s))|
        ≤ Real.exp (-lam * t) * (‖ν₁ - ν₂‖ * ((Real.exp (lam * t) - 1) / lam)) := by
          rw [← hint_exp]
          exact mul_le_mul_of_nonneg_left hnorm (le_of_lt (Real.exp_pos _))
    _ = ‖ν₁ - ν₂‖ * (Real.exp (-lam * t) * ((Real.exp (lam * t) - 1) / lam)) := by ring
    _ ≤ ‖ν₁ - ν₂‖ * 1 := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ‖ν₁ - ν₂‖ := mul_one _

/-- Fixed-horizon `C^1` Volterra solution on `[0, T]` (`0 < T < 1`) via Banach contraction on `C([0, T])`. -/
lemma exists_volterra_C1_on {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    ∃ (μ μ' : ℝ → ℝ),
      μ 0 = 0 ∧ ContinuousOn μ' (Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt μ (μ' t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, μ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ s = u0 t (b t)) := by
  have hT0' : 0 ≤ T := le_of_lt hT0
  let M : ℝ := (-b' T) + (-b'' T) * (1 + (-b' T) ^ 2) + 1
  have hMpos : 0 < M := by
    dsimp [M]
    have h1 : 0 < -b' T := by linarith [b'_neg hT1]
    have h2 : 0 < -b'' T := by
      dsimp [b'']
      have hpos : 0 < (1 - T) ^ (-7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      linarith
    positivity
  let lam : ℝ := max 1 ((16 * M) ^ 2)
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by linarith
  have hcontr_const : 4 * M / Real.sqrt lam ≤ 1 / 2 := by
    have hsq : 16 * M ≤ Real.sqrt lam := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hlam_pos)]
      exact le_max_right _ _
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hlam_pos)]
    linarith
  let H : C(Icc (0 : ℝ) T, ℝ) → ℝ → ℝ → ℝ := fun ν t r =>
    Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) *
      (Fker_t t r * (Real.exp (-lam * (t - r)) * intExp hT0' lam ν (t - r)) +
        Fker t r * ν (Set.projIcc 0 T hT0' (t - r)))
  have hH_bound : ∀ (ν : C(Icc (0 : ℝ) T, ℝ)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Ioc (0 : ℝ) t, |H ν t r| ≤ C * r ^ (-1 / 2 : ℝ) := by
    intro ν
    have h1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Ioc (0 : ℝ) t,
        |Real.exp (-lam * (t - r)) * intExp hT0' lam ν (t - r)| ≤ ‖ν‖ := by
      intro t ht r hr
      have hsub := exp_neg_mul_intExp_sub_le hT0' hlam1 ν 0 (t := t - r) (by linarith [hr.2])
      simpa [intExp] using hsub
    refine ⟨M * ‖ν‖, by positivity, fun t ht r hr => ?_⟩
    have hr0 : 0 ≤ r := le_of_lt hr.1
    have hr1 : r ≤ 1 := by linarith [hr.2, ht.2]
    have hexp : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hFt := Fker_t_bound hT1 ht.2 hr0 hr1
    have hF := Fker_bound hT1 ht.2 hr0
    have hνpt : |ν (Set.projIcc 0 T hT0' (t - r))| ≤ ‖ν‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ν (Set.projIcc 0 T hT0' (t - r))
    dsimp [H]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hr0 _)]
    have hsum : |Fker_t t r * (Real.exp (-lam * (t - r)) * intExp hT0' lam ν (t - r)) +
        Fker t r * ν (Set.projIcc 0 T hT0' (t - r))| ≤ M * ‖ν‖ := by
      have htri := abs_add_le
        (Fker_t t r * (Real.exp (-lam * (t - r)) * intExp hT0' lam ν (t - r)))
        (Fker t r * ν (Set.projIcc 0 T hT0' (t - r)))
      rw [abs_mul (Fker_t t r), abs_mul (Fker t r)] at htri
      have ha := mul_le_mul hFt (h1 t ht r hr) (abs_nonneg _) (by
        have : 0 ≤ -b'' T := by
          dsimp [b'']
          have hpos : 0 < (1 - T) ^ (-7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          linarith
        positivity)
      have hb := mul_le_mul hF hνpt (abs_nonneg _) (by linarith [b'_neg hT1])
      dsimp [M]
      linarith [norm_nonneg ν]
    have hmul1 : Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤ 1 * r ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hr0 _)
    have hmul2 := mul_le_mul (by linarith : Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) ≤ r ^ (-1 / 2 : ℝ))
      hsum (abs_nonneg _) (Real.rpow_nonneg hr0 _)
    linarith
  have hH_cont : ∀ (ν : C(Icc (0 : ℝ) T, ℝ)),
      ContinuousOn (fun p : ℝ × ℝ => H ν p.1 p.2) {p | p.1 ≤ T ∧ 0 < p.2} := by
    intro ν p hp
    have hpos : 0 < p.2 := hp.2
    have hq_c : ContinuousWithinAt (fun q : ℝ × ℝ => qSlope q.1 q.2) {q | q.1 ≤ T ∧ 0 < q.2} p :=
      (continuousOn_qSlope hT1 p ⟨hp.1, le_of_lt hp.2⟩).mono (fun q hq => ⟨hq.1, le_of_lt hq.2⟩)
    have hqt_c : ContinuousWithinAt (fun q : ℝ × ℝ => qSlope_t q.1 q.2) {q | q.1 ≤ T ∧ 0 < q.2} p :=
      (continuousOn_qSlope_t hT1 p ⟨hp.1, le_of_lt hp.2⟩).mono (fun q hq => ⟨hq.1, le_of_lt hq.2⟩)
    have hexp_q : ContinuousWithinAt (fun q : ℝ × ℝ => Real.exp (-(q.2 / 2) * (qSlope q.1 q.2) ^ 2))
        {q | q.1 ≤ T ∧ 0 < q.2} p :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt
        ((continuousWithinAt_snd.div_const 2).neg.mul (hq_c.pow 2))
    have hF_c : ContinuousWithinAt (fun q : ℝ × ℝ => Fker q.1 q.2) {q | q.1 ≤ T ∧ 0 < q.2} p := by
      dsimp [Fker]
      exact (continuousWithinAt_const.mul hq_c).mul hexp_q
    have hFt_c : ContinuousWithinAt (fun q : ℝ × ℝ => Fker_t q.1 q.2) {q | q.1 ≤ T ∧ 0 < q.2} p := by
      dsimp [Fker_t]
      exact ((continuousWithinAt_const.mul hqt_c).mul
        (continuousWithinAt_const.sub (continuousWithinAt_snd.mul (hq_c.pow 2)))).mul hexp_q
    have hint_c : Continuous (fun u : ℝ => intExp hT0' lam ν u) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_intExp hT0' lam ν u).continuousAt
    have hν_c : Continuous (fun u : ℝ => ν (Set.projIcc 0 T hT0' u)) :=
      ν.continuous.comp continuous_projIcc
    have hsub_c : Continuous (fun q : ℝ × ℝ => q.1 - q.2) := continuous_fst.sub continuous_snd
    have hrpow_c : ContinuousAt (fun q : ℝ × ℝ => q.2 ^ (-1 / 2 : ℝ)) p :=
      continuousAt_snd.rpow_const (Or.inl (ne_of_gt hpos))
    have hexp_c : Continuous (fun q : ℝ × ℝ => Real.exp (-lam * q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    have hexp2_c : Continuous (fun q : ℝ × ℝ => Real.exp (-lam * (q.1 - q.2))) :=
      Real.continuous_exp.comp (continuous_const.mul hsub_c)
    dsimp [H]
    exact ((hexp_c.continuousWithinAt.mul hrpow_c.continuousWithinAt).mul
      ((hFt_c.mul (hexp2_c.continuousWithinAt.mul (hint_c.comp hsub_c).continuousWithinAt)).add
        (hF_c.mul (hν_c.comp hsub_c).continuousWithinAt)))
  have hH_int : ∀ (ν : C(Icc (0 : ℝ) T, ℝ)) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      IntervalIntegrable (H ν t) volume 0 t := by
    intro ν t ht
    rcases hH_bound ν with ⟨C, hC, hbd⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hdom : IntegrableOn (fun r : ℝ => C * r ^ (-1 / 2 : ℝ)) (Ioc 0 t) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by norm_num)).const_mul C
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp)
    refine hdom.mono' ?_ ?_
    · have hc : ContinuousOn (H ν t) (Ioc 0 t) := fun r hr =>
        (hH_cont ν (t, r) ⟨ht.2, hr.1⟩).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
          (fun u hu => ⟨ht.2, hu.1⟩)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
      simpa [Real.norm_eq_abs] using hbd t ht r hr
  -- Define the operator `Ψ : C(Icc 0 T, ℝ) → C(Icc 0 T, ℝ)`.
  let Ψ : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) := fun ν =>
    ⟨fun t => Real.exp (-lam * t.1) * gFun' t.1 - ∫ r in (0 : ℝ)..t.1, H ν t.1 r, by
      have hg_c : Continuous (fun t : Icc (0 : ℝ) T => Real.exp (-lam * t.1) * gFun' t.1) := by
        have h1 : Continuous (fun t : Icc (0 : ℝ) T => Real.exp (-lam * t.1)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
        have h2 : Continuous (fun t : Icc (0 : ℝ) T => gFun' t.1) :=
          continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_gFun'.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hT1⟩)
        exact h1.mul h2
      refine hg_c.sub ?_
      rw [continuous_iff_continuousAt]
      intro t₀
      rcases hH_bound ν with ⟨C, hC, hbd⟩
      have heq_int : ∀ t : Icc (0 : ℝ) T,
          (∫ r in (0 : ℝ)..t.1, H ν t.1 r) =
            ∫ r in Ioc (0 : ℝ) T, if r ≤ t.1 then H ν t.1 r else 0 := by
        intro t
        rw [integral_of_le t.2.1]
        have hset : Ioc (0 : ℝ) t.1 = Ioc (0 : ℝ) T ∩ Iic t.1 := by
          ext r; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans t.2.2⟩, h2⟩
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        rw [hset, ← setIntegral_indicator measurableSet_Iic]
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        simp [Set.indicator, mem_Iic]
      have hlim : Tendsto (fun t : Icc (0 : ℝ) T =>
          ∫ r in Ioc (0 : ℝ) T, if r ≤ t.1 then H ν t.1 r else 0)
          (𝓝 t₀) (𝓝 (∫ r in Ioc (0 : ℝ) T, if r ≤ t₀.1 then H ν t₀.1 r else 0)) := by
        apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun r => C * r ^ (-1 / 2 : ℝ))
        · refine Eventually.of_forall fun t => ?_
          have h1 : AEStronglyMeasurable (H ν t.1) (volume.restrict (Ioc 0 T)) := by
            have hc : ContinuousOn (H ν t.1) (Ioc 0 T) := fun r hr =>
              (hH_cont ν (t.1, r) ⟨t.2.2, hr.1⟩).comp (continuousWithinAt_const.prodMk continuousWithinAt_id)
                (fun u hu => ⟨t.2.2, hu.1⟩)
            exact hc.aestronglyMeasurable measurableSet_Ioc
          refine (h1.indicator (s := Iic t.1) measurableSet_Iic).congr (Eventually.of_forall fun r => ?_)
          by_cases hle : r ≤ t.1 <;> simp [Set.indicator, mem_Iic, hle]
        · refine Eventually.of_forall fun t => ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
          by_cases hle : r ≤ t.1
          · simp only [hle, ↓reduceIte, Real.norm_eq_abs]
            exact hbd t.1 t.2 r ⟨hr.1, hle⟩
          · simp only [hle, ↓reduceIte, norm_zero]
            exact mul_nonneg hC (Real.rpow_nonneg (le_of_lt hr.1) _)
        · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by norm_num)).const_mul C
            |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0').mp)
        · have hne : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) T)), r ≠ t₀.1 := by
            rw [ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₀.1)] with r hr _
            exact hr
          filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with r hrne hr
          rcases lt_or_gt_of_ne hrne with hlt | hgt
          · have hev : ∀ᶠ t : Icc (0 : ℝ) T in 𝓝 t₀, r < t.1 :=
              (continuous_subtype_val.continuousAt.eventually (Ioi_mem_nhds hlt))
            have hlimH : Tendsto (fun t : Icc (0 : ℝ) T => H ν t.1 r) (𝓝 t₀) (𝓝 (H ν t₀.1 r)) :=
              (hH_cont ν (t₀.1, r) ⟨t₀.2.2, hr.1⟩).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  (continuous_subtype_val.continuousAt.prodMk tendsto_const_nhds)
                  (Eventually.of_forall fun t => ⟨t.2.2, hr.1⟩))
            simp only [le_of_lt hlt, ↓reduceIte]
            refine hlimH.congr' ?_
            filter_upwards [hev] with t ht
            simp [le_of_lt ht]
          · have hev : ∀ᶠ t : Icc (0 : ℝ) T in 𝓝 t₀, t.1 < r :=
              (continuous_subtype_val.continuousAt.eventually (Iio_mem_nhds hgt))
            simp only [not_le.mpr hgt, ↓reduceIte]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with t ht
            simp [not_le.mpr ht]
      simpa only [ContinuousAt, ← heq_int] using hlim⟩
  -- Prove `Ψ` is `ContractingWith (1 / 2)`!
  have hΨ_contr : ContractingWith (1 / 2 : NNReal) Ψ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro ν₁ ν₂
    rw [dist_eq_norm, dist_eq_norm]
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hdiff_eq : (Ψ ν₁ - Ψ ν₂) t = -∫ r in (0 : ℝ)..t.1, (H ν₁ t.1 r - H ν₂ t.1 r) := by
      change (Ψ ν₁ t - Ψ ν₂ t) = _
      dsimp [Ψ]
      rw [intervalIntegral.integral_sub (hH_int ν₁ t.1 t.2) (hH_int ν₂ t.1 t.2)]
      ring
    rw [Real.norm_eq_abs, hdiff_eq, abs_neg]
    have hsub_int : IntervalIntegrable (fun r => H ν₁ t.1 r - H ν₂ t.1 r) volume 0 t.1 :=
      (hH_int ν₁ t.1 t.2).sub (hH_int ν₂ t.1 t.2)
    have hdom_int : IntervalIntegrable (fun r : ℝ =>
        (M * ‖ν₁ - ν₂‖) * (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ))) volume 0 t.1 := by
      have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-1 / 2 : ℝ)) volume 0 t.1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hc : ContinuousOn (fun r : ℝ => Real.exp (-lam * r)) (uIcc 0 t.1) := by fun_prop
      exact (h1.continuousOn_mul hc).const_mul (M * ‖ν₁ - ν₂‖)
    have hpt_le : ∀ r ∈ Icc (0 : ℝ) t.1,
        |H ν₁ t.1 r - H ν₂ t.1 r| ≤ (M * ‖ν₁ - ν₂‖) * (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ)) := by
      intro r hr
      have hr0 : 0 ≤ r := hr.1
      have hr1 : r ≤ 1 := by linarith [hr.2, t.2.2]
      have hsub1 := exp_neg_mul_intExp_sub_le hT0' hlam1 ν₁ ν₂ (t := t.1 - r) (by linarith [hr.2])
      have hFt := Fker_t_bound hT1 t.2.2 hr0 hr1
      have hF := Fker_bound hT1 t.2.2 hr0
      have hνpt : |ν₁ (Set.projIcc 0 T hT0' (t.1 - r)) - ν₂ (Set.projIcc 0 T hT0' (t.1 - r))| ≤ ‖ν₁ - ν₂‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (ν₁ - ν₂) (Set.projIcc 0 T hT0' (t.1 - r))
      have hfac : H ν₁ t.1 r - H ν₂ t.1 r =
          (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ)) *
            (Fker_t t.1 r * (Real.exp (-lam * (t.1 - r)) * (intExp hT0' lam ν₁ (t.1 - r) - intExp hT0' lam ν₂ (t.1 - r))) +
              Fker t.1 r * (ν₁ (Set.projIcc 0 T hT0' (t.1 - r)) - ν₂ (Set.projIcc 0 T hT0' (t.1 - r)))) := by
        dsimp [H]
        ring
      rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg hr0 _))]
      have hsum : |Fker_t t.1 r * (Real.exp (-lam * (t.1 - r)) *
            (intExp hT0' lam ν₁ (t.1 - r) - intExp hT0' lam ν₂ (t.1 - r))) +
          Fker t.1 r * (ν₁ (Set.projIcc 0 T hT0' (t.1 - r)) - ν₂ (Set.projIcc 0 T hT0' (t.1 - r)))| ≤
          M * ‖ν₁ - ν₂‖ := by
        have htri := abs_add_le
          (Fker_t t.1 r * (Real.exp (-lam * (t.1 - r)) * (intExp hT0' lam ν₁ (t.1 - r) - intExp hT0' lam ν₂ (t.1 - r))))
          (Fker t.1 r * (ν₁ (Set.projIcc 0 T hT0' (t.1 - r)) - ν₂ (Set.projIcc 0 T hT0' (t.1 - r))))
        rw [abs_mul (Fker_t t.1 r), abs_mul (Fker t.1 r)] at htri
        have ha := mul_le_mul hFt hsub1 (abs_nonneg _) (by
          have : 0 ≤ -b'' T := by
            dsimp [b'']
            have hpos : 0 < (1 - T) ^ (-7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
            linarith
          positivity)
        have hb := mul_le_mul hF hνpt (abs_nonneg _) (by linarith [b'_neg hT1])
        dsimp [M]
        linarith [norm_nonneg (ν₁ - ν₂)]
      have hmul := mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (le_of_lt (Real.exp_pos (-lam * r))) (Real.rpow_nonneg hr0 (-1 / 2 : ℝ)))
      linarith
    have hint_le : |∫ r in (0 : ℝ)..t.1, (H ν₁ t.1 r - H ν₂ t.1 r)| ≤
        (M * ‖ν₁ - ν₂‖) * (4 / Real.sqrt lam) := by
      calc
        |∫ r in (0 : ℝ)..t.1, (H ν₁ t.1 r - H ν₂ t.1 r)|
            ≤ ∫ r in (0 : ℝ)..t.1, |H ν₁ t.1 r - H ν₂ t.1 r| := abs_integral_le_integral_abs t.2.1
        _ ≤ ∫ r in (0 : ℝ)..t.1, (M * ‖ν₁ - ν₂‖) * (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ)) :=
              integral_mono_on t.2.1 hsub_int.abs hdom_int hpt_le
        _ = (M * ‖ν₁ - ν₂‖) * ∫ r in (0 : ℝ)..t.1, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) :=
              intervalIntegral.integral_const_mul _ _
        _ ≤ (M * ‖ν₁ - ν₂‖) * (4 / Real.sqrt lam) :=
              mul_le_mul_of_nonneg_left (integral_exp_mul_rpow_neg_half_le hlam_pos t.2.1) (by positivity)
    have hhalf : (M * ‖ν₁ - ν₂‖) * (4 / Real.sqrt lam) ≤ ((1 / 2 : NNReal) : ℝ) * ‖ν₁ - ν₂‖ := by
      have hrew : (M * ‖ν₁ - ν₂‖) * (4 / Real.sqrt lam) = (4 * M / Real.sqrt lam) * ‖ν₁ - ν₂‖ := by ring
      rw [hrew]
      push_cast
      exact mul_le_mul_of_nonneg_right hcontr_const (norm_nonneg _)
    exact hint_le.trans hhalf
  -- Extract fixed point `ν`!
  let ν : C(Icc (0 : ℝ) T, ℝ) := hΨ_contr.fixedPoint Ψ
  have hν_fix : Ψ ν = ν := hΨ_contr.fixedPoint_isFixedPt
  let μ : ℝ → ℝ := intExp hT0' lam ν
  let μ' : ℝ → ℝ := fun t => Real.exp (lam * t) * ν (Set.projIcc 0 T hT0' t)
  have hμ0 : μ 0 = 0 := intExp_zero hT0' lam ν
  have hμ'_cont : ContinuousOn μ' (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ν.continuous.comp continuous_projIcc)).continuousOn
  have hμ_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt μ (μ' t) t := fun t _ =>
    hasDerivAt_intExp hT0' lam ν t
  -- Unpack the fixed point equation for `μ' s` (`s ∈ [0, T]`):
  have hμ'_eq : ∀ s ∈ Icc (0 : ℝ) T,
      μ' s = gFun' s - ∫ r in (0 : ℝ)..s, r ^ (-1 / 2 : ℝ) *
        (Fker_t s r * μ (s - r) + Fker s r * μ' (s - r)) := by
    intro s hs
    have hpt := congrArg (fun f : C(Icc (0 : ℝ) T, ℝ) => f ⟨s, hs⟩) hν_fix
    dsimp [Ψ] at hpt
    have hmul := congrArg (fun z => Real.exp (lam * s) * z) hpt.symm
    have hexp_cancel : Real.exp (lam * s) * Real.exp (-lam * s) = 1 := by
      rw [← Real.exp_add]
      simp
    have hlhs : Real.exp (lam * s) * ν ⟨s, hs⟩ = μ' s := by
      dsimp [μ']
      rw [Set.projIcc_of_mem hT0' hs]
    rw [hlhs, mul_sub, ← mul_assoc, hexp_cancel, one_mul, ← intervalIntegral.integral_const_mul] at hmul
    rw [hmul]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    dsimp [H, μ, μ']
    have hexp1 : Real.exp (lam * s) * Real.exp (-lam * r) = Real.exp (lam * (s - r)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (lam * (s - r)) * Real.exp (-lam * (s - r)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (lam * s) * (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) *
          (Fker_t s r * (Real.exp (-lam * (s - r)) * intExp hT0' lam ν (s - r)) +
            Fker s r * ν (Set.projIcc 0 T hT0' (s - r))))
          = r ^ (-1 / 2 : ℝ) * (Fker_t s r * ((Real.exp (lam * (s - r)) * Real.exp (-lam * (s - r))) *
              intExp hT0' lam ν (s - r)) +
            Fker s r * (Real.exp (lam * (s - r)) * ν (Set.projIcc 0 T hT0' (s - r)))) := by
              rw [← hexp1]; ring
      _ = r ^ (-1 / 2 : ℝ) * (Fker_t s r * intExp hT0' lam ν (s - r) +
            Fker s r * (Real.exp (lam * (s - r)) * ν (Set.projIcc 0 T hT0' (s - r)))) := by
              rw [hexp2, one_mul]
  -- Integrate `hμ'_eq` from `0` to `t` and apply Fubini + FTC on the triangle `0 < r < s ≤ t`!
  refine ⟨μ, μ', hμ0, hμ'_cont, hμ_deriv, fun t ht => ?_⟩
  let D : ℝ → ℝ → ℝ := fun s r => r ^ (-1 / 2 : ℝ) * (Fker_t s r * μ (s - r) + Fker s r * μ' (s - r))
  -- Step A: `μ t = gFun t - ∫ s in 0..t, ∫ r in 0..s, D s r`.
  have hD_int_inner : ∀ s ∈ Icc (0 : ℝ) t, IntervalIntegrable (D s) volume 0 s := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have hEq : D s = fun r => Real.exp (lam * s) * H ν s r := by
      funext r
      dsimp [D, H, μ, μ']
      have hexp1 : Real.exp (lam * s) * Real.exp (-lam * r) = Real.exp (lam * (s - r)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (lam * (s - r)) * Real.exp (-lam * (s - r)) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        r ^ (-1 / 2 : ℝ) * (Fker_t s r * intExp hT0' lam ν (s - r) +
            Fker s r * (Real.exp (lam * (s - r)) * ν (Set.projIcc 0 T hT0' (s - r))))
            = r ^ (-1 / 2 : ℝ) * (Fker_t s r * ((Real.exp (lam * (s - r)) * Real.exp (-lam * (s - r))) *
                intExp hT0' lam ν (s - r)) +
              Fker s r * (Real.exp (lam * (s - r)) * ν (Set.projIcc 0 T hT0' (s - r)))) := by
                rw [hexp2, one_mul]
        _ = Real.exp (lam * s) * (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) *
              (Fker_t s r * (Real.exp (-lam * (s - r)) * intExp hT0' lam ν (s - r)) +
                Fker s r * ν (Set.projIcc 0 T hT0' (s - r)))) := by
                rw [← hexp1]; ring
    rw [hEq]
    exact (hH_int ν s hsT).const_mul _
  have hg_int : IntervalIntegrable gFun' volume 0 t :=
    (continuousOn_gFun'.mono fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1, lt_of_le_of_lt (hs.2.trans ht.2) hT1⟩).intervalIntegrable
  have hμ'_int : IntervalIntegrable μ' volume 0 t :=
    (hμ'_cont.mono fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans ht.2⟩).intervalIntegrable
  have hinner_eq : ∀ s ∈ Icc (0 : ℝ) t, ∫ r in (0 : ℝ)..s, D s r = gFun' s - μ' s := by
    intro s hs
    dsimp [D]
    have := hμ'_eq s ⟨hs.1, hs.2.trans ht.2⟩
    linarith
  have hμ_int_eq : μ t = gFun t - ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, D s r := by
    have h1 : ∫ s in (0 : ℝ)..t, μ' s = μ t - μ 0 :=
      integral_eq_sub_of_hasDerivAt (fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact hμ_deriv s ⟨hs.1, hs.2.trans ht.2⟩) hμ'_int
    have h2 : ∫ s in (0 : ℝ)..t, gFun' s = gFun t - gFun 0 :=
      integral_eq_sub_of_hasDerivAt (fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact hasDerivAt_gFun (by linarith [hs.1]) (lt_of_le_of_lt (hs.2.trans ht.2) hT1)) hg_int
    have h3 : ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, D s r =
        ∫ s in (0 : ℝ)..t, (gFun' s - μ' s) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact hinner_eq s hs
    rw [h3, intervalIntegral.integral_sub hg_int hμ'_int, h1, h2, hμ0, gFun_zero]
    ring
  -- Step B: Fubini on `(Ioc 0 t) × (Ioc 0 t)` for `fun p => if p.2 ≤ p.1 then D p.1 p.2 else 0`!
  let Φ : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then D p.1 p.2 else 0
  have hΦ_int : Integrable (Function.uncurry fun s r => Φ (s, r))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    rcases hH_bound ν with ⟨C, hC, hbd⟩
    let C' : ℝ := Real.exp (lam * T) * C
    have hdom_r : IntegrableOn (fun r : ℝ => C' * r ^ (-1 / 2 : ℝ)) (Ioc 0 t) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by norm_num)).const_mul C'
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp)
    have hdom_1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 t) volume :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hdom_prod : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (C' * p.2 ^ (-1 / 2 : ℝ)))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))) :=
      hdom_1.mul_prod hdom_r
    refine hdom_prod.mono' ?_ ?_
    · -- Measurability of `Φ` on `(Ioc 0 t) × (Ioc 0 t)`: `D` is continuous on `{p | p.1 ≤ T ∧ 0 < p.2}`!
      have hD_cont : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) {p | p.1 ≤ T ∧ 0 < p.2} := by
        have hEqD : ∀ p : ℝ × ℝ, D p.1 p.2 = Real.exp (lam * p.1) * H ν p.1 p.2 := by
          intro p
          dsimp [D, H, μ, μ']
          have hexp1 : Real.exp (lam * p.1) * Real.exp (-lam * p.2) = Real.exp (lam * (p.1 - p.2)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hexp2 : Real.exp (lam * (p.1 - p.2)) * Real.exp (-lam * (p.1 - p.2)) = 1 := by
            rw [← Real.exp_add]; simp
          calc
            p.2 ^ (-1 / 2 : ℝ) * (Fker_t p.1 p.2 * intExp hT0' lam ν (p.1 - p.2) +
                Fker p.1 p.2 * (Real.exp (lam * (p.1 - p.2)) * ν (Set.projIcc 0 T hT0' (p.1 - p.2))))
                = p.2 ^ (-1 / 2 : ℝ) * (Fker_t p.1 p.2 * ((Real.exp (lam * (p.1 - p.2)) *
                    Real.exp (-lam * (p.1 - p.2))) * intExp hT0' lam ν (p.1 - p.2)) +
                  Fker p.1 p.2 * (Real.exp (lam * (p.1 - p.2)) * ν (Set.projIcc 0 T hT0' (p.1 - p.2)))) := by
                    rw [hexp2, one_mul]
            _ = Real.exp (lam * p.1) * (Real.exp (-lam * p.2) * p.2 ^ (-1 / 2 : ℝ) *
                  (Fker_t p.1 p.2 * (Real.exp (-lam * (p.1 - p.2)) * intExp hT0' lam ν (p.1 - p.2)) +
                    Fker p.1 p.2 * ν (Set.projIcc 0 T hT0' (p.1 - p.2)))) := by
                    rw [← hexp1]; ring
        have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (lam * p.1) * H ν p.1 p.2) {p | p.1 ≤ T ∧ 0 < p.2} :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul (hH_cont ν)
        exact h1.congr fun p _ => hEqD p
      have hsub : (Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t) ⊆ {p : ℝ × ℝ | p.1 ≤ T ∧ 0 < p.2} :=
        fun p hp => ⟨hp.1.2.trans ht.2, hp.2.1⟩
      have hmeasD : AEStronglyMeasurable (fun p : ℝ × ℝ => D p.1 p.2)
          ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
        rw [Measure.prod_restrict]
        exact (hD_cont.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
      have hclosed : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        (isClosed_le continuous_snd continuous_fst).measurableSet
      refine (hmeasD.indicator hclosed).congr (Eventually.of_forall fun p => ?_)
      by_cases hle : p.2 ≤ p.1 <;> simp [Φ, Set.indicator, hle, Function.uncurry]
    · rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
      simp only [one_mul, Real.norm_eq_abs, Φ, Function.uncurry]
      by_cases hle : p.2 ≤ p.1
      · simp only [hle, ↓reduceIte]
        have hEqD : D p.1 p.2 = Real.exp (lam * p.1) * H ν p.1 p.2 := by
          dsimp [D, H, μ, μ']
          have hexp1 : Real.exp (lam * p.1) * Real.exp (-lam * p.2) = Real.exp (lam * (p.1 - p.2)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hexp2 : Real.exp (lam * (p.1 - p.2)) * Real.exp (-lam * (p.1 - p.2)) = 1 := by
            rw [← Real.exp_add]; simp
          calc
            p.2 ^ (-1 / 2 : ℝ) * (Fker_t p.1 p.2 * intExp hT0' lam ν (p.1 - p.2) +
                Fker p.1 p.2 * (Real.exp (lam * (p.1 - p.2)) * ν (Set.projIcc 0 T hT0' (p.1 - p.2))))
                = p.2 ^ (-1 / 2 : ℝ) * (Fker_t p.1 p.2 * ((Real.exp (lam * (p.1 - p.2)) *
                    Real.exp (-lam * (p.1 - p.2))) * intExp hT0' lam ν (p.1 - p.2)) +
                  Fker p.1 p.2 * (Real.exp (lam * (p.1 - p.2)) * ν (Set.projIcc 0 T hT0' (p.1 - p.2)))) := by
                    rw [hexp2, one_mul]
            _ = Real.exp (lam * p.1) * (Real.exp (-lam * p.2) * p.2 ^ (-1 / 2 : ℝ) *
                  (Fker_t p.1 p.2 * (Real.exp (-lam * (p.1 - p.2)) * intExp hT0' lam ν (p.1 - p.2)) +
                    Fker p.1 p.2 * ν (Set.projIcc 0 T hT0' (p.1 - p.2)))) := by
                    rw [← hexp1]; ring
        rw [hEqD, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (lam * p.1) ≤ Real.exp (lam * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hp.1.2.trans ht.2) (le_of_lt hlam_pos))
        have hbdH := hbd p.1 ⟨le_of_lt hp.1.1, hp.1.2.trans ht.2⟩ p.2 ⟨hp.2.1, hle⟩
        have hmul := mul_le_mul hexp hbdH (abs_nonneg _) (le_of_lt (Real.exp_pos _))
        dsimp [C']
        linarith
      · simp only [hle, ↓reduceIte, abs_zero]
        exact mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hC) (Real.rpow_nonneg (le_of_lt hp.2.1) _)
  have hfub := integral_integral_swap hΦ_int
  have hlhs_fub : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, D s r) =
      ∫ s in Ioc (0 : ℝ) t, ∫ r in Ioc (0 : ℝ) t, Φ (s, r) := by
    rw [integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [integral_of_le (le_of_lt hs.1)]
    have hset : Ioc (0 : ℝ) s = Ioc (0 : ℝ) t ∩ Iic s := by
      ext r; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hs.2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [hset, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    simp [Φ, Set.indicator, mem_Iic]
  have hrhs_fub : (∫ r in Ioc (0 : ℝ) t, ∫ s in Ioc (0 : ℝ) t, Φ (s, r)) =
      ∫ r in (0 : ℝ)..t, r ^ (-1 / 2 : ℝ) * Fker t r * μ (t - r) := by
    rw [integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hset : Ioc r t = Ioc (0 : ℝ) t ∩ Ioi r := by
      ext s; simp only [mem_Ioc, mem_inter_iff, mem_Ioi]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_trans hr.1 h1, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    have hae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)), Φ (s, r) = (Ioi r).indicator (fun s => D s r) s := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with s hsne _
      by_cases hlt : r < s
      · simp [Φ, Set.indicator, mem_Ioi, hlt, le_of_lt hlt]
      · have hgt : s < r := lt_of_le_of_ne (not_lt.mp hlt) hsne
        simp [Φ, Set.indicator, mem_Ioi, hlt, not_le.mpr hgt]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi, ← hset, ← integral_of_le hr.2]
    have hD_fac : ∀ s : ℝ, D s r = r ^ (-1 / 2 : ℝ) * (Fker_t s r * μ (s - r) + Fker s r * μ' (s - r)) :=
      fun _ => rfl
    simp_rw [hD_fac]
    rw [intervalIntegral.integral_const_mul, mul_assoc]
    congr 1
    have hderiv : ∀ s ∈ uIcc r t,
        HasDerivAt (fun τ => Fker τ r * μ (τ - r)) (Fker_t s r * μ (s - r) + Fker s r * μ' (s - r)) s := by
      intro s hs
      rw [uIcc_of_le hr.2] at hs
      have hs1 : s < 1 := lt_of_le_of_lt (hs.2.trans ht.2) hT1
      have hF := hasDerivAt_Fker_left hs1 (le_of_lt hr.1)
      have hμ_s : HasDerivAt (fun τ => μ (τ - r)) (μ' (s - r)) s := by
        have hlin : HasDerivAt (fun τ : ℝ => τ - r) 1 s := (hasDerivAt_id' s).sub_const r
        have hcomp := (hasDerivAt_intExp hT0' lam ν (s - r)).comp s hlin
        exact hcomp.congr_deriv (by dsimp [μ']; ring)
      exact hF.mul hμ_s
    have hint_s : IntervalIntegrable (fun s => Fker_t s r * μ (s - r) + Fker s r * μ' (s - r)) volume r t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2]
      have hsub_c : Continuous (fun s : ℝ => s - r) := continuous_id.sub continuous_const
      have hμ_c : Continuous μ := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_intExp hT0' lam ν u).continuousAt
      have hμ'_c : Continuous μ' :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (ν.continuous.comp continuous_projIcc)
      have hq_c : ContinuousOn (fun s : ℝ => qSlope s r) (Icc r t) := fun s hs =>
        (continuousOn_qSlope hT1 (s, r) ⟨hs.2.trans ht.2, le_of_lt hr.1⟩).comp
          (f := fun u : ℝ => (u, r))
          (continuousWithinAt_id.prodMk continuousWithinAt_const)
          (fun u hu => ⟨hu.2.trans ht.2, le_of_lt hr.1⟩)
      have hqt_c : ContinuousOn (fun s : ℝ => qSlope_t s r) (Icc r t) := fun s hs =>
        (continuousOn_qSlope_t hT1 (s, r) ⟨hs.2.trans ht.2, le_of_lt hr.1⟩).comp
          (f := fun u : ℝ => (u, r))
          (continuousWithinAt_id.prodMk continuousWithinAt_const)
          (fun u hu => ⟨hu.2.trans ht.2, le_of_lt hr.1⟩)
      have hF_c : ContinuousOn (fun s : ℝ => Fker s r) (Icc r t) := by
        dsimp [Fker]
        exact (continuousOn_const.mul hq_c).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hq_c.pow 2)))
      have hFt_c : ContinuousOn (fun s : ℝ => Fker_t s r) (Icc r t) := by
        dsimp [Fker_t]
        exact ((continuousOn_const.mul hqt_c).mul (continuousOn_const.sub (continuousOn_const.mul (hq_c.pow 2)))).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hq_c.pow 2)))
      exact (hFt_c.mul (hμ_c.comp hsub_c).continuousOn).add (hF_c.mul (hμ'_c.comp hsub_c).continuousOn)
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint_s
    rw [hftc, sub_self, hμ0, mul_zero, sub_zero]
  -- Step C: Combine `hμ_int_eq`, `hfub`, `hrhs_fub`, and substitute `s = t - r`!
  have hsub_K : (∫ r in (0 : ℝ)..t, r ^ (-1 / 2 : ℝ) * Fker t r * μ (t - r)) =
      ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ s := by
    have h1 : (∫ r in (0 : ℝ)..t, r ^ (-1 / 2 : ℝ) * Fker t r * μ (t - r)) =
        ∫ r in (0 : ℝ)..t, K r (b (t - r) - b t) * μ (t - r) := by
      rw [integral_of_le ht.1, integral_of_le ht.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [Fker_eq_K (lt_of_le_of_lt ht.2 hT1) hr.1]
    rw [h1]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s => K (t - s) (b s - b t) * μ s) t (a := 0) (b := t)
    simpa [sub_sub_cancel] using hcomp
  have hfinal : μ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ s = gFun t := by
    rw [hμ_int_eq, hlhs_fub, hfub, hrhs_fub, hsub_K]
    ring
  exact hfinal

/-- Uniqueness of continuous solutions to the Volterra equation on `[0, T]` (`0 < T < 1`). -/
lemma volterra_unique_on {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) {μ₁ μ₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn μ₁ (Icc 0 T)) (hc₂ : ContinuousOn μ₂ (Icc 0 T))
    (heq₁ : ∀ t ∈ Icc (0 : ℝ) T, μ₁ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ₁ s = u0 t (b t))
    (heq₂ : ∀ t ∈ Icc (0 : ℝ) T, μ₂ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ₂ s = u0 t (b t)) :
    ∀ t ∈ Icc (0 : ℝ) T, μ₁ t = μ₂ t := by
  let M : ℝ := (-b' T) + 1
  have hMpos : 0 < M := by dsimp [M]; linarith [b'_neg hT1]
  let lam : ℝ := max 1 ((16 * M) ^ 2)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhalf : 4 * M / Real.sqrt lam ≤ 1 / 2 := by
    have hsq : 16 * M ≤ Real.sqrt lam := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hlam_pos)]
      exact le_max_right _ _
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hlam_pos)]
    linarith
  let w : ℝ → ℝ := fun t => Real.exp (-lam * t) * (μ₁ t - μ₂ t)
  have hw_cont : ContinuousOn (fun t => |w t|) (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hc₁.sub hc₂)).abs
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_of_lt hT0⟩ hw_cont
  have hw_t₀ : |w t₀| ≤ (1 / 2) * |w t₀| := by
    have hdiff : μ₁ t₀ - μ₂ t₀ =
        -(∫ s in (0 : ℝ)..t₀, K (t₀ - s) (b s - b t₀) * (μ₁ s - μ₂ s)) := by
      have hint_K : ∀ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 T) →
          IntervalIntegrable (fun s => K (t₀ - s) (b s - b t₀) * μ s) volume 0 t₀ := by
        intro μ hμ
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1]
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ
        have hdom : IntegrableOn (fun s : ℝ => (M * max B 0) * (t₀ - s) ^ (-1 / 2 : ℝ)) (Ioc 0 t₀) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1]
          have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-1 / 2 : ℝ)) volume 0 t₀ :=
            intervalIntegral.intervalIntegrable_rpow' (by norm_num)
          have h2 : IntervalIntegrable (fun s : ℝ => (t₀ - s) ^ (-1 / 2 : ℝ)) volume 0 t₀ := by
            have h := h1.comp_sub_left t₀
            simpa using h.symm
          exact h2.const_mul (M * max B 0)
        refine hdom.mono' ?_ ?_
        · have hcK : ContinuousOn (fun s => K (t₀ - s) (b s - b t₀) * μ s) (Ioo 0 t₀) := by
            intro s hs
            have hτ : 0 < t₀ - s := by linarith [hs.2]
            have hK_eq : (fun u => K (t₀ - u) (b u - b t₀)) =ᶠ[𝓝 s]
                fun u => (b u - b t₀) / (Real.sqrt (2 * Real.pi) * (t₀ - u) ^ (3 / 2 : ℝ)) *
                  Real.exp (-(b u - b t₀) ^ 2 / (2 * (t₀ - u))) := by
              filter_upwards [Iio_mem_nhds hs.2] with u hu
              dsimp [K]
              rw [if_pos (by linarith [mem_Iio.mp hu])]
            have hcontK : ContinuousAt (fun u => K (t₀ - u) (b u - b t₀)) s := by
              have hval : K (t₀ - s) (b s - b t₀) =
                  (b s - b t₀) / (Real.sqrt (2 * Real.pi) * (t₀ - s) ^ (3 / 2 : ℝ)) *
                    Real.exp (-(b s - b t₀) ^ 2 / (2 * (t₀ - s))) := hK_eq.self_of_nhds
              rw [ContinuousAt, Filter.tendsto_congr' hK_eq, hval]
              have hb_c : ContinuousAt b s :=
                (hasDerivAt_b (lt_trans hs.2 (lt_of_le_of_lt ht₀.2 hT1))).continuousAt
              have hsub_c : ContinuousAt (fun u : ℝ => t₀ - u) s := continuousAt_const.sub continuousAt_id
              have hpow_c : ContinuousAt (fun u : ℝ => (t₀ - u) ^ (3 / 2 : ℝ)) s :=
                hsub_c.rpow_const (Or.inl (ne_of_gt hτ))
              have hden_ne : Real.sqrt (2 * Real.pi) * (t₀ - s) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
              have hq1 : ContinuousAt (fun u : ℝ => (b u - b t₀) / (Real.sqrt (2 * Real.pi) * (t₀ - u) ^ (3 / 2 : ℝ))) s :=
                (hb_c.sub continuousAt_const).div (continuousAt_const.mul hpow_c) hden_ne
              have hexp : ContinuousAt (fun u : ℝ => Real.exp (-(b u - b t₀) ^ 2 / (2 * (t₀ - u)))) s :=
                Real.continuous_exp.continuousAt.comp
                  ((((hb_c.sub continuousAt_const).pow 2).neg).div
                    (continuousAt_const.mul hsub_c) (by positivity))
              exact hq1.mul hexp
            have hμ_c : ContinuousWithinAt μ (Ioo 0 t₀) s :=
              (hμ s ⟨le_of_lt hs.1, (le_of_lt hs.2).trans ht₀.2⟩).mono
                (fun u hu => ⟨le_of_lt hu.1, (le_of_lt hu.2).trans ht₀.2⟩)
            exact hcontK.continuousWithinAt.mul hμ_c
          have hae : (Ioo (0 : ℝ) t₀ : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) t₀ := Ioo_ae_eq_Ioc
          rw [Measure.restrict_congr_set hae.symm]
          exact hcK.aestronglyMeasurable measurableSet_Ioo
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
          have hμs' : |μ s| ≤ B := by
            simpa [Real.norm_eq_abs] using hB s ⟨le_of_lt hs.1, hs.2.trans ht₀.2⟩
          have hμs : |μ s| ≤ max B 0 := hμs'.trans (le_max_left _ _)
          by_cases hst : s = t₀
          · simp [hst, K, M]
          · have hr : 0 < t₀ - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
            have hKeq : K (t₀ - s) (b s - b t₀) = (t₀ - s) ^ (-1 / 2 : ℝ) * Fker t₀ (t₀ - s) := by
              have h := Fker_eq_K (lt_of_le_of_lt ht₀.2 hT1) hr
              simpa [sub_sub_cancel] using h.symm
            rw [Real.norm_eq_abs, hKeq, abs_mul, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (le_of_lt hr) _)]
            have hFbd : |Fker t₀ (t₀ - s)| ≤ M := (Fker_bound hT1 ht₀.2 (le_of_lt hr)).trans (by dsimp [M]; linarith)
            have h1 : |Fker t₀ (t₀ - s)| * |μ s| ≤ M * max B 0 :=
              mul_le_mul hFbd hμs (abs_nonneg _) (le_of_lt hMpos)
            have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hr) (-1 / 2 : ℝ))
            linarith
      have hsub := intervalIntegral.integral_sub (hint_K μ₁ hc₁) (hint_K μ₂ hc₂)
      have hcongr : ∫ s in (0 : ℝ)..t₀, (K (t₀ - s) (b s - b t₀) * μ₁ s - K (t₀ - s) (b s - b t₀) * μ₂ s) =
          ∫ s in (0 : ℝ)..t₀, K (t₀ - s) (b s - b t₀) * (μ₁ s - μ₂ s) :=
        intervalIntegral.integral_congr fun s _ => by ring
      rw [hcongr] at hsub
      linarith [heq₁ t₀ ht₀, heq₂ t₀ ht₀, hsub]
    have hlhs_eq : |w t₀| = |∫ r in (0 : ℝ)..t₀, Real.exp (-lam * t₀) *
        (K r (b (t₀ - r) - b t₀) * (μ₁ (t₀ - r) - μ₂ (t₀ - r)))| := by
      dsimp [w]
      rw [hdiff, mul_neg, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s => K (t₀ - s) (b s - b t₀) * (μ₁ s - μ₂ s)) t₀ (a := 0) (b := t₀)
      have hrew : ∫ s in (0 : ℝ)..t₀, K (t₀ - s) (b s - b t₀) * (μ₁ s - μ₂ s) =
          ∫ r in (0 : ℝ)..t₀, K r (b (t₀ - r) - b t₀) * (μ₁ (t₀ - r) - μ₂ (t₀ - r)) := by
        simpa [sub_sub_cancel] using hcomp.symm
      rw [hrew, intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdom : IntervalIntegrable (fun r : ℝ =>
        (M * |w t₀|) * (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ))) volume 0 t₀ := by
      have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-1 / 2 : ℝ)) volume 0 t₀ :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hc : ContinuousOn (fun r : ℝ => Real.exp (-lam * r)) (uIcc 0 t₀) := by fun_prop
      exact (h1.continuousOn_mul hc).const_mul (M * |w t₀|)
    have hintegrand : IntervalIntegrable
        (fun r : ℝ => Real.exp (-lam * t₀) * (K r (b (t₀ - r) - b t₀) * (μ₁ (t₀ - r) - μ₂ (t₀ - r))))
        volume 0 t₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1).mp hdom).mono' ?_ ?_
      · have hcont : ContinuousOn
            (fun r : ℝ => Real.exp (-lam * t₀) * (K r (b (t₀ - r) - b t₀) * (μ₁ (t₀ - r) - μ₂ (t₀ - r))))
            (Ioc 0 t₀) := by
          intro r hr
          have hKeq : ∀ u ∈ Ioc (0 : ℝ) t₀, K u (b (t₀ - u) - b t₀) = u ^ (-1 / 2 : ℝ) * Fker t₀ u :=
            fun u hu => (Fker_eq_K (lt_of_le_of_lt ht₀.2 hT1) hu.1).symm
          have hc1 : ContinuousOn (fun u => u ^ (-1 / 2 : ℝ) * Fker t₀ u) (Ioc 0 t₀) := by
            intro u hu
            have hpow : ContinuousAt (fun x : ℝ => x ^ (-1 / 2 : ℝ)) u :=
              continuousAt_id.rpow_const (Or.inl (ne_of_gt hu.1))
            have hq : ContinuousWithinAt (fun x => qSlope t₀ x) (Ioc 0 t₀) u :=
              (continuousOn_qSlope hT1 (t₀, u) ⟨ht₀.2, le_of_lt hu.1⟩).comp
                (continuousWithinAt_const.prodMk continuousWithinAt_id)
                (fun x hx => ⟨ht₀.2, le_of_lt hx.1⟩)
            have hF : ContinuousWithinAt (fun x => Fker t₀ x) (Ioc 0 t₀) u := by
              dsimp [Fker]
              exact (continuousWithinAt_const.mul hq).mul
                (Real.continuous_exp.continuousAt.comp_continuousWithinAt
                  ((continuousWithinAt_id.div_const 2).neg.mul (hq.pow 2)))
            exact hpow.continuousWithinAt.mul hF
          have hcK : ContinuousOn (fun u => K u (b (t₀ - u) - b t₀)) (Ioc 0 t₀) :=
            hc1.congr fun u hu => hKeq u hu
          have hμc : ContinuousOn (fun u => μ₁ (t₀ - u) - μ₂ (t₀ - u)) (Ioc 0 t₀) :=
            (hc₁.sub hc₂).comp (continuousOn_const.sub continuousOn_id)
              fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, ht₀.2]⟩
          exact (continuousOn_const.mul (hcK.mul hμc)) r hr
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
        rw [Real.norm_eq_abs, ← Fker_eq_K (lt_of_le_of_lt ht₀.2 hT1) hr.1]
        have hexp : Real.exp (-lam * t₀) = Real.exp (-lam * r) * Real.exp (-lam * (t₀ - r)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hfac : Real.exp (-lam * t₀) * (r ^ (-1 / 2 : ℝ) * Fker t₀ r * (μ₁ (t₀ - r) - μ₂ (t₀ - r))) =
            (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ)) * (Fker t₀ r * w (t₀ - r)) := by
          dsimp [w]
          rw [hexp]; ring
        rw [hfac, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (Real.rpow_nonneg (le_of_lt hr.1) _), abs_mul]
        have hF : |Fker t₀ r| ≤ M := (Fker_bound hT1 ht₀.2 (le_of_lt hr.1)).trans (by dsimp [M]; linarith)
        have hwr : |w (t₀ - r)| ≤ |w t₀| := hmax ⟨by linarith [hr.2], by linarith [hr.1, ht₀.2]⟩
        have h1 : |Fker t₀ r| * |w (t₀ - r)| ≤ M * |w t₀| := mul_le_mul hF hwr (abs_nonneg _) (le_of_lt hMpos)
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (le_of_lt (Real.exp_pos (-lam * r))) (Real.rpow_nonneg (le_of_lt hr.1) (-1 / 2 : ℝ)))
        linarith
    calc
      |w t₀| = |∫ r in (0 : ℝ)..t₀, Real.exp (-lam * t₀) * (K r (b (t₀ - r) - b t₀) * (μ₁ (t₀ - r) - μ₂ (t₀ - r)))| := hlhs_eq
      _ ≤ ∫ r in (0 : ℝ)..t₀, |Real.exp (-lam * t₀) * (K r (b (t₀ - r) - b t₀) * (μ₁ (t₀ - r) - μ₂ (t₀ - r)))| :=
            abs_integral_le_integral_abs ht₀.1
      _ ≤ ∫ r in (0 : ℝ)..t₀, (M * |w t₀|) * (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ)) := by
            rw [integral_of_le ht₀.1, integral_of_le ht₀.1]
            apply setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1).mp hintegrand.abs)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1).mp hdom) measurableSet_Ioc
            intro r hr
            rw [← Fker_eq_K (lt_of_le_of_lt ht₀.2 hT1) hr.1]
            have hexp : Real.exp (-lam * t₀) = Real.exp (-lam * r) * Real.exp (-lam * (t₀ - r)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hfac : Real.exp (-lam * t₀) * (r ^ (-1 / 2 : ℝ) * Fker t₀ r * (μ₁ (t₀ - r) - μ₂ (t₀ - r))) =
                (Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ)) * (Fker t₀ r * w (t₀ - r)) := by
              dsimp [w]; rw [hexp]; ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_nonneg (Real.rpow_nonneg (le_of_lt hr.1) _), abs_mul]
            have hF : |Fker t₀ r| ≤ M := (Fker_bound hT1 ht₀.2 (le_of_lt hr.1)).trans (by dsimp [M]; linarith)
            have hwr : |w (t₀ - r)| ≤ |w t₀| := hmax ⟨by linarith [hr.2], by linarith [hr.1, ht₀.2]⟩
            have h1 : |Fker t₀ r| * |w (t₀ - r)| ≤ M * |w t₀| := mul_le_mul hF hwr (abs_nonneg _) (le_of_lt hMpos)
            have h2 := mul_le_mul_of_nonneg_left h1
              (mul_nonneg (le_of_lt (Real.exp_pos (-lam * r))) (Real.rpow_nonneg (le_of_lt hr.1) (-1 / 2 : ℝ)))
            linarith
      _ = (M * |w t₀|) * ∫ r in (0 : ℝ)..t₀, Real.exp (-lam * r) * r ^ (-1 / 2 : ℝ) :=
            intervalIntegral.integral_const_mul _ _
      _ ≤ (M * |w t₀|) * (4 / Real.sqrt lam) :=
            mul_le_mul_of_nonneg_left (integral_exp_mul_rpow_neg_half_le hlam_pos ht₀.1) (by positivity)
      _ = (4 * M / Real.sqrt lam) * |w t₀| := by ring
      _ ≤ (1 / 2) * |w t₀| := mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
  have hw0 : |w t₀| = 0 := by linarith [abs_nonneg (w t₀)]
  intro t ht
  have hwt : |w t| = 0 := le_antisymm ((hmax ht).trans (le_of_eq hw0)) (abs_nonneg _)
  have h0 : w t = 0 := abs_eq_zero.mp hwt
  have hmul : μ₁ t - μ₂ t = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt (Real.exp_pos _))
  linarith

/-- Global `C^1` Volterra density `(μ, μ')` on `[0, 1)`. -/
lemma exists_volterra_C1_global :
    ∃ (μ μ' : ℝ → ℝ),
      μ 0 = 0 ∧ ContinuousOn μ (Ico 0 1) ∧ ContinuousOn μ' (Ico 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt μ (μ' t) t) ∧
      (∀ T ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, μ t = ∫ s in (0 : ℝ)..t, μ' s) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, μ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ s = u0 t (b t)) := by
  let T_n : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hT_pos : ∀ n : ℕ, 0 < T_n n := fun n => by
    dsimp [T_n]
    have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hT_lt1 : ∀ n : ℕ, T_n n < 1 := fun n => by
    dsimp [T_n]
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hsol : ∀ n : ℕ, ∃ (μ μ' : ℝ → ℝ),
      μ 0 = 0 ∧ ContinuousOn μ' (Icc 0 (T_n n)) ∧
      (∀ t ∈ Icc (0 : ℝ) (T_n n), HasDerivAt μ (μ' t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) (T_n n), μ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ s = u0 t (b t)) :=
    fun n => exists_volterra_C1_on (hT_pos n) (hT_lt1 n)
  choose μn μ'n hμn0 hμ'n_cont hμn_deriv hμn_eq using hsol
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (T_n m), μn m t = μn n t := by
    intro m n hmn
    have hTle : T_n m ≤ T_n n := by
      dsimp [T_n]
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      linarith
    have hc1 : ContinuousOn (μn m) (Icc 0 (T_n m)) := fun t ht =>
      (hμn_deriv m t ht).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (μn n) (Icc 0 (T_n m)) := fun t ht =>
      (hμn_deriv n t ⟨ht.1, ht.2.trans hTle⟩).continuousAt.continuousWithinAt
    exact volterra_unique_on (hT_pos m) (hT_lt1 m) hc1 hc2 (hμn_eq m)
      (fun t ht => hμn_eq n t ⟨ht.1, ht.2.trans hTle⟩)
  have hpick : ∀ t ∈ Ico (0 : ℝ) 1, ∃ n : ℕ, t < T_n n := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - t))
    refine ⟨n, ?_⟩
    dsimp [T_n]
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have hlt : 1 / ((n : ℝ) + 2) < 1 - t := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (n : ℝ) * (1 - t) := (div_lt_iff₀ hpos).mp hn
      nlinarith
    linarith
  let idx : ℝ → ℕ := fun t => if h : t ∈ Ico (0 : ℝ) 1 then Classical.choose (hpick t h) else 0
  let μ : ℝ → ℝ := fun t => μn (idx t) t
  let μ' : ℝ → ℝ := fun t => μ'n (idx t) t
  have hμ_eq_n : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (T_n n), μ t = μn n t := by
    intro n t ht
    have hmem : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 (hT_lt1 n)⟩
    have hlt_idx : t < T_n (idx t) := by
      dsimp [idx]
      rw [dif_pos hmem]
      exact Classical.choose_spec (hpick t hmem)
    dsimp [μ]
    rcases le_total (idx t) n with hle | hle
    · exact hagree (idx t) n hle t ⟨ht.1, le_of_lt hlt_idx⟩
    · exact (hagree n (idx t) hle t ht).symm
  have hμ'_eq_n : ∀ n : ℕ, ∀ t ∈ Ioo (0 : ℝ) (T_n n), μ' t = μ'n n t := by
    intro n t ht
    have hmem : t ∈ Ico (0 : ℝ) 1 := ⟨le_of_lt ht.1, lt_trans ht.2 (hT_lt1 n)⟩
    have hlt_idx : t < T_n (idx t) := by
      dsimp [idx]; rw [dif_pos hmem]; exact Classical.choose_spec (hpick t hmem)
    let M : ℕ := max (idx t) n
    have hev1 : μn (idx t) =ᶠ[𝓝 t] μn M := by
      filter_upwards [Ioo_mem_nhds ht.1 hlt_idx] with s hs
      exact hagree (idx t) M (le_max_left _ _) s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hev2 : μn n =ᶠ[𝓝 t] μn M := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hagree n M (le_max_right _ _) s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hd1 : deriv (μn (idx t)) t = deriv (μn M) t := hev1.deriv_eq
    have hd2 : deriv (μn n) t = deriv (μn M) t := hev2.deriv_eq
    dsimp [μ']
    rw [← (hμn_deriv (idx t) t ⟨le_of_lt ht.1, le_of_lt hlt_idx⟩).deriv,
      ← (hμn_deriv n t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv, hd1, hd2]
  have hμ'_eq_n_zero : ∀ n : ℕ, μ' 0 = μ'n n 0 := by
    intro n
    have hlim1 : Tendsto (μ'n (idx 0)) (𝓝[>] 0) (𝓝 (μ'n (idx 0) 0)) :=
      ((hμ'n_cont (idx 0) 0 ⟨le_rfl, le_of_lt (hT_pos (idx 0))⟩).mono
        (fun s hs => ⟨le_of_lt hs.1, le_of_lt hs.2⟩) :
          ContinuousWithinAt (μ'n (idx 0)) (Ioo 0 (T_n (idx 0))) 0).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT (hT_pos (idx 0))))
    have hlim2 : Tendsto (μ'n n) (𝓝[>] 0) (𝓝 (μ'n n 0)) :=
      ((hμ'n_cont n 0 ⟨le_rfl, le_of_lt (hT_pos n)⟩).mono
        (fun s hs => ⟨le_of_lt hs.1, le_of_lt hs.2⟩) :
          ContinuousWithinAt (μ'n n) (Ioo 0 (T_n n)) 0).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT (hT_pos n)))
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), μ'n (idx 0) s = μ'n n s := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (hT_pos (idx 0)) (hT_pos n))] with s hs
      have h1 := hμ'_eq_n (idx 0) s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have h2 := hμ'_eq_n n s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
      linarith
    exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
  have hμ'_eq_n_Ico : ∀ n : ℕ, ∀ t ∈ Ico (0 : ℝ) (T_n n), μ' t = μ'n n t := by
    intro n t ht
    by_cases ht0 : t = 0
    · rw [ht0]; exact hμ'_eq_n_zero n
    · exact hμ'_eq_n n t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
  refine ⟨μ, μ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ_eq_n 0 0 ⟨le_rfl, le_of_lt (hT_pos 0)⟩, hμn0 0]
  · intro t ht
    rcases hpick t ht with ⟨n, hn⟩
    have hev : μ =ᶠ[𝓝[Ico 0 1] t] μn n := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hn), self_mem_nhdsWithin] with s hs1 hs2
      exact hμ_eq_n n s ⟨hs2.1, le_of_lt hs1⟩
    have hc : ContinuousWithinAt (μn n) (Ico 0 1) t :=
      (hμn_deriv n t ⟨ht.1, le_of_lt hn⟩).continuousAt.continuousWithinAt
    exact hc.congr_of_eventuallyEq hev (hμ_eq_n n t ⟨ht.1, le_of_lt hn⟩)
  · intro t ht
    rcases hpick t ht with ⟨n, hn⟩
    have hev : μ' =ᶠ[𝓝[Ico 0 1] t] μ'n n := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hn), self_mem_nhdsWithin] with s hs1 hs2
      exact hμ'_eq_n_Ico n s ⟨hs2.1, hs1⟩
    have hc : ContinuousWithinAt (μ'n n) (Ico 0 1) t := by
      have h1 := hμ'n_cont n t ⟨ht.1, le_of_lt hn⟩
      have hle : 𝓝[Ico (0 : ℝ) 1] t ≤ 𝓝[Icc (0 : ℝ) (T_n n)] t := by
        rw [nhdsWithin_le_iff]
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hn), self_mem_nhdsWithin] with s hs1 hs2
        exact ⟨hs2.1, le_of_lt hs1⟩
      exact h1.tendsto.mono_left hle
    exact hc.congr_of_eventuallyEq hev (hμ'_eq_n_Ico n t ⟨ht.1, hn⟩)
  · intro t ht
    rcases hpick t ⟨le_of_lt ht.1, ht.2⟩ with ⟨n, hn⟩
    have hev : μ =ᶠ[𝓝 t] μn n := by
      filter_upwards [Ioo_mem_nhds ht.1 hn] with s hs
      exact hμ_eq_n n s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hd := (hμn_deriv n t ⟨le_of_lt ht.1, le_of_lt hn⟩).congr_of_eventuallyEq hev
    rwa [← hμ'_eq_n n t ⟨ht.1, hn⟩] at hd
  · intro T hT t ht
    rcases hpick T ⟨le_of_lt hT.1, hT.2⟩ with ⟨n, hn⟩
    have h1 : μ t = μn n t := hμ_eq_n n t ⟨ht.1, (ht.2.trans_lt hn).le⟩
    have h2 : ∫ s in (0 : ℝ)..t, μ' s = ∫ s in (0 : ℝ)..t, μ'n n s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact hμ'_eq_n_Ico n s ⟨hs.1, lt_of_le_of_lt (hs.2.trans ht.2) hn⟩
    have hftc : ∫ s in (0 : ℝ)..t, μ'n n s = μn n t - μn n 0 :=
      integral_eq_sub_of_hasDerivAt
        (fun s hs => by
          rw [uIcc_of_le ht.1] at hs
          exact hμn_deriv n s ⟨hs.1, (hs.2.trans ht.2).trans (le_of_lt hn)⟩)
        ((hμ'n_cont n).mono fun s hs => by
          rw [uIcc_of_le ht.1] at hs
          exact ⟨hs.1, (hs.2.trans ht.2).trans (le_of_lt hn)⟩).intervalIntegrable
    rw [h1, h2, hftc, hμn0 n, sub_zero]
  · intro t ht
    rcases hpick t ht with ⟨n, hn⟩
    have h1 : μ t = μn n t := hμ_eq_n n t ⟨ht.1, le_of_lt hn⟩
    have h2 : ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ s =
        ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μn n s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        rw [hμ_eq_n n s ⟨hs.1, (hs.2.trans (le_of_lt hn))⟩]
    rw [h1, h2]
    exact hμn_eq n t ⟨ht.1, le_of_lt hn⟩

end MO307473


-- === MO307473/HeatKernel.lean ===

namespace MO307473

open Set Filter Topology MeasureTheory intervalIntegral

/-- Generic heat-kernel monomial `ψ_{a, p}(τ, z) = z^a τ^p exp(-z^2 / (2 τ))` for `τ > 0`, else `0`. -/
noncomputable def psi (a : ℕ) (p : ℝ) (τ z : ℝ) : ℝ :=
  if 0 < τ then z ^ a * τ ^ p * Real.exp (-z ^ 2 / (2 * τ)) else 0

/-- Time partial derivative of `ψ_{a, p}`. -/
noncomputable def psi_t (a : ℕ) (p : ℝ) (τ z : ℝ) : ℝ :=
  p * psi a (p - 1) τ z + (1 / 2 : ℝ) * psi (a + 2) (p - 2) τ z

/-- Space partial derivative of `ψ_{a, p}`. -/
noncomputable def psi_z (a : ℕ) (p : ℝ) (τ z : ℝ) : ℝ :=
  (a : ℝ) * psi (a - 1) p τ z - psi (a + 1) (p - 1) τ z

lemma psi_of_nonpos {a : ℕ} {p τ z : ℝ} (hτ : τ ≤ 0) : psi a p τ z = 0 := by
  dsimp [psi]
  rw [if_neg (not_lt.mpr hτ)]

lemma psi_t_of_nonpos {a : ℕ} {p τ z : ℝ} (hτ : τ ≤ 0) : psi_t a p τ z = 0 := by
  simp [psi_t, psi_of_nonpos hτ]

lemma psi_z_of_nonpos {a : ℕ} {p τ z : ℝ} (hτ : τ ≤ 0) : psi_z a p τ z = 0 := by
  simp [psi_z, psi_of_nonpos hτ]

/-- Rapid vanishing of `ψ_{a, p}(τ, z)` as `τ → 0⁺`, uniformly on `0 < δ ≤ z ≤ R` and `τ ≤ T`. -/
lemma psi_bound_pow (a k : ℕ) (p : ℝ) {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (_hT : 0 < T) :
    ∃ C ≥ 0, ∀ τ z : ℝ, τ ≤ T → δ ≤ z → z ≤ R → |psi a p τ z| ≤ C * |τ| ^ k := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((k : ℝ) - p)
  have hpm : 0 ≤ p + (m : ℝ) - (k : ℝ) := by linarith
  let M : ℝ := max 1 T
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMT : T ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let C : ℝ := R ^ a * (m.factorial : ℝ) * (2 / δ ^ 2) ^ m * M ^ (p + (m : ℝ) - (k : ℝ))
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun τ z hτT hδz hzR => ?_⟩
  by_cases hτ : 0 < τ
  · dsimp [psi]
    rw [if_pos hτ, abs_of_pos hτ]
    have hzpos : 0 < z := lt_of_lt_of_le hδ hδz
    have hz0 : 0 ≤ z := le_of_lt hzpos
    have hnonneg : 0 ≤ z ^ a * τ ^ p * Real.exp (-z ^ 2 / (2 * τ)) := by positivity
    rw [abs_of_nonneg hnonneg]
    have hu : 0 < z ^ 2 / (2 * τ) := by positivity
    have hexp_low : (z ^ 2 / (2 * τ)) ^ m / (m.factorial : ℝ) ≤ Real.exp (z ^ 2 / (2 * τ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu) (m + 1)
      have hterm : (z ^ 2 / (2 * τ)) ^ m / (m.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), (z ^ 2 / (2 * τ)) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (z ^ 2 / (2 * τ)) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact hterm.trans hsum
    have hexp_ub : Real.exp (-z ^ 2 / (2 * τ)) ≤ (m.factorial : ℝ) * (2 / δ ^ 2) ^ m * τ ^ m := by
      rw [show -z ^ 2 / (2 * τ) = -(z ^ 2 / (2 * τ)) by ring, Real.exp_neg]
      have hpos_l : 0 < (z ^ 2 / (2 * τ)) ^ m / (m.factorial : ℝ) := by positivity
      have hinv := inv_anti₀ hpos_l hexp_low
      have hinv_eq : ((z ^ 2 / (2 * τ)) ^ m / (m.factorial : ℝ))⁻¹ =
          (m.factorial : ℝ) * (2 / z ^ 2) ^ m * τ ^ m := by
        rw [inv_div, div_pow, div_pow, mul_pow]
        have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
        have hz2 : z ^ 2 ≠ 0 := by positivity
        field_simp [hfac, hz2]
      rw [hinv_eq] at hinv
      have hdz : 2 / z ^ 2 ≤ 2 / δ ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have hpow : (2 / z ^ 2) ^ m ≤ (2 / δ ^ 2) ^ m :=
        pow_le_pow_left₀ (by positivity) hdz m
      have h1 : (m.factorial : ℝ) * (2 / z ^ 2) ^ m * τ ^ m ≤
          (m.factorial : ℝ) * (2 / δ ^ 2) ^ m * τ ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      exact hinv.trans h1
    have hz_pow : z ^ a ≤ R ^ a := pow_le_pow_left₀ hz0 hzR a
    have hτ_comb : τ ^ p * τ ^ m ≤ M ^ (p + (m : ℝ) - (k : ℝ)) * τ ^ k := by
      rw [← Real.rpow_natCast τ m, ← Real.rpow_add hτ]
      have hsplit : τ ^ (p + (m : ℝ)) = τ ^ (p + (m : ℝ) - (k : ℝ)) * τ ^ (k : ℝ) := by
        rw [← Real.rpow_add hτ]
        congr 1
        ring
      rw [hsplit, Real.rpow_natCast]
      have hle : τ ^ (p + (m : ℝ) - (k : ℝ)) ≤ M ^ (p + (m : ℝ) - (k : ℝ)) :=
        Real.rpow_le_rpow (le_of_lt hτ) (hτT.trans hMT) hpm
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    calc
      z ^ a * τ ^ p * Real.exp (-z ^ 2 / (2 * τ))
          ≤ R ^ a * τ ^ p * ((m.factorial : ℝ) * (2 / δ ^ 2) ^ m * τ ^ m) := by
            have h1 : z ^ a * τ ^ p ≤ R ^ a * τ ^ p :=
              mul_le_mul_of_nonneg_right hz_pow (by positivity)
            exact mul_le_mul h1 hexp_ub (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = R ^ a * (m.factorial : ℝ) * (2 / δ ^ 2) ^ m * (τ ^ p * τ ^ m) := by ring
      _ ≤ R ^ a * (m.factorial : ℝ) * (2 / δ ^ 2) ^ m * (M ^ (p + (m : ℝ) - (k : ℝ)) * τ ^ k) :=
            mul_le_mul_of_nonneg_left hτ_comb (by positivity)
      _ = C * τ ^ k := by dsimp [C]; ring
  · rw [psi_of_nonpos (not_lt.mp hτ), abs_zero]
    positivity

/-- Uniform bound on `|ψ_{a, p}(τ, z)|` on `{ τ ≤ T, δ ≤ z ≤ R }`. -/
lemma psi_bound (a : ℕ) (p : ℝ) {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hT : 0 < T) :
    ∃ C ≥ 0, ∀ τ z : ℝ, τ ≤ T → δ ≤ z → z ≤ R → |psi a p τ z| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := psi_bound_pow a 0 p hδ hR hT
  exact ⟨C, hC, fun τ z h1 h2 h3 => by simpa using hbd τ z h1 h2 h3⟩

/-- `ψ_{a, p}` is Fréchet differentiable everywhere on `{ (τ, z) | 0 < z }`. -/
lemma psi_hasFDerivAt (a : ℕ) (p : ℝ) {q : ℝ × ℝ} (hq : 0 < q.2) :
    HasFDerivAt (fun x : ℝ × ℝ => psi a p x.1 x.2)
      ((psi_t a p q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (psi_z a p q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  rcases lt_trichotomy q.1 0 with hlt | heq | hgt
  · have hev : (fun x : ℝ × ℝ => psi a p x.1 x.2) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {x : ℝ × ℝ | x.1 < 0} := isOpen_lt continuous_fst continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact psi_of_nonpos (le_of_lt hx)
    have h0 : HasFDerivAt (fun _ : ℝ × ℝ => (0 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) q :=
      hasFDerivAt_const (0 : ℝ) q
    have hL : (psi_t a p q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (psi_z a p q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ = 0 := by
      apply ContinuousLinearMap.ext; intro x
      simp [psi_t_of_nonpos (le_of_lt hlt), psi_z_of_nonpos (le_of_lt hlt)]
    rw [hL]
    exact h0.congr_of_eventuallyEq hev
  · -- At `q.1 = 0`, `psi` vanishes faster than `|τ|^2`, so `HasFDerivAt _ 0 q`.
    have hL : (psi_t a p q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (psi_z a p q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ = 0 := by
      apply ContinuousLinearMap.ext; intro x
      simp [psi_t_of_nonpos (le_of_eq heq), psi_z_of_nonpos (le_of_eq heq)]
    rw [hL, hasFDerivAt_iff_tendsto]
    obtain ⟨C, hC, hbd⟩ := psi_bound_pow a 2 p (δ := q.2 / 2) (R := q.2 + 1) (T := 1)
      (by linarith) (by linarith) zero_lt_one
    have hlim0 : Tendsto (fun x : ℝ × ℝ => C * ‖x - q‖) (𝓝 q) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ × ℝ => ‖x - q‖) (𝓝 q) (𝓝 ‖q - q‖) :=
        ((continuous_id.sub continuous_const).norm).continuousAt.tendsto
      rw [sub_self, norm_zero] at h1
      simpa using h1.const_mul C
    refine squeeze_zero_norm' ?_ hlim0
    have hopen : IsOpen {x : ℝ × ℝ | x.1 < 1 ∧ q.2 / 2 < x.2 ∧ x.2 < q.2 + 1} :=
      (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith, by linarith⟩] with x hx
    rw [psi_of_nonpos (le_of_eq heq), sub_zero, zero_apply, sub_zero,
      norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have h1 := hbd x.1 x.2 (le_of_lt hx.1) (le_of_lt hx.2.1) (le_of_lt hx.2.2)
    have hfst : |x.1| ≤ ‖x - q‖ := by
      have h := norm_fst_le (x - q)
      simpa [heq, Real.norm_eq_abs] using h
    by_cases hx0 : ‖x - q‖ = 0
    · simp [hx0]
    · have hpos : 0 < ‖x - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      have hsq : |x.1| ^ 2 ≤ ‖x - q‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfst 2
      have h2 : |psi a p x.1 x.2| ≤ C * ‖x - q‖ ^ 2 := h1.trans (mul_le_mul_of_nonneg_left hsq hC)
      calc
        ‖x - q‖⁻¹ * |psi a p x.1 x.2| ≤ ‖x - q‖⁻¹ * (C * ‖x - q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hpos))
        _ = C * ‖x - q‖ := by field_simp [hx0]
  · -- At `q.1 > 0`, compute the Fréchet derivative directly.
    have hev : (fun x : ℝ × ℝ => psi a p x.1 x.2) =ᶠ[𝓝 q]
        fun x => x.2 ^ a * x.1 ^ p * Real.exp (-x.2 ^ 2 / (2 * x.1)) := by
      have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
      filter_upwards [hopen.mem_nhds hgt] with x hx
      dsimp [psi]
      rw [if_pos hx]
    have hfst : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hasFDerivAt_snd
    have hza : HasFDerivAt (fun x : ℝ × ℝ => x.2 ^ a)
        (((a : ℝ) * q.2 ^ (a - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have h1 : HasDerivAt (fun z : ℝ => z ^ a) ((a : ℝ) * q.2 ^ (a - 1)) q.2 :=
        hasDerivAt_pow a q.2
      exact h1.comp_hasFDerivAt q hsnd
    have hτp : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ p)
        ((p * q.1 ^ (p - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have h1 : HasDerivAt (fun τ : ℝ => τ ^ p) (p * q.1 ^ (p - 1)) q.1 := by
        simpa using (hasDerivAt_id' q.1).rpow_const (p := p) (Or.inl (ne_of_gt hgt))
      exact h1.comp_hasFDerivAt q hfst
    have harg : HasFDerivAt (fun x : ℝ × ℝ => -x.2 ^ 2 / (2 * x.1))
        ((q.2 ^ 2 / (2 * q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-q.2 / q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have hnum : HasFDerivAt (fun x : ℝ × ℝ => -x.2 ^ 2)
          ((-2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have h1 : HasDerivAt (fun z : ℝ => -z ^ 2) (-2 * q.2) q.2 := by
          have h := (hasDerivAt_pow 2 q.2).neg
          refine h.congr_deriv ?_; ring
        exact h1.comp_hasFDerivAt q hsnd
      have hden : HasFDerivAt (fun x : ℝ × ℝ => (2 * x.1)⁻¹)
          ((-(2 * q.1) ^ 2)⁻¹ • ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
        have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-(2 * q.1) ^ 2)⁻¹ (2 * q.1) := by
          simpa using hasDerivAt_inv (by positivity : 2 * q.1 ≠ 0)
        exact h1.comp_hasFDerivAt q (hfst.const_mul 2)
      have hmul := hnum.mul hden
      have hEqDiv : (fun x : ℝ × ℝ => -x.2 ^ 2 / (2 * x.1)) = fun x => -x.2 ^ 2 * (2 * x.1)⁻¹ :=
        funext fun x => div_eq_mul_inv _ _
      rw [hEqDiv]
      refine hmul.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨dt, dz⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      field_simp [ne_of_gt hgt]
    have hexp : HasFDerivAt (fun x : ℝ × ℝ => Real.exp (-x.2 ^ 2 / (2 * x.1)))
        (Real.exp (-q.2 ^ 2 / (2 * q.1)) •
          ((q.2 ^ 2 / (2 * q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-q.2 / q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt q harg
    have hfull := (hza.mul hτp).mul hexp
    refine (hfull.congr_of_eventuallyEq hev).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dt, dz⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Pi.mul_apply, psi_t, psi_z, psi, if_pos hgt]
    have hr1 : q.1 ^ p = q.1 ^ (p - 1) * q.1 := by
      rw [← Real.rpow_add_one (ne_of_gt hgt)]
      congr 1; ring
    have hr2 : q.1 ^ p = q.1 ^ (p - 2) * q.1 ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hgt]
      congr 1; ring
    have hcoeff_t :
        q.2 ^ a * (p * q.1 ^ (p - 1)) * Real.exp (-q.2 ^ 2 / (2 * q.1)) +
          q.2 ^ a * q.1 ^ p * (Real.exp (-q.2 ^ 2 / (2 * q.1)) * (q.2 ^ 2 / (2 * q.1 ^ 2))) =
        p * (q.2 ^ a * q.1 ^ (p - 1) * Real.exp (-q.2 ^ 2 / (2 * q.1))) +
          1 / 2 * (q.2 ^ (a + 2) * q.1 ^ (p - 2) * Real.exp (-q.2 ^ 2 / (2 * q.1))) := by
      conv_lhs => rw [hr2]
      rw [pow_add]
      field_simp [ne_of_gt hgt]
    have hcoeff_z :
        (a : ℝ) * q.2 ^ (a - 1) * q.1 ^ p * Real.exp (-q.2 ^ 2 / (2 * q.1)) +
          q.2 ^ a * q.1 ^ p * (Real.exp (-q.2 ^ 2 / (2 * q.1)) * (-q.2 / q.1)) =
        (a : ℝ) * (q.2 ^ (a - 1) * q.1 ^ p * Real.exp (-q.2 ^ 2 / (2 * q.1))) -
          q.2 ^ (a + 1) * q.1 ^ (p - 1) * Real.exp (-q.2 ^ 2 / (2 * q.1)) := by
      rw [hr1, pow_succ]
      field_simp [ne_of_gt hgt]
      ring
    linarith [congrArg (· * dt) hcoeff_t, congrArg (· * dz) hcoeff_z]

/-- `ψ_{a, p}` is `C^n` on `{ (τ, z) | 0 < z }` for every `n : ℕ`. -/
lemma psi_contDiffOn (n : ℕ) :
    ∀ (a : ℕ) (p : ℝ), ContDiffOn ℝ n (fun q : ℝ × ℝ => psi a p q.1 q.2) {q | 0 < q.2} := by
  induction n with
  | zero =>
    intro a p
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun q hq => (psi_hasFDerivAt a p hq).continuousAt.continuousWithinAt
  | succ n ih =>
    intro a p
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    intro q hq
    refine (ContDiffAt.contDiffWithinAt ?_)
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x => (psi_t a p x.1 x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (psi_z a p x.1 x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, ?_⟩
    · exact ⟨{x | 0 < x.2}, hopen.mem_nhds hq, fun x hx => psi_hasFDerivAt a p hx⟩
    · have h1 : ContDiffAt ℝ n (fun x : ℝ × ℝ => psi a (p - 1) x.1 x.2) q :=
        (ih a (p - 1) q hq).contDiffAt (hopen.mem_nhds hq)
      have h2 : ContDiffAt ℝ n (fun x : ℝ × ℝ => psi (a + 2) (p - 2) x.1 x.2) q :=
        (ih (a + 2) (p - 2) q hq).contDiffAt (hopen.mem_nhds hq)
      have h3 : ContDiffAt ℝ n (fun x : ℝ × ℝ => psi (a - 1) p x.1 x.2) q :=
        (ih (a - 1) p q hq).contDiffAt (hopen.mem_nhds hq)
      have h4 : ContDiffAt ℝ n (fun x : ℝ × ℝ => psi (a + 1) (p - 1) x.1 x.2) q :=
        (ih (a + 1) (p - 1) q hq).contDiffAt (hopen.mem_nhds hq)
      have ht : ContDiffAt ℝ n (fun x : ℝ × ℝ => psi_t a p x.1 x.2) q :=
        (contDiffAt_const.mul h1).add (contDiffAt_const.mul h2)
      have hz : ContDiffAt ℝ n (fun x : ℝ × ℝ => psi_z a p x.1 x.2) q :=
        (contDiffAt_const.mul h3).sub h4
      exact (ht.smul contDiffAt_const).add (hz.smul contDiffAt_const)

/-- Exact partial derivatives of `ψ_{a, p}` in `τ` and `z`. -/
lemma psi_hasDerivAt_t (a : ℕ) (p : ℝ) {τ z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => psi a p t z) (psi_t a p τ z) τ := by
  have h1 := (psi_hasFDerivAt a p (q := (τ, z)) hz).comp_hasDerivAt τ
    ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ z))
  refine h1.congr_deriv ?_
  simp

lemma psi_hasDerivAt_z (a : ℕ) (p : ℝ) {τ z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y => psi a p τ y) (psi_z a p τ z) z := by
  have h1 := (psi_hasFDerivAt a p (q := (τ, z)) hz).comp_hasDerivAt z
    ((hasDerivAt_const z τ).prodMk (hasDerivAt_id' z))
  refine h1.congr_deriv ?_
  simp

/-- Representation of `G` and `K` in terms of `ψ`. -/
lemma G_eq_psi (τ z : ℝ) :
    G τ z = (Real.sqrt (2 * Real.pi))⁻¹ * psi 0 (-1 / 2 : ℝ) τ z := by
  dsimp [G, psi]
  split_ifs with hτ
  · rw [pow_zero, one_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv,
      Real.sqrt_eq_rpow τ, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hτ)]
    ring
  · ring

lemma K_eq_psi (τ z : ℝ) :
    K τ z = (Real.sqrt (2 * Real.pi))⁻¹ * psi 1 (-3 / 2 : ℝ) τ z := by
  dsimp [K, psi]
  split_ifs with hτ
  · rw [pow_one, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hτ),
      div_eq_mul_inv, mul_inv]
    ring
  · ring

/-- Explicit partial derivatives of `K` and `G` for all `τ ∈ ℝ`, `z > 0`. -/
noncomputable def G_t (τ z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * psi_t 0 (-1 / 2 : ℝ) τ z

noncomputable def K_t (τ z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * psi_t 1 (-3 / 2 : ℝ) τ z

noncomputable def K_z (τ z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * psi_z 1 (-3 / 2 : ℝ) τ z

noncomputable def K_zz (τ z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    (psi_z 0 (-3 / 2 : ℝ) τ z - psi_z 2 (-5 / 2 : ℝ) τ z)

lemma G_hasFDerivAt {q : ℝ × ℝ} (hq : 0 < q.2) :
    HasFDerivAt (fun x : ℝ × ℝ => G x.1 x.2)
      ((G_t q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-K q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have h1 := (psi_hasFDerivAt 0 (-1 / 2 : ℝ) hq).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hEq : (fun x : ℝ × ℝ => G x.1 x.2) = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * psi 0 (-1 / 2 : ℝ) x.1 x.2 :=
    funext fun x => G_eq_psi x.1 x.2
  rw [hEq]
  refine h1.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dt, dz⟩
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, G_t, K_eq_psi, psi_z]
  norm_num
  ring

lemma G_hasDerivAt_t {τ z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => G t z) (G_t τ z) τ := by
  have h1 := (G_hasFDerivAt (q := (τ, z)) hz).comp_hasDerivAt τ
    ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ z))
  refine h1.congr_deriv ?_
  simp

lemma G_hasDerivAt_z {τ z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y => G τ y) (-K τ z) z := by
  have h1 := (G_hasFDerivAt (q := (τ, z)) hz).comp_hasDerivAt z
    ((hasDerivAt_const z τ).prodMk (hasDerivAt_id' z))
  refine h1.congr_deriv ?_
  simp

lemma G_heat_eq (τ z : ℝ) : G_t τ z = -(1 / 2 : ℝ) * K_z τ z := by
  dsimp [G_t, K_z, psi_t, psi_z]
  norm_num
  ring

lemma K_hasFDerivAt {q : ℝ × ℝ} (hq : 0 < q.2) :
    HasFDerivAt (fun x : ℝ × ℝ => K x.1 x.2)
      ((K_t q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (K_z q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have h1 := (psi_hasFDerivAt 1 (-3 / 2 : ℝ) hq).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hEq : (fun x : ℝ × ℝ => K x.1 x.2) = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * psi 1 (-3 / 2 : ℝ) x.1 x.2 :=
    funext fun x => K_eq_psi x.1 x.2
  rw [hEq]
  refine h1.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dt, dz⟩
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, K_t, K_z]
  ring

lemma K_hasDerivAt_t {τ z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => K t z) (K_t τ z) τ := by
  have h1 := (K_hasFDerivAt (q := (τ, z)) hz).comp_hasDerivAt τ
    ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ z))
  refine h1.congr_deriv ?_
  simp

lemma K_hasDerivAt_z {τ z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y => K τ y) (K_z τ z) z := by
  have h1 := (K_hasFDerivAt (q := (τ, z)) hz).comp_hasDerivAt z
    ((hasDerivAt_const z τ).prodMk (hasDerivAt_id' z))
  refine h1.congr_deriv ?_
  simp

lemma K_z_hasDerivAt_z {τ z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y => K_z τ y) (K_zz τ z) z := by
  have hEq : (fun y => K_z τ y) =
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ *
        ((1 : ℝ) * psi 0 (-3 / 2 : ℝ) τ y - psi 2 (-5 / 2 : ℝ) τ y) := by
    funext y
    dsimp [K_z, psi_z]
    norm_num
  rw [hEq]
  have h1 := (psi_hasDerivAt_z 0 (-3 / 2 : ℝ) (τ := τ) hz).const_mul (1 : ℝ)
  have h2 := psi_hasDerivAt_z 2 (-5 / 2 : ℝ) (τ := τ) hz
  have h3 := (h1.sub h2).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h3.congr_deriv ?_
  dsimp [K_zz]
  ring

lemma K_heat_eq (τ z : ℝ) : K_t τ z = (1 / 2 : ℝ) * K_zz τ z := by
  dsimp [K_t, K_zz, psi_t, psi_z]
  norm_num
  ring

lemma K_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ => K q.1 q.2) {q | 0 < q.2} := by
  have hEq : (fun q : ℝ × ℝ => K q.1 q.2) =
      fun q => (Real.sqrt (2 * Real.pi))⁻¹ * psi 1 (-3 / 2 : ℝ) q.1 q.2 :=
    funext fun q => K_eq_psi q.1 q.2
  rw [hEq]
  exact contDiffOn_const.mul (psi_contDiffOn n 1 (-3 / 2 : ℝ))

lemma G_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ => G q.1 q.2) {q | 0 < q.2} := by
  have hEq : (fun q : ℝ × ℝ => G q.1 q.2) =
      fun q => (Real.sqrt (2 * Real.pi))⁻¹ * psi 0 (-1 / 2 : ℝ) q.1 q.2 :=
    funext fun q => G_eq_psi q.1 q.2
  rw [hEq]
  exact contDiffOn_const.mul (psi_contDiffOn n 0 (-1 / 2 : ℝ))

/-- Exact bound on `|K_z r y|` for `r > 0`, `y ≥ 0`: `|K_z r y| ≤ 3 * r^(-3/2)`. -/
lemma K_z_abs_le {r y : ℝ} (hr : 0 < r) :
    |K_z r y| ≤ 3 * r ^ (-3 / 2 : ℝ) := by
  dsimp [K_z, psi_z, psi]
  rw [if_pos hr, if_pos hr, Nat.cast_one]
  have hfac : (Real.sqrt (2 * Real.pi))⁻¹ *
      ((1 : ℝ) * (y ^ 0 * r ^ (-3 / 2 : ℝ) * Real.exp (-y ^ 2 / (2 * r))) -
        y ^ 2 * r ^ (-3 / 2 - 1 : ℝ) * Real.exp (-y ^ 2 / (2 * r))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * r ^ (-3 / 2 : ℝ) *
        ((1 - y ^ 2 / r) * Real.exp (-y ^ 2 / (2 * r))) := by
    have hrsub : r ^ (-3 / 2 - 1 : ℝ) = r ^ (-3 / 2 : ℝ) * r⁻¹ := by
      rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
    rw [hrsub, pow_zero]
    ring
  rw [hfac, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ h1
  let u : ℝ := y ^ 2 / r
  have hu : 0 ≤ u := by positivity
  have hexp1 : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have huexp : u * Real.exp (-(u / 2)) ≤ 2 := by
    rw [Real.exp_neg]
    have hlow : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have hpos : 0 < Real.exp (u / 2) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  have hmid : |(1 - u) * Real.exp (-(u / 2))| ≤ 3 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |1 - u| ≤ 1 + u := by
      rw [abs_le]
      constructor <;> linarith
    have h2 : |1 - u| * Real.exp (-(u / 2)) ≤ (1 + u) * Real.exp (-(u / 2)) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    linarith
  have harg : -y ^ 2 / (2 * r) = -(u / 2) := by dsimp [u]; ring
  rw [show y ^ 2 / r = u from rfl, harg]
  have h3 : (Real.sqrt (2 * Real.pi))⁻¹ * r ^ (-3 / 2 : ℝ) ≤ r ^ (-3 / 2 : ℝ) := by
    nlinarith [Real.rpow_pos_of_pos hr (-3 / 2 : ℝ)]
  have h4 := mul_le_mul h3 hmid (abs_nonneg _) (Real.rpow_nonneg (le_of_lt hr) _)
  linarith

/-- Mean-value difference bound: `|K r (z + Δ) - K r z| ≤ 3 * Δ * r^(-3/2)` for `r > 0, z > 0, Δ ≥ 0`. -/
lemma K_sub_K_abs_le {r z Δ : ℝ} (hr : 0 < r) (hz : 0 < z) (hΔ : 0 ≤ Δ) :
    |K r (z + Δ) - K r z| ≤ 3 * Δ * r ^ (-3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔpos
  · simp
  · have hlt : z < z + Δ := by linarith
    have hcont : ContinuousOn (fun y => K r y) (Icc z (z + Δ)) := fun y hy =>
      (K_hasDerivAt_z (lt_of_lt_of_le hz hy.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Ioo z (z + Δ), HasDerivAt (fun u => K r u) (K_z r y) y := fun y hy =>
      K_hasDerivAt_z (lt_trans hz hy.1)
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => K r y) (K_z r) hlt hcont hdiff
    have heq : K r (z + Δ) - K r z = Δ * K_z r c := by
      have hne : (z + Δ) - z ≠ 0 := by linarith
      have h1 := (eq_div_iff hne).mp hslope
      linarith
    rw [heq, abs_mul, abs_of_pos hΔpos]
    have hbd := K_z_abs_le (y := c) hr
    have hmul := mul_le_mul_of_nonneg_left hbd (le_of_lt hΔpos)
    linarith

/-- Normalized error function `Phi(w) = (2 / √(2π)) ∫_0^w e^{-u^2/2} du`. -/
noncomputable def Phi (w : ℝ) : ℝ :=
  (2 / Real.sqrt (2 * Real.pi)) * ∫ u in (0 : ℝ)..w, Real.exp (-u ^ 2 / 2)

lemma Phi_zero : Phi 0 = 0 := by
  simp [Phi]

lemma continuous_Phi : Continuous Phi := by
  unfold Phi
  refine continuous_const.mul ?_
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) volume a b :=
    fun a b => (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2))).intervalIntegrable a b
  exact intervalIntegral.continuous_primitive hint 0

lemma hasDerivAt_Phi (w : ℝ) :
    HasDerivAt Phi ((2 / Real.sqrt (2 * Real.pi)) * Real.exp (-w ^ 2 / 2)) w := by
  unfold Phi
  have hc : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by fun_prop
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 w) (hc.stronglyMeasurableAtFilter volume (𝓝 w)) hc.continuousAt
  exact h1.const_mul (2 / Real.sqrt (2 * Real.pi))

lemma Phi_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ Phi w := by
  dsimp [Phi]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hw fun u _ => le_of_lt (Real.exp_pos _)

lemma Phi_tendsto_one : Tendsto Phi atTop (𝓝 1) := by
  have hint_full : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hgauss : ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  have hlim_symm : Tendsto (fun w : ℝ => ∫ u in (-w)..w, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop
      (𝓝 (∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2))) := by
    have hEq : (fun w : ℝ => ∫ u in (-w)..w, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =ᶠ[atTop]
        fun w => ∫ u : ℝ, (Ioc (-w) w).indicator (fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) u := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
      rw [integral_of_le (by linarith), MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [tendsto_congr' hEq]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2))
    · refine Eventually.of_forall fun w => ?_
      exact hint_full.aestronglyMeasurable.indicator measurableSet_Ioc
    · refine Eventually.of_forall fun w => ae_of_all _ fun u => ?_
      by_cases hu : u ∈ Ioc (-w) w
      · simp [Set.indicator, hu, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      · simp [Set.indicator, hu, le_of_lt (Real.exp_pos _)]
    · exact hint_full
    · refine ae_of_all _ fun u => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (|u| + 1)] with w hw
      have hmem : u ∈ Ioc (-w) w := by
        have h1 := neg_abs_le u
        have h2 := le_abs_self u
        exact ⟨by linarith, by linarith⟩
      simp [Set.indicator, hmem]
  have hPhi_eq : Phi =ᶠ[atTop]
      fun w => (1 / Real.sqrt (2 * Real.pi)) * ∫ u in (-w)..w, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with w _
    have hc : Continuous (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by fun_prop
    have hsplit := (integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-w) 0) (hc.intervalIntegrable (μ := volume) 0 w)).symm
    have hneg : ∫ u in (-w)..(0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
        ∫ u in (0 : ℝ)..w, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) (a := (0 : ℝ)) (b := w)
      simp only [neg_zero, even_two.neg_pow] at h1
      exact h1.symm
    have harg : (∫ u in (0 : ℝ)..w, Real.exp (-u ^ 2 / 2)) =
        ∫ u in (0 : ℝ)..w, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 1; ring
    dsimp [Phi]
    rw [hsplit, hneg, harg]
    ring
  rw [tendsto_congr' hPhi_eq]
  have hlim := hlim_symm.const_mul (1 / Real.sqrt (2 * Real.pi))
  rw [hgauss] at hlim
  have hone : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi) = 1 := by
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hne]
  rwa [hone] at hlim

lemma Phi_le_one {w : ℝ} (hw : 0 ≤ w) : Phi w ≤ 1 := by
  have hmono : Monotone Phi := by
    intro a b hab
    dsimp [Phi]
    have hsub : (∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2 / 2)) -
        (∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2 / 2)) =
        ∫ u in a..b, Real.exp (-u ^ 2 / 2) := by
      have hc : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by fun_prop
      have h := integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a b)
      linarith
    have hnonneg : 0 ≤ ∫ u in a..b, Real.exp (-u ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hab fun u _ => le_of_lt (Real.exp_pos _)
    have hge : ∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2 / 2) ≤ ∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2 / 2) := by
      linarith
    exact mul_le_mul_of_nonneg_left hge (by positivity)
  have _ := hw
  exact hmono.ge_of_tendsto Phi_tendsto_one w

/-- Exact evaluation: for `t > 0` and `z > 0`, `∫ r in 0..t, K r z = 1 - Phi (z / √t)`. -/
lemma integral_K_eq_one_sub_Phi {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    ∫ r in (0 : ℝ)..t, K r z = 1 - Phi (z / Real.sqrt t) := by
  have hK_cont : ContinuousOn (fun r : ℝ => K r z) (Icc 0 t) := fun r _ =>
    (K_hasDerivAt_t hz).continuousAt.continuousWithinAt
  have hK_int : IntervalIntegrable (fun r : ℝ => K r z) volume 0 t :=
    (hK_cont.mono (by rw [uIcc_of_le (le_of_lt ht)])).intervalIntegrable (μ := volume)
  have hftc_eps : ∀ ε : ℝ, 0 < ε → ε < t →
      ∫ r in ε..t, K r z = Phi (z / Real.sqrt ε) - Phi (z / Real.sqrt t) := by
    intro ε hε hεt
    have hderiv : ∀ r ∈ uIcc ε t,
        HasDerivAt (fun u => -Phi (z / Real.sqrt u)) (K r z) r := by
      intro r hr
      rw [uIcc_of_le (le_of_lt hεt)] at hr
      have hrpos : 0 < r := lt_of_lt_of_le hε hr.1
      have harg : HasDerivAt (fun u : ℝ => z / Real.sqrt u) (-(1 / 2 : ℝ) * z * r ^ (-3 / 2 : ℝ)) r := by
        have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := Real.hasDerivAt_sqrt (ne_of_gt hrpos)
        have hq := (hasDerivAt_const r z).div hsq (ne_of_gt (Real.sqrt_pos.mpr hrpos))
        refine hq.congr_deriv ?_
        have hsqne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrpos)
        have hrpow : r ^ (-3 / 2 : ℝ) = (r * Real.sqrt r)⁻¹ := by
          rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hrpos)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hrpos) (by norm_num)]
          norm_num
        rw [hrpow, Real.sq_sqrt (le_of_lt hrpos)]
        field_simp [hsqne, ne_of_gt hrpos]
        ring
      have hcomp := ((hasDerivAt_Phi (z / Real.sqrt r)).comp r harg).neg
      refine hcomp.congr_deriv ?_
      dsimp [K]
      rw [if_pos hrpos]
      have hsqeq : -(z / Real.sqrt r) ^ 2 / 2 = -z ^ 2 / (2 * r) := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hrpos)]
        ring
      rw [hsqeq]
      have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hne2 : r ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hrpos _)
      have hneg : r ^ (-3 / 2 : ℝ) = (r ^ (3 / 2 : ℝ))⁻¹ := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hrpos)]
      rw [hneg]
      field_simp [hne1, hne2]
    have hint_eps : IntervalIntegrable (fun r : ℝ => K r z) volume ε t :=
      hK_int.mono_set (by rw [uIcc_of_le (le_of_lt hεt), uIcc_of_le (le_of_lt ht)]; exact Icc_subset_Icc (le_of_lt hε) le_rfl)
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint_eps
    linarith
  have hlim_lhs : Tendsto (fun ε : ℝ => ∫ r in ε..t, K r z) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..t, K r z)) := by
    have hcont_left : ContinuousAt (fun ε : ℝ => ∫ r in ε..t, K r z) 0 := by
      have hEq : (fun ε : ℝ => ∫ r in ε..t, K r z) = fun ε => (∫ r in (0 : ℝ)..t, K r z) - ∫ r in (0 : ℝ)..ε, K r z := by
        funext ε
        have h1 : IntervalIntegrable (fun r : ℝ => K r z) volume 0 ε :=
          ((K_contDiffOn 0).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            (fun r _ => hz)).intervalIntegrable
        have h2 : IntervalIntegrable (fun r : ℝ => K r z) volume ε t :=
          ((K_contDiffOn 0).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            (fun r _ => hz)).intervalIntegrable
        have h := integral_add_adjacent_intervals h1 h2
        linarith
      rw [hEq]
      have hprim : Continuous (fun ε : ℝ => ∫ r in (0 : ℝ)..ε, K r z) :=
        intervalIntegral.continuous_primitive
          (fun a b => ((K_contDiffOn 0).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            (fun r _ => hz)).intervalIntegrable) 0
      exact (continuous_const.sub hprim).continuousAt
    exact hcont_left.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ => Phi (z / Real.sqrt ε) - Phi (z / Real.sqrt t))
      (𝓝[>] 0) (𝓝 (1 - Phi (z / Real.sqrt t))) := by
    have hdiv_top : Tendsto (fun ε : ℝ => z / Real.sqrt ε) (𝓝[>] 0) atTop := by
      rw [tendsto_atTop]
      intro M
      let δ : ℝ := (z / max M 1) ^ 2
      have hδ : 0 < δ := by positivity
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hsq : Real.sqrt ε < z / max M 1 := by
        have h1 : Real.sqrt ε < Real.sqrt δ := Real.sqrt_lt_sqrt (le_of_lt hε.1) hε.2
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hle : max M 1 ≤ z / Real.sqrt ε := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hε.1)]
        have h1 := (lt_div_iff₀ (show (0 : ℝ) < max M 1 by positivity)).mp hsq
        linarith
      exact (le_max_left M 1).trans hle
    exact (Phi_tendsto_one.comp hdiv_top).sub tendsto_const_nhds
  have hev : (fun ε : ℝ => ∫ r in ε..t, K r z) =ᶠ[𝓝[>] 0]
      fun ε => Phi (z / Real.sqrt ε) - Phi (z / Real.sqrt t) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact hftc_eps ε hε.1 hε.2
  exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs

lemma integral_K_le_one {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    ∫ r in (0 : ℝ)..t, K r z ≤ 1 := by
  rw [integral_K_eq_one_sub_Phi ht hz]
  linarith [Phi_nonneg (show (0 : ℝ) ≤ z / Real.sqrt t by positivity)]

/-- Left derivative existence via Mean Value Theorem when `deriv f` has a finite left limit. -/
lemma hasDerivWithinAt_of_tendsto_deriv_nhdsLT {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hlim : Tendsto (deriv f) (𝓝[<] b) (𝓝 L)) :
    HasDerivWithinAt f L (Iic b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp hlim) (ε / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  let ρ : ℝ := min δ (b - a)
  have hρ : 0 < ρ := lt_min hδ (sub_pos.mpr hab)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ρ, hρ, fun x hx hmem => ?_⟩
  have hxb : x < b := lt_of_le_of_ne hmem.1 hmem.2
  have hax : a < x := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxb)] at hx
    have : ρ ≤ b - a := min_le_right _ _
    linarith
  have hcont_sub : ContinuousOn f (Icc x b) := hcont.mono (Icc_subset_Icc (le_of_lt hax) le_rfl)
  have hdiff_sub : ∀ y ∈ Ioo x b, HasDerivAt f (deriv f y) y := fun y hy =>
    (hdiff y ⟨lt_trans hax hy.1, hy.2⟩).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxb hcont_sub hdiff_sub
  have hdist_c : dist c b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxb)] at hx
    have hρδ : ρ ≤ δ := min_le_left _ _
    linarith [hc.1]
  have hc_lt : dist (deriv f c) L < ε / 2 := hball hdist_c hc.2
  have hslope_eq : slope f b x = deriv f c := by
    rw [slope_def_field, hslope]
    have hne : x - b ≠ 0 := sub_ne_zero.mpr (ne_of_lt hxb)
    have hne' : b - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxb)
    field_simp [hne, hne']
    ring
  rw [hslope_eq]
  linarith

end MO307473

-- === MO307473/DoubleLayer.lean ===

namespace MO307473

open Set Filter Topology MeasureTheory intervalIntegral

/-- Fixed-endpoint heat-kernel integral `∫ s in 0..T₁, ψ_{a, p}(t - s, b(s) - x) * ρ(s)`. -/
noncomputable def psiInt (a : ℕ) (p T₁ : ℝ) (ρ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T₁, psi a p (q.1 - s) (b s - q.2) * ρ s

lemma psiInt_continuousOn_integrand (a : ℕ) (p : ℝ) {T₁ : ℝ} (_hT0 : 0 ≤ T₁) (hT1 : T₁ < 1)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T₁)) {q : ℝ × ℝ} (hq : q.2 < b T₁) :
    ContinuousOn (fun s : ℝ => psi a p (q.1 - s) (b s - q.2) * ρ s) (Icc 0 T₁) := by
  intro s hs
  have hs1 : s < 1 := lt_of_le_of_lt hs.2 hT1
  have hz : 0 < b s - q.2 := by linarith [b_le_b_of_le hs.2 hT1]
  have hpsi : ContinuousAt (fun x : ℝ × ℝ => psi a p x.1 x.2) (q.1 - s, b s - q.2) :=
    (psi_hasFDerivAt a p hz).continuousAt
  have hmap : ContinuousAt (fun u : ℝ => (q.1 - u, b u - q.2)) s :=
    (continuousAt_const.sub continuousAt_id).prodMk ((hasDerivAt_b hs1).continuousAt.sub continuousAt_const)
  exact (ContinuousAt.comp (g := fun x : ℝ × ℝ => psi a p x.1 x.2)
    (f := fun u : ℝ => (q.1 - u, b u - q.2)) hpsi hmap).continuousWithinAt.mul (hρ s hs)

lemma psiInt_integrable (a : ℕ) (p : ℝ) {T₁ : ℝ} (hT0 : 0 ≤ T₁) (hT1 : T₁ < 1)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T₁)) {q : ℝ × ℝ} (hq : q.2 < b T₁) :
    IntervalIntegrable (fun s : ℝ => psi a p (q.1 - s) (b s - q.2) * ρ s) volume 0 T₁ := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT0]
  exact psiInt_continuousOn_integrand a p hT0 hT1 hρ hq

/-- Fréchet differentiability of `psiInt` on `{ q | q.2 < b T₁ }`. -/
lemma psiInt_hasFDerivAt (a : ℕ) (p : ℝ) {T₁ : ℝ} (hT0 : 0 ≤ T₁) (hT1 : T₁ < 1)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T₁)) {q₀ : ℝ × ℝ} (hq₀ : q₀.2 < b T₁) :
    HasFDerivAt (psiInt a p T₁ ρ)
      ((p * psiInt a (p - 1) T₁ ρ q₀ + (1 / 2 : ℝ) * psiInt (a + 2) (p - 2) T₁ ρ q₀) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(a : ℝ) * psiInt (a - 1) p T₁ ρ q₀ + psiInt (a + 1) (p - 1) T₁ ρ q₀) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ := by
  let δ : ℝ := (b T₁ - q₀.2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let U : Set (ℝ × ℝ) := {q | q.1 < q₀.1 + 1 ∧ q₀.2 - 1 < q.2 ∧ q.2 < b T₁ - δ}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hq₀U : q₀ ∈ U := ⟨by linarith, by linarith, by dsimp [δ]; linarith⟩
  obtain ⟨Bρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ
  let B : ℝ := max Bρ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  let R : ℝ := max 1 (1 - (q₀.2 - 1))
  have hR0 : 0 ≤ R := by positivity
  let Tmax : ℝ := max 1 (q₀.1 + 1)
  have hTmax : 0 < Tmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C1, hC1, hb1⟩ := psi_bound a (p - 1) hδ hR0 hTmax
  obtain ⟨C2, hC2, hb2⟩ := psi_bound (a + 2) (p - 2) hδ hR0 hTmax
  obtain ⟨C3, hC3, hb3⟩ := psi_bound (a - 1) p hδ hR0 hTmax
  obtain ⟨C4, hC4, hb4⟩ := psi_bound (a + 1) (p - 1) hδ hR0 hTmax
  let M : ℝ := (|p| * C1 + (1 / 2 : ℝ) * C2 + (a : ℝ) * C3 + C4) * B * 2
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q s => psi a p (q.1 - s) (b s - q.2) * ρ s
  let F' : (ℝ × ℝ) → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q s =>
    (psi_t a p (q.1 - s) (b s - q.2) * ρ s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-psi_z a p (q.1 - s) (b s - q.2) * ρ s) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hmain : HasFDerivAt (fun q => ∫ s in (0 : ℝ)..T₁, F q s) (∫ s in (0 : ℝ)..T₁, F' q₀ s) q₀ := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := U) (bound := fun _ => M) (hU_open.mem_nhds hq₀U)
    · filter_upwards [hU_open.mem_nhds hq₀U] with q hq
      have hq2 : q.2 < b T₁ := by linarith [hq.2.2]
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
      rw [uIoc_of_le hT0]
      exact (psiInt_continuousOn_integrand a p hT0 hT1 hρ hq2).mono Ioc_subset_Icc_self
    · exact psiInt_integrable a p hT0 hT1 hρ hq₀
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
      rw [uIoc_of_le hT0]
      have h1 := (psiInt_continuousOn_integrand a (p - 1) hT0 hT1 hρ hq₀).mono Ioc_subset_Icc_self
      have h2 := (psiInt_continuousOn_integrand (a + 2) (p - 2) hT0 hT1 hρ hq₀).mono Ioc_subset_Icc_self
      have h3 := (psiInt_continuousOn_integrand (a - 1) p hT0 hT1 hρ hq₀).mono Ioc_subset_Icc_self
      have h4 := (psiInt_continuousOn_integrand (a + 1) (p - 1) hT0 hT1 hρ hq₀).mono Ioc_subset_Icc_self
      have ht : ContinuousOn (fun s => psi_t a p (q₀.1 - s) (b s - q₀.2) * ρ s) (Ioc 0 T₁) := by
        have hEq : (fun s => psi_t a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
            fun s => p * (psi a (p - 1) (q₀.1 - s) (b s - q₀.2) * ρ s) +
              (1 / 2 : ℝ) * (psi (a + 2) (p - 2) (q₀.1 - s) (b s - q₀.2) * ρ s) := by
          funext s; dsimp [psi_t]; ring
        rw [hEq]
        exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
      have hz : ContinuousOn (fun s => -psi_z a p (q₀.1 - s) (b s - q₀.2) * ρ s) (Ioc 0 T₁) := by
        have hEq : (fun s => -psi_z a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
            fun s => -(a : ℝ) * (psi (a - 1) p (q₀.1 - s) (b s - q₀.2) * ρ s) +
              psi (a + 1) (p - 1) (q₀.1 - s) (b s - q₀.2) * ρ s := by
          funext s; dsimp [psi_z]; ring
        rw [hEq]
        exact (continuousOn_const.mul h3).add h4
      exact (ht.smul continuousOn_const).add (hz.smul continuousOn_const)
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le hT0] at hs
      intro q hq
      have hs_icc : s ∈ Icc 0 T₁ := ⟨le_of_lt hs.1, hs.2⟩
      have hτle : q.1 - s ≤ Tmax := by
        have : q.1 ≤ q₀.1 + 1 := le_of_lt hq.1
        have : q₀.1 + 1 ≤ Tmax := le_max_right _ _
        linarith [hs.1]
      have hz_ge : δ ≤ b s - q.2 := by
        have := b_le_b_of_le hs.2 hT1
        linarith [hq.2.2]
      have hz_le : b s - q.2 ≤ R := by
        have hb1' : b s ≤ 1 := by
          simpa [b_zero] using b_le_b_of_le (le_of_lt hs.1) (lt_of_le_of_lt hs.2 hT1)
        have hR2 : 1 - (q₀.2 - 1) ≤ R := le_max_right _ _
        linarith [hq.2.1]
      have hρs : |ρ s| ≤ B :=
        (show |ρ s| ≤ Bρ by simpa [Real.norm_eq_abs] using hBρ s hs_icc).trans (le_max_left _ _)
      have h1 := hb1 (q.1 - s) (b s - q.2) hτle hz_ge hz_le
      have h2 := hb2 (q.1 - s) (b s - q.2) hτle hz_ge hz_le
      have h3 := hb3 (q.1 - s) (b s - q.2) hτle hz_ge hz_le
      have h4 := hb4 (q.1 - s) (b s - q.2) hτle hz_ge hz_le
      have hpt : |psi_t a p (q.1 - s) (b s - q.2)| ≤ |p| * C1 + (1 / 2 : ℝ) * C2 := by
        dsimp [psi_t]
        calc
          |p * psi a (p - 1) (q.1 - s) (b s - q.2) + (1 / 2 : ℝ) * psi (a + 2) (p - 2) (q.1 - s) (b s - q.2)|
              ≤ |p * psi a (p - 1) (q.1 - s) (b s - q.2)| +
                |(1 / 2 : ℝ) * psi (a + 2) (p - 2) (q.1 - s) (b s - q.2)| := abs_add_le _ _
          _ = |p| * |psi a (p - 1) (q.1 - s) (b s - q.2)| +
                (1 / 2 : ℝ) * |psi (a + 2) (p - 2) (q.1 - s) (b s - q.2)| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ |p| * C1 + (1 / 2 : ℝ) * C2 := by nlinarith [abs_nonneg p]
      have hpz : |psi_z a p (q.1 - s) (b s - q.2)| ≤ (a : ℝ) * C3 + C4 := by
        dsimp [psi_z]
        calc
          |(a : ℝ) * psi (a - 1) p (q.1 - s) (b s - q.2) - psi (a + 1) (p - 1) (q.1 - s) (b s - q.2)|
              ≤ |(a : ℝ) * psi (a - 1) p (q.1 - s) (b s - q.2)| +
                |psi (a + 1) (p - 1) (q.1 - s) (b s - q.2)| := abs_sub _ _
          _ = (a : ℝ) * |psi (a - 1) p (q.1 - s) (b s - q.2)| +
                |psi (a + 1) (p - 1) (q.1 - s) (b s - q.2)| := by
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
          _ ≤ (a : ℝ) * C3 + C4 := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
      have hnfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          simpa using norm_fst_le x
      have hnsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          simpa using norm_snd_le x
      dsimp [F']
      calc
        ‖(psi_t a p (q.1 - s) (b s - q.2) * ρ s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-psi_z a p (q.1 - s) (b s - q.2) * ρ s) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
            ≤ ‖(psi_t a p (q.1 - s) (b s - q.2) * ρ s) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
              ‖(-psi_z a p (q.1 - s) (b s - q.2) * ρ s) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
        _ = |psi_t a p (q.1 - s) (b s - q.2) * ρ s| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            |-psi_z a p (q.1 - s) (b s - q.2) * ρ s| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |psi_t a p (q.1 - s) (b s - q.2)| * |ρ s| * 1 + |psi_z a p (q.1 - s) (b s - q.2)| * |ρ s| * 1 := by
              rw [abs_mul, abs_mul, abs_neg]
              have h1' := mul_le_mul_of_nonneg_left hnfst
                (mul_nonneg (abs_nonneg (psi_t a p (q.1 - s) (b s - q.2))) (abs_nonneg (ρ s)))
              have h2' := mul_le_mul_of_nonneg_left hnsnd
                (mul_nonneg (abs_nonneg (psi_z a p (q.1 - s) (b s - q.2))) (abs_nonneg (ρ s)))
              linarith
        _ ≤ (|p| * C1 + (1 / 2 : ℝ) * C2) * B + ((a : ℝ) * C3 + C4) * B := by
              have ha' := mul_le_mul hpt hρs (abs_nonneg _) (by positivity)
              have hb' := mul_le_mul hpz hρs (abs_nonneg _) (by positivity)
              linarith
        _ ≤ M := by
              dsimp [M]
              have hsum0 : 0 ≤ (|p| * C1 + (1 / 2 : ℝ) * C2 + (a : ℝ) * C3 + C4) * B := by positivity
              linarith
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le hT0] at hs
      intro q hq
      have hz : 0 < b s - q.2 := by linarith [b_le_b_of_le hs.2 hT1, hq.2.2]
      have hlin : HasFDerivAt (fun x : ℝ × ℝ => (x.1 - s, b s - x.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        (hasFDerivAt_fst.sub_const s).prodMk ((hasFDerivAt_snd.neg).const_add (b s))
      have hcomp := (psi_hasFDerivAt a p (q := (q.1 - s, b s - q.2)) hz).comp q hlin
      have hmul := hcomp.mul_const (ρ s)
      refine hmul.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨dt, dz⟩
      simp only [F', ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        neg_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
  refine hmain.congr_fderiv ?_
  have hint1 := psiInt_integrable a (p - 1) hT0 hT1 hρ hq₀
  have hint2 := psiInt_integrable (a + 2) (p - 2) hT0 hT1 hρ hq₀
  have hint3 := psiInt_integrable (a - 1) p hT0 hT1 hρ hq₀
  have hint4 := psiInt_integrable (a + 1) (p - 1) hT0 hT1 hρ hq₀
  have hc1 := psiInt_continuousOn_integrand a (p - 1) hT0 hT1 hρ hq₀
  have hc2 := psiInt_continuousOn_integrand (a + 2) (p - 2) hT0 hT1 hρ hq₀
  have hc3 := psiInt_continuousOn_integrand (a - 1) p hT0 hT1 hρ hq₀
  have hc4 := psiInt_continuousOn_integrand (a + 1) (p - 1) hT0 hT1 hρ hq₀
  have hclm1 : IntervalIntegrable (fun s => (psi_t a p (q₀.1 - s) (b s - q₀.2) * ρ s) •
      ContinuousLinearMap.fst ℝ ℝ ℝ) volume 0 T₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT0]
    have ht_c : ContinuousOn (fun s => psi_t a p (q₀.1 - s) (b s - q₀.2) * ρ s) (Icc 0 T₁) := by
      have hEq : (fun s => psi_t a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
          fun s => p * (psi a (p - 1) (q₀.1 - s) (b s - q₀.2) * ρ s) +
            (1 / 2 : ℝ) * (psi (a + 2) (p - 2) (q₀.1 - s) (b s - q₀.2) * ρ s) := by
        funext s; dsimp [psi_t]; ring
      rw [hEq]
      exact (continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)
    exact ht_c.smul continuousOn_const
  have hclm2 : IntervalIntegrable (fun s => (-psi_z a p (q₀.1 - s) (b s - q₀.2) * ρ s) •
      ContinuousLinearMap.snd ℝ ℝ ℝ) volume 0 T₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT0]
    have hz_c : ContinuousOn (fun s => -psi_z a p (q₀.1 - s) (b s - q₀.2) * ρ s) (Icc 0 T₁) := by
      have hEq : (fun s => -psi_z a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
          fun s => -(a : ℝ) * (psi (a - 1) p (q₀.1 - s) (b s - q₀.2) * ρ s) +
            psi (a + 1) (p - 1) (q₀.1 - s) (b s - q₀.2) * ρ s := by
        funext s; dsimp [psi_z]; ring
      rw [hEq]
      exact (continuousOn_const.mul hc3).add hc4
    exact hz_c.smul continuousOn_const
  dsimp [F']
  rw [intervalIntegral.integral_add hclm1 hclm2,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  have ht_eq : (∫ s in (0 : ℝ)..T₁, psi_t a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
      p * psiInt a (p - 1) T₁ ρ q₀ + (1 / 2 : ℝ) * psiInt (a + 2) (p - 2) T₁ ρ q₀ := by
    have hEq : (fun s => psi_t a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
        fun s => p * (psi a (p - 1) (q₀.1 - s) (b s - q₀.2) * ρ s) +
          (1 / 2 : ℝ) * (psi (a + 2) (p - 2) (q₀.1 - s) (b s - q₀.2) * ρ s) := by
      funext s; dsimp [psi_t]; ring
    rw [hEq, intervalIntegral.integral_add (hint1.const_mul p) (hint2.const_mul (1 / 2 : ℝ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hz_eq : (∫ s in (0 : ℝ)..T₁, -psi_z a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
      -(a : ℝ) * psiInt (a - 1) p T₁ ρ q₀ + psiInt (a + 1) (p - 1) T₁ ρ q₀ := by
    have hEq : (fun s => -psi_z a p (q₀.1 - s) (b s - q₀.2) * ρ s) =
        fun s => -(a : ℝ) * (psi (a - 1) p (q₀.1 - s) (b s - q₀.2) * ρ s) +
          psi (a + 1) (p - 1) (q₀.1 - s) (b s - q₀.2) * ρ s := by
      funext s; dsimp [psi_z]; ring
    rw [hEq, intervalIntegral.integral_add (hint3.const_mul (-(a : ℝ))) hint4,
      intervalIntegral.integral_const_mul]
    rfl
  rw [ht_eq, hz_eq]

/-- `psiInt a p T₁ ρ` is `C^n` on `{ q | q.2 < b T₁ }` for every `n : ℕ`. -/
lemma psiInt_contDiffOn (n : ℕ) {T₁ : ℝ} (hT0 : 0 ≤ T₁) (hT1 : T₁ < 1)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T₁)) :
    ∀ (a : ℕ) (p : ℝ), ContDiffOn ℝ n (psiInt a p T₁ ρ) {q | q.2 < b T₁} := by
  induction n with
  | zero =>
    intro a p
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun q hq => (psiInt_hasFDerivAt a p hT0 hT1 hρ hq).continuousAt.continuousWithinAt
  | succ n ih =>
    intro a p
    have hopen : IsOpen {q : ℝ × ℝ | q.2 < b T₁} := isOpen_lt continuous_snd continuous_const
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x =>
      (p * psiInt a (p - 1) T₁ ρ x + (1 / 2 : ℝ) * psiInt (a + 2) (p - 2) T₁ ρ x) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(a : ℝ) * psiInt (a - 1) p T₁ ρ x + psiInt (a + 1) (p - 1) T₁ ρ x) •
          ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, ?_⟩
    · exact ⟨{x | x.2 < b T₁}, hopen.mem_nhds hq, fun x hx => psiInt_hasFDerivAt a p hT0 hT1 hρ hx⟩
    · have h1 := (ih a (p - 1) q hq).contDiffAt (hopen.mem_nhds hq)
      have h2 := (ih (a + 2) (p - 2) q hq).contDiffAt (hopen.mem_nhds hq)
      have h3 := (ih (a - 1) p q hq).contDiffAt (hopen.mem_nhds hq)
      have h4 := (ih (a + 1) (p - 1) q hq).contDiffAt (hopen.mem_nhds hq)
      exact (((contDiffAt_const.mul h1).add (contDiffAt_const.mul h2)).smul contDiffAt_const).add
        (((contDiffAt_const.mul h3).add h4).smul contDiffAt_const)

/-- Double-layer heat potential `D ρ(t, x) = ∫ s in 0..t, K(t - s, b(s) - x) * ρ(s)`. -/
noncomputable def D (ρ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, K (t - s) (b s - x) * ρ s

lemma D_eq_psiInt {T₁ : ℝ} (hT0 : 0 ≤ T₁) (hT1 : T₁ < 1) {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 T₁)) {t x : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T₁) (hx : x < b T₁) :
    D ρ t x = (Real.sqrt (2 * Real.pi))⁻¹ * psiInt 1 (-3 / 2 : ℝ) T₁ ρ (t, x) := by
  dsimp [D, psiInt]
  rw [← intervalIntegral.integral_const_mul]
  have hint := psiInt_integrable 1 (-3 / 2 : ℝ) hT0 hT1 hρ (q := (t, x)) hx
  have h1 : IntervalIntegrable (fun s => psi 1 (-3 / 2 : ℝ) (t - s) (b s - x) * ρ s) volume 0 t :=
    hint.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl htT)
  have h2 : IntervalIntegrable (fun s => psi 1 (-3 / 2 : ℝ) (t - s) (b s - x) * ρ s) volume t T₁ :=
    hint.mono_set (by rw [uIcc_of_le htT, uIcc_of_le hT0]; exact Icc_subset_Icc ht0 le_rfl)
  have hsplit := (integral_add_adjacent_intervals (h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    (h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹)).symm
  have hzero : ∫ s in t..T₁, (Real.sqrt (2 * Real.pi))⁻¹ * (psi 1 (-3 / 2 : ℝ) (t - s) (b s - x) * ρ s) = 0 := by
    rw [← intervalIntegral.integral_zero (a := t) (b := T₁)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le htT] at hs
    rw [psi_of_nonpos (by linarith [hs.1])]
    ring
  rw [hsplit, hzero, add_zero]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [K_eq_psi]
  ring

lemma D_contDiffOn_interior {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ico 0 1)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => D ρ p.1 p.2) (OMA.S_mo_307473.interior (1 / 4)) := by
  intro q hq
  rcases hq with ⟨hq0, hq1, hqx⟩
  have hbx : q.2 < b q.1 := hqx
  have hb_cont : ContinuousAt b q.1 := (hasDerivAt_b hq1).continuousAt
  have hev : ∀ᶠ τ in 𝓝 q.1, q.2 < b τ ∧ τ < 1 :=
    (hb_cont.eventually (Ioi_mem_nhds hbx)).and (Iio_mem_nhds hq1)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let T₁ : ℝ := q.1 + ε / 2
  have hqT : q.1 < T₁ := by dsimp [T₁]; linarith
  have hT_mem : dist T₁ q.1 < ε := by
    dsimp [T₁]
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hT_prop := hball hT_mem
  have hT0 : 0 ≤ T₁ := by linarith
  have hT1 : T₁ < 1 := hT_prop.2
  have hqxT : q.2 < b T₁ := hT_prop.1
  have hρT : ContinuousOn ρ (Icc 0 T₁) := hρ.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT1⟩
  have hU_open : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < T₁ ∧ p.2 < b T₁} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const))
  have hqU : q ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < T₁ ∧ p.2 < b T₁} := ⟨hq0, hqT, hqxT⟩
  have hev_eq : (fun p : ℝ × ℝ => D ρ p.1 p.2) =ᶠ[𝓝 q]
      fun p => (Real.sqrt (2 * Real.pi))⁻¹ * psiInt 1 (-3 / 2 : ℝ) T₁ ρ p := by
    filter_upwards [hU_open.mem_nhds hqU] with p hp
    exact D_eq_psiInt hT0 hT1 hρT (le_of_lt hp.1) (le_of_lt hp.2.1) hp.2.2
  have hcd : ContDiffAt ℝ 2 (fun p => (Real.sqrt (2 * Real.pi))⁻¹ * psiInt 1 (-3 / 2 : ℝ) T₁ ρ p) q :=
    contDiffAt_const.mul ((psiInt_contDiffOn 2 hT0 hT1 hρT 1 (-3 / 2 : ℝ) q hqxT).contDiffAt
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hqxT))
  exact (hcd.congr_of_eventuallyEq hev_eq).contDiffWithinAt

lemma D_hasDerivAt_t {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ico 0 1)) {t x : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : x < b t) :
    HasDerivAt (fun τ => D ρ τ x) (∫ s in (0 : ℝ)..t, K_t (t - s) (b s - x) * ρ s) t := by
  have hb_cont : ContinuousAt b t := (hasDerivAt_b ht1).continuousAt
  have hev : ∀ᶠ τ in 𝓝 t, x < b τ ∧ τ < 1 :=
    (hb_cont.eventually (Ioi_mem_nhds hx)).and (Iio_mem_nhds ht1)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let T₁ : ℝ := t + ε / 2
  have hT_prop := hball (y := T₁) (by dsimp [T₁]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have hT0 : 0 ≤ T₁ := by dsimp [T₁]; linarith
  have hT1 : T₁ < 1 := hT_prop.2
  have hxT : x < b T₁ := hT_prop.1
  have htT : t < T₁ := by dsimp [T₁]; linarith
  have hρT : ContinuousOn ρ (Icc 0 T₁) := hρ.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT1⟩
  have hev_eq : (fun τ => D ρ τ x) =ᶠ[𝓝 t]
      fun τ => (Real.sqrt (2 * Real.pi))⁻¹ * psiInt 1 (-3 / 2 : ℝ) T₁ ρ (τ, x) := by
    filter_upwards [Ioo_mem_nhds ht0 htT] with τ hτ
    exact D_eq_psiInt hT0 hT1 hρT (le_of_lt hτ.1) (le_of_lt hτ.2) hxT
  have hd := ((psiInt_hasFDerivAt 1 (-3 / 2 : ℝ) hT0 hT1 hρT (q₀ := (t, x)) hxT).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine (hd.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero]
  have hint1 := psiInt_integrable 1 (-3 / 2 - 1 : ℝ) hT0 hT1 hρT (q := (t, x)) hxT
  have hint2 := psiInt_integrable 3 (-3 / 2 - 2 : ℝ) hT0 hT1 hρT (q := (t, x)) hxT
  have hEq : (Real.sqrt (2 * Real.pi))⁻¹ *
      ((-3 / 2 : ℝ) * psiInt 1 (-3 / 2 - 1 : ℝ) T₁ ρ (t, x) +
        (1 / 2 : ℝ) * psiInt 3 (-3 / 2 - 2 : ℝ) T₁ ρ (t, x)) =
      ∫ s in (0 : ℝ)..T₁, K_t (t - s) (b s - x) * ρ s := by
    dsimp [psiInt]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp [K_t, psi_t]
    ring
  rw [hEq]
  have hKt_int : IntervalIntegrable (fun s => K_t (t - s) (b s - x) * ρ s) volume 0 T₁ := by
    have hfun : (fun s => K_t (t - s) (b s - x) * ρ s) =
        fun s => (Real.sqrt (2 * Real.pi))⁻¹ *
          ((-3 / 2 : ℝ) * (psi 1 (-3 / 2 - 1 : ℝ) (t - s) (b s - x) * ρ s) +
            (1 / 2 : ℝ) * (psi 3 (-3 / 2 - 2 : ℝ) (t - s) (b s - x) * ρ s)) := by
      funext s; dsimp [K_t, psi_t]; ring
    rw [hfun]
    exact ((hint1.const_mul _).add (hint2.const_mul _)).const_mul _
  have h1 := hKt_int.mono_set (by rw [uIcc_of_le (le_of_lt ht0), uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl (le_of_lt htT))
  have h2 := hKt_int.mono_set (by rw [uIcc_of_le (le_of_lt htT), uIcc_of_le hT0]; exact Icc_subset_Icc (le_of_lt ht0) le_rfl)
  have hsplit := (integral_add_adjacent_intervals h1 h2).symm
  have hzero : ∫ s in t..T₁, K_t (t - s) (b s - x) * ρ s = 0 := by
    rw [← intervalIntegral.integral_zero (a := t) (b := T₁)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (le_of_lt htT)] at hs
    dsimp [K_t]
    rw [psi_t_of_nonpos (by linarith [hs.1])]
    ring
  linarith

lemma D_hasDerivAt_x {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ico 0 1)) {t x : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : x < b t) :
    HasDerivAt (D ρ t) (∫ s in (0 : ℝ)..t, -K_z (t - s) (b s - x) * ρ s) x := by
  have hρt : ContinuousOn ρ (Icc 0 t) := hρ.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht1⟩
  have hev_eq : D ρ t =ᶠ[𝓝 x]
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ * psiInt 1 (-3 / 2 : ℝ) t ρ (t, y) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact D_eq_psiInt (le_of_lt ht0) ht1 hρt (le_of_lt ht0) le_rfl hy
  have hd := ((psiInt_hasFDerivAt 1 (-3 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q₀ := (t, x)) hx).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine (hd.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, zero_add]
  have hint3 := psiInt_integrable 0 (-3 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q := (t, x)) hx
  have hint4 := psiInt_integrable 2 (-3 / 2 - 1 : ℝ) (le_of_lt ht0) ht1 hρt (q := (t, x)) hx
  dsimp [psiInt]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint3.const_mul _) hint4,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp [K_z, psi_z]
  norm_num
  ring

lemma D_hasDerivAt_xx {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ico 0 1)) {t x : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : x < b t) :
    HasDerivAt (deriv (D ρ t)) (∫ s in (0 : ℝ)..t, K_zz (t - s) (b s - x) * ρ s) x := by
  have hρt : ContinuousOn ρ (Icc 0 t) := hρ.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht1⟩
  have hev_eq : deriv (D ρ t) =ᶠ[𝓝 x]
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ *
        (-psiInt 0 (-3 / 2 : ℝ) t ρ (t, y) + psiInt 2 (-5 / 2 : ℝ) t ρ (t, y)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [(D_hasDerivAt_x hρ ht0 ht1 hy).deriv]
    have h1 := psiInt_integrable 0 (-3 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q := (t, y)) hy
    have h2 := psiInt_integrable 2 (-5 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q := (t, y)) hy
    have h1n : IntervalIntegrable (fun s => -(psi 0 (-3 / 2 : ℝ) (t - s) (b s - y) * ρ s)) volume 0 t := h1.neg
    have h2' : IntervalIntegrable (fun s => psi 2 (-5 / 2 : ℝ) (t - s) (b s - y) * ρ s) volume 0 t := h2
    dsimp [psiInt]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add h1n h2',
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp [K_z, psi_z]
    norm_num
    ring
  have hd1 := ((psiInt_hasFDerivAt 0 (-3 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q₀ := (t, x)) hx).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).neg
  have hd2 := (psiInt_hasFDerivAt 2 (-5 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q₀ := (t, x)) hx).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  have hd := (hd1.add hd2).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine (hd.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, zero_add]
  have ha := psiInt_integrable 1 (-5 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q := (t, x)) hx
  have hb := psiInt_integrable 3 (-7 / 2 : ℝ) (le_of_lt ht0) ht1 hρt (q := (t, x)) hx
  have hEq0 : -(psiInt 1 (-3 / 2 - 1 : ℝ) t ρ (t, x)) +
      (-(2 : ℝ) * psiInt 1 (-5 / 2 : ℝ) t ρ (t, x) + psiInt 3 (-5 / 2 - 1 : ℝ) t ρ (t, x)) =
      (-3 : ℝ) * psiInt 1 (-5 / 2 : ℝ) t ρ (t, x) + psiInt 3 (-7 / 2 : ℝ) t ρ (t, x) := by
    rw [show (-3 / 2 - 1 : ℝ) = -5 / 2 by norm_num, show (-5 / 2 - 1 : ℝ) = -7 / 2 by norm_num]
    ring
  have hcast0 : -(0 : ℕ) * psiInt 0 (-3 / 2 : ℝ) t ρ (t, x) = 0 := by simp
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast0, zero_add, hcast2, hEq0]
  dsimp [psiInt]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ha.const_mul (-3)) hb,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp [K_zz, psi_z]
  norm_num
  ring

lemma D_heat {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ico 0 1)) {t x : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hx : x < b t) :
    deriv (fun τ => D ρ τ x) t = (1 / 2 : ℝ) * deriv (deriv (D ρ t)) x := by
  rw [(D_hasDerivAt_t hρ ht0 ht1 hx).deriv, (D_hasDerivAt_xx hρ ht0 ht1 hx).deriv,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [K_heat_eq]
  ring

/-- General Jump Theorem for continuous density `ρ` on `[0, T]` (`0 < T < 1`) at `t₀ ∈ (0, T]`. -/
lemma tendsto_D_boundary {T t₀ : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (ht₀0 : 0 < t₀) (ht₀T : t₀ ≤ T)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T)) :
    Tendsto (fun p : ℝ × ℝ => D ρ p.1 p.2)
      (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ T ∧ p.2 < b p.1}] (t₀, b t₀))
      (𝓝 (ρ t₀ + ∫ s in (0 : ℝ)..t₀, K (t₀ - s) (b s - b t₀) * ρ s)) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ T ∧ p.2 < b p.1}
  obtain ⟨Bρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ
  let B : ℝ := max Bρ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  -- Decompose `D ρ t x = T1 + T2 + T3` on `S`.
  let T1 : ℝ × ℝ → ℝ := fun p => ρ p.1 * ∫ r in (0 : ℝ)..p.1, K r (b p.1 - p.2)
  let T2 : ℝ × ℝ → ℝ := fun p => ∫ r in (0 : ℝ)..p.1, K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)
  let T3 : ℝ × ℝ → ℝ := fun p =>
    ∫ r in (0 : ℝ)..p.1, (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)
  have hdecomp : ∀ p ∈ S, D ρ p.1 p.2 = T1 p + T2 p + T3 p := by
    intro p hp
    have hsub : D ρ p.1 p.2 = ∫ r in (0 : ℝ)..p.1, K r (b (p.1 - r) - p.2) * ρ (p.1 - r) := by
      dsimp [D]
      have h := intervalIntegral.integral_comp_sub_left
        (fun s => K (p.1 - s) (b s - p.2) * ρ s) p.1 (a := 0) (b := p.1)
      simpa [sub_sub_cancel] using h.symm
    rw [hsub]
    have hz : 0 < b p.1 - p.2 := sub_pos.mpr hp.2.2
    have hK_c : ContinuousOn (fun r => K r (b p.1 - p.2)) (Icc 0 p.1) := fun r _ =>
      (K_hasDerivAt_t hz).continuousAt.continuousWithinAt
    have hKb_c : ContinuousOn (fun r => K r (b (p.1 - r) - p.2)) (Icc 0 p.1) := by
      intro r hr
      have harg1 : p.1 - r < 1 := by linarith [hr.1, hp.2.1, hT1]
      have hz' : 0 < b (p.1 - r) - p.2 := by
        have := b_le_b_of_le (show p.1 - r ≤ p.1 by linarith [hr.1]) (lt_of_le_of_lt hp.2.1 hT1)
        linarith
      have hcK := (K_hasFDerivAt (q := (r, b (p.1 - r) - p.2)) hz').continuousAt
      have hmap : ContinuousAt (fun u : ℝ => (u, b (p.1 - u) - p.2)) r := by
        have hb1 : ContinuousAt (fun u : ℝ => b (p.1 - u)) r :=
          ContinuousAt.comp (g := b) (f := fun u : ℝ => p.1 - u) (hasDerivAt_b harg1).continuousAt (by fun_prop)
        exact continuousAt_id.prodMk (hb1.sub continuousAt_const)
      exact (ContinuousAt.comp (g := fun q : ℝ × ℝ => K q.1 q.2)
        (f := fun u : ℝ => (u, b (p.1 - u) - p.2)) hcK hmap).continuousWithinAt
    have hρ_c : ContinuousOn (fun r => ρ (p.1 - r)) (Icc 0 p.1) :=
      hρ.comp (continuousOn_const.sub continuousOn_id) fun r hr => ⟨by linarith [hr.2], by linarith [hr.1, hp.2.1]⟩
    have hi1 : IntervalIntegrable (fun r => K r (b p.1 - p.2) * ρ p.1) volume 0 p.1 :=
      ((hK_c.mul continuousOn_const).mono (by rw [uIcc_of_le (le_of_lt hp.1)])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun r => K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)) volume 0 p.1 :=
      ((hK_c.mul (hρ_c.sub continuousOn_const)).mono (by rw [uIcc_of_le (le_of_lt hp.1)])).intervalIntegrable
    have hi3 : IntervalIntegrable (fun r => (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)) volume 0 p.1 :=
      (((hKb_c.sub hK_c).mul hρ_c).mono (by rw [uIcc_of_le (le_of_lt hp.1)])).intervalIntegrable
    dsimp [T1, T2, T3]
    rw [← intervalIntegral.integral_const_mul,
      show (fun r => ρ p.1 * K r (b p.1 - p.2)) = fun r => K r (b p.1 - p.2) * ρ p.1 by funext r; ring,
      ← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  -- Limit of `T1`: `→ ρ t₀`.
  have hlim1 : Tendsto T1 (𝓝[S] (t₀, b t₀)) (𝓝 (ρ t₀)) := by
    have hEq : T1 =ᶠ[𝓝[S] (t₀, b t₀)] fun p => ρ p.1 * (1 - Phi ((b p.1 - p.2) / Real.sqrt p.1)) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      dsimp [T1]
      rw [integral_K_eq_one_sub_Phi hp.1 (sub_pos.mpr hp.2.2)]
    rw [tendsto_congr' hEq]
    have hfst : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[S] (t₀, b t₀)) (𝓝[Icc 0 T] t₀) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with p hp; exact ⟨le_of_lt hp.1, hp.2.1⟩⟩
    have hρlim : Tendsto (fun p : ℝ × ℝ => ρ p.1) (𝓝[S] (t₀, b t₀)) (𝓝 (ρ t₀)) :=
      (hρ t₀ ⟨le_of_lt ht₀0, ht₀T⟩).tendsto.comp hfst
    have hquot : Tendsto (fun p : ℝ × ℝ => (b p.1 - p.2) / Real.sqrt p.1) (𝓝[S] (t₀, b t₀)) (𝓝 0) := by
      have hb_lim : Tendsto (fun p : ℝ × ℝ => b p.1) (𝓝[S] (t₀, b t₀)) (𝓝 (b t₀)) :=
        (ContinuousAt.comp (g := b) (f := fun p : ℝ × ℝ => p.1)
          (hasDerivAt_b (lt_of_le_of_lt ht₀T hT1)).continuousAt continuous_fst.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hx_lim : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[S] (t₀, b t₀)) (𝓝 (b t₀)) :=
        continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsq_lim : Tendsto (fun p : ℝ × ℝ => Real.sqrt p.1) (𝓝[S] (t₀, b t₀)) (𝓝 (Real.sqrt t₀)) :=
        (ContinuousAt.comp (g := Real.sqrt) (f := fun p : ℝ × ℝ => p.1)
          Real.continuous_sqrt.continuousAt continuous_fst.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have h := (hb_lim.sub hx_lim).div hsq_lim (ne_of_gt (Real.sqrt_pos.mpr ht₀0))
      rw [sub_self, zero_div] at h
      exact h
    have hPhi_lim : Tendsto (fun p : ℝ × ℝ => 1 - Phi ((b p.1 - p.2) / Real.sqrt p.1))
        (𝓝[S] (t₀, b t₀)) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((continuous_Phi.tendsto 0).comp hquot)
      simpa [Phi_zero] using h
    simpa using hρlim.mul hPhi_lim
  -- Limit of `T2`: `→ 0`.
  have hlim2 : Tendsto T2 (𝓝[S] (t₀, b t₀)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif : UniformContinuousOn ρ (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hρ
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ, hδρ⟩ := hunif (ε / 2) (by linarith)
    have hcz : Tendsto (fun p : ℝ × ℝ => b p.1 - p.2) (𝓝 (t₀, b t₀)) (𝓝 0) := by
      have hb_c : ContinuousAt (fun p : ℝ × ℝ => b p.1) (t₀, b t₀) :=
        ContinuousAt.comp (g := b) (f := fun p : ℝ × ℝ => p.1)
          (hasDerivAt_b (lt_of_le_of_lt ht₀T hT1)).continuousAt continuous_fst.continuousAt
      have h : Tendsto (fun p : ℝ × ℝ => b p.1 - p.2) (𝓝 (t₀, b t₀)) (𝓝 (b t₀ - b t₀)) :=
        hb_c.tendsto.sub continuous_snd.continuousAt.tendsto
      rwa [sub_self] at h
    let Ctail : ℝ := T * (2 * B) / (Real.sqrt (2 * Real.pi) * (δ / 2) ^ (3 / 2 : ℝ)) + 1
    have hCtail : 0 < Ctail := by dsimp [Ctail]; positivity
    have hev_z : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, b t₀), b p.1 - p.2 < (ε / 2) / Ctail :=
      hcz.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [nhdsWithin_le_nhds hev_z, self_mem_nhdsWithin] with p hzlt hp
    have hp1 : 0 < p.1 := hp.1
    have hpT : p.1 ≤ T := hp.2.1
    have hpb : p.2 < b p.1 := hp.2.2
    rw [Real.dist_eq, sub_zero]
    have hz : 0 < b p.1 - p.2 := sub_pos.mpr hpb
    have hK_c : ContinuousOn (fun r => K r (b p.1 - p.2)) (Icc 0 p.1) := fun r _ =>
      (K_hasDerivAt_t hz).continuousAt.continuousWithinAt
    have hρ_c : ContinuousOn (fun r => ρ (p.1 - r) - ρ p.1) (Icc 0 p.1) :=
      (hρ.comp (continuousOn_const.sub continuousOn_id : ContinuousOn (fun r => p.1 - r) (Icc 0 p.1))
        fun r hr => ⟨by simp only [Pi.sub_apply]; linarith [hr.2],
          by simp only [Pi.sub_apply]; linarith [hr.1, hpT]⟩).sub continuousOn_const
    have hint_all : IntervalIntegrable (fun r => K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)) volume 0 p.1 :=
      ((hK_c.mul hρ_c).mono (by rw [uIcc_of_le (le_of_lt hp1)])).intervalIntegrable
    let m : ℝ := min p.1 (δ / 2)
    have hm0 : 0 ≤ m := le_min (le_of_lt hp1) (by linarith)
    have hmp : m ≤ p.1 := min_le_left _ _
    have hmδ : m ≤ δ / 2 := min_le_right _ _
    have hsplit : T2 p = (∫ r in (0 : ℝ)..m, K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)) +
        ∫ r in m..p.1, K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1) :=
      (integral_add_adjacent_intervals
        (hint_all.mono_set (by rw [uIcc_of_le hm0, uIcc_of_le (le_of_lt hp1)]; exact Icc_subset_Icc le_rfl hmp))
        (hint_all.mono_set (by rw [uIcc_of_le hmp, uIcc_of_le (le_of_lt hp1)]; exact Icc_subset_Icc hm0 le_rfl))).symm
    have hpart1 : |∫ r in (0 : ℝ)..m, K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)| ≤ ε / 2 := by
      have hi_m := hint_all.mono_set (by rw [uIcc_of_le hm0, uIcc_of_le (le_of_lt hp1)]; exact Icc_subset_Icc le_rfl hmp)
      have hK_m : IntervalIntegrable (fun r => (ε / 2) * K r (b p.1 - p.2)) volume 0 m :=
        ((continuousOn_const.mul hK_c).mono
          (by rw [uIcc_of_le hm0]; exact Icc_subset_Icc le_rfl hmp)).intervalIntegrable
      have hle1 : |∫ r in (0 : ℝ)..m, K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)| ≤
          ∫ r in (0 : ℝ)..m, (ε / 2) * K r (b p.1 - p.2) := by
        refine (abs_integral_le_integral_abs hm0).trans ?_
        apply integral_mono_on hm0 hi_m.abs hK_m
        intro r hr
        rw [abs_mul, abs_of_nonneg (K_nonneg (le_of_lt hz))]
        have hdist : dist (p.1 - r) p.1 < δ := by
          rw [Real.dist_eq]
          have : p.1 - r - p.1 = -r := by ring
          rw [this, abs_neg, abs_of_nonneg hr.1]
          linarith [hr.2]
        have hρlt := hδρ (p.1 - r) ⟨by linarith [hr.2, hmp], by linarith [hr.1, hpT]⟩
          p.1 ⟨le_of_lt hp1, hpT⟩ hdist
        rw [Real.dist_eq] at hρlt
        have := mul_le_mul_of_nonneg_left (le_of_lt hρlt) (K_nonneg (τ := r) (le_of_lt hz))
        linarith
      have hle2 : ∫ r in (0 : ℝ)..m, (ε / 2) * K r (b p.1 - p.2) ≤ ε / 2 := by
        rw [intervalIntegral.integral_const_mul]
        have hK_le : ∫ r in (0 : ℝ)..m, K r (b p.1 - p.2) ≤ ∫ r in (0 : ℝ)..p.1, K r (b p.1 - p.2) := by
          have h1 := ((hK_c.mono (by rw [uIcc_of_le hm0]; exact Icc_subset_Icc le_rfl hmp))).intervalIntegrable (μ := volume)
          have h2 := ((hK_c.mono (by rw [uIcc_of_le hmp]; exact Icc_subset_Icc hm0 le_rfl))).intervalIntegrable (μ := volume)
          have hs := integral_add_adjacent_intervals h1 h2
          have hnn : 0 ≤ ∫ r in m..p.1, K r (b p.1 - p.2) :=
            intervalIntegral.integral_nonneg hmp fun r _ => K_nonneg (le_of_lt hz)
          linarith
        have h1 := hK_le.trans (integral_K_le_one hp1 hz)
        nlinarith
      exact hle1.trans hle2
    have hpart2 : |∫ r in m..p.1, K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)| < ε / 2 := by
      by_cases hm_eq : m = p.1
      · rw [hm_eq, intervalIntegral.integral_same, abs_zero]; linarith
      · have hm_eq_d : m = δ / 2 := by
          rcases le_total p.1 (δ / 2) with h | h
          · exact absurd (min_eq_left h) hm_eq
          · exact min_eq_right h
        have hi_tail := hint_all.mono_set (by rw [uIcc_of_le hmp, uIcc_of_le (le_of_lt hp1)]; exact Icc_subset_Icc hm0 le_rfl)
        let Mtail : ℝ := (b p.1 - p.2) / (Real.sqrt (2 * Real.pi) * (δ / 2) ^ (3 / 2 : ℝ)) * (2 * B)
        have hle_tail : |∫ r in m..p.1, K r (b p.1 - p.2) * (ρ (p.1 - r) - ρ p.1)| ≤
            ∫ _r in m..p.1, Mtail := by
          refine (abs_integral_le_integral_abs hmp).trans ?_
          apply integral_mono_on hmp hi_tail.abs intervalIntegrable_const
          intro r hr
          have hrpos : 0 < r := by linarith [hr.1, hm_eq_d]
          rw [abs_mul, abs_of_nonneg (K_nonneg (le_of_lt hz))]
          have hK_ub : K r (b p.1 - p.2) ≤ (b p.1 - p.2) / (Real.sqrt (2 * Real.pi) * (δ / 2) ^ (3 / 2 : ℝ)) := by
            dsimp [K]
            rw [if_pos hrpos]
            have hexp : Real.exp (-(b p.1 - p.2) ^ 2 / (2 * r)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have : 0 ≤ (b p.1 - p.2) ^ 2 / (2 * r) := by positivity
                rw [neg_div]; linarith)
            have hpow : (δ / 2) ^ (3 / 2 : ℝ) ≤ r ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith) (by linarith [hr.1, hm_eq_d]) (by norm_num)
            have hdiv : (b p.1 - p.2) / (Real.sqrt (2 * Real.pi) * r ^ (3 / 2 : ℝ)) ≤
                (b p.1 - p.2) / (Real.sqrt (2 * Real.pi) * (δ / 2) ^ (3 / 2 : ℝ)) :=
              div_le_div_of_nonneg_left (le_of_lt hz) (by positivity)
                (mul_le_mul_of_nonneg_left hpow (by positivity))
            have hmul := mul_le_mul_of_nonneg_left hexp
              (show 0 ≤ (b p.1 - p.2) / (Real.sqrt (2 * Real.pi) * r ^ (3 / 2 : ℝ)) by positivity)
            linarith
          have hρ_ub : |ρ (p.1 - r) - ρ p.1| ≤ 2 * B := by
            have h1 : |ρ (p.1 - r)| ≤ B :=
              (show |ρ (p.1 - r)| ≤ Bρ by
                simpa [Real.norm_eq_abs] using hBρ (p.1 - r)
                  ⟨by linarith [hr.2], by linarith [hr.1, hm_eq_d, hpT]⟩).trans (le_max_left _ _)
            have h2 : |ρ p.1| ≤ B :=
              (show |ρ p.1| ≤ Bρ by
                simpa [Real.norm_eq_abs] using hBρ p.1 ⟨le_of_lt hp1, hpT⟩).trans (le_max_left _ _)
            exact (abs_sub _ _).trans (by linarith)
          exact mul_le_mul hK_ub hρ_ub (abs_nonneg _) (by positivity)
        have hint_c : ∫ _r in m..p.1, Mtail = (p.1 - m) * Mtail := by simp
        rw [hint_c] at hle_tail
        have hlen : p.1 - m ≤ T := by linarith [hpT, hm0]
        have hM_nn : 0 ≤ Mtail := by dsimp [Mtail]; positivity
        have h1 : (p.1 - m) * Mtail ≤ T * Mtail := mul_le_mul_of_nonneg_right hlen hM_nn
        have h2 : T * Mtail = (b p.1 - p.2) * (T * (2 * B) / (Real.sqrt (2 * Real.pi) * (δ / 2) ^ (3 / 2 : ℝ))) := by
          dsimp [Mtail]; ring
        have h3 : T * Mtail ≤ (b p.1 - p.2) * Ctail := by
          rw [h2]
          dsimp [Ctail]
          nlinarith
        have h4 : (b p.1 - p.2) * Ctail < ε / 2 := (lt_div_iff₀ hCtail).mp hzlt
        linarith
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith)
  -- Limit of `T3`: `→ ∫ s in 0..t₀, K (t₀ - s) (b s - b t₀) * ρ s` by Dominated Convergence!
  have hlim3 : Tendsto T3 (𝓝[S] (t₀, b t₀)) (𝓝 (∫ s in (0 : ℝ)..t₀, K (t₀ - s) (b s - b t₀) * ρ s)) := by
    have htarget : (∫ s in (0 : ℝ)..t₀, K (t₀ - s) (b s - b t₀) * ρ s) =
        ∫ r in Ioc (0 : ℝ) T, (Iic t₀).indicator (fun r => K r (b (t₀ - r) - b t₀) * ρ (t₀ - r)) r := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s => K (t₀ - s) (b s - b t₀) * ρ s) t₀ (a := 0) (b := t₀)
      have h1 : (∫ s in (0 : ℝ)..t₀, K (t₀ - s) (b s - b t₀) * ρ s) =
          ∫ r in (0 : ℝ)..t₀, K r (b (t₀ - r) - b t₀) * ρ (t₀ - r) := by
        simpa [sub_sub_cancel] using hcomp.symm
      rw [h1, integral_of_le (le_of_lt ht₀0), setIntegral_indicator measurableSet_Iic]
      have hset : Ioc (0 : ℝ) T ∩ Iic t₀ = Ioc (0 : ℝ) t₀ := by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans ht₀T⟩, h2⟩
      rw [hset]
    rw [htarget]
    have hEq3 : T3 =ᶠ[𝓝[S] (t₀, b t₀)] fun p =>
        ∫ r in Ioc (0 : ℝ) T, (Iic p.1).indicator
          (fun r => (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)) r := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      dsimp [T3]
      rw [integral_of_le (le_of_lt hp.1), setIntegral_indicator measurableSet_Iic]
      have hset : Ioc (0 : ℝ) T ∩ Iic p.1 = Ioc (0 : ℝ) p.1 := by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hp.2.1⟩, h2⟩
      rw [hset]
    rw [tendsto_congr' hEq3]
    let C3 : ℝ := 3 * (-b' T) * B
    have hb'pos : 0 < -b' T := by linarith [b'_neg hT1]
    have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun r => C3 * r ^ (-1 / 2 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hz : 0 < b p.1 - p.2 := sub_pos.mpr hp.2.2
      have hc : ContinuousOn (fun r => (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r))
          (Ioc 0 p.1) := by
        intro r hr
        have harg1 : p.1 - r < 1 := by linarith [hr.1, hp.2.1, hT1]
        have hz' : 0 < b (p.1 - r) - p.2 := by
          have := b_le_b_of_le (show p.1 - r ≤ p.1 by linarith [hr.1]) (lt_of_le_of_lt hp.2.1 hT1)
          linarith
        have hK1 : ContinuousAt (fun u => K u (b (p.1 - u) - p.2)) r := by
          have hb1 : ContinuousAt (fun u : ℝ => b (p.1 - u)) r :=
            ContinuousAt.comp (g := b) (f := fun u : ℝ => p.1 - u) (hasDerivAt_b harg1).continuousAt (by fun_prop)
          exact ContinuousAt.comp (g := fun q : ℝ × ℝ => K q.1 q.2)
            (f := fun u : ℝ => (u, b (p.1 - u) - p.2))
            (K_hasFDerivAt (q := (r, b (p.1 - r) - p.2)) hz').continuousAt
            (continuousAt_id.prodMk (hb1.sub continuousAt_const))
        have hK2 : ContinuousAt (fun u => K u (b p.1 - p.2)) r := (K_hasDerivAt_t hz).continuousAt
        have hρ1 : ContinuousWithinAt (fun u => ρ (p.1 - u)) (Ioc 0 p.1) r :=
          (hρ (p.1 - r) ⟨by linarith [hr.2], by linarith [hr.1, hp.2.1]⟩).comp
            (continuousAt_const.sub continuousAt_id).continuousWithinAt
            fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, hp.2.1]⟩
        exact (hK1.sub hK2).continuousWithinAt.mul hρ1
      have hmeas1 : AEStronglyMeasurable
          ((Ioc (0 : ℝ) p.1).indicator (fun r => (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)))
          (volume.restrict (Ioc 0 T)) :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
          (by
            have hsub : Ioc (0 : ℝ) p.1 ∩ Ioc (0 : ℝ) T = Ioc (0 : ℝ) p.1 := by
              ext r; simp only [mem_inter_iff, mem_Ioc]; constructor
              · rintro ⟨h1, _⟩; exact h1
              · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, ⟨h1, h2.trans hp.2.1⟩⟩
            rw [Measure.restrict_restrict measurableSet_Ioc, hsub]
            exact hc.aestronglyMeasurable measurableSet_Ioc)
      refine hmeas1.congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
      by_cases hle : r ≤ p.1 <;> simp [Set.indicator, mem_Ioc, mem_Iic, hr.1, hle]
    · filter_upwards [self_mem_nhdsWithin] with p hp
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
      by_cases hle : r ≤ p.1
      · simp only [Set.indicator, mem_Iic, hle, ↓reduceIte, Real.norm_eq_abs, abs_mul]
        have hz : 0 < b p.1 - p.2 := sub_pos.mpr hp.2.2
        have hΔ0 : 0 ≤ b (p.1 - r) - b p.1 := by
          have := b_le_b_of_le (show p.1 - r ≤ p.1 by linarith [hr.1]) (lt_of_le_of_lt hp.2.1 hT1)
          linarith
        have hΔ_le : b (p.1 - r) - b p.1 ≤ (-b' T) * r := by
          have := b_sub_b_le hT1 (by linarith : 0 ≤ p.1 - r) (by linarith [hr.1]) hp.2.1
          simpa [sub_sub_cancel] using this
        have hKdiff : |K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)| ≤ 3 * (-b' T) * r ^ (-1 / 2 : ℝ) := by
          have hsum : b (p.1 - r) - p.2 = (b p.1 - p.2) + (b (p.1 - r) - b p.1) := by ring
          rw [hsum]
          have h1 := K_sub_K_abs_le hr.1 hz hΔ0
          have h2 : 3 * (b (p.1 - r) - b p.1) * r ^ (-3 / 2 : ℝ) ≤ 3 * ((-b' T) * r) * r ^ (-3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by norm_num))
              (Real.rpow_nonneg (le_of_lt hr.1) _)
          have hrpow : r * r ^ (-3 / 2 : ℝ) = r ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_one_add' (le_of_lt hr.1) (by norm_num)]
            norm_num
          have h3 : 3 * ((-b' T) * r) * r ^ (-3 / 2 : ℝ) = 3 * (-b' T) * r ^ (-1 / 2 : ℝ) := by
            rw [show 3 * ((-b' T) * r) * r ^ (-3 / 2 : ℝ) = 3 * (-b' T) * (r * r ^ (-3 / 2 : ℝ)) by ring, hrpow]
          linarith
        have hρ_ub : |ρ (p.1 - r)| ≤ B :=
          (show |ρ (p.1 - r)| ≤ Bρ by
            simpa [Real.norm_eq_abs] using hBρ (p.1 - r) ⟨by linarith, by linarith [hr.1, hp.2.1]⟩).trans
              (le_max_left _ _)
        have hmul := mul_le_mul hKdiff hρ_ub (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hr.1) _))
        dsimp [C3]
        linarith
      · simp only [Set.indicator, mem_Iic, hle, ↓reduceIte, norm_zero]
        exact mul_nonneg hC3 (Real.rpow_nonneg (le_of_lt hr.1) _)
    · exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by norm_num)).const_mul C3
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hT0)).mp)
    · have hne : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) T)), r ≠ t₀ := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₀)] with r hr _
        exact hr
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with r hrne hr
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · simp only [Set.indicator, mem_Iic, le_of_lt hlt, ↓reduceIte]
        have hev_lt : ∀ᶠ p : ℝ × ℝ in 𝓝[S] (t₀, b t₀), r ≤ p.1 :=
          nhdsWithin_le_nhds ((continuous_fst.continuousAt.eventually (Ioi_mem_nhds hlt)).mono fun _ h => le_of_lt h)
        refine Tendsto.congr' (f₁ := fun p => (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)) ?_ ?_
        · filter_upwards [hev_lt] with p hp; simp [hp]
        · have hsub_lim : Tendsto (fun p : ℝ × ℝ => p.1 - r) (𝓝[S] (t₀, b t₀)) (𝓝[Icc 0 T] (t₀ - r)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(continuous_fst.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [hev_lt, self_mem_nhdsWithin] with p hle hp
            exact ⟨by linarith, by linarith [hr.1, hp.2.1]⟩
          have hρ_lim : Tendsto (fun p : ℝ × ℝ => ρ (p.1 - r)) (𝓝[S] (t₀, b t₀)) (𝓝 (ρ (t₀ - r))) :=
            (hρ (t₀ - r) ⟨by linarith, by linarith [hr.1, ht₀T]⟩).tendsto.comp hsub_lim
          have hK_c : Continuous (fun z : ℝ => K r z) := by
            dsimp [K]
            simp_rw [if_pos hr.1]
            fun_prop
          have harg1_lim : Tendsto (fun p : ℝ × ℝ => b (p.1 - r) - p.2) (𝓝[S] (t₀, b t₀))
              (𝓝 (b (t₀ - r) - b t₀)) := by
            have hb1 : ContinuousAt (fun p : ℝ × ℝ => b (p.1 - r)) (t₀, b t₀) :=
              ContinuousAt.comp (g := b) (f := fun p : ℝ × ℝ => p.1 - r)
                (hasDerivAt_b (by linarith [hr.1, ht₀T, hT1])).continuousAt (by fun_prop)
            exact (hb1.tendsto.sub continuous_snd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          have harg2_lim : Tendsto (fun p : ℝ × ℝ => b p.1 - p.2) (𝓝[S] (t₀, b t₀)) (𝓝 0) := by
            have hb2 : ContinuousAt (fun p : ℝ × ℝ => b p.1) (t₀, b t₀) :=
              ContinuousAt.comp (g := b) (f := fun p : ℝ × ℝ => p.1)
                (hasDerivAt_b (lt_of_le_of_lt ht₀T hT1)).continuousAt continuous_fst.continuousAt
            have h := hb2.tendsto.sub continuous_snd.continuousAt.tendsto
            rw [sub_self] at h
            exact h.mono_left nhdsWithin_le_nhds
          have hK0 : K r 0 = 0 := by simp [K]
          have hK1_lim := (hK_c.tendsto (b (t₀ - r) - b t₀)).comp harg1_lim
          have hK2_lim := (hK_c.tendsto 0).comp harg2_lim
          rw [hK0] at hK2_lim
          simpa using (hK1_lim.sub hK2_lim).mul hρ_lim
      · simp only [Set.indicator, mem_Iic, not_le.mpr hgt, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually (Iio_mem_nhds hgt))] with p hp
        simp [not_le.mpr hp]
  have hsum := (hlim1.add hlim2).add hlim3
  rw [add_zero] at hsum
  exact hsum.congr' (by filter_upwards [self_mem_nhdsWithin] with p hp; exact (hdecomp p hp).symm)

end MO307473

-- === MO307473/Solution.lean ===

namespace MO307473

open Set Filter Topology MeasureTheory intervalIntegral

/-- Corner limit `(t, x) → (0, 1)` of `D ρ` when `ρ 0 = 0`. -/
lemma tendsto_D_corner {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T)) (hρ0 : ρ 0 = 0) :
    Tendsto (fun p : ℝ × ℝ => D ρ p.1 p.2)
      (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ T ∧ p.2 < b p.1}] (0, 1)) (𝓝 0) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ T ∧ p.2 < b p.1}
  obtain ⟨Bρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ
  let B : ℝ := max Bρ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hb'pos : 0 < -b' T := by linarith [b'_neg hT1]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hρ_lim0 : Tendsto ρ (𝓝[Icc 0 T] 0) (𝓝 0) := by
    simpa [hρ0] using (hρ 0 ⟨le_rfl, le_of_lt hT0⟩).tendsto
  have hev_ρ := (Metric.tendsto_nhds.mp hρ_lim0) (ε / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ρ
  rcases hev_ρ with ⟨δ₁, hδ₁, hball₁⟩
  let C2 : ℝ := 6 * (-b' T) * B + 1
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  let δ : ℝ := min δ₁ ((ε / (2 * C2)) ^ 2)
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have hev_t : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1), p.1 < δ :=
    continuous_fst.continuousAt.eventually (Iio_mem_nhds hδ)
  filter_upwards [nhdsWithin_le_nhds hev_t, self_mem_nhdsWithin] with p hpt hp
  have hp1 : 0 < p.1 := hp.1
  have hpT : p.1 ≤ T := hp.2.1
  have hpb : p.2 < b p.1 := hp.2.2
  have hz : 0 < b p.1 - p.2 := sub_pos.mpr hpb
  rw [Real.dist_eq, sub_zero]
  have hsub : D ρ p.1 p.2 = ∫ r in (0 : ℝ)..p.1, K r (b (p.1 - r) - p.2) * ρ (p.1 - r) := by
    dsimp [D]
    have h := intervalIntegral.integral_comp_sub_left
      (fun s => K (p.1 - s) (b s - p.2) * ρ s) p.1 (a := 0) (b := p.1)
    simpa [sub_sub_cancel] using h.symm
  have hK_c : ContinuousOn (fun r => K r (b p.1 - p.2)) (Icc 0 p.1) := fun r _ =>
    (K_hasDerivAt_t hz).continuousAt.continuousWithinAt
  have hKb_c : ContinuousOn (fun r => K r (b (p.1 - r) - p.2)) (Icc 0 p.1) := by
    intro r hr
    have harg1 : p.1 - r < 1 := by linarith [hr.1, hpT, hT1]
    have hz' : 0 < b (p.1 - r) - p.2 := by
      have := b_le_b_of_le (show p.1 - r ≤ p.1 by linarith [hr.1]) (lt_of_le_of_lt hpT hT1)
      linarith
    have hcK := (K_hasFDerivAt (q := (r, b (p.1 - r) - p.2)) hz').continuousAt
    have hmap : ContinuousAt (fun u : ℝ => (u, b (p.1 - u) - p.2)) r := by
      have hb1 : ContinuousAt (fun u : ℝ => b (p.1 - u)) r :=
        ContinuousAt.comp (g := b) (f := fun u : ℝ => p.1 - u) (hasDerivAt_b harg1).continuousAt (by fun_prop)
      exact continuousAt_id.prodMk (hb1.sub continuousAt_const)
    exact (ContinuousAt.comp (g := fun q : ℝ × ℝ => K q.1 q.2)
      (f := fun u : ℝ => (u, b (p.1 - u) - p.2)) hcK hmap).continuousWithinAt
  have hρ_c : ContinuousOn (fun r => ρ (p.1 - r)) (Icc 0 p.1) :=
    hρ.comp (continuousOn_const.sub continuousOn_id : ContinuousOn (fun r => p.1 - r) (Icc 0 p.1))
      fun r hr => ⟨by linarith [hr.2], by linarith [hr.1, hpT]⟩
  have hi1 : IntervalIntegrable (fun r => K r (b p.1 - p.2) * ρ (p.1 - r)) volume 0 p.1 :=
    ((hK_c.mul hρ_c).mono (by rw [uIcc_of_le (le_of_lt hp1)])).intervalIntegrable
  have hi2 : IntervalIntegrable (fun r => (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)) volume 0 p.1 :=
    (((hKb_c.sub hK_c).mul hρ_c).mono (by rw [uIcc_of_le (le_of_lt hp1)])).intervalIntegrable
  have hsplit : D ρ p.1 p.2 = (∫ r in (0 : ℝ)..p.1, K r (b p.1 - p.2) * ρ (p.1 - r)) +
      ∫ r in (0 : ℝ)..p.1, (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r) := by
    rw [hsub, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  have hp1_lt_δ1 : p.1 < δ₁ := lt_of_lt_of_le hpt (min_le_left _ _)
  have hpart1 : |∫ r in (0 : ℝ)..p.1, K r (b p.1 - p.2) * ρ (p.1 - r)| ≤ ε / 2 := by
    have hK_int : IntervalIntegrable (fun r => (ε / 2) * K r (b p.1 - p.2)) volume 0 p.1 :=
      ((continuousOn_const.mul hK_c).mono (by rw [uIcc_of_le (le_of_lt hp1)])).intervalIntegrable
    have hle : |∫ r in (0 : ℝ)..p.1, K r (b p.1 - p.2) * ρ (p.1 - r)| ≤
        ∫ r in (0 : ℝ)..p.1, (ε / 2) * K r (b p.1 - p.2) := by
      refine (abs_integral_le_integral_abs (le_of_lt hp1)).trans ?_
      apply integral_mono_on (le_of_lt hp1) hi1.abs hK_int
      intro r hr
      rw [abs_mul, abs_of_nonneg (K_nonneg (le_of_lt hz))]
      have hdist : dist (p.1 - r) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hr.2])]
        linarith [hr.1]
      have hlt := hball₁ hdist ⟨by linarith [hr.2], by linarith [hr.1, hpT]⟩
      rw [Real.dist_eq, sub_zero] at hlt
      have := mul_le_mul_of_nonneg_left (le_of_lt hlt) (K_nonneg (τ := r) (le_of_lt hz))
      linarith
    rw [intervalIntegral.integral_const_mul] at hle
    have hK1 := integral_K_le_one hp1 hz
    nlinarith
  have hpart2 : |∫ r in (0 : ℝ)..p.1, (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)| < ε / 2 := by
    have hdom_int : IntervalIntegrable (fun r => (3 * (-b' T) * B) * r ^ (-1 / 2 : ℝ)) volume 0 p.1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have hle : |∫ r in (0 : ℝ)..p.1, (K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)) * ρ (p.1 - r)| ≤
        ∫ r in (0 : ℝ)..p.1, (3 * (-b' T) * B) * r ^ (-1 / 2 : ℝ) := by
      refine (abs_integral_le_integral_abs (le_of_lt hp1)).trans ?_
      rw [integral_of_le (le_of_lt hp1), integral_of_le (le_of_lt hp1)]
      apply setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hp1)).mp hi2.abs)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hp1)).mp hdom_int) measurableSet_Ioc
      intro r hr
      rw [abs_mul]
      have hΔ0 : 0 ≤ b (p.1 - r) - b p.1 := by
        have := b_le_b_of_le (show p.1 - r ≤ p.1 by linarith [hr.1]) (lt_of_le_of_lt hpT hT1)
        linarith
      have hΔ_le : b (p.1 - r) - b p.1 ≤ (-b' T) * r := by
        have := b_sub_b_le hT1 (by linarith [hr.2] : 0 ≤ p.1 - r) (by linarith [hr.1]) hpT
        simpa [sub_sub_cancel] using this
      have hKdiff : |K r (b (p.1 - r) - p.2) - K r (b p.1 - p.2)| ≤ 3 * (-b' T) * r ^ (-1 / 2 : ℝ) := by
        have hsum : b (p.1 - r) - p.2 = (b p.1 - p.2) + (b (p.1 - r) - b p.1) := by ring
        rw [hsum]
        have h1 := K_sub_K_abs_le hr.1 hz hΔ0
        have h2 : 3 * (b (p.1 - r) - b p.1) * r ^ (-3 / 2 : ℝ) ≤ 3 * ((-b' T) * r) * r ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by norm_num))
            (Real.rpow_nonneg (le_of_lt hr.1) _)
        have hrpow : r * r ^ (-3 / 2 : ℝ) = r ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' (le_of_lt hr.1) (by norm_num)]
          norm_num
        have h3 : 3 * ((-b' T) * r) * r ^ (-3 / 2 : ℝ) = 3 * (-b' T) * r ^ (-1 / 2 : ℝ) := by
          rw [show 3 * ((-b' T) * r) * r ^ (-3 / 2 : ℝ) = 3 * (-b' T) * (r * r ^ (-3 / 2 : ℝ)) by ring, hrpow]
        linarith
      have hρ_ub : |ρ (p.1 - r)| ≤ B :=
        (show |ρ (p.1 - r)| ≤ Bρ by
          simpa [Real.norm_eq_abs] using hBρ (p.1 - r) ⟨by linarith [hr.2], by linarith [hr.1, hpT]⟩).trans
            (le_max_left _ _)
      have hmul := mul_le_mul hKdiff hρ_ub (abs_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hr.1) _))
      linarith
    have heval : ∫ r in (0 : ℝ)..p.1, (3 * (-b' T) * B) * r ^ (-1 / 2 : ℝ) =
        6 * (-b' T) * B * Real.sqrt p.1 := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        Real.zero_rpow (by norm_num), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring
    rw [heval] at hle
    have hsq : Real.sqrt p.1 < ε / (2 * C2) := by
      have hp1_lt : p.1 < (ε / (2 * C2)) ^ 2 := lt_of_lt_of_le hpt (min_le_right _ _)
      have h1 := Real.sqrt_lt_sqrt (le_of_lt hp1) hp1_lt
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hC2_lt : C2 * Real.sqrt p.1 < ε / 2 := by
      have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * C2 by positivity)).mp hsq
      linarith
    have h6_le : 6 * (-b' T) * B * Real.sqrt p.1 ≤ C2 * Real.sqrt p.1 := by
      dsimp [C2]
      nlinarith [Real.sqrt_nonneg p.1]
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Initial limit `(t, x) → (0, x₀)` (`x₀ < 1`) of `D ρ` is `0`. -/
lemma tendsto_D_initial {T x₀ : ℝ} (hT0 : 0 < T) (hT1 : T < 1) (hx₀ : x₀ < 1)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T)) :
    Tendsto (fun p : ℝ × ℝ => D ρ p.1 p.2)
      (𝓝[{p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ T ∧ p.2 < b p.1}] (0, x₀)) (𝓝 0) := by
  have hb0 : ContinuousAt b 0 := (hasDerivAt_b (by norm_num)).continuousAt
  have hev_b : ∀ᶠ τ in 𝓝 (0 : ℝ), x₀ < b τ := hb0.eventually (Ioi_mem_nhds (by simpa [b_zero] using hx₀))
  rw [Metric.eventually_nhds_iff] at hev_b
  rcases hev_b with ⟨r, hr, hball_b⟩
  let T₁ : ℝ := min T (r / 2)
  have hT₁0 : 0 < T₁ := lt_min hT0 (by linarith)
  have hT₁T : T₁ ≤ T := min_le_left _ _
  have hT₁1 : T₁ < 1 := lt_of_le_of_lt hT₁T hT1
  have hx₀T₁ : x₀ < b T₁ := by
    apply hball_b
    rw [Real.dist_eq, sub_zero, abs_of_pos hT₁0]
    have : T₁ ≤ r / 2 := min_le_right _ _
    linarith
  let δ : ℝ := (b T₁ - x₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let R : ℝ := max 1 (1 - (x₀ - 1))
  have hR : 0 ≤ R := by positivity
  obtain ⟨C, hC, hbd⟩ := psi_bound 1 (-3 / 2 : ℝ) hδ hR zero_lt_one
  obtain ⟨Bρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ
  let B : ℝ := max Bρ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := C * B + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let U : Set (ℝ × ℝ) := {p | p.1 < min T₁ (ε / M) ∧ x₀ - 1 < p.2 ∧ p.2 < b T₁ - δ}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hmem0 : (0, x₀) ∈ U := ⟨lt_min hT₁0 (by positivity), by linarith, by dsimp [δ]; linarith⟩
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hmem0), self_mem_nhdsWithin] with p hpU hpS
  have hp0 : 0 ≤ p.1 := hpS.1
  have hpT₁ : p.1 ≤ T₁ := le_of_lt (lt_of_lt_of_le hpU.1 (min_le_left _ _))
  have hpε : p.1 < ε / M := lt_of_lt_of_le hpU.1 (min_le_right _ _)
  rw [Real.dist_eq, sub_zero]
  have hρT₁ : ContinuousOn ρ (Icc 0 T₁) := hρ.mono (Icc_subset_Icc le_rfl hT₁T)
  have hint := psiInt_integrable 1 (-3 / 2 : ℝ) (le_of_lt hT₁0) hT₁1 hρT₁ (q := p) (by linarith [hpU.2.2])
  have hint_p : IntervalIntegrable (fun s => K (p.1 - s) (b s - p.2) * ρ s) volume 0 p.1 := by
    have h1 := (hint.mono_set (by rw [uIcc_of_le hp0, uIcc_of_le (le_of_lt hT₁0)]; exact Icc_subset_Icc le_rfl hpT₁)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    refine h1.congr fun s _ => ?_
    rw [K_eq_psi]; ring
  have hle : |D ρ p.1 p.2| ≤ ∫ _s in (0 : ℝ)..p.1, (C * B) := by
    dsimp [D]
    refine (abs_integral_le_integral_abs hp0).trans ?_
    apply integral_mono_on hp0 hint_p.abs intervalIntegrable_const
    intro s hs
    rw [abs_mul, K_eq_psi, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.pi_gt_three])
    have hτ : p.1 - s ≤ 1 := by linarith [hs.1, hpT₁, hT₁1]
    have hz_ge : δ ≤ b s - p.2 := by linarith [b_le_b_of_le (hs.2.trans hpT₁) hT₁1, hpU.2.2]
    have hz_le : b s - p.2 ≤ R := by
      have hb1 : b s ≤ 1 := by simpa [b_zero] using b_le_b_of_le hs.1 (lt_of_le_of_lt (hs.2.trans hpT₁) hT₁1)
      have hR2 : 1 - (x₀ - 1) ≤ R := le_max_right _ _
      linarith [hpU.2.1]
    have hpsi : |psi 1 (-3 / 2 : ℝ) (p.1 - s) (b s - p.2)| ≤ C := hbd _ _ hτ hz_ge hz_le
    have hρs : |ρ s| ≤ B :=
      (show |ρ s| ≤ Bρ by
        simpa [Real.norm_eq_abs] using hBρ s ⟨hs.1, (hs.2.trans hpT₁).trans hT₁T⟩).trans (le_max_left _ _)
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * |psi 1 (-3 / 2 : ℝ) (p.1 - s) (b s - p.2)| ≤ C := by
      have := mul_le_mul hpi hpsi (abs_nonneg _) zero_le_one
      linarith
    exact mul_le_mul h1 hρs (abs_nonneg _) hC
  have hval : ∫ _s in (0 : ℝ)..p.1, (C * B) = p.1 * (C * B) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hval] at hle
  have h1 : p.1 * (C * B) ≤ p.1 * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hp0
  have h2 : p.1 * M < ε := (lt_div_iff₀ hM).mp hpε
  linarith

/-- Integration-by-parts formula for `∂_x D(μ)(t, x)` (`0 < t < 1`, `x < b t`). -/
lemma D_deriv_x_ibp {μ μ' : ℝ → ℝ} (hμ0 : μ 0 = 0)
    (hμ_c : ContinuousOn μ (Ico 0 1)) (hμ'_c : ContinuousOn μ' (Ico 0 1))
    (hμ_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt μ (μ' s) s)
    {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : x < b t) :
    deriv (D μ t) x = 2 * (∫ s in (0 : ℝ)..t, G (t - s) (b s - x) * μ' s) -
      2 * D (fun s => b' s * μ s) t x := by
  have hdx := (D_hasDerivAt_x hμ_c ht0 ht1 hx).deriv
  have hμt : ContinuousOn μ (Icc 0 t) := hμ_c.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht1⟩
  have hμ't : ContinuousOn μ' (Icc 0 t) := hμ'_c.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht1⟩
  have hb'μt : ContinuousOn (fun s => b' s * μ s) (Icc 0 t) :=
    (continuousOn_b'.mono fun s hs => lt_of_le_of_lt hs.2 ht1).mul hμt
  have hF_cont : ContinuousOn (fun s => -2 * G (t - s) (b s - x) * μ s) (Icc 0 t) := by
    have hG_c : ContinuousOn (fun s => G (t - s) (b s - x)) (Icc 0 t) := by
      intro s hs
      have hz : 0 < b s - x := by linarith [b_le_b_of_le hs.2 ht1]
      have hG := (G_hasFDerivAt (q := (t - s, b s - x)) hz).continuousAt
      have hmap : ContinuousAt (fun u : ℝ => (t - u, b u - x)) s :=
        (continuousAt_const.sub continuousAt_id).prodMk
          ((hasDerivAt_b (lt_of_le_of_lt hs.2 ht1)).continuousAt.sub continuousAt_const)
      exact (ContinuousAt.comp (g := fun q : ℝ × ℝ => G q.1 q.2)
        (f := fun u : ℝ => (t - u, b u - x)) hG hmap).continuousWithinAt
    exact (continuousOn_const.mul hG_c).mul hμt
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun u => -2 * G (t - u) (b u - x) * μ u)
        (-K_z (t - s) (b s - x) * μ s + 2 * (K (t - s) (b s - x) * (b' s * μ s)) -
          2 * (G (t - s) (b s - x) * μ' s)) s := by
    intro s hs
    have hs1 : s < 1 := lt_trans hs.2 ht1
    have hz : 0 < b s - x := by linarith [b_le_b_of_le (le_of_lt hs.2) ht1]
    have hmap : HasDerivAt (fun u : ℝ => (t - u, b u - x)) (-1, b' s) s :=
      ((hasDerivAt_id' s).const_sub t).prodMk ((hasDerivAt_b hs1).sub_const x)
    have hG := (G_hasFDerivAt (q := (t - s, b s - x)) hz).comp_hasDerivAt s hmap
    have hmul := (hG.const_mul (-2 : ℝ)).mul (hμ_d s ⟨hs.1, hs1⟩)
    refine hmul.congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Function.comp_apply]
    rw [G_heat_eq]
    ring
  have hKz_int : IntervalIntegrable (fun s => -K_z (t - s) (b s - x) * μ s) volume 0 t := by
    have h1 := psiInt_integrable 0 (-3 / 2 : ℝ) (le_of_lt ht0) ht1 hμt (q := (t, x)) hx
    have h2 := psiInt_integrable 2 (-5 / 2 : ℝ) (le_of_lt ht0) ht1 hμt (q := (t, x)) hx
    have hEq : (fun s => -K_z (t - s) (b s - x) * μ s) =
        fun s => (Real.sqrt (2 * Real.pi))⁻¹ *
          (-(psi 0 (-3 / 2 : ℝ) (t - s) (b s - x) * μ s) +
            psi 2 (-5 / 2 : ℝ) (t - s) (b s - x) * μ s) := by
      funext s; dsimp [K_z, psi_z]; norm_num; ring
    rw [hEq]
    have h1n : IntervalIntegrable (fun s => -(psi 0 (-3 / 2 : ℝ) (t - s) (b s - x) * μ s)) volume 0 t := h1.neg
    exact (h1n.add h2).const_mul _
  have hK_int : IntervalIntegrable (fun s => K (t - s) (b s - x) * (b' s * μ s)) volume 0 t := by
    have h1 := psiInt_integrable 1 (-3 / 2 : ℝ) (le_of_lt ht0) ht1 hb'μt (q := (t, x)) hx
    have hEq : (fun s => K (t - s) (b s - x) * (b' s * μ s)) =
        fun s => (Real.sqrt (2 * Real.pi))⁻¹ * (psi 1 (-3 / 2 : ℝ) (t - s) (b s - x) * (b' s * μ s)) := by
      funext s; rw [K_eq_psi]; ring
    rw [hEq]
    exact h1.const_mul _
  have hG_int : IntervalIntegrable (fun s => G (t - s) (b s - x) * μ' s) volume 0 t := by
    have h1 := psiInt_integrable 0 (-1 / 2 : ℝ) (le_of_lt ht0) ht1 hμ't (q := (t, x)) hx
    have hEq : (fun s => G (t - s) (b s - x) * μ' s) =
        fun s => (Real.sqrt (2 * Real.pi))⁻¹ * (psi 0 (-1 / 2 : ℝ) (t - s) (b s - x) * μ' s) := by
      funext s; rw [G_eq_psi]; ring
    rw [hEq]
    exact h1.const_mul _
  have hftc := integral_eq_sub_of_hasDerivAt_of_le (le_of_lt ht0) hF_cont hF_deriv
    ((hKz_int.add (hK_int.const_mul 2)).sub (hG_int.const_mul 2))
  have hFt : -2 * G (t - t) (b t - x) * μ t = 0 := by simp [G]
  have hF0 : -2 * G (t - 0) (b 0 - x) * μ 0 = 0 := by simp [hμ0]
  rw [hFt, hF0, sub_zero, intervalIntegral.integral_sub (hKz_int.add (hK_int.const_mul 2)) (hG_int.const_mul 2),
    intervalIntegral.integral_add hKz_int (hK_int.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  dsimp [D]
  linarith

/-- Left limit of `deriv (D μ t)` at the boundary `x → b(t)⁻` exists for every `t ∈ (0, 1)`. -/
lemma D_tendsto_deriv_x_boundary {μ μ' : ℝ → ℝ} (hμ0 : μ 0 = 0)
    (hμ_c : ContinuousOn μ (Ico 0 1)) (hμ'_c : ContinuousOn μ' (Ico 0 1))
    (hμ_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt μ (μ' s) s)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ L : ℝ, Tendsto (deriv (D μ t)) (𝓝[<] (b t)) (𝓝 L) := by
  have hμt : ContinuousOn μ (Icc 0 t) := hμ_c.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht1⟩
  have hμ't : ContinuousOn μ' (Icc 0 t) := hμ'_c.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht1⟩
  have hb'μt : ContinuousOn (fun s => b' s * μ s) (Icc 0 t) :=
    (continuousOn_b'.mono fun s hs => lt_of_le_of_lt hs.2 ht1).mul hμt
  -- Limit of the first IBP term by Dominated Convergence.
  have hlim1 : Tendsto (fun x => ∫ s in (0 : ℝ)..t, G (t - s) (b s - x) * μ' s)
      (𝓝[<] (b t)) (𝓝 (∫ s in (0 : ℝ)..t, G (t - s) (b s - b t) * μ' s)) := by
    simp_rw [integral_of_le (le_of_lt ht0)]
    obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ't
    let B : ℝ := max B' 0
    have hB0 : 0 ≤ B := le_max_right _ _
    let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * B
    have hdom_int : IntegrableOn (fun s => C * (t - s) ^ (-1 / 2 : ℝ)) (Ioc 0 t) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht0)]
      have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-1 / 2 : ℝ)) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-1 / 2 : ℝ)) volume 0 t := by
        have h := h1.comp_sub_left t
        simpa using h.symm
      exact h2.const_mul C
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s => C * (t - s) ^ (-1 / 2 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mem_Iio] at hx
      have h1 := psiInt_continuousOn_integrand 0 (-1 / 2 : ℝ) (le_of_lt ht0) ht1 hμ't (q := (t, x)) hx
      have hEq : (fun s => G (t - s) (b s - x) * μ' s) =
          fun s => (Real.sqrt (2 * Real.pi))⁻¹ * (psi 0 (-1 / 2 : ℝ) (t - s) (b s - x) * μ' s) := by
        funext s; rw [G_eq_psi]; ring
      rw [hEq]
      exact (continuousOn_const.mul (h1.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with x _
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hst : s = t
      · simp [hst, G]
      · have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
        have hG_le : |G (t - s) (b s - x)| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (t - s) ^ (-1 / 2 : ℝ) := by
          rw [abs_of_nonneg (G_nonneg _ _), G_eq_psi]
          dsimp [psi]
          rw [if_pos hτ, pow_zero, one_mul]
          have hexp : Real.exp (-(b s - x) ^ 2 / (2 * (t - s))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (b s - x) ^ 2 / (2 * (t - s)) := by positivity
              rw [neg_div]; linarith)
          have h1 : (t - s) ^ (-1 / 2 : ℝ) * Real.exp (-(b s - x) ^ 2 / (2 * (t - s))) ≤ (t - s) ^ (-1 / 2 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (le_of_lt hτ) (-1 / 2 : ℝ))
            linarith
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hμ'_le : |μ' s| ≤ B :=
          (show |μ' s| ≤ B' by
            simpa [Real.norm_eq_abs] using hB' s ⟨le_of_lt hs.1, hs.2⟩).trans (le_max_left _ _)
        have hmul := mul_le_mul hG_le hμ'_le (abs_nonneg _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hτ) _))
        dsimp [C]
        linarith
    · exact hdom_int
    · have hne : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)), s ≠ t := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs _
        exact hs
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with s hsne hs
      have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hsne)
      have hGc : Continuous (fun x => G (t - s) (b s - x) * μ' s) := by
        dsimp [G]
        simp_rw [if_pos hτ]
        fun_prop
      exact (hGc.tendsto (b t)).mono_left nhdsWithin_le_nhds
  -- Limit of the second IBP term by the general Jump Theorem `tendsto_D_boundary`.
  have hlim2 : Tendsto (fun x => D (fun s => b' s * μ s) t x) (𝓝[<] (b t))
      (𝓝 (b' t * μ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * (b' s * μ s))) := by
    have hj := tendsto_D_boundary ht0 ht1 ht0 le_rfl hb'μt
    have hmap : Tendsto (fun x : ℝ => (t, x)) (𝓝[<] (b t))
        (𝓝[{p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t ∧ p.2 < b p.1}] (t, b t)) := by
      rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
      refine ⟨(tendsto_const_nhds.prodMk tendsto_id).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨ht0, le_rfl, hx⟩
    exact hj.comp hmap
  refine ⟨2 * (∫ s in (0 : ℝ)..t, G (t - s) (b s - b t) * μ' s) -
      2 * (b' t * μ t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * (b' s * μ s)), ?_⟩
  have hcomb := (hlim1.const_mul 2).sub (hlim2.const_mul 2)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (D_deriv_x_ibp hμ0 hμ_c hμ'_c hμ_d ht0 ht1 hx).symm

/-- Uniform decay of `D ρ t x` as `x → -∞` on `[0, T]` (`0 < T < 1`). -/
lemma D_tendsto_zero_atBot {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 T)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ≤ -R, |D ρ t x| < ε := by
  obtain ⟨Bρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ
  let B : ℝ := max Bρ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  intro ε hε
  let R : ℝ := max 1 (8 * B / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨R, fun t ht x hx => ?_⟩
  have hρt : ContinuousOn ρ (Icc 0 t) := hρ.mono (Icc_subset_Icc le_rfl ht.2)
  have hxt : x < b t := by
    have := b_pos (lt_of_le_of_lt ht.2 hT1)
    linarith
  have hint : IntervalIntegrable (fun s => K (t - s) (b s - x) * ρ s) volume 0 t := by
    have h1 := psiInt_integrable 1 (-3 / 2 : ℝ) ht.1 (lt_of_le_of_lt ht.2 hT1) hρt (q := (t, x)) hxt
    have hEq : (fun s => K (t - s) (b s - x) * ρ s) =
        fun s => (Real.sqrt (2 * Real.pi))⁻¹ * (psi 1 (-3 / 2 : ℝ) (t - s) (b s - x) * ρ s) := by
      funext s; rw [K_eq_psi]; ring
    rw [hEq]
    exact h1.const_mul _
  have hle : |D ρ t x| ≤ ∫ _s in (0 : ℝ)..t, (8 * B / R ^ 3) := by
    dsimp [D]
    refine (abs_integral_le_integral_abs ht.1).trans ?_
    apply integral_mono_on ht.1 hint.abs intervalIntegrable_const
    intro s hs
    rw [abs_mul]
    have hz_ge : R ≤ b s - x := by
      have := b_pos (lt_of_le_of_lt (hs.2.trans ht.2) hT1)
      linarith
    have hz_pos : 0 < b s - x := lt_of_lt_of_le hRpos hz_ge
    have hK_ub : |K (t - s) (b s - x)| ≤ 8 / R ^ 3 := by
      rw [abs_of_nonneg (K_nonneg (le_of_lt hz_pos))]
      by_cases hst : s = t
      · simp [hst, K]; positivity
      · have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
        have hτ1 : t - s ≤ 1 := by linarith [hs.1, ht.2, hT1]
        dsimp [K]
        rw [if_pos hτ]
        let u : ℝ := (b s - x) ^ 2 / (2 * (t - s))
        have hu : 0 < u := by dsimp [u]; positivity
        have hexp_low : u ^ 2 / 2 ≤ Real.exp u := by
          have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
          norm_num at hsum
          linarith
        have hexp_ub : Real.exp (-(b s - x) ^ 2 / (2 * (t - s))) ≤ 8 * (t - s) ^ 2 / (b s - x) ^ 4 := by
          rw [show -(b s - x) ^ 2 / (2 * (t - s)) = -u by dsimp [u]; ring, Real.exp_neg]
          have hinv := inv_anti₀ (show 0 < u ^ 2 / 2 by positivity) hexp_low
          have heq : (u ^ 2 / 2)⁻¹ = 8 * (t - s) ^ 2 / (b s - x) ^ 4 := by
            dsimp [u]
            field_simp [ne_of_gt hτ, ne_of_gt hz_pos]
            ring
          rwa [heq] at hinv
        have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
          rw [Real.le_sqrt zero_le_one (by positivity)]
          linarith [Real.pi_gt_three]
        have hfac_ub : (b s - x) / (Real.sqrt (2 * Real.pi) * (t - s) ^ (3 / 2 : ℝ)) ≤
            (b s - x) / (t - s) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hz_pos) (Real.rpow_pos_of_pos hτ _)
            (by nlinarith [Real.rpow_pos_of_pos hτ (3 / 2 : ℝ)])
        have hprod := mul_le_mul hfac_ub hexp_ub (le_of_lt (Real.exp_pos _)) (by positivity)
        have hsimp : (b s - x) / (t - s) ^ (3 / 2 : ℝ) * (8 * (t - s) ^ 2 / (b s - x) ^ 4) =
            8 * (t - s) ^ (1 / 2 : ℝ) / (b s - x) ^ 3 := by
          have hpow : (t - s) ^ 2 = (t - s) ^ (3 / 2 : ℝ) * (t - s) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hτ, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
          rw [hpow]
          have hne1 : (t - s) ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hτ _)
          field_simp [hne1, ne_of_gt hz_pos]
        rw [hsimp] at hprod
        have hτhalf : (t - s) ^ (1 / 2 : ℝ) ≤ 1 := by
          simpa using Real.rpow_le_rpow (le_of_lt hτ) hτ1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h8z : 8 * (t - s) ^ (1 / 2 : ℝ) / (b s - x) ^ 3 ≤ 8 / R ^ 3 := by
          have h1 : 8 * (t - s) ^ (1 / 2 : ℝ) / (b s - x) ^ 3 ≤ 8 / (b s - x) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h2 : 8 / (b s - x) ^ 3 ≤ 8 / R ^ 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hRpos) hz_ge 3)
          exact h1.trans h2
        exact hprod.trans h8z
    have hρs : |ρ s| ≤ B :=
      (show |ρ s| ≤ Bρ by
        simpa [Real.norm_eq_abs] using hBρ s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_max_left _ _)
    have hmul := mul_le_mul hK_ub hρs (abs_nonneg _) (by positivity)
    rw [div_mul_eq_mul_div] at hmul
    exact hmul
  have heval : ∫ _s in (0 : ℝ)..t, (8 * B / R ^ 3) = t * (8 * B / R ^ 3) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [heval] at hle
  have h1 : t * (8 * B / R ^ 3) ≤ 8 * B / R ^ 3 := by
    have : t ≤ 1 := le_of_lt (lt_of_le_of_lt ht.2 hT1)
    nlinarith [show (0 : ℝ) ≤ 8 * B / R ^ 3 by positivity]
  have hR2' : R ≤ R ^ 2 := by nlinarith
  have hR3 : R ≤ R ^ 3 := by nlinarith
  have h2 : 8 * B / R ^ 3 ≤ 8 * B / R :=
    div_le_div_of_nonneg_left (by positivity) hRpos hR3
  have hR2 : 8 * B / ε + 1 ≤ R := le_max_right _ _
  have h3 : 8 * B / R < ε := by
    rw [div_lt_iff₀ hRpos]
    have := (div_le_iff₀ hε).mp (show 8 * B / ε ≤ R - 1 by linarith)
    nlinarith
  linarith

/-- Chosen global C¹ Volterra density `μ_sol` and its derivative `μ'_sol` on `[0, 1)`. -/
noncomputable def μ_sol : ℝ → ℝ := Classical.choose exists_volterra_C1_global

noncomputable def μ'_sol : ℝ → ℝ := Classical.choose (Classical.choose_spec exists_volterra_C1_global)

lemma μ_sol_spec :
    μ_sol 0 = 0 ∧
    ContinuousOn μ_sol (Ico 0 1) ∧
    ContinuousOn μ'_sol (Ico 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt μ_sol (μ'_sol t) t) ∧
    (∀ T ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, μ_sol t = ∫ s in (0 : ℝ)..t, μ'_sol s) ∧
    (∀ t ∈ Ico (0 : ℝ) 1,
      μ_sol t + ∫ s in (0 : ℝ)..t, K (t - s) (b s - b t) * μ_sol s = u0 t (b t)) :=
  Classical.choose_spec (Classical.choose_spec exists_volterra_C1_global)

/-- Constructed moving-boundary heat solution `u_sol(t, x) = u0(t, x) - D(μ_sol)(t, x)` for `x < b(t)`. -/
noncomputable def u_sol (t x : ℝ) : ℝ :=
  if x < b t then u0 t x - D μ_sol t x else 0

lemma u_sol_eq_sub {t x : ℝ} (hx : x < b t) : u_sol t x = u0 t x - D μ_sol t x := by
  dsimp [u_sol]
  rw [if_pos hx]

lemma u_sol_boundary {t : ℝ} : u_sol t (b t) = 0 := by
  dsimp [u_sol]
  rw [if_neg (lt_irrefl _)]

lemma u0_deriv_x_contDiff {t : ℝ} (ht : -1 < t) : ContDiff ℝ 1 (deriv (u0 t)) := by
  have hEq : deriv (u0 t) = fun x : ℝ =>
      (t + 1) ^ (-11 / 2 : ℝ) * Real.exp (-x ^ 2 / (2 * (t + 1))) *
        (-x * P_poly (t + 1) x +
          (t + 1) * (4 * x ^ 3 - 6 * (t + 1) * x ^ 2 +
            2 * (t + 1) * (7 * (t + 1) - 6) * x + 6 * (t + 1) ^ 2 * (1 - (t + 1)))) :=
    funext fun x => (u0_hasDerivAt_x ht).deriv
  rw [hEq]
  unfold P_poly
  fun_prop

lemma u_sol_initial {x : ℝ} (hx : x ≤ 1) : u_sol 0 x = f0 x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [← b_zero, u_sol_boundary, f0, b_zero, u0_zero_one]
  · rw [u_sol_eq_sub (by simpa [b_zero] using hlt)]
    simp [D, f0]

lemma u_sol_contDiffOn :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u_sol p.1 p.2) (OMA.S_mo_307473.interior (1 / 4)) := by
  have hopen : IsOpen (OMA.S_mo_307473.interior (1 / 4)) := by
    have hEq : OMA.S_mo_307473.interior (1 / 4) =
        {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} ∩ {p : ℝ × ℝ | p.2 < b p.1} := by
      ext p; simp [OMA.S_mo_307473.interior, b_eq_boundary]; tauto
    rw [hEq]
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    have hcont : ContinuousOn (fun p : ℝ × ℝ => b p.1 - p.2) {p | 0 < p.1 ∧ p.1 < 1} :=
      (continuousOn_b.comp continuous_fst.continuousOn fun p hp => hp.2).sub continuous_snd.continuousOn
    have hpre : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} ∩ {p : ℝ × ℝ | p.2 < b p.1} =
        {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} ∩ (fun p : ℝ × ℝ => b p.1 - p.2) ⁻¹' Ioi 0 := by
      ext p; simp [sub_pos]
    rw [hpre]
    exact hcont.isOpen_inter_preimage h1 isOpen_Ioi
  have hsub : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u0 p.1 p.2 - D μ_sol p.1 p.2)
      (OMA.S_mo_307473.interior (1 / 4)) :=
    (u0_contDiff.mono fun p hp => show -1 < p.1 by linarith [hp.1]).sub (D_contDiffOn_interior μ_sol_spec.2.1)
  refine hsub.congr fun p hp => ?_
  exact u_sol_eq_sub hp.2.2

lemma u_sol_heat {p : ℝ × ℝ} (hp : p ∈ OMA.S_mo_307473.interior (1 / 4)) :
    deriv (fun t => u_sol t p.2) p.1 = (1 / 2 : ℝ) * deriv (deriv (u_sol p.1)) p.2 := by
  rcases hp with ⟨hp0, hp1, hpx⟩
  have hb_c : ContinuousAt b p.1 := (hasDerivAt_b hp1).continuousAt
  have hev_t : (fun t => u_sol t p.2) =ᶠ[𝓝 p.1] fun t => u0 t p.2 - D μ_sol t p.2 := by
    filter_upwards [hb_c.eventually (Ioi_mem_nhds hpx)] with t ht
    exact u_sol_eq_sub ht
  have hev_x : u_sol p.1 =ᶠ[𝓝 p.2] fun y => u0 p.1 y - D μ_sol p.1 y := by
    filter_upwards [Iio_mem_nhds hpx] with y hy
    exact u_sol_eq_sub hy
  have hdt : deriv (fun t => u_sol t p.2) p.1 =
      deriv (fun t => u0 t p.2) p.1 - deriv (fun t => D μ_sol t p.2) p.1 := by
    rw [hev_t.deriv_eq]
    have h1 := (u0_hasDerivAt_t (t := p.1) (x := p.2) (by linarith)).differentiableAt
    have h2 := (D_hasDerivAt_t μ_sol_spec.2.1 hp0 hp1 hpx).differentiableAt
    exact deriv_sub h1 h2
  have hdx_ev : deriv (u_sol p.1) =ᶠ[𝓝 p.2] fun y => deriv (u0 p.1) y - deriv (D μ_sol p.1) y := by
    filter_upwards [Iio_mem_nhds hpx] with y hy
    have hev_y : u_sol p.1 =ᶠ[𝓝 y] fun z => u0 p.1 z - D μ_sol p.1 z := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact u_sol_eq_sub hz
    rw [hev_y.deriv_eq]
    have h1 := (u0_hasDerivAt_x (t := p.1) (x := y) (by linarith)).differentiableAt
    have h2 := (D_hasDerivAt_x μ_sol_spec.2.1 hp0 hp1 hy).differentiableAt
    exact deriv_sub h1 h2
  have hdxx : deriv (deriv (u_sol p.1)) p.2 =
      deriv (deriv (u0 p.1)) p.2 - deriv (deriv (D μ_sol p.1)) p.2 := by
    rw [hdx_ev.deriv_eq]
    have h1 : DifferentiableAt ℝ (deriv (u0 p.1)) p.2 :=
      (u0_deriv_x_contDiff (by linarith)).differentiable one_ne_zero p.2
    have h2 := (D_hasDerivAt_xx μ_sol_spec.2.1 hp0 hp1 hpx).differentiableAt
    exact deriv_sub h1 h2
  rw [hdt, hdxx, u0_heat (by linarith), D_heat μ_sol_spec.2.1 hp0 hp1 hpx]
  ring

lemma u_sol_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => u_sol p.1 p.2) (OMA.S_mo_307473.parabolicDomain (1 / 4)) := by
  intro p₀ hp₀
  rcases hp₀ with ⟨ht0, ht1, hx_le⟩
  have hbx₀ : p₀.2 ≤ b p₀.1 := hx_le
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · -- Case `p₀.1 = 0`.
    rcases eq_or_lt_of_le hbx₀ with hx_eq | hx_lt
    · -- Corner `(0, 1)`.
      have hp₀_eq : p₀ = (0, 1) := Prod.ext ht_zero.symm (by rw [hx_eq, ← ht_zero, b_zero])
      have hu01 : u_sol 0 1 = 0 := by rw [← b_zero, u_sol_boundary]
      rw [ContinuousWithinAt, hp₀_eq, hu01, Metric.tendsto_nhds]
      intro ε hε
      have hT0 : (0 : ℝ) < 1 / 2 := by norm_num
      have hT1 : (1 / 2 : ℝ) < 1 := by norm_num
      have hμ_c : ContinuousOn μ_sol (Icc 0 (1 / 2)) :=
        μ_sol_spec.2.1.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩
      have hu0_c : Tendsto (fun p : ℝ × ℝ => u0 p.1 p.2) (𝓝 (0, 1)) (𝓝 0) := by
        have h := (u0_contDiff (0, 1) (show (-1 : ℝ) < (0, 1).1 by norm_num)).contDiffAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds (show (-1 : ℝ) < (0, 1).1 by norm_num))
        simpa [u0_zero_one] using h.continuousAt.tendsto
      have hev_u0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1), |u0 p.1 p.2| < ε / 2 := by
        filter_upwards [(Metric.tendsto_nhds.mp hu0_c) (ε / 2) (by linarith)] with p hp
        simpa [Real.dist_eq] using hp
      have hev_D := (Metric.tendsto_nhds.mp (tendsto_D_corner hT0 hT1 hμ_c μ_sol_spec.1)) (ε / 2) (by linarith)
      rw [eventually_nhdsWithin_iff] at hev_D
      have hev_half : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 1), p.1 < 1 / 2 :=
        continuous_fst.continuousAt.eventually (Iio_mem_nhds (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (hev_u0.and (hev_D.and hev_half)), self_mem_nhdsWithin]
        with p ⟨hu0_lt, hD_imp, hhalf⟩ hp_dom
      rw [Real.dist_eq, sub_zero]
      by_cases hlt : p.2 < b p.1
      · rw [u_sol_eq_sub hlt]
        by_cases hp1 : 0 < p.1
        · have hD_lt : |D μ_sol p.1 p.2| < ε / 2 := by
            have := hD_imp ⟨hp1, le_of_lt hhalf, hlt⟩
            simpa [Real.dist_eq] using this
          exact (abs_sub _ _).trans_lt (by linarith)
        · have hp1_eq : p.1 = 0 := le_antisymm (not_lt.mp hp1) hp_dom.1
          simp only [hp1_eq, D, intervalIntegral.integral_same, sub_zero]
          rw [← hp1_eq]
          linarith
      · have heq : p.2 = b p.1 := le_antisymm hp_dom.2.2 (not_lt.mp hlt)
        rw [heq, u_sol_boundary, abs_zero]
        exact hε
    · -- Initial line `(0, x₀)` with `x₀ < 1`.
      have hx₀ : p₀.2 < 1 := by simpa [← ht_zero, b_zero] using hx_lt
      have hp₀_eq : p₀ = (0, p₀.2) := Prod.ext ht_zero.symm rfl
      rw [ContinuousWithinAt, hp₀_eq, u_sol_eq_sub (by simpa [b_zero] using hx₀)]
      simp only [D, intervalIntegral.integral_same, sub_zero]
      have hT0 : (0 : ℝ) < 1 / 2 := by norm_num
      have hT1 : (1 / 2 : ℝ) < 1 := by norm_num
      have hμ_c : ContinuousOn μ_sol (Icc 0 (1 / 2)) :=
        μ_sol_spec.2.1.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩
      have hu0_lim : Tendsto (fun p : ℝ × ℝ => u0 p.1 p.2)
          (𝓝[OMA.S_mo_307473.parabolicDomain (1 / 4)] (0, p₀.2)) (𝓝 (u0 0 p₀.2)) :=
        ((u0_contDiff (0, p₀.2) (show (-1 : ℝ) < (0, p₀.2).1 by norm_num)).contDiffAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (-1 : ℝ) < (0, p₀.2).1 by norm_num))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hD_lim : Tendsto (fun p : ℝ × ℝ => D μ_sol p.1 p.2)
          (𝓝[OMA.S_mo_307473.parabolicDomain (1 / 4)] (0, p₀.2)) (𝓝 0) := by
        have h1 := tendsto_D_initial hT0 hT1 hx₀ hμ_c
        refine h1.mono_left ?_
        rw [nhdsWithin_le_iff]
        have hb0 : ContinuousAt (fun p : ℝ × ℝ => b p.1 - p.2) (0, p₀.2) :=
          (ContinuousAt.comp (g := b) (f := fun p : ℝ × ℝ => p.1)
            (hasDerivAt_b (by norm_num)).continuousAt continuous_fst.continuousAt).sub continuous_snd.continuousAt
        have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, p₀.2), 0 < b p.1 - p.2 :=
          hb0.eventually (Ioi_mem_nhds (show (0 : ℝ) < b 0 - p₀.2 by rw [b_zero]; linarith))
        have hev2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, p₀.2), p.1 < 1 / 2 :=
          continuous_fst.continuousAt.eventually (Iio_mem_nhds (by norm_num))
        filter_upwards [nhdsWithin_le_nhds (hev1.and hev2), self_mem_nhdsWithin] with p ⟨hsub, hhalf⟩ hp_dom
        exact ⟨hp_dom.1, le_of_lt hhalf, sub_pos.mp hsub⟩
      have hsub_lim : Tendsto (fun p : ℝ × ℝ => u0 p.1 p.2 - D μ_sol p.1 p.2)
          (𝓝[OMA.S_mo_307473.parabolicDomain (1 / 4)] (0, p₀.2)) (𝓝 (u0 0 p₀.2)) := by
        simpa using hu0_lim.sub hD_lim
      refine hsub_lim.congr' ?_
      have hb0 : ContinuousAt (fun p : ℝ × ℝ => b p.1 - p.2) (0, p₀.2) :=
        (ContinuousAt.comp (g := b) (f := fun p : ℝ × ℝ => p.1)
          (hasDerivAt_b (by norm_num)).continuousAt continuous_fst.continuousAt).sub continuous_snd.continuousAt
      filter_upwards [nhdsWithin_le_nhds (hb0.eventually (Ioi_mem_nhds (show (0 : ℝ) < b 0 - p₀.2 by rw [b_zero]; linarith)))]
        with p hp
      exact (u_sol_eq_sub (sub_pos.mp hp)).symm
  · -- Case `0 < p₀.1 < 1`.
    rcases eq_or_lt_of_le hbx₀ with hx_eq | hx_lt
    · -- Lateral boundary `(t₀, b t₀)` with `0 < t₀ < 1`.
      have hp₀_eq : p₀ = (p₀.1, b p₀.1) := Prod.ext rfl hx_eq
      rw [ContinuousWithinAt, hp₀_eq, u_sol_boundary, Metric.tendsto_nhds]
      intro ε hε
      let T : ℝ := (p₀.1 + 1) / 2
      have hT0 : 0 < T := by dsimp [T]; linarith
      have hT1 : T < 1 := by dsimp [T]; linarith
      have ht₀T : p₀.1 < T := by dsimp [T]; linarith
      have hμ_c : ContinuousOn μ_sol (Icc 0 T) :=
        μ_sol_spec.2.1.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT1⟩
      have hvol : μ_sol p₀.1 + ∫ s in (0 : ℝ)..p₀.1, K (p₀.1 - s) (b s - b p₀.1) * μ_sol s = u0 p₀.1 (b p₀.1) :=
        μ_sol_spec.2.2.2.2.2 p₀.1 ⟨le_of_lt ht_pos, ht1⟩
      have hu0_lim : Tendsto (fun p : ℝ × ℝ => u0 p.1 p.2) (𝓝 (p₀.1, b p₀.1)) (𝓝 (u0 p₀.1 (b p₀.1))) :=
        ((u0_contDiff (p₀.1, b p₀.1) (show (-1 : ℝ) < (p₀.1, b p₀.1).1 by dsimp; linarith)).contDiffAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (-1 : ℝ) < (p₀.1, b p₀.1).1 by dsimp; linarith))).continuousAt.tendsto
      have hev_u0 := (Metric.tendsto_nhds.mp hu0_lim) (ε / 2) (by linarith)
      have hD_lim := tendsto_D_boundary hT0 hT1 ht_pos (le_of_lt ht₀T) hμ_c
      rw [hvol] at hD_lim
      have hev_D := (Metric.tendsto_nhds.mp hD_lim) (ε / 2) (by linarith)
      rw [eventually_nhdsWithin_iff] at hev_D
      have hev_t : ∀ᶠ p : ℝ × ℝ in 𝓝 (p₀.1, b p₀.1), 0 < p.1 ∧ p.1 < T :=
        ((continuous_fst.continuousAt (x := (p₀.1, b p₀.1))).eventually (Ioi_mem_nhds ht_pos)).and
          ((continuous_fst.continuousAt (x := (p₀.1, b p₀.1))).eventually (Iio_mem_nhds ht₀T))
      filter_upwards [nhdsWithin_le_nhds (hev_u0.and (hev_D.and hev_t)), self_mem_nhdsWithin]
        with p ⟨hu0_lt, hD_imp, hpt⟩ hp_dom
      rw [Real.dist_eq, sub_zero]
      by_cases hlt : p.2 < b p.1
      · rw [u_sol_eq_sub hlt]
        have hD_lt := hD_imp ⟨hpt.1, le_of_lt hpt.2, hlt⟩
        rw [Real.dist_eq] at hu0_lt hD_lt
        have h1 : |u0 p.1 p.2 - D μ_sol p.1 p.2| ≤
            |u0 p.1 p.2 - u0 p₀.1 (b p₀.1)| + |D μ_sol p.1 p.2 - u0 p₀.1 (b p₀.1)| := by
          have : u0 p.1 p.2 - D μ_sol p.1 p.2 =
              (u0 p.1 p.2 - u0 p₀.1 (b p₀.1)) - (D μ_sol p.1 p.2 - u0 p₀.1 (b p₀.1)) := by ring
          rw [this]
          exact abs_sub _ _
        linarith
      · have heq : p.2 = b p.1 := le_antisymm hp_dom.2.2 (not_lt.mp hlt)
        rw [heq, u_sol_boundary, abs_zero]
        exact hε
    · -- Interior point `p₀ ∈ interior (1/4)`.
      have hopen : IsOpen (OMA.S_mo_307473.interior (1 / 4)) := by
        have hEq : OMA.S_mo_307473.interior (1 / 4) =
            {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} ∩ {p : ℝ × ℝ | p.2 < b p.1} := by
          ext p; simp [OMA.S_mo_307473.interior, b_eq_boundary]; tauto
        rw [hEq]
        have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        have hcont : ContinuousOn (fun p : ℝ × ℝ => b p.1 - p.2) {p | 0 < p.1 ∧ p.1 < 1} :=
          (continuousOn_b.comp continuous_fst.continuousOn fun p hp => hp.2).sub continuous_snd.continuousOn
        have hpre : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} ∩ {p : ℝ × ℝ | p.2 < b p.1} =
            {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1} ∩ (fun p : ℝ × ℝ => b p.1 - p.2) ⁻¹' Ioi 0 := by
          ext p; simp [sub_pos]
        rw [hpre]
        exact hcont.isOpen_inter_preimage h1 isOpen_Ioi
      exact ((u_sol_contDiffOn p₀ ⟨ht_pos, ht1, hx_lt⟩).contDiffAt
        (hopen.mem_nhds ⟨ht_pos, ht1, hx_lt⟩)).continuousAt.continuousWithinAt

lemma u_sol_differentiableWithinAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    DifferentiableWithinAt ℝ (u_sol t) (Iic (b t)) (b t) := by
  obtain ⟨L_D, hLD⟩ := D_tendsto_deriv_x_boundary μ_sol_spec.1 μ_sol_spec.2.1 μ_sol_spec.2.2.1
    μ_sol_spec.2.2.2.1 ht0 ht1
  have hLu0 : Tendsto (deriv (u0 t)) (𝓝[<] (b t)) (𝓝 (deriv (u0 t) (b t))) :=
    ((u0_deriv_x_contDiff (by linarith)).continuous.tendsto (b t)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (deriv (u_sol t)) (𝓝[<] (b t)) (𝓝 (deriv (u0 t) (b t) - L_D)) := by
    refine (hLu0.sub hLD).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hev : u_sol t =ᶠ[𝓝 x] fun y => u0 t y - D μ_sol t y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact u_sol_eq_sub hy
    rw [hev.deriv_eq]
    have h1 := (u0_hasDerivAt_x (t := t) (x := x) (by linarith)).differentiableAt
    have h2 := (D_hasDerivAt_x μ_sol_spec.2.1 ht0 ht1 hx).differentiableAt
    exact (deriv_sub h1 h2).symm
  have hcont : ContinuousOn (u_sol t) (Icc (b t - 1) (b t)) := by
    have hcomp := u_sol_continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id : ContinuousOn (fun x => (t, x)) (Icc (b t - 1) (b t)))
      fun x hx => ⟨le_of_lt ht0, ht1, hx.2⟩
    exact hcomp
  have hdiff : ∀ x ∈ Ioo (b t - 1) (b t), DifferentiableAt ℝ (u_sol t) x := by
    intro x hx
    have hev : u_sol t =ᶠ[𝓝 x] fun y => u0 t y - D μ_sol t y := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      exact u_sol_eq_sub hy
    have h1 := (u0_hasDerivAt_x (t := t) (x := x) (by linarith)).differentiableAt
    have h2 := (D_hasDerivAt_x μ_sol_spec.2.1 ht0 ht1 hx.2).differentiableAt
    exact (h1.sub h2).congr_of_eventuallyEq hev
  exact (hasDerivWithinAt_of_tendsto_deriv_nhdsLT (by linarith) hcont hdiff hlim).differentiableWithinAt

lemma u_sol_tendsto_zero_atBot {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ≤ -R, |u_sol t x| < ε := by
  intro ε hε
  obtain ⟨R1, hR1⟩ := u0_tendsto_zero_atBot T (le_of_lt hT0) (le_of_lt hT1) (ε / 2) (by linarith)
  have hμT : ContinuousOn μ_sol (Icc 0 T) :=
    μ_sol_spec.2.1.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT1⟩
  obtain ⟨R2, hR2⟩ := D_tendsto_zero_atBot hT0 hT1 hμT (ε / 2) (by linarith)
  refine ⟨max 1 (max R1 R2), fun t ht x hx => ?_⟩
  have hlt : x < b t := by
    have : (1 : ℝ) ≤ max 1 (max R1 R2) := le_max_left _ _
    have := b_pos (lt_of_le_of_lt ht.2 hT1)
    linarith
  rw [u_sol_eq_sub hlt]
  have h1 := hR1 t ht x (by linarith [le_max_left R1 R2, le_max_right (1 : ℝ) (max R1 R2)])
  have h2 := hR2 t ht x (by linarith [le_max_right R1 R2, le_max_right (1 : ℝ) (max R1 R2)])
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Global bounds `0 ≤ u_sol t x ≤ 16` on `parabolicDomain (1/4)` via `parabolic_max_principle`. -/
lemma u_sol_bounds {p : ℝ × ℝ} (hp : p ∈ OMA.S_mo_307473.parabolicDomain (1 / 4)) :
    0 ≤ u_sol p.1 p.2 ∧ u_sol p.1 p.2 ≤ 16 := by
  rcases hp with ⟨hp0, hp1, hpx⟩
  let T : ℝ := (p.1 + 1) / 2
  have hT0 : 0 < T := by dsimp [T]; linarith
  have hT1 : T < 1 := by dsimp [T]; linarith
  have hpT : p.1 ≤ T := by dsimp [T]; linarith
  have hlow : ∀ ε > 0, -ε ≤ u_sol p.1 p.2 := by
    intro ε hε
    obtain ⟨R0, hR0⟩ := u_sol_tendsto_zero_atBot hT0 hT1 ε hε
    let R : ℝ := max (max R0 1) (-p.2 + 1)
    have hRx : -R ≤ p.2 := by dsimp [R]; linarith [le_max_right (max R0 1) (-p.2 + 1)]
    have hR0' : R0 ≤ R := (le_max_left R0 1).trans (le_max_left _ _)
    have hR1 : 1 ≤ R := (le_max_right R0 1).trans (le_max_left _ _)
    have hmp := parabolic_max_principle hT0 (a := fun _ => -R) (b := b) continuousOn_const
      (continuousOn_b.mono fun t ht => lt_of_le_of_lt ht.2 hT1)
      (fun t ht => by linarith [b_pos (lt_of_le_of_lt ht.2 hT1)])
      (w := fun t x => -u_sol t x - ε)
      (by
        have hsub : {q : ℝ × ℝ | q.1 ∈ Icc 0 T ∧ q.2 ∈ Icc (-R) (b q.1)} ⊆
            OMA.S_mo_307473.parabolicDomain (1 / 4) :=
          fun q hq => ⟨hq.1.1, lt_of_le_of_lt hq.1.2 hT1, hq.2.2⟩
        exact ((u_sol_continuousOn.mono hsub).neg).sub continuousOn_const)
      (fun t ht x hx => by
        have hev : (fun τ => u_sol τ x) =ᶠ[𝓝 t] fun τ => u0 τ x - D μ_sol τ x := by
          filter_upwards [(hasDerivAt_b (lt_of_le_of_lt ht.2 hT1)).continuousAt.eventually (Ioi_mem_nhds hx.2)]
            with τ hτ
          exact u_sol_eq_sub hτ
        have hd : DifferentiableAt ℝ (fun τ => u_sol τ x) t :=
          (((u0_hasDerivAt_t (t := t) (x := x) (by linarith [ht.1])).differentiableAt).sub
            ((D_hasDerivAt_t μ_sol_spec.2.1 ht.1 (lt_of_le_of_lt ht.2 hT1) hx.2).differentiableAt)).congr_of_eventuallyEq hev
        exact hd.neg.sub (differentiableAt_const ε))
      (fun t ht x hx => by
        have ht1' : t < 1 := lt_of_le_of_lt ht.2 hT1
        have hev : u_sol t =ᶠ[𝓝 x] fun y => u0 t y - D μ_sol t y := by
          filter_upwards [Iio_mem_nhds hx.2] with y hy; exact u_sol_eq_sub hy
        have hd1 : DifferentiableAt ℝ (u_sol t) x :=
          (((u0_hasDerivAt_x (t := t) (x := x) (by linarith [ht.1])).differentiableAt).sub
            ((D_hasDerivAt_x μ_sol_spec.2.1 ht.1 ht1' hx.2).differentiableAt)).congr_of_eventuallyEq hev
        have hderiv_eq : deriv (fun y => -u_sol t y - ε) =ᶠ[𝓝 x] fun y => -(deriv (u0 t) y - deriv (D μ_sol t) y) := by
          filter_upwards [Iio_mem_nhds hx.2] with y hy
          have hev_y : (fun z => -u_sol t z - ε) =ᶠ[𝓝 y] fun z => -(u0 t z - D μ_sol t z) - ε := by
            filter_upwards [Iio_mem_nhds hy] with z hz; rw [u_sol_eq_sub hz]
          rw [hev_y.deriv_eq, deriv_sub_const, deriv.fun_neg]
          congr 1
          exact deriv_sub (u0_hasDerivAt_x (t := t) (x := y) (by linarith [ht.1])).differentiableAt
            (D_hasDerivAt_x μ_sol_spec.2.1 ht.1 ht1' hy).differentiableAt
        have hd_u0_xx : DifferentiableAt ℝ (deriv (u0 t)) x :=
          (u0_deriv_x_contDiff (by linarith [ht.1])).differentiable one_ne_zero x
        have hd2 : DifferentiableAt ℝ (deriv (fun y => -u_sol t y - ε)) x :=
          (hd_u0_xx.sub (D_hasDerivAt_xx μ_sol_spec.2.1 ht.1 ht1' hx.2).differentiableAt).neg.congr_of_eventuallyEq
            hderiv_eq
        exact ⟨hd1.neg.sub (differentiableAt_const ε), hd2⟩)
      (fun t ht x hx => by
        have ht1' : t < 1 := lt_of_le_of_lt ht.2 hT1
        have hdt : deriv (fun τ => -u_sol τ x - ε) t = -deriv (fun τ => u_sol τ x) t := by
          rw [deriv_sub_const, deriv.fun_neg]
        have hdx_ev : deriv (fun y => -u_sol t y - ε) =ᶠ[𝓝 x] fun y => -deriv (u_sol t) y := by
          filter_upwards [Iio_mem_nhds hx.2] with y _
          rw [deriv_sub_const, deriv.fun_neg]
        have hdxx : deriv (deriv (fun y => -u_sol t y - ε)) x = -deriv (deriv (u_sol t)) x := by
          rw [hdx_ev.deriv_eq, deriv.fun_neg]
        have hh := u_sol_heat (p := (t, x)) ⟨ht.1, ht1', hx.2⟩
        dsimp at hh
        rw [hdt, hdxx, hh]
        linarith)
      (fun x hx => by
        rw [u_sol_initial (by simpa [b_zero] using hx.2)]
        linarith [f0_nonneg x])
      (fun t ht => by
        have hlt := hR0 t ht (-R) (by linarith)
        linarith [(abs_lt.mp hlt).1])
      (fun t _ => by rw [u_sol_boundary]; linarith)
    have hval := hmp p.1 ⟨hp0, hpT⟩ p.2 ⟨hRx, hpx⟩
    linarith
  have hhigh : ∀ ε > 0, u_sol p.1 p.2 ≤ 16 + ε := by
    intro ε hε
    obtain ⟨R0, hR0⟩ := u_sol_tendsto_zero_atBot hT0 hT1 ε hε
    let R : ℝ := max (max R0 1) (-p.2 + 1)
    have hRx : -R ≤ p.2 := by dsimp [R]; linarith [le_max_right (max R0 1) (-p.2 + 1)]
    have hR0' : R0 ≤ R := (le_max_left R0 1).trans (le_max_left _ _)
    have hR1 : 1 ≤ R := (le_max_right R0 1).trans (le_max_left _ _)
    have hmp := parabolic_max_principle hT0 (a := fun _ => -R) (b := b) continuousOn_const
      (continuousOn_b.mono fun t ht => lt_of_le_of_lt ht.2 hT1)
      (fun t ht => by linarith [b_pos (lt_of_le_of_lt ht.2 hT1)])
      (w := fun t x => u_sol t x - 16 - ε)
      (by
        have hsub : {q : ℝ × ℝ | q.1 ∈ Icc 0 T ∧ q.2 ∈ Icc (-R) (b q.1)} ⊆
            OMA.S_mo_307473.parabolicDomain (1 / 4) :=
          fun q hq => ⟨hq.1.1, lt_of_le_of_lt hq.1.2 hT1, hq.2.2⟩
        exact ((u_sol_continuousOn.mono hsub).sub continuousOn_const).sub continuousOn_const)
      (fun t ht x hx => by
        have hev : (fun τ => u_sol τ x) =ᶠ[𝓝 t] fun τ => u0 τ x - D μ_sol τ x := by
          filter_upwards [(hasDerivAt_b (lt_of_le_of_lt ht.2 hT1)).continuousAt.eventually (Ioi_mem_nhds hx.2)]
            with τ hτ
          exact u_sol_eq_sub hτ
        have hd : DifferentiableAt ℝ (fun τ => u_sol τ x) t :=
          (((u0_hasDerivAt_t (t := t) (x := x) (by linarith [ht.1])).differentiableAt).sub
            ((D_hasDerivAt_t μ_sol_spec.2.1 ht.1 (lt_of_le_of_lt ht.2 hT1) hx.2).differentiableAt)).congr_of_eventuallyEq hev
        exact (hd.sub (differentiableAt_const 16)).sub (differentiableAt_const ε))
      (fun t ht x hx => by
        have ht1' : t < 1 := lt_of_le_of_lt ht.2 hT1
        have hev : u_sol t =ᶠ[𝓝 x] fun y => u0 t y - D μ_sol t y := by
          filter_upwards [Iio_mem_nhds hx.2] with y hy; exact u_sol_eq_sub hy
        have hd1 : DifferentiableAt ℝ (u_sol t) x :=
          (((u0_hasDerivAt_x (t := t) (x := x) (by linarith [ht.1])).differentiableAt).sub
            ((D_hasDerivAt_x μ_sol_spec.2.1 ht.1 ht1' hx.2).differentiableAt)).congr_of_eventuallyEq hev
        have hderiv_eq : deriv (fun y => u_sol t y - 16 - ε) =ᶠ[𝓝 x] fun y => deriv (u0 t) y - deriv (D μ_sol t) y := by
          filter_upwards [Iio_mem_nhds hx.2] with y hy
          have hev_y : (fun z => u_sol t z - 16 - ε) =ᶠ[𝓝 y] fun z => (u0 t z - D μ_sol t z) - 16 - ε := by
            filter_upwards [Iio_mem_nhds hy] with z hz; rw [u_sol_eq_sub hz]
          rw [hev_y.deriv_eq, deriv_sub_const, deriv_sub_const]
          exact deriv_sub (u0_hasDerivAt_x (t := t) (x := y) (by linarith [ht.1])).differentiableAt
            (D_hasDerivAt_x μ_sol_spec.2.1 ht.1 ht1' hy).differentiableAt
        have hd_u0_xx : DifferentiableAt ℝ (deriv (u0 t)) x :=
          (u0_deriv_x_contDiff (by linarith [ht.1])).differentiable one_ne_zero x
        have hd2 : DifferentiableAt ℝ (deriv (fun y => u_sol t y - 16 - ε)) x :=
          (hd_u0_xx.sub (D_hasDerivAt_xx μ_sol_spec.2.1 ht.1 ht1' hx.2).differentiableAt).congr_of_eventuallyEq
            hderiv_eq
        exact ⟨(hd1.sub (differentiableAt_const 16)).sub (differentiableAt_const ε), hd2⟩)
      (fun t ht x hx => by
        have ht1' : t < 1 := lt_of_le_of_lt ht.2 hT1
        have hdt : deriv (fun τ => u_sol τ x - 16 - ε) t = deriv (fun τ => u_sol τ x) t := by
          rw [deriv_sub_const, deriv_sub_const]
        have hdx_ev : deriv (fun y => u_sol t y - 16 - ε) =ᶠ[𝓝 x] fun y => deriv (u_sol t) y := by
          filter_upwards [Iio_mem_nhds hx.2] with y _
          rw [deriv_sub_const, deriv_sub_const]
        have hdxx : deriv (deriv (fun y => u_sol t y - 16 - ε)) x = deriv (deriv (u_sol t)) x := by
          rw [hdx_ev.deriv_eq]
        have hh := u_sol_heat (p := (t, x)) ⟨ht.1, ht1', hx.2⟩
        dsimp at hh
        rw [hdt, hdxx, hh]
        linarith)
      (fun x hx => by
        rw [u_sol_initial (by simpa [b_zero] using hx.2)]
        linarith [f0_le_sixteen x])
      (fun t ht => by
        have hlt := hR0 t ht (-R) (by linarith)
        linarith [(abs_lt.mp hlt).2])
      (fun t _ => by rw [u_sol_boundary]; linarith)
    have hval := hmp p.1 ⟨hp0, hpT⟩ p.2 ⟨hRx, hpx⟩
    linarith
  constructor
  · by_contra hneg
    push Not at hneg
    have := hlow (-u_sol p.1 p.2 / 2) (by linarith)
    linarith
  · by_contra hgt
    push Not at hgt
    have := hhigh ((u_sol p.1 p.2 - 16) / 2) (by linarith)
    linarith

lemma isHeatSolution_u_sol : OMA.S_mo_307473.IsHeatSolution (1 / 4) f0 u_sol := by
  refine ⟨u_sol_continuousOn, u_sol_contDiffOn, ?_, fun x hx => u_sol_initial hx,
    fun t _ => u_sol_boundary, fun t ht => u_sol_differentiableWithinAt ht.1 ht.2,
    fun p hp => u_sol_heat hp⟩
  refine ⟨16, by norm_num, fun p hp => ?_⟩
  rcases u_sol_bounds hp with ⟨h1, h2⟩
  rw [abs_of_nonneg h1]
  exact h2

end MO307473

-- === MO307473/Blowup.lean ===

namespace MO307473

open Set Filter Topology

/-- Reusable comparison lemma against `u_sol` on `{ (t, x) | t₁ ≤ t ≤ T, a t ≤ x ≤ c t }` with `c t ≤ b t`. -/
lemma parabolic_compare_u_sol {t₁ T : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ < T) (hT1 : T < 1)
    {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc t₁ T)) (hc : ContinuousOn c (Icc t₁ T))
    (hac : ∀ t ∈ Icc t₁ T, a t < c t) (hcb : ∀ t ∈ Icc t₁ T, c t ≤ b t)
    {v : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2)
      {p | p.1 ∈ Icc t₁ T ∧ p.2 ∈ Icc (a p.1) (c p.1)})
    (hdiff_t : ∀ t ∈ Ioc t₁ T, ∀ x ∈ Ioo (a t) (c t),
      DifferentiableAt ℝ (fun τ => v τ x) t)
    (hdiff_x : ∀ t ∈ Ioc t₁ T, ∀ x ∈ Ioo (a t) (c t),
      DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (deriv (v t)) x)
    (hpde : ∀ t ∈ Ioc t₁ T, ∀ x ∈ Ioo (a t) (c t),
      deriv (fun τ => v τ x) t - (1 / 2 : ℝ) * deriv (deriv (v t)) x ≤ 0)
    (hbot : ∀ x ∈ Icc (a t₁) (c t₁), v t₁ x ≤ u_sol t₁ x)
    (hleft : ∀ t ∈ Icc t₁ T, v t (a t) ≤ u_sol t (a t))
    (hright : ∀ t ∈ Icc t₁ T, v t (c t) ≤ u_sol t (c t)) :
    ∀ t ∈ Icc t₁ T, ∀ x ∈ Icc (a t) (c t), v t x ≤ u_sol t x := by
  have hmp := parabolic_max_principle ht₁T ha hc hac (w := fun t x => v t x - u_sol t x)
    (by
      have hsub : {p : ℝ × ℝ | p.1 ∈ Icc t₁ T ∧ p.2 ∈ Icc (a p.1) (c p.1)} ⊆
          OMA.S_mo_307473.parabolicDomain (1 / 4) := fun p hp =>
        ⟨ht₁0.trans hp.1.1, lt_of_le_of_lt hp.1.2 hT1, hp.2.2.trans (hcb p.1 hp.1)⟩
      exact hcont.sub (u_sol_continuousOn.mono hsub))
    (fun t ht x hx => by
      have ht0 : 0 < t := lt_of_le_of_lt ht₁0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hT1
      have hxb : x < b t := lt_of_lt_of_le hx.2 (hcb t ⟨le_of_lt ht.1, ht.2⟩)
      have hev : (fun τ => u_sol τ x) =ᶠ[𝓝 t] fun τ => u0 τ x - D μ_sol τ x := by
        filter_upwards [(hasDerivAt_b ht1).continuousAt.eventually (Ioi_mem_nhds hxb)] with τ hτ
        exact u_sol_eq_sub hτ
      have hu : DifferentiableAt ℝ (fun τ => u_sol τ x) t :=
        (((u0_hasDerivAt_t (t := t) (x := x) (by linarith)).differentiableAt).sub
          ((D_hasDerivAt_t μ_sol_spec.2.1 ht0 ht1 hxb).differentiableAt)).congr_of_eventuallyEq hev
      exact (hdiff_t t ht x hx).sub hu)
    (fun t ht x hx => by
      have ht0 : 0 < t := lt_of_le_of_lt ht₁0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hT1
      have hxb : x < b t := lt_of_lt_of_le hx.2 (hcb t ⟨le_of_lt ht.1, ht.2⟩)
      have hev : u_sol t =ᶠ[𝓝 x] fun y => u0 t y - D μ_sol t y := by
        filter_upwards [Iio_mem_nhds hxb] with y hy; exact u_sol_eq_sub hy
      have hu1 : DifferentiableAt ℝ (u_sol t) x :=
        (((u0_hasDerivAt_x (t := t) (x := x) (by linarith)).differentiableAt).sub
          ((D_hasDerivAt_x μ_sol_spec.2.1 ht0 ht1 hxb).differentiableAt)).congr_of_eventuallyEq hev
      have hdx_ev : deriv (fun y => v t y - u_sol t y) =ᶠ[𝓝 x]
          fun y => deriv (v t) y - (deriv (u0 t) y - deriv (D μ_sol t) y) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hyb : y < b t := lt_of_lt_of_le hy.2 (hcb t ⟨le_of_lt ht.1, ht.2⟩)
        have hev_y : u_sol t =ᶠ[𝓝 y] fun z => u0 t z - D μ_sol t z := by
          filter_upwards [Iio_mem_nhds hyb] with z hz; exact u_sol_eq_sub hz
        have huy : DifferentiableAt ℝ (u_sol t) y :=
          (((u0_hasDerivAt_x (t := t) (x := y) (by linarith)).differentiableAt).sub
            ((D_hasDerivAt_x μ_sol_spec.2.1 ht0 ht1 hyb).differentiableAt)).congr_of_eventuallyEq hev_y
        rw [deriv_fun_sub (hdiff_x t ht y hy).1 huy, hev_y.deriv_eq,
          deriv_fun_sub (u0_hasDerivAt_x (t := t) (x := y) (by linarith)).differentiableAt
            (D_hasDerivAt_x μ_sol_spec.2.1 ht0 ht1 hyb).differentiableAt]
      have hu2 : DifferentiableAt ℝ (fun y => deriv (u0 t) y - deriv (D μ_sol t) y) x :=
        ((u0_deriv_x_contDiff (by linarith)).differentiable one_ne_zero x).sub
          (D_hasDerivAt_xx μ_sol_spec.2.1 ht0 ht1 hxb).differentiableAt
      exact ⟨(hdiff_x t ht x hx).1.sub hu1, ((hdiff_x t ht x hx).2.sub hu2).congr_of_eventuallyEq hdx_ev⟩)
    (fun t ht x hx => by
      have ht0 : 0 < t := lt_of_le_of_lt ht₁0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hT1
      have hxb : x < b t := lt_of_lt_of_le hx.2 (hcb t ⟨le_of_lt ht.1, ht.2⟩)
      have hev_t : (fun τ => u_sol τ x) =ᶠ[𝓝 t] fun τ => u0 τ x - D μ_sol τ x := by
        filter_upwards [(hasDerivAt_b ht1).continuousAt.eventually (Ioi_mem_nhds hxb)] with τ hτ
        exact u_sol_eq_sub hτ
      have hu_t : DifferentiableAt ℝ (fun τ => u_sol τ x) t :=
        (((u0_hasDerivAt_t (t := t) (x := x) (by linarith)).differentiableAt).sub
          ((D_hasDerivAt_t μ_sol_spec.2.1 ht0 ht1 hxb).differentiableAt)).congr_of_eventuallyEq hev_t
      have hdt : deriv (fun τ => v τ x - u_sol τ x) t =
          deriv (fun τ => v τ x) t - deriv (fun τ => u_sol τ x) t :=
        deriv_sub (hdiff_t t ht x hx) hu_t
      have hdx_ev : deriv (fun y => v t y - u_sol t y) =ᶠ[𝓝 x]
          fun y => deriv (v t) y - deriv (u_sol t) y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have hyb : y < b t := lt_of_lt_of_le hy.2 (hcb t ⟨le_of_lt ht.1, ht.2⟩)
        have hev_y : u_sol t =ᶠ[𝓝 y] fun z => u0 t z - D μ_sol t z := by
          filter_upwards [Iio_mem_nhds hyb] with z hz; exact u_sol_eq_sub hz
        have huy : DifferentiableAt ℝ (u_sol t) y :=
          (((u0_hasDerivAt_x (t := t) (x := y) (by linarith)).differentiableAt).sub
            ((D_hasDerivAt_x μ_sol_spec.2.1 ht0 ht1 hyb).differentiableAt)).congr_of_eventuallyEq hev_y
        exact deriv_sub (hdiff_x t ht y hy).1 huy
      have hdx_u_ev : deriv (u_sol t) =ᶠ[𝓝 x] fun y => deriv (u0 t) y - deriv (D μ_sol t) y := by
        filter_upwards [Iio_mem_nhds hxb] with y hy
        have hev_y : u_sol t =ᶠ[𝓝 y] fun z => u0 t z - D μ_sol t z := by
          filter_upwards [Iio_mem_nhds hy] with z hz; exact u_sol_eq_sub hz
        rw [hev_y.deriv_eq]
        exact deriv_sub (u0_hasDerivAt_x (t := t) (x := y) (by linarith)).differentiableAt
          (D_hasDerivAt_x μ_sol_spec.2.1 ht0 ht1 hy).differentiableAt
      have hu_xx : DifferentiableAt ℝ (deriv (u_sol t)) x :=
        (((u0_deriv_x_contDiff (by linarith)).differentiable one_ne_zero x).sub
          (D_hasDerivAt_xx μ_sol_spec.2.1 ht0 ht1 hxb).differentiableAt).congr_of_eventuallyEq hdx_u_ev
      have hdxx : deriv (deriv (fun y => v t y - u_sol t y)) x =
          deriv (deriv (v t)) x - deriv (deriv (u_sol t)) x := by
        rw [hdx_ev.deriv_eq]
        exact deriv_sub (hdiff_x t ht x hx).2 hu_xx
      have hh := u_sol_heat (p := (t, x)) ⟨ht0, ht1, hxb⟩
      dsimp at hh
      have hpv := hpde t ht x hx
      linarith)
    (fun x hx => by linarith [hbot x hx])
    (fun t ht => by linarith [hleft t ht])
    (fun t ht => by linarith [hright t ht])
  intro t ht x hx
  linarith [hmp t ht x hx]

/-- Blowup scale parameters `δ₀ = 2^(-44)`, `t₀ = 1 - δ₀`, `b₀ = b(t₀) = 2^(-11)`. -/
noncomputable def δ₀ : ℝ := (1 / 2 : ℝ) ^ 44
noncomputable def t₀ : ℝ := 1 - δ₀
noncomputable def b₀ : ℝ := b t₀

lemma δ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
lemma δ₀_lt_half : δ₀ < 1 / 2 := by dsimp [δ₀]; norm_num
lemma t₀_pos : 0 < t₀ := by dsimp [t₀, δ₀]; norm_num
lemma t₀_lt_one : t₀ < 1 := by dsimp [t₀, δ₀]; norm_num

lemma b₀_eq : b₀ = (1 / 2 : ℝ) ^ 11 := by
  dsimp [b₀, b, t₀, δ₀]
  rw [show 1 - (1 - (1 / 2 : ℝ) ^ 44) = ((1 / 2 : ℝ) ^ 11) ^ (4 : ℝ) by norm_num,
    ← Real.rpow_mul (by positivity)]
  norm_num

lemma δ₀_rpow_half : δ₀ ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 22 := by
  dsimp [δ₀]
  rw [show ((1 / 2 : ℝ) ^ 44) = ((1 / 2 : ℝ) ^ 22) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by positivity)]
  norm_num

lemma δ₀_rpow_three_quarters : δ₀ ^ (3 / 4 : ℝ) = (1 / 2 : ℝ) ^ 33 := by
  dsimp [δ₀]
  rw [show ((1 / 2 : ℝ) ^ 44) = ((1 / 2 : ℝ) ^ 11) ^ (4 : ℝ) by norm_num,
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- Barrier 1: Reflected free solution `v_img(t, x) = u0(t, x) - u0(t, 2 b₀ - x)` on `[0, t₀] × (-∞, b₀]`. -/
noncomputable def v_img (t x : ℝ) : ℝ := u0 t x - u0 t (2 * b₀ - x)

/-- Elementary linear lower-bound constant `c₁ = (1/16) * exp(-9/2) > 0`. -/
noncomputable def c₁ : ℝ := (1 / 16 : ℝ) * Real.exp (-9 / 2)

lemma c₁_pos : 0 < c₁ := by dsimp [c₁]; positivity

lemma u_sol_ge_v_img {x : ℝ} (hx : x ≤ b₀) : v_img t₀ x ≤ u_sol t₀ x := by
  suffices hε : ∀ ε > 0, v_img t₀ x - ε ≤ u_sol t₀ x by
    by_contra hlt
    push Not at hlt
    have := hε ((v_img t₀ x - u_sol t₀ x) / 2) (by linarith)
    linarith
  intro ε hε
  obtain ⟨R0, hR0⟩ := u0_tendsto_zero_atBot t₀ (le_of_lt t₀_pos) (le_of_lt t₀_lt_one) ε hε
  let R : ℝ := max (max R0 24) (-x + 1)
  have hRx : -R ≤ x := by dsimp [R]; linarith [le_max_right (max R0 24) (-x + 1)]
  have hR0' : R0 ≤ R := (le_max_left R0 24).trans (le_max_left _ _)
  have hR24 : 24 ≤ R := (le_max_right R0 24).trans (le_max_left _ _)
  have hb₀_pos : 0 < b₀ := by rw [b₀_eq]; positivity
  have hcmp := parabolic_compare_u_sol (t₁ := 0) (T := t₀) le_rfl t₀_pos t₀_lt_one
    (a := fun _ => -R) (c := fun _ => b₀) continuousOn_const continuousOn_const
    (fun _ _ => by linarith)
    (fun t ht => by
      dsimp [b₀]
      exact b_le_b_of_le ht.2 t₀_lt_one)
    (v := fun t y => v_img t y - ε)
    (by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => u0 p.1 p.2)
          {p | p.1 ∈ Icc 0 t₀ ∧ p.2 ∈ Icc (-R) b₀} :=
        (u0_contDiff.mono fun p hp => show -1 < p.1 by linarith [hp.1.1]).continuousOn
      have h2 : ContinuousOn (fun p : ℝ × ℝ => u0 p.1 (2 * b₀ - p.2))
          {p | p.1 ∈ Icc 0 t₀ ∧ p.2 ∈ Icc (-R) b₀} :=
        (u0_contDiff.continuousOn.comp
          (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
          fun p hp => show -1 < p.1 by linarith [hp.1.1])
      exact (h1.sub h2).sub continuousOn_const)
    (fun t ht y _ => by
      have h1 := (u0_hasDerivAt_t (t := t) (x := y) (by linarith [ht.1])).differentiableAt
      have h2 := (u0_hasDerivAt_t (t := t) (x := 2 * b₀ - y) (by linarith [ht.1])).differentiableAt
      exact (h1.sub h2).sub (differentiableAt_const ε))
    (fun t ht y _ => by
      have h1 := (u0_hasDerivAt_x (t := t) (x := y) (by linarith [ht.1])).differentiableAt
      have h2 : HasDerivAt (fun z => u0 t (2 * b₀ - z)) (-deriv (u0 t) (2 * b₀ - y)) y := by
        have hlin : HasDerivAt (fun z : ℝ => 2 * b₀ - z) (-1) y := (hasDerivAt_id' y).const_sub (2 * b₀)
        have hcomp := (u0_hasDerivAt_x (t := t) (x := 2 * b₀ - y) (by linarith [ht.1])).comp y hlin
        rw [(u0_hasDerivAt_x (t := t) (x := 2 * b₀ - y) (by linarith [ht.1])).deriv]
        refine hcomp.congr_deriv ?_; ring
      have hdx_eq : deriv (fun z => v_img t z - ε) = fun z => deriv (u0 t) z + deriv (u0 t) (2 * b₀ - z) := by
        funext z
        have hz1 := u0_hasDerivAt_x (t := t) (x := z) (by linarith [ht.1])
        have hz2 : HasDerivAt (fun w => u0 t (2 * b₀ - w)) (-deriv (u0 t) (2 * b₀ - z)) z := by
          have hlin : HasDerivAt (fun w : ℝ => 2 * b₀ - w) (-1) z := (hasDerivAt_id' z).const_sub (2 * b₀)
          have hcomp := (u0_hasDerivAt_x (t := t) (x := 2 * b₀ - z) (by linarith [ht.1])).comp z hlin
          rw [(u0_hasDerivAt_x (t := t) (x := 2 * b₀ - z) (by linarith [ht.1])).deriv]
          refine hcomp.congr_deriv ?_; ring
        have hval : deriv (fun w => v_img t w - ε) z = _ := ((hz1.sub hz2).sub (hasDerivAt_const z ε)).deriv
        rw [hval, hz1.deriv]
        ring
      have hd2_1 : DifferentiableAt ℝ (deriv (u0 t)) y :=
        (u0_deriv_x_contDiff (t := t) (by linarith [ht.1])).differentiable one_ne_zero y
      have hd2_2 : DifferentiableAt ℝ (fun z => deriv (u0 t) (2 * b₀ - z)) y :=
        ((u0_deriv_x_contDiff (t := t) (by linarith [ht.1])).differentiable one_ne_zero (2 * b₀ - y)).comp y
          ((differentiableAt_const (2 * b₀)).sub differentiableAt_id)
      refine ⟨(h1.sub h2.differentiableAt).sub (differentiableAt_const ε), ?_⟩
      rw [hdx_eq]
      exact hd2_1.add hd2_2)
    (fun t ht y _ => by
      have hdt : deriv (fun τ => v_img τ y - ε) t =
          deriv (fun τ => u0 τ y) t - deriv (fun τ => u0 τ (2 * b₀ - y)) t := by
        rw [deriv_sub_const]
        exact deriv_fun_sub (u0_hasDerivAt_t (t := t) (x := y) (by linarith [ht.1])).differentiableAt
          (u0_hasDerivAt_t (t := t) (x := 2 * b₀ - y) (by linarith [ht.1])).differentiableAt
      have hdx_eq : deriv (fun z => v_img t z - ε) = fun z => deriv (u0 t) z + deriv (u0 t) (2 * b₀ - z) := by
        funext z
        have hz1 := u0_hasDerivAt_x (t := t) (x := z) (by linarith [ht.1])
        have hz2 : HasDerivAt (fun w => u0 t (2 * b₀ - w)) (-deriv (u0 t) (2 * b₀ - z)) z := by
          have hlin : HasDerivAt (fun w : ℝ => 2 * b₀ - w) (-1) z := (hasDerivAt_id' z).const_sub (2 * b₀)
          have hcomp := (u0_hasDerivAt_x (t := t) (x := 2 * b₀ - z) (by linarith [ht.1])).comp z hlin
          rw [(u0_hasDerivAt_x (t := t) (x := 2 * b₀ - z) (by linarith [ht.1])).deriv]
          refine hcomp.congr_deriv ?_; ring
        have hval : deriv (fun w => v_img t w - ε) z = _ := ((hz1.sub hz2).sub (hasDerivAt_const z ε)).deriv
        rw [hval, hz1.deriv]
        ring
      have hdxx : deriv (deriv (fun z => v_img t z - ε)) y =
          deriv (deriv (u0 t)) y - deriv (deriv (u0 t)) (2 * b₀ - y) := by
        rw [hdx_eq]
        have hd1 := ((u0_deriv_x_contDiff (t := t) (by linarith [ht.1])).differentiable one_ne_zero y).hasDerivAt
        have hlin : HasDerivAt (fun z : ℝ => 2 * b₀ - z) (-1) y := (hasDerivAt_id' y).const_sub (2 * b₀)
        have hd2 := (((u0_deriv_x_contDiff (t := t) (by linarith [ht.1])).differentiable one_ne_zero (2 * b₀ - y)).hasDerivAt).comp y hlin
        have hval : deriv (fun z => deriv (u0 t) z + deriv (u0 t) (2 * b₀ - z)) y = _ := (hd1.add hd2).deriv
        linarith
      rw [hdt, hdxx, u0_heat (t := t) (x := y) (by linarith [ht.1]),
        u0_heat (t := t) (x := 2 * b₀ - y) (by linarith [ht.1])]
      linarith)
    (fun y hy => by
      have hy1 : y ≤ 1 := by rw [b₀_eq] at hy; linarith [hy.2]
      rw [u_sol_initial hy1]
      dsimp [v_img, f0]
      have hf0_nn : 0 ≤ u0 0 (2 * b₀ - y) := f0_nonneg (2 * b₀ - y)
      linarith)
    (fun t ht => by
      have hu_nn : 0 ≤ u_sol t (-R) :=
        (u_sol_bounds (p := (t, -R))
          ⟨ht.1, lt_of_le_of_lt ht.2 t₀_lt_one,
            show (-R : ℝ) ≤ b t by linarith [b_pos (lt_of_le_of_lt ht.2 t₀_lt_one)]⟩).1
      have h1 := (abs_lt.mp (hR0 t ht (-R) (by linarith))).2
      have hP_nn : 0 ≤ P_poly (t + 1) (2 * b₀ - (-R)) := by
        let s : ℝ := t + 1
        let z : ℝ := 2 * b₀ - (-R)
        have hs1 : 1 ≤ s := by dsimp [s]; linarith [ht.1]
        have hs2 : s ≤ 2 := by dsimp [s]; linarith [ht.2, t₀_lt_one]
        have hz24 : 24 ≤ z := by dsimp [z]; linarith
        dsimp [P_poly]
        change 0 ≤ z ^ 4 - 2 * s * z ^ 3 + s * (7 * s - 6) * z ^ 2 +
          6 * s ^ 2 * (1 - s) * z + s ^ 2 * (4 * s ^ 2 - 7 * s + 3)
        have h_a : 0 ≤ z ^ 4 - 2 * s * z ^ 3 := by
          rw [show z ^ 4 - 2 * s * z ^ 3 = z ^ 3 * (z - 2 * s) by ring]
          exact mul_nonneg (by positivity) (by linarith)
        have h_b : 0 ≤ s * (7 * s - 6) * z ^ 2 + 6 * s ^ 2 * (1 - s) * z := by
          have hc1 : 1 ≤ s * (7 * s - 6) := by nlinarith
          have hc2 : -24 ≤ 6 * s ^ 2 * (1 - s) := by nlinarith
          nlinarith
        have h_c : 0 ≤ s ^ 2 * (4 * s ^ 2 - 7 * s + 3) := by
          rw [show s ^ 2 * (4 * s ^ 2 - 7 * s + 3) = s ^ 2 * (4 * s - 3) * (s - 1) by ring]
          exact mul_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) (by linarith)
        linarith
      have hu2_nn : 0 ≤ u0 t (2 * b₀ - (-R)) := by
        dsimp [u0]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (le_of_lt (Real.exp_pos _))) hP_nn
      dsimp [v_img]
      linarith)
    (fun t ht => by
      have hu_nn : 0 ≤ u_sol t b₀ :=
        (u_sol_bounds (p := (t, b₀))
          ⟨ht.1, lt_of_le_of_lt ht.2 t₀_lt_one, by change b t₀ ≤ b t; exact b_le_b_of_le ht.2 t₀_lt_one⟩).1
      have hv0 : v_img t b₀ = 0 := by dsimp [v_img]; ring_nf
      linarith)
  exact hcmp t₀ ⟨le_of_lt t₀_pos, le_rfl⟩ x ⟨hRx, hx⟩

/-- Explicit linear lower bound `u_sol t₀ (b₀ - y) ≥ c₁ * y` for all `y ∈ [0, 3]`. -/
lemma u_sol_t₀_linear_lower {y : ℝ} (hy0 : 0 ≤ y) (hy3 : y ≤ 3) :
    c₁ * y ≤ u_sol t₀ (b₀ - y) := by
  have h1 : v_img t₀ (b₀ - y) ≤ u_sol t₀ (b₀ - y) := u_sol_ge_v_img (by linarith)
  suffices h2 : c₁ * y ≤ v_img t₀ (b₀ - y) by linarith
  let s : ℝ := t₀ + 1
  have hs_lo : (199 : ℝ) / 100 ≤ s := by dsimp [s, t₀, δ₀]; norm_num
  have hs_hi : s ≤ 2 := by dsimp [s, t₀, δ₀]; norm_num
  have hb₀_lo : 0 < b₀ := by rw [b₀_eq]; positivity
  have hb₀_hi : b₀ ≤ 1 / 1000 := by rw [b₀_eq]; norm_num
  have hP_pos : 0 ≤ P_poly s (b₀ + y) := by
    let z : ℝ := b₀ + y
    dsimp [P_poly]
    change 0 ≤ z ^ 4 - 2 * s * z ^ 3 + s * (7 * s - 6) * z ^ 2 +
      6 * s ^ 2 * (1 - s) * z + s ^ 2 * (4 * s ^ 2 - 7 * s + 3)
    have hsq1 : 0 ≤ (z ^ 2 - s * z + 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (z - 1) ^ 2 := sq_nonneg _
    have hc1 : 7 ≤ 6 * s ^ 2 - 6 * s - 4 := by nlinarith
    have hrem : z ^ 4 - 2 * s * z ^ 3 + s * (7 * s - 6) * z ^ 2 +
        6 * s ^ 2 * (1 - s) * z + s ^ 2 * (4 * s ^ 2 - 7 * s + 3) - (z ^ 2 - s * z + 2) ^ 2 =
        (6 * s ^ 2 - 6 * s - 4) * z ^ 2 + (6 * s ^ 2 - 6 * s ^ 3 + 4 * s) * z +
        (4 * s ^ 4 - 7 * s ^ 3 + 3 * s ^ 2 - 4) := by ring
    have hquad : 0 ≤ (6 * s ^ 2 - 6 * s - 4) * z ^ 2 + (6 * s ^ 2 - 6 * s ^ 3 + 4 * s) * z +
        (4 * s ^ 4 - 7 * s ^ 3 + 3 * s ^ 2 - 4) := by
      have ha : 7 ≤ 6 * s ^ 2 - 6 * s - 4 := by nlinarith
      have hb1 : -17 ≤ 6 * s ^ 2 - 6 * s ^ 3 + 4 * s := by nlinarith
      have hb2 : 6 * s ^ 2 - 6 * s ^ 3 + 4 * s ≤ -15 := by nlinarith
      have hc : 14 ≤ 4 * s ^ 4 - 7 * s ^ 3 + 3 * s ^ 2 - 4 := by nlinarith
      nlinarith [sq_nonneg (z - 1), sq_nonneg (z - 2)]
    linarith
  have hP_diff : 2 * y ≤ P_poly s (b₀ - y) - P_poly s (b₀ + y) := by
    have hident : P_poly s (b₀ - y) - P_poly s (b₀ + y) =
        2 * y * ((2 * s - 4 * b₀) * y ^ 2 +
          (6 * s ^ 2 * (s - 1) - 2 * s * (7 * s - 6) * b₀ + 6 * s * b₀ ^ 2 - 4 * b₀ ^ 3)) := by
      dsimp [P_poly]; ring
    rw [hident]
    have hcoeff1 : 0 ≤ (2 * s - 4 * b₀) * y ^ 2 := by nlinarith [sq_nonneg y]
    have hcoeff2 : 1 ≤ 6 * s ^ 2 * (s - 1) - 2 * s * (7 * s - 6) * b₀ + 6 * s * b₀ ^ 2 - 4 * b₀ ^ 3 := by
      have h1' : 20 ≤ 6 * s ^ 2 * (s - 1) := by nlinarith
      have h2' : 2 * s * (7 * s - 6) * b₀ ≤ 1 := by nlinarith
      have h3' : 4 * b₀ ^ 3 ≤ 1 := by nlinarith [sq_nonneg b₀]
      nlinarith [sq_nonneg b₀]
    nlinarith
  have hexp_mono : Real.exp (-(b₀ + y) ^ 2 / (2 * s)) ≤ Real.exp (-(b₀ - y) ^ 2 / (2 * s)) := by
    apply Real.exp_le_exp.mpr
    have hsq : (b₀ - y) ^ 2 ≤ (b₀ + y) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * s by linarith)
    rw [neg_div, neg_div]
    linarith
  have hexp_lo : Real.exp (-9 / 2) ≤ Real.exp (-(b₀ - y) ^ 2 / (2 * s)) := by
    apply Real.exp_le_exp.mpr
    have hsq : (b₀ - y) ^ 2 ≤ 9 := by nlinarith
    have hdiv : (b₀ - y) ^ 2 / (2 * s) ≤ 9 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    rw [neg_div, neg_div]
    linarith
  have hrpow_lo : (1 / 32 : ℝ) ≤ s ^ (-9 / 2 : ℝ) := by
    rw [show (-9 / 2 : ℝ) = -(9 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith)]
    have hle : s ^ (9 / 2 : ℝ) ≤ 32 := by
      have h1 : s ^ (9 / 2 : ℝ) ≤ (2 : ℝ) ^ (9 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hs_hi (by norm_num)
      have h2 : (2 : ℝ) ^ (9 / 2 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at h2
      linarith
    have hpos : 0 < s ^ (9 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [show (1 / 32 : ℝ) = (32 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hpos hle
  have hv_eq : v_img t₀ (b₀ - y) =
      s ^ (-9 / 2 : ℝ) * (Real.exp (-(b₀ - y) ^ 2 / (2 * s)) * P_poly s (b₀ - y) -
        Real.exp (-(b₀ + y) ^ 2 / (2 * s)) * P_poly s (b₀ + y)) := by
    dsimp [v_img, u0, s]
    have h2b : 2 * b₀ - (b₀ - y) = b₀ + y := by ring
    rw [h2b]
    ring
  rw [hv_eq]
  have hinner : Real.exp (-9 / 2) * (2 * y) ≤
      Real.exp (-(b₀ - y) ^ 2 / (2 * s)) * P_poly s (b₀ - y) -
        Real.exp (-(b₀ + y) ^ 2 / (2 * s)) * P_poly s (b₀ + y) := by
    have h1 : Real.exp (-(b₀ + y) ^ 2 / (2 * s)) * P_poly s (b₀ + y) ≤
        Real.exp (-(b₀ - y) ^ 2 / (2 * s)) * P_poly s (b₀ + y) :=
      mul_le_mul_of_nonneg_right hexp_mono hP_pos
    have h2 : Real.exp (-(b₀ - y) ^ 2 / (2 * s)) * (2 * y) ≤
        Real.exp (-(b₀ - y) ^ 2 / (2 * s)) * (P_poly s (b₀ - y) - P_poly s (b₀ + y)) :=
      mul_le_mul_of_nonneg_left hP_diff (le_of_lt (Real.exp_pos _))
    have h3 : Real.exp (-9 / 2) * (2 * y) ≤ Real.exp (-(b₀ - y) ^ 2 / (2 * s)) * (2 * y) :=
      mul_le_mul_of_nonneg_right hexp_lo (by linarith)
    linarith
  have hmul := mul_le_mul hrpow_lo hinner (by positivity) (Real.rpow_nonneg (by linarith) _)
  dsimp [c₁]
  linarith

/-- Uniform lower-bound constant `c_min = c₁ * (4 * δ₀^(3/4) * log 2) > 0` for Barrier 2. -/
noncomputable def c_min : ℝ := c₁ * (4 * δ₀ ^ (3 / 4 : ℝ) * Real.log 2)

lemma c_min_pos : 0 < c_min := by
  dsimp [c_min]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 < c₁ := c₁_pos
  have h2 : 0 < δ₀ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos δ₀_pos _
  positivity

/-- Boundary-layer exponential `E(t, x) = exp(-(1/4) * (1 - t)^(-3/4) * (b t - x))`. -/
noncomputable def E_layer (t x : ℝ) : ℝ :=
  Real.exp (-(1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * (b t - x))

lemma E_layer_pos (t x : ℝ) : 0 < E_layer t x := Real.exp_pos _

lemma E_layer_hasDerivAt_t {t x : ℝ} (ht1 : t < 1) :
    HasDerivAt (fun τ => E_layer τ x)
      (E_layer t x * ((1 / 16 : ℝ) * (1 - t) ^ (-3 / 2 : ℝ) -
        (3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ) * (b t - x))) t := by
  have hs : 0 < 1 - t := by linarith
  have hsne : 1 - t ≠ 0 := ne_of_gt hs
  have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) ^ (-3 / 4 : ℝ))
      ((3 / 4 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ)) t := by
    have h := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := (-3 / 4 : ℝ)) (Or.inl hsne)
    refine h.congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun τ : ℝ => b τ - x) (b' t) t := (hasDerivAt_b ht1).sub_const x
  have harg := (h1.const_mul (-(1 / 4 : ℝ))).mul h2
  have hexp := harg.exp
  refine hexp.congr_deriv ?_
  dsimp [E_layer, b']
  have hprod : (1 - t) ^ (-3 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) = (1 - t) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_add hs]
    norm_num
  have hcalc : -(1 / 4 : ℝ) * (3 / 4 * (1 - t) ^ (-7 / 4 : ℝ)) * (b t - x) +
      -(1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * (-(1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ)) =
      (1 / 16 : ℝ) * ((1 - t) ^ (-3 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ)) -
        (3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ) * (b t - x) := by ring
  rw [hcalc, hprod]

lemma E_layer_hasDerivAt_x {t x : ℝ} :
    HasDerivAt (E_layer t) ((1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * E_layer t x) x := by
  have harg : HasDerivAt (fun y : ℝ => -(1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * (b t - y))
      ((1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ)) x := by
    have h := ((hasDerivAt_id' x).const_sub (b t)).const_mul (-(1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ))
    refine h.congr_deriv ?_; ring
  have hexp := harg.exp
  refine hexp.congr_deriv ?_
  dsimp [E_layer]; ring

lemma E_layer_hasDerivAt_xx {t x : ℝ} (ht1 : t < 1) :
    HasDerivAt (deriv (E_layer t)) ((1 / 16 : ℝ) * (1 - t) ^ (-3 / 2 : ℝ) * E_layer t x) x := by
  have hEq : deriv (E_layer t) = fun y => (1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * E_layer t y :=
    funext fun y => E_layer_hasDerivAt_x.deriv
  rw [hEq]
  have hd := E_layer_hasDerivAt_x (t := t) (x := x).const_mul ((1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ))
  refine hd.congr_deriv ?_
  have hprod : (1 - t) ^ (-3 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) = (1 - t) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by linarith : 0 < 1 - t)]
    norm_num
  calc
    1 / 4 * (1 - t) ^ (-3 / 4 : ℝ) * (1 / 4 * (1 - t) ^ (-3 / 4 : ℝ) * E_layer t x)
        = 1 / 16 * ((1 - t) ^ (-3 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ)) * E_layer t x := by ring
    _ = 1 / 16 * (1 - t) ^ (-3 / 2 : ℝ) * E_layer t x := by rw [hprod]

/-- Key PDE identity for `1 - E_layer`: `(-E_t + (1/2) E_xx) = E * ((3/16) s^(-7/4) (b t - x) - (1/32) s^(-3/2))`. -/
lemma E_layer_pde_expr {t x : ℝ} (ht1 : t < 1) :
    -deriv (fun τ => E_layer τ x) t + (1 / 2 : ℝ) * deriv (deriv (E_layer t)) x =
      E_layer t x * ((3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ) * (b t - x) -
        (1 / 32 : ℝ) * (1 - t) ^ (-3 / 2 : ℝ)) := by
  rw [(E_layer_hasDerivAt_t ht1).deriv, (E_layer_hasDerivAt_xx ht1).deriv]
  ring

/-- On `b t - x ≤ (1/6) b t`, `(-E_t + (1/2) E_xx) ≤ 0`. -/
lemma E_layer_pde_nonpos_near {t x : ℝ} (ht1 : t < 1) (hx : (5 / 6 : ℝ) * b t ≤ x) :
    -deriv (fun τ => E_layer τ x) t + (1 / 2 : ℝ) * deriv (deriv (E_layer t)) x ≤ 0 := by
  rw [E_layer_pde_expr ht1]
  have hs : 0 < 1 - t := by linarith
  have hy : b t - x ≤ (1 / 6 : ℝ) * b t := by linarith
  have hprod : (1 - t) ^ (-7 / 4 : ℝ) * b t = (1 - t) ^ (-3 / 2 : ℝ) := by
    dsimp [b]
    rw [← Real.rpow_add hs]
    norm_num
  have h1 : (3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ) * (b t - x) ≤
      (3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ) * ((1 / 6 : ℝ) * b t) :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : (3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ) * ((1 / 6 : ℝ) * b t) =
      (1 / 32 : ℝ) * (1 - t) ^ (-3 / 2 : ℝ) := by
    rw [show (3 / 16 : ℝ) * (1 - t) ^ (-7 / 4 : ℝ) * ((1 / 6 : ℝ) * b t) =
        (1 / 32 : ℝ) * ((1 - t) ^ (-7 / 4 : ℝ) * b t) by ring, hprod]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (E_layer_pos t x)) (by linarith)

/-- Barrier 2: `H(t, x) = c_min * (1 - 2 E_layer(t, x) - (1/4) (x^2 + 2(t - t₀)))` on `[t₀, 1) × [-2, b t]`. -/
noncomputable def H_bar (t x : ℝ) : ℝ :=
  c_min * (1 - 2 * E_layer t x - (1 / 4 : ℝ) * (x ^ 2 + 2 * (t - t₀)))

lemma u_sol_ge_c_min_half {t : ℝ} (ht0 : t₀ ≤ t) (ht1 : t < 1) :
    c_min / 2 ≤ u_sol t ((5 / 6 : ℝ) * b t) := by
  let T : ℝ := (t + 1) / 2
  have hT0 : t₀ < T := by dsimp [T]; linarith
  have hT1 : T < 1 := by dsimp [T]; linarith
  have htT : t ≤ T := by dsimp [T]; linarith
  have hcmp := parabolic_compare_u_sol (t₁ := t₀) (T := T) (le_of_lt t₀_pos) hT0 hT1
    (a := fun _ => (-2 : ℝ)) (c := b) continuousOn_const
    (continuousOn_b.mono fun τ hτ => lt_of_le_of_lt hτ.2 hT1)
    (fun τ hτ => by linarith [b_pos (lt_of_le_of_lt hτ.2 hT1)])
    (fun _ _ => le_rfl)
    (v := H_bar)
    (by
      intro p hp
      have hp1 : p.1 < 1 := lt_of_le_of_lt hp.1.2 hT1
      have hsub : ContinuousAt (fun q : ℝ × ℝ => 1 - q.1) p := by fun_prop
      have hpow : ContinuousAt (fun q : ℝ × ℝ => (1 - q.1) ^ (-3 / 4 : ℝ)) p :=
        hsub.rpow_const (Or.inl (by linarith))
      have hb_c : ContinuousAt (fun q : ℝ × ℝ => b q.1) p :=
        ContinuousAt.comp (g := b) (f := fun q : ℝ × ℝ => q.1) (hasDerivAt_b hp1).continuousAt continuous_fst.continuousAt
      have hE_c : ContinuousAt (fun q : ℝ × ℝ => E_layer q.1 q.2) p := by
        dsimp [E_layer]
        exact Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul hpow).mul (hb_c.sub continuous_snd.continuousAt))
      have hpoly : ContinuousAt (fun q : ℝ × ℝ => (1 / 4 : ℝ) * (q.2 ^ 2 + 2 * (q.1 - t₀))) p := by fun_prop
      exact (continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.mul hE_c)).sub hpoly)).continuousWithinAt)
    (fun τ hτ x _ => by
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 hT1
      have hE := (E_layer_hasDerivAt_t (x := x) hτ1).differentiableAt
      have hpoly : DifferentiableAt ℝ (fun u : ℝ => (1 / 4 : ℝ) * (x ^ 2 + 2 * (u - t₀))) τ := by fun_prop
      exact (((differentiableAt_const (1 : ℝ)).sub (hE.const_mul 2)).sub hpoly).const_mul c_min)
    (fun τ hτ x _ => by
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 hT1
      have hE := (E_layer_hasDerivAt_x (t := τ) (x := x)).differentiableAt
      have hpoly : DifferentiableAt ℝ (fun y : ℝ => (1 / 4 : ℝ) * (y ^ 2 + 2 * (τ - t₀))) x := by fun_prop
      have hdx_eq : deriv (H_bar τ) = fun y => c_min * (-2 * deriv (E_layer τ) y - (1 / 2 : ℝ) * y) := by
        funext y
        have hdE := E_layer_hasDerivAt_x (t := τ) (x := y)
        have hdp : HasDerivAt (fun z : ℝ => (1 / 4 : ℝ) * (z ^ 2 + 2 * (τ - t₀))) ((1 / 2 : ℝ) * y) y := by
          have h := (((hasDerivAt_pow 2 y).add (hasDerivAt_const y (2 * (τ - t₀)))).const_mul (1 / 4 : ℝ))
          refine h.congr_deriv ?_; ring
        have hall := (((hasDerivAt_const y (1 : ℝ)).sub (hdE.const_mul 2)).sub hdp).const_mul c_min
        have hval : deriv (H_bar τ) y = c_min * (0 - 2 * (1 / 4 * (1 - τ) ^ (-3 / 4 : ℝ) * E_layer τ y) - 1 / 2 * y) :=
          hall.deriv
        rw [hval, hdE.deriv]
        ring
      refine ⟨(((differentiableAt_const (1 : ℝ)).sub (hE.const_mul 2)).sub hpoly).const_mul c_min, ?_⟩
      rw [hdx_eq]
      exact (((E_layer_hasDerivAt_xx (x := x) hτ1).differentiableAt.const_mul (-2)).sub
        (differentiableAt_id.const_mul (1 / 2 : ℝ))).const_mul c_min)
    (fun τ hτ x hx => by
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 hT1
      have hs : 0 < 1 - τ := by linarith
      have hs_le : 1 - τ ≤ δ₀ := by dsimp [t₀] at hτ; linarith [hτ.1]
      have hdt : deriv (fun u => H_bar u x) τ = c_min * (-2 * deriv (fun u => E_layer u x) τ - 1 / 2) := by
        have hdE := E_layer_hasDerivAt_t (x := x) hτ1
        have hdp : HasDerivAt (fun u : ℝ => (1 / 4 : ℝ) * (x ^ 2 + 2 * (u - t₀))) (1 / 2 : ℝ) τ := by
          have h := ((hasDerivAt_const τ (x ^ 2)).add (((hasDerivAt_id' τ).sub_const t₀).const_mul 2)).const_mul (1 / 4 : ℝ)
          refine h.congr_deriv ?_; ring
        have hall := (((hasDerivAt_const τ (1 : ℝ)).sub (hdE.const_mul 2)).sub hdp).const_mul c_min
        have hval : deriv (fun u => H_bar u x) τ = _ := hall.deriv
        rw [hval, hdE.deriv]
        ring
      have hdx_eq : deriv (H_bar τ) = fun y => c_min * (-2 * deriv (E_layer τ) y - (1 / 2 : ℝ) * y) := by
        funext y
        have hdE := E_layer_hasDerivAt_x (t := τ) (x := y)
        have hdp : HasDerivAt (fun z : ℝ => (1 / 4 : ℝ) * (z ^ 2 + 2 * (τ - t₀))) ((1 / 2 : ℝ) * y) y := by
          have h := (((hasDerivAt_pow 2 y).add (hasDerivAt_const y (2 * (τ - t₀)))).const_mul (1 / 4 : ℝ))
          refine h.congr_deriv ?_; ring
        have hall := (((hasDerivAt_const y (1 : ℝ)).sub (hdE.const_mul 2)).sub hdp).const_mul c_min
        have hval : deriv (H_bar τ) y = _ := hall.deriv
        rw [hval, hdE.deriv]
        ring
      have hdxx : deriv (deriv (H_bar τ)) x = c_min * (-2 * deriv (deriv (E_layer τ)) x - 1 / 2) := by
        rw [hdx_eq]
        have hd1 := (E_layer_hasDerivAt_xx (x := x) hτ1).const_mul (-2 : ℝ)
        have hd2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y) (1 / 2 : ℝ) x := by
          simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
        have hall := (hd1.sub hd2).const_mul c_min
        have hval : deriv (fun y => c_min * (-2 * deriv (E_layer τ) y - 1 / 2 * y)) x = _ := hall.deriv
        rw [hval, (E_layer_hasDerivAt_xx (x := x) hτ1).deriv]
      have hcomb : deriv (fun u => H_bar u x) τ - (1 / 2 : ℝ) * deriv (deriv (H_bar τ)) x =
          c_min * (2 * (-deriv (fun u => E_layer u x) τ + (1 / 2 : ℝ) * deriv (deriv (E_layer τ)) x) - 1 / 4) := by
        rw [hdt, hdxx]; ring
      rw [hcomb]
      refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt c_min_pos) ?_
      by_cases hnear : (5 / 6 : ℝ) * b τ ≤ x
      · linarith [E_layer_pde_nonpos_near hτ1 hnear]
      · push Not at hnear
        rw [E_layer_pde_expr hτ1]
        let z : ℝ := (1 / 4 : ℝ) * (1 - τ) ^ (-3 / 4 : ℝ) * (b τ - x)
        have hz_lo : (1 / 24 : ℝ) * (1 - τ) ^ (-1 / 2 : ℝ) ≤ z := by
          have hy : (1 / 6 : ℝ) * b τ ≤ b τ - x := by linarith
          have hmul := mul_le_mul_of_nonneg_left hy
            (show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 - τ) ^ (-3 / 4 : ℝ) by positivity)
          have hpow : (1 - τ) ^ (-3 / 4 : ℝ) * b τ = (1 - τ) ^ (-1 / 2 : ℝ) := by
            dsimp [b]; rw [← Real.rpow_add hs]; norm_num
          have heq : (1 / 4 : ℝ) * (1 - τ) ^ (-3 / 4 : ℝ) * ((1 / 6 : ℝ) * b τ) =
              (1 / 24 : ℝ) * (1 - τ) ^ (-1 / 2 : ℝ) := by
            rw [show (1 / 4 : ℝ) * (1 - τ) ^ (-3 / 4 : ℝ) * ((1 / 6 : ℝ) * b τ) =
              (1 / 24 : ℝ) * ((1 - τ) ^ (-3 / 4 : ℝ) * b τ) by ring, hpow]
          dsimp [z]; linarith
        have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hz_lo
        have hexp_low : z ^ 4 / 24 ≤ Real.exp z := by
          have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hz_pos) 5
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
          norm_num at hsum
          nlinarith [pow_nonneg (le_of_lt hz_pos) 2, pow_nonneg (le_of_lt hz_pos) 3]
        have hE_eq : E_layer τ x = (Real.exp z)⁻¹ := by
          dsimp [E_layer, z]
          rw [← Real.exp_neg]
          congr 1; ring
        have hE_ub : E_layer τ x ≤ 24 / z ^ 4 := by
          rw [hE_eq]
          have hinv := inv_anti₀ (show 0 < z ^ 4 / 24 by positivity) hexp_low
          rwa [inv_div] at hinv
        have hterm_eq : E_layer τ x * ((3 / 16 : ℝ) * (1 - τ) ^ (-7 / 4 : ℝ) * (b τ - x)) =
            (3 / 4 : ℝ) * (1 - τ)⁻¹ * (z * E_layer τ x) := by
          have hr : (1 - τ) ^ (-7 / 4 : ℝ) = (1 - τ)⁻¹ * (1 - τ) ^ (-3 / 4 : ℝ) := by
            rw [← Real.rpow_neg_one (1 - τ), ← Real.rpow_add hs]
            norm_num
          dsimp [z]; rw [hr]; ring
        have hzE : z * E_layer τ x ≤ 24 / z ^ 3 := by
          have h1 := mul_le_mul_of_nonneg_left hE_ub (le_of_lt hz_pos)
          have h2 : z * (24 / z ^ 4) = 24 / z ^ 3 := by field_simp [ne_of_gt hz_pos]
          linarith
        have hzcube : (1 / 24 ^ 3 : ℝ) * (1 - τ) ^ (-3 / 2 : ℝ) ≤ z ^ 3 := by
          have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ (1 / 24 : ℝ) * (1 - τ) ^ (-1 / 2 : ℝ) by positivity) hz_lo 3
          have h2 : ((1 / 24 : ℝ) * (1 - τ) ^ (-1 / 2 : ℝ)) ^ 3 = (1 / 24 ^ 3 : ℝ) * (1 - τ) ^ (-3 / 2 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((1 - τ) ^ (-1 / 2 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hs)]
            norm_num
          linarith
        have hzE_s : z * E_layer τ x ≤ 24 ^ 4 * (1 - τ) ^ (3 / 2 : ℝ) := by
          have hdiv : 24 / z ^ 3 ≤ 24 / ((1 / 24 ^ 3 : ℝ) * (1 - τ) ^ (-3 / 2 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hzcube
          have heq : 24 / ((1 / 24 ^ 3 : ℝ) * (1 - τ) ^ (-3 / 2 : ℝ)) = 24 ^ 4 * (1 - τ) ^ (3 / 2 : ℝ) := by
            rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hs)]
            have hne : (1 - τ) ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
            field_simp [hne]
          linarith
        have hmain : (3 / 4 : ℝ) * (1 - τ)⁻¹ * (z * E_layer τ x) ≤ 1 / 8 := by
          have h1 := mul_le_mul_of_nonneg_left hzE_s (show (0 : ℝ) ≤ (3 / 4 : ℝ) * (1 - τ)⁻¹ by positivity)
          have hr : (1 - τ)⁻¹ * (1 - τ) ^ (3 / 2 : ℝ) = (1 - τ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_neg_one (1 - τ), ← Real.rpow_add hs]
            norm_num
          have h2 : (3 / 4 : ℝ) * (1 - τ)⁻¹ * (24 ^ 4 * (1 - τ) ^ (3 / 2 : ℝ)) =
              ((3 / 4 : ℝ) * 24 ^ 4) * (1 - τ) ^ (1 / 2 : ℝ) := by
            rw [show (3 / 4 : ℝ) * (1 - τ)⁻¹ * (24 ^ 4 * (1 - τ) ^ (3 / 2 : ℝ)) =
              ((3 / 4 : ℝ) * 24 ^ 4) * ((1 - τ)⁻¹ * (1 - τ) ^ (3 / 2 : ℝ)) by ring, hr]
          have hs_half : (1 - τ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ 22 := by
            rw [← δ₀_rpow_half]
            exact Real.rpow_le_rpow (le_of_lt hs) hs_le (by norm_num)
          have hnum : ((3 / 4 : ℝ) * 24 ^ 4) * (1 / 2 : ℝ) ^ 22 ≤ 1 / 8 := by norm_num
          have h3 : ((3 / 4 : ℝ) * 24 ^ 4) * (1 - τ) ^ (1 / 2 : ℝ) ≤ ((3 / 4 : ℝ) * 24 ^ 4) * (1 / 2 : ℝ) ^ 22 :=
            mul_le_mul_of_nonneg_left hs_half (by positivity)
          linarith
        have hdrop : E_layer τ x * ((3 / 16 : ℝ) * (1 - τ) ^ (-7 / 4 : ℝ) * (b τ - x) -
            (1 / 32 : ℝ) * (1 - τ) ^ (-3 / 2 : ℝ)) ≤
            E_layer τ x * ((3 / 16 : ℝ) * (1 - τ) ^ (-7 / 4 : ℝ) * (b τ - x)) := by
          have : 0 ≤ E_layer τ x * ((1 / 32 : ℝ) * (1 - τ) ^ (-3 / 2 : ℝ)) := by
            have := E_layer_pos τ x
            have := Real.rpow_pos_of_pos hs (-3 / 2 : ℝ)
            positivity
          linarith
        linarith)
    (fun x hx => by
      have hu_nn : 0 ≤ u_sol t₀ x := (u_sol_bounds (p := (t₀, x)) ⟨le_of_lt t₀_pos, t₀_lt_one, hx.2⟩).1
      by_cases hcut : x ≤ b₀ - 4 * δ₀ ^ (3 / 4 : ℝ) * Real.log 2
      · have hy0 : 0 ≤ b₀ - x := by dsimp [b₀]; linarith [hx.2]
        have hy3 : b₀ - x ≤ 3 := by rw [b₀_eq]; linarith [hx.1]
        have hu_lo := u_sol_t₀_linear_lower hy0 hy3
        rw [sub_sub_cancel] at hu_lo
        have hcmin_le : c_min ≤ u_sol t₀ x := by
          dsimp [c_min]
          have h1 : 4 * δ₀ ^ (3 / 4 : ℝ) * Real.log 2 ≤ b₀ - x := by linarith
          have := mul_le_mul_of_nonneg_left h1 (le_of_lt c₁_pos)
          linarith
        have hH_le : H_bar t₀ x ≤ c_min := by
          dsimp [H_bar]
          have hE := E_layer_pos t₀ x
          have hxsq : 0 ≤ x ^ 2 := sq_nonneg x
          nlinarith [c_min_pos]
        linarith
      · push Not at hcut
        have hH_neg : H_bar t₀ x ≤ 0 := by
          dsimp [H_bar, E_layer]
          have h1t : 1 - t₀ = δ₀ := by dsimp [t₀]; ring
          rw [h1t]
          have harg : -Real.log 2 < -(1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b t₀ - x) := by
            have hpow : δ₀ ^ (-3 / 4 : ℝ) * δ₀ ^ (3 / 4 : ℝ) = 1 := by
              rw [← Real.rpow_add δ₀_pos]; norm_num
            have h1 : b t₀ - x < 4 * δ₀ ^ (3 / 4 : ℝ) * Real.log 2 := by dsimp [b₀] at hcut; linarith
            have h2 := mul_lt_mul_of_pos_left h1
              (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (Real.rpow_pos_of_pos δ₀_pos (-3 / 4 : ℝ)))
            have h3 : (1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (4 * δ₀ ^ (3 / 4 : ℝ) * Real.log 2) = Real.log 2 := by
              rw [show (1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (4 * δ₀ ^ (3 / 4 : ℝ) * Real.log 2) =
                (δ₀ ^ (-3 / 4 : ℝ) * δ₀ ^ (3 / 4 : ℝ)) * Real.log 2 by ring, hpow, one_mul]
            linarith
          have hexp : (1 / 2 : ℝ) < Real.exp (-(1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b t₀ - x)) := by
            have h1 := Real.exp_lt_exp.mpr harg
            rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
            have h2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
            linarith
          have hxsq : 0 ≤ x ^ 2 := sq_nonneg x
          nlinarith [c_min_pos]
        linarith)
    (fun τ hτ => by
      have hu_nn : 0 ≤ u_sol τ (-2) :=
        (u_sol_bounds (p := (τ, -2)) ⟨(le_of_lt t₀_pos).trans hτ.1, lt_of_le_of_lt hτ.2 hT1,
          show (-2 : ℝ) ≤ b τ by linarith [b_pos (lt_of_le_of_lt hτ.2 hT1)]⟩).1
      have hH_le : H_bar τ (-2) ≤ 0 := by
        dsimp [H_bar]
        have hE := E_layer_pos τ (-2)
        have hd : 0 ≤ τ - t₀ := by linarith [hτ.1]
        nlinarith [c_min_pos]
      linarith)
    (fun τ hτ => by
      rw [u_sol_boundary]
      dsimp [H_bar, E_layer]
      rw [sub_self, mul_zero, Real.exp_zero]
      have hd : 0 ≤ τ - t₀ := by linarith [hτ.1]
      have hsq : 0 ≤ (b τ) ^ 2 := sq_nonneg _
      nlinarith [c_min_pos])
  have hval := hcmp t ⟨ht0, htT⟩ ((5 / 6 : ℝ) * b t)
    ⟨by linarith [b_pos ht1], by linarith [b_pos ht1]⟩
  suffices hH_ge : c_min / 2 ≤ H_bar t ((5 / 6 : ℝ) * b t) by linarith
  dsimp [H_bar, E_layer]
  have hs : 0 < 1 - t := by linarith
  have hs_le : 1 - t ≤ δ₀ := by dsimp [t₀] at ht0; linarith
  let z : ℝ := (1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * (b t - (5 / 6 : ℝ) * b t)
  have hz_eq : -(1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * (b t - (5 / 6 : ℝ) * b t) = -z := by dsimp [z]; ring
  rw [hz_eq]
  have hz_ge : (16 : ℝ) ≤ z := by
    have hpow : (1 - t) ^ (-3 / 4 : ℝ) * b t = (1 - t) ^ (-1 / 2 : ℝ) := by
      dsimp [b]; rw [← Real.rpow_add hs]; norm_num
    have hz_s : z = (1 / 24 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) := by
      dsimp [z]
      rw [show (1 / 4 : ℝ) * (1 - t) ^ (-3 / 4 : ℝ) * (b t - (5 / 6 : ℝ) * b t) =
        (1 / 24 : ℝ) * ((1 - t) ^ (-3 / 4 : ℝ) * b t) by ring, hpow]
    rw [hz_s]
    have hinv : (2 : ℝ) ^ 22 ≤ (1 - t) ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hs)]
      have h1 : (1 - t) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ 22 := by
        rw [← δ₀_rpow_half]
        exact Real.rpow_le_rpow (le_of_lt hs) hs_le (by norm_num)
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos hs (1 / 2 : ℝ)) h1
      norm_num at h2 ⊢
      exact h2
    linarith
  have hE_le : Real.exp (-z) ≤ 1 / 16 := by
    rw [Real.exp_neg]
    have h1 : 16 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 16) h1
    norm_num at h2 ⊢
    exact h2
  have hb_le : b t ≤ b₀ := b_le_b_of_le ht0 ht1
  have hb_sq : ((5 / 6 : ℝ) * b t) ^ 2 ≤ 1 / 4 := by
    rw [b₀_eq] at hb_le
    have hpos := b_pos ht1
    nlinarith
  have hdt_le : 2 * (t - t₀) ≤ 1 / 4 := by
    dsimp [t₀, δ₀] at ht0 ⊢
    linarith
  nlinarith [c_min_pos]

/-- Barrier 3: `W(t, x) = η * (1 - E_layer(t, x))` on `[t₀, 1) × [(5/6) b t, b t]`. -/
noncomputable def η_bar : ℝ := min (c_min / 2) (4 * δ₀ ^ (3 / 4 : ℝ) * c₁)

lemma η_bar_pos : 0 < η_bar := by
  dsimp [η_bar]
  have h1 : 0 < c_min / 2 := by linarith [c_min_pos]
  have h2 : 0 < 4 * δ₀ ^ (3 / 4 : ℝ) * c₁ := by
    have := c₁_pos
    have := Real.rpow_pos_of_pos δ₀_pos (3 / 4 : ℝ)
    positivity
  exact lt_min h1 h2

noncomputable def W_bar (t x : ℝ) : ℝ := η_bar * (1 - E_layer t x)

lemma u_sol_ge_W_bar {t : ℝ} (ht0 : t₀ < t) (ht1 : t < 1) {x : ℝ}
    (hx1 : (5 / 6 : ℝ) * b t ≤ x) (hx2 : x ≤ b t) :
    W_bar t x ≤ u_sol t x := by
  have hcmp := parabolic_compare_u_sol (t₁ := t₀) (T := t) (le_of_lt t₀_pos) ht0 ht1
    (a := fun τ => (5 / 6 : ℝ) * b τ) (c := b)
    (continuousOn_const.mul (continuousOn_b.mono fun τ hτ => lt_of_le_of_lt hτ.2 ht1))
    (continuousOn_b.mono fun τ hτ => lt_of_le_of_lt hτ.2 ht1)
    (fun τ hτ => by linarith [b_pos (lt_of_le_of_lt hτ.2 ht1)])
    (fun _ _ => le_rfl)
    (v := W_bar)
    (by
      intro p hp
      have hp1 : p.1 < 1 := lt_of_le_of_lt hp.1.2 ht1
      have hsub : ContinuousAt (fun q : ℝ × ℝ => 1 - q.1) p := by fun_prop
      have hpow : ContinuousAt (fun q : ℝ × ℝ => (1 - q.1) ^ (-3 / 4 : ℝ)) p :=
        hsub.rpow_const (Or.inl (by linarith))
      have hb_c : ContinuousAt (fun q : ℝ × ℝ => b q.1) p :=
        ContinuousAt.comp (g := b) (f := fun q : ℝ × ℝ => q.1) (hasDerivAt_b hp1).continuousAt continuous_fst.continuousAt
      have hE_c : ContinuousAt (fun q : ℝ × ℝ => E_layer q.1 q.2) p := by
        dsimp [E_layer]
        exact Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul hpow).mul (hb_c.sub continuous_snd.continuousAt))
      exact (continuousAt_const.mul (continuousAt_const.sub hE_c)).continuousWithinAt)
    (fun τ hτ y _ =>
      ((differentiableAt_const (1 : ℝ)).sub (E_layer_hasDerivAt_t (x := y) (lt_of_le_of_lt hτ.2 ht1)).differentiableAt).const_mul η_bar)
    (fun τ hτ y _ => by
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 ht1
      have hdx_eq : deriv (W_bar τ) = fun z => -η_bar * deriv (E_layer τ) z := by
        funext z
        have hd := ((hasDerivAt_const z (1 : ℝ)).sub (E_layer_hasDerivAt_x (t := τ) (x := z))).const_mul η_bar
        have hval : deriv (W_bar τ) z = _ := hd.deriv
        rw [hval, (E_layer_hasDerivAt_x (t := τ) (x := z)).deriv]
        ring
      refine ⟨((differentiableAt_const (1 : ℝ)).sub (E_layer_hasDerivAt_x (t := τ) (x := y)).differentiableAt).const_mul η_bar, ?_⟩
      rw [hdx_eq]
      exact (E_layer_hasDerivAt_xx (x := y) hτ1).differentiableAt.const_mul (-η_bar))
    (fun τ hτ y hy => by
      have hτ1 : τ < 1 := lt_of_le_of_lt hτ.2 ht1
      have hdt : deriv (fun u => W_bar u y) τ = -η_bar * deriv (fun u => E_layer u y) τ := by
        have hd := ((hasDerivAt_const τ (1 : ℝ)).sub (E_layer_hasDerivAt_t (x := y) hτ1)).const_mul η_bar
        have hval : deriv (fun u => W_bar u y) τ = _ := hd.deriv
        rw [hval, (E_layer_hasDerivAt_t (x := y) hτ1).deriv]
        ring
      have hdx_eq : deriv (W_bar τ) = fun z => -η_bar * deriv (E_layer τ) z := by
        funext z
        have hd := ((hasDerivAt_const z (1 : ℝ)).sub (E_layer_hasDerivAt_x (t := τ) (x := z))).const_mul η_bar
        have hval : deriv (W_bar τ) z = _ := hd.deriv
        rw [hval, (E_layer_hasDerivAt_x (t := τ) (x := z)).deriv]
        ring
      have hdxx : deriv (deriv (W_bar τ)) y = -η_bar * deriv (deriv (E_layer τ)) y := by
        rw [hdx_eq]
        have hd := (E_layer_hasDerivAt_xx (x := y) hτ1).const_mul (-η_bar)
        rw [hd.deriv, (E_layer_hasDerivAt_xx (x := y) hτ1).deriv]
      rw [hdt, hdxx]
      have hfac : -η_bar * deriv (fun u => E_layer u y) τ -
          (1 / 2 : ℝ) * (-η_bar * deriv (deriv (E_layer τ)) y) =
          η_bar * (-deriv (fun u => E_layer u y) τ + (1 / 2 : ℝ) * deriv (deriv (E_layer τ)) y) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt η_bar_pos) (E_layer_pde_nonpos_near hτ1 (le_of_lt hy.1)))
    (fun y hy => by
      let z : ℝ := (1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b₀ - y)
      have h1t : 1 - t₀ = δ₀ := by dsimp [t₀]; ring
      have hW_le : W_bar t₀ y ≤ η_bar * z := by
        dsimp [W_bar, E_layer, z]
        rw [h1t]
        have harg : -(1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b t₀ - y) = -((1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b₀ - y)) := by
          dsimp [b₀]; ring
        rw [harg]
        have hexp : 1 - (1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b₀ - y) ≤
            Real.exp (-((1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b₀ - y))) := by
          linarith [Real.add_one_le_exp (-((1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b₀ - y)))]
        nlinarith [η_bar_pos]
      have hη_le : η_bar ≤ 4 * δ₀ ^ (3 / 4 : ℝ) * c₁ := min_le_right _ _
      have hz_nn : 0 ≤ z := by
        dsimp [z, b₀]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt δ₀_pos) _)) (by linarith [hy.2])
      have hpow : δ₀ ^ (3 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add δ₀_pos]; norm_num
      have hprod_le : η_bar * z ≤ c₁ * (b₀ - y) := by
        have h1 := mul_le_mul_of_nonneg_right hη_le hz_nn
        have h2 : (4 * δ₀ ^ (3 / 4 : ℝ) * c₁) * z = c₁ * (b₀ - y) := by
          dsimp [z]
          rw [show (4 * δ₀ ^ (3 / 4 : ℝ) * c₁) * ((1 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ) * (b₀ - y)) =
            (δ₀ ^ (3 / 4 : ℝ) * δ₀ ^ (-3 / 4 : ℝ)) * (c₁ * (b₀ - y)) by ring, hpow, one_mul]
        linarith
      have hy0 : 0 ≤ b₀ - y := by dsimp [b₀]; linarith [hy.2]
      have hy3 : b₀ - y ≤ 3 := by
        have hb₀_pos : 0 < b₀ := by rw [b₀_eq]; positivity
        have hb₀_le : b₀ ≤ 1 := by rw [b₀_eq]; norm_num
        dsimp [b₀] at hy ⊢
        linarith [hy.1]
      have hu_lo := u_sol_t₀_linear_lower hy0 hy3
      rw [sub_sub_cancel] at hu_lo
      linarith)
    (fun τ hτ => by
      have h1 : W_bar τ ((5 / 6 : ℝ) * b τ) ≤ η_bar := by
        dsimp [W_bar]
        nlinarith [η_bar_pos, E_layer_pos τ ((5 / 6 : ℝ) * b τ)]
      have h2 : η_bar ≤ c_min / 2 := min_le_left _ _
      have h3 := u_sol_ge_c_min_half hτ.1 (lt_of_le_of_lt hτ.2 ht1)
      linarith)
    (fun τ _ => by
      rw [u_sol_boundary]
      dsimp [W_bar, E_layer]
      rw [sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero])
  exact hcmp t ⟨le_of_lt ht0, le_rfl⟩ x ⟨hx1, hx2⟩

/-- Boundary gradient blowup: `|derivWithin (u_sol t) (Iic (b t)) (b t)| ≥ (η_bar / 4) * (1 - t)^(-3/4)`. -/
lemma u_sol_boundary_gradient_lower {t : ℝ} (ht0 : t₀ < t) (ht1 : t < 1) :
    (η_bar / 4) * (1 - t) ^ (-3 / 4 : ℝ) ≤
      |derivWithin (u_sol t) (Iic (b t)) (b t)| := by
  have hdiff_u : HasDerivWithinAt (u_sol t) (derivWithin (u_sol t) (Iic (b t)) (b t)) (Iic (b t)) (b t) :=
    (u_sol_differentiableWithinAt (lt_trans t₀_pos ht0) ht1).hasDerivWithinAt
  have hdiff_W : HasDerivAt (W_bar t) (-(η_bar / 4) * (1 - t) ^ (-3 / 4 : ℝ)) (b t) := by
    have hE := E_layer_hasDerivAt_x (t := t) (x := b t)
    have h1 := ((hasDerivAt_const (b t) (1 : ℝ)).sub hE).const_mul η_bar
    refine h1.congr_deriv ?_
    dsimp [E_layer]
    rw [sub_self, mul_zero, Real.exp_zero]
    ring
  have hlim_u : Tendsto (fun x => (u_sol t x - u_sol t (b t)) / (x - b t))
      (𝓝[<] (b t)) (𝓝 (derivWithin (u_sol t) (Iic (b t)) (b t))) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hdiff_u
    have hle : 𝓝[<] (b t) ≤ 𝓝[Iic (b t) \ {b t}] (b t) :=
      nhdsWithin_mono (b t) fun x hx => ⟨le_of_lt (mem_Iio.mp hx), ne_of_lt (mem_Iio.mp hx)⟩
    refine (h.mono_left hle).congr fun x => ?_
    simp [slope_def_field]
  have hlim_W : Tendsto (fun x => (W_bar t x - W_bar t (b t)) / (x - b t))
      (𝓝[<] (b t)) (𝓝 (-(η_bar / 4) * (1 - t) ^ (-3 / 4 : ℝ))) := by
    have h := hdiff_W.tendsto_slope
    have hle : 𝓝[<] (b t) ≤ 𝓝[≠] (b t) := nhdsWithin_mono (b t) fun x hx => ne_of_lt hx
    refine (h.mono_left hle).congr fun x => ?_
    simp [slope_def_field]
  have hle_ev : ∀ᶠ x in 𝓝[<] (b t),
      (u_sol t x - u_sol t (b t)) / (x - b t) ≤ (W_bar t x - W_bar t (b t)) / (x - b t) := by
    have hlt : (5 / 6 : ℝ) * b t < b t := by linarith [b_pos ht1]
    filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
    have hW_le := u_sol_ge_W_bar ht0 ht1 (le_of_lt hx.1) (le_of_lt hx.2)
    have hu0 : u_sol t (b t) = 0 := u_sol_boundary
    have hW0 : W_bar t (b t) = 0 := by
      dsimp [W_bar, E_layer]
      rw [sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero]
    rw [hu0, hW0, sub_zero, sub_zero, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right hW_le (inv_nonpos.mpr (by linarith [hx.2]))
  have hderiv_le : derivWithin (u_sol t) (Iic (b t)) (b t) ≤ -(η_bar / 4) * (1 - t) ^ (-3 / 4 : ℝ) :=
    le_of_tendsto_of_tendsto hlim_u hlim_W hle_ev
  have hneg := neg_le_abs (derivWithin (u_sol t) (Iic (b t)) (b t))
  linarith

/-- Main disproof of the proposed boundary gradient upper bound. -/
theorem main_disproof :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      OMA.S_mo_307473.IsInitialData f → OMA.S_mo_307473.IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (OMA.S_mo_307473.boundary α t)) (OMA.S_mo_307473.boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  intro hmain
  obtain ⟨C, δ, hC, hδ, hbd⟩ := hmain (1 / 4) (by norm_num) (by norm_num) f0 u_sol
    isInitialData_f0 isHeatSolution_u_sol
  let s : ℝ := min (δ₀ / 2) (min (δ / 2) ((η_bar / (8 * C)) ^ 2))
  have hs_pos : 0 < s := by
    have hη := η_bar_pos
    exact lt_min (by linarith [δ₀_pos]) (lt_min (by linarith) (by positivity))
  have hs_δ₀ : s < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith [δ₀_pos])
  have hs_δ : s < δ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hs_sq : s ≤ (η_bar / (8 * C)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  let t : ℝ := 1 - s
  have ht_t₀ : t₀ < t := by dsimp [t, t₀]; linarith
  have ht_0 : 0 < t := lt_trans t₀_pos ht_t₀
  have ht_1 : t < 1 := by dsimp [t]; linarith
  have h1t : 1 - t = s := by dsimp [t]; ring
  have hup := hbd t ⟨ht_0, ht_1⟩ (by rwa [h1t])
  have hlo := u_sol_boundary_gradient_lower ht_t₀ ht_1
  rw [← b_eq_boundary] at hup
  have hcomb : (η_bar / 4) * s ^ (-3 / 4 : ℝ) ≤ C * s ^ (-1 / 4 : ℝ) := by
    rw [h1t] at hlo hup
    have hexp : (1 / 4 : ℝ) - 1 / 2 = -1 / 4 := by norm_num
    rw [hexp] at hup
    exact hlo.trans hup
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg (le_of_lt hs_pos) (3 / 4 : ℝ))
  have hr1 : s ^ (-3 / 4 : ℝ) * s ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hs_pos]; norm_num
  have hr2 : s ^ (-1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) = s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs_pos]; norm_num
  have hclean : η_bar / 4 ≤ C * s ^ (1 / 2 : ℝ) := by
    rw [mul_assoc, hr1, mul_one, mul_assoc, hr2] at hmul
    exact hmul
  have hsqrt : s ^ (1 / 2 : ℝ) ≤ η_bar / (8 * C) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 := Real.sqrt_le_sqrt hs_sq
    rwa [Real.sqrt_sq (by have := η_bar_pos; positivity)] at h1
  have hC_lt : C * s ^ (1 / 2 : ℝ) ≤ η_bar / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hC)
    have h2 : C * (η_bar / (8 * C)) = η_bar / 8 := by field_simp [ne_of_gt hC]
    linarith
  linarith [η_bar_pos]

end MO307473

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307473.main) :=
  MO307473.main_disproof
