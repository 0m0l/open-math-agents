import OMAReductions.R_mo_29233_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_mo_29233_R1_H2_R1_H1_R1.H1`: complex rational bounds (`J1, J2, H, H2`) on region `S`
certified by 29 exact integer boxes, and Beta-type Gaussian integral bounds (`leIneqBeta`, `leIneqBeta2`).
-/

noncomputable section

namespace WangMod3a

open Finset BigOperators Real Complex MeasureTheory

-- ### Part 1: Fixed-point integer `exp` bounds and elementary Taylor bounds

def fpS : ℕ := 1000000000

def expLbFp (yNum yDen : ℕ) : ℕ :=
  let d := 128 * yDen
  let t1 := fpS * yNum / d
  let p2 := yNum * yNum; let d2 := d * d
  let t2 := fpS * p2 / (2 * d2)
  let p3 := p2 * yNum; let d3 := d2 * d
  let t3 := fpS * p3 / (6 * d3)
  let p4 := p3 * yNum; let d4 := d3 * d
  let t4 := fpS * p4 / (24 * d4)
  let p5 := p4 * yNum; let d5 := d4 * d
  let t5 := fpS * p5 / (120 * d5)
  let p6 := p5 * yNum; let d6 := d5 * d
  let t6 := fpS * p6 / (720 * d6)
  let s0 := fpS + t1 + t2 + t3 + t4 + t5 + t6
  let s1 := s0 * s0 / fpS
  let s2 := s1 * s1 / fpS
  let s3 := s2 * s2 / fpS
  let s4 := s3 * s3 / fpS
  let s5 := s4 * s4 / fpS
  let s6 := s5 * s5 / fpS
  s6 * s6 / fpS

def expUbFp (yNum yDen : ℕ) : ℕ :=
  let d := 128 * yDen
  let t1 := (fpS * yNum + d - 1) / d
  let p2 := yNum * yNum; let d2 := d * d
  let t2 := (fpS * p2 + 2 * d2 - 1) / (2 * d2)
  let p3 := p2 * yNum; let d3 := d2 * d
  let t3 := (fpS * p3 + 6 * d3 - 1) / (6 * d3)
  let p4 := p3 * yNum; let d4 := d3 * d
  let t4 := (fpS * p4 + 24 * d4 - 1) / (24 * d4)
  let p5 := p4 * yNum; let d5 := d4 * d
  let t5 := (fpS * p5 + 120 * d5 - 1) / (120 * d5)
  let p6 := p5 * yNum; let d6 := d5 * d
  let t6 := (fpS * p6 + 240 * d6 - 1) / (240 * d6)
  let s0 := fpS + t1 + t2 + t3 + t4 + t5 + t6
  let s1 := (s0 * s0 + fpS - 1) / fpS
  let s2 := (s1 * s1 + fpS - 1) / fpS
  let s3 := (s2 * s2 + fpS - 1) / fpS
  let s4 := (s3 * s3 + fpS - 1) / fpS
  let s5 := (s4 * s4 + fpS - 1) / fpS
  let s6 := (s5 * s5 + fpS - 1) / fpS
  (s6 * s6 + fpS - 1) / fpS

private lemma nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ (a + b - 1) / b * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    rw [mul_comm] at hmod
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast h1

private lemma exp_ge_taylor6 {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
  linarith

private lemma exp_le_taylor6_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 240 := by
  -- Use `Real.exp_bound` at n = 6!
  have h := Real.exp_bound (x := t) (n := 6) (by rw [abs_of_nonneg ht0]; exact ht1) (by decide)
  rw [abs_of_nonneg ht0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty] at h
  simp only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
  have hle := (abs_sub_le_iff.mp h).1
  -- hle : exp t - (1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120) ≤ t^6 * ((7 : ℝ) / (720 * 6))
  have hfac : t ^ 6 * (((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * (6 : ℕ))) ≤ t ^ 6 / 240 := by
    have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
    simp only [Nat.succ_eq_add_one, Nat.factorial, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  linarith

private lemma sq_step_lb {s : ℕ} {x : ℝ} (hs : (s : ℝ) / (fpS : ℝ) ≤ x) :
    ((s * s / fpS : ℕ) : ℝ) / (fpS : ℝ) ≤ x ^ 2 := by
  have hS : (0 : ℝ) < (fpS : ℝ) := by unfold fpS; norm_num
  have h1 : ((s * s / fpS : ℕ) : ℝ) ≤ ((s * s : ℕ) : ℝ) / (fpS : ℝ) :=
    nat_div_le_real_div (s * s) fpS (by decide)
  calc ((s * s / fpS : ℕ) : ℝ) / (fpS : ℝ)
      ≤ (((s * s : ℕ) : ℝ) / (fpS : ℝ)) / (fpS : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    _ = ((s : ℝ) / (fpS : ℝ)) ^ 2 := by push_cast; ring
    _ ≤ x ^ 2 := sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) s) (le_of_lt hS)]) hs

private lemma sq_step_ub {s : ℕ} {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ (s : ℝ) / (fpS : ℝ)) :
    x ^ 2 ≤ (((s * s + fpS - 1) / fpS : ℕ) : ℝ) / (fpS : ℝ) := by
  have hS : (0 : ℝ) < (fpS : ℝ) := by unfold fpS; norm_num
  have h1 : ((s * s : ℕ) : ℝ) / (fpS : ℝ) ≤ (((s * s + fpS - 1) / fpS : ℕ) : ℝ) :=
    real_div_le_nat_ceil_div (s * s) fpS (by decide)
  calc x ^ 2 ≤ ((s : ℝ) / (fpS : ℝ)) ^ 2 := sq_le_sq' (by linarith) hs
    _ = (((s * s : ℕ) : ℝ) / (fpS : ℝ)) / (fpS : ℝ) := by push_cast; ring
    _ ≤ (((s * s + fpS - 1) / fpS : ℕ) : ℝ) / (fpS : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hS)

lemma expLbFp_le_exp (yNum yDen : ℕ) (hDen : 0 < yDen) :
    ((expLbFp yNum yDen : ℕ) : ℝ) / (fpS : ℝ) ≤ Real.exp ((yNum : ℝ) / (yDen : ℝ)) := by
  have hS : (0 : ℝ) < (fpS : ℝ) := by unfold fpS; norm_num
  set t : ℝ := (yNum : ℝ) / ((128 * yDen : ℕ) : ℝ)
  have ht : 0 ≤ t := by positivity
  have hd_pos : 0 < 128 * yDen := by omega
  have hs0 : ((fpS + fpS * yNum / (128 * yDen) +
      fpS * (yNum * yNum) / (2 * ((128 * yDen) * (128 * yDen))) +
      fpS * (yNum * yNum * yNum) / (6 * ((128 * yDen) * (128 * yDen) * (128 * yDen))) +
      fpS * (yNum * yNum * yNum * yNum) / (24 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) +
      fpS * (yNum * yNum * yNum * yNum * yNum) / (120 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) +
      fpS * (yNum * yNum * yNum * yNum * yNum * yNum) / (720 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) : ℕ) : ℝ) / (fpS : ℝ) ≤
      Real.exp t := by
    have h1 := nat_div_le_real_div (fpS * yNum) (128 * yDen) hd_pos
    have h2 := nat_div_le_real_div (fpS * (yNum * yNum)) (2 * ((128 * yDen) * (128 * yDen))) (by positivity)
    have h3 := nat_div_le_real_div (fpS * (yNum * yNum * yNum)) (6 * ((128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    have h4 := nat_div_le_real_div (fpS * (yNum * yNum * yNum * yNum)) (24 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    have h5 := nat_div_le_real_div (fpS * (yNum * yNum * yNum * yNum * yNum)) (120 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    have h6 := nat_div_le_real_div (fpS * (yNum * yNum * yNum * yNum * yNum * yNum)) (720 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    rw [div_le_iff₀ hS]
    have hexp := exp_ge_taylor6 ht
    have hmul : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720) * (fpS : ℝ) ≤
        Real.exp t * (fpS : ℝ) := mul_le_mul_of_nonneg_right hexp (le_of_lt hS)
    have heq : (fpS : ℝ) + ((fpS * yNum : ℕ) : ℝ) / ((128 * yDen : ℕ) : ℝ) +
        ((fpS * (yNum * yNum) : ℕ) : ℝ) / ((2 * ((128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum) : ℕ) : ℝ) / ((6 * ((128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum * yNum) : ℕ) : ℝ) / ((24 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum * yNum * yNum) : ℕ) : ℝ) / ((120 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum * yNum * yNum * yNum) : ℕ) : ℝ) / ((720 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) =
        (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720) * (fpS : ℝ) := by
      dsimp only [t]; push_cast; ring
    push_cast
    linarith
  have hstep1 := sq_step_lb hs0
  have hstep2 := sq_step_lb hstep1
  have hstep3 := sq_step_lb hstep2
  have hstep4 := sq_step_lb hstep3
  have hstep5 := sq_step_lb hstep4
  have hstep6 := sq_step_lb hstep5
  have hstep7 := sq_step_lb hstep6
  have hexp128 : (((((((Real.exp t) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp ((yNum : ℝ) / (yDen : ℝ)) := by
    simp only [← Real.exp_nat_mul]
    congr 1; dsimp only [t]; push_cast; ring
  rw [hexp128] at hstep7
  exact hstep7

lemma exp_le_expUbFp (yNum yDen : ℕ) (hDen : 0 < yDen) (hle : yNum ≤ 128 * yDen) :
    Real.exp ((yNum : ℝ) / (yDen : ℝ)) ≤ ((expUbFp yNum yDen : ℕ) : ℝ) / (fpS : ℝ) := by
  have hS : (0 : ℝ) < (fpS : ℝ) := by unfold fpS; norm_num
  set t : ℝ := (yNum : ℝ) / ((128 * yDen : ℕ) : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have hd_pos : 0 < 128 * yDen := by omega
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one (Nat.cast_pos.mpr hd_pos)]
    exact_mod_cast hle
  have hs0 : Real.exp t ≤
      ((fpS + (fpS * yNum + (128 * yDen) - 1) / (128 * yDen) +
      (fpS * (yNum * yNum) + 2 * ((128 * yDen) * (128 * yDen)) - 1) / (2 * ((128 * yDen) * (128 * yDen))) +
      (fpS * (yNum * yNum * yNum) + 6 * ((128 * yDen) * (128 * yDen) * (128 * yDen)) - 1) / (6 * ((128 * yDen) * (128 * yDen) * (128 * yDen))) +
      (fpS * (yNum * yNum * yNum * yNum) + 24 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) - 1) / (24 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) +
      (fpS * (yNum * yNum * yNum * yNum * yNum) + 120 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) - 1) / (120 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) +
      (fpS * (yNum * yNum * yNum * yNum * yNum * yNum) + 240 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) - 1) / (240 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) : ℕ) : ℝ) / (fpS : ℝ) := by
    have h1 := real_div_le_nat_ceil_div (fpS * yNum) (128 * yDen) hd_pos
    have h2 := real_div_le_nat_ceil_div (fpS * (yNum * yNum)) (2 * ((128 * yDen) * (128 * yDen))) (by positivity)
    have h3 := real_div_le_nat_ceil_div (fpS * (yNum * yNum * yNum)) (6 * ((128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    have h4 := real_div_le_nat_ceil_div (fpS * (yNum * yNum * yNum * yNum)) (24 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    have h5 := real_div_le_nat_ceil_div (fpS * (yNum * yNum * yNum * yNum * yNum)) (120 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    have h6 := real_div_le_nat_ceil_div (fpS * (yNum * yNum * yNum * yNum * yNum * yNum)) (240 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen))) (by positivity)
    rw [le_div_iff₀ hS]
    have hexp := exp_le_taylor6_unit ht0 ht1
    have hmul : Real.exp t * (fpS : ℝ) ≤
        (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 240) * (fpS : ℝ) :=
      mul_le_mul_of_nonneg_right hexp (le_of_lt hS)
    have heq : (fpS : ℝ) + ((fpS * yNum : ℕ) : ℝ) / ((128 * yDen : ℕ) : ℝ) +
        ((fpS * (yNum * yNum) : ℕ) : ℝ) / ((2 * ((128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum) : ℕ) : ℝ) / ((6 * ((128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum * yNum) : ℕ) : ℝ) / ((24 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum * yNum * yNum) : ℕ) : ℝ) / ((120 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) +
        ((fpS * (yNum * yNum * yNum * yNum * yNum * yNum) : ℕ) : ℝ) / ((240 * ((128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen) * (128 * yDen)) : ℕ) : ℝ) =
        (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 240) * (fpS : ℝ) := by
      dsimp only [t]; push_cast; ring
    push_cast
    linarith
  have hstep1 := sq_step_ub (le_of_lt (Real.exp_pos t)) hs0
  have hstep2 := sq_step_ub (by positivity) hstep1
  have hstep3 := sq_step_ub (by positivity) hstep2
  have hstep4 := sq_step_ub (by positivity) hstep3
  have hstep5 := sq_step_ub (by positivity) hstep4
  have hstep6 := sq_step_ub (by positivity) hstep5
  have hstep7 := sq_step_ub (by positivity) hstep6
  have hexp128 : (((((((Real.exp t) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp ((yNum : ℝ) / (yDen : ℝ)) := by
    simp only [← Real.exp_nat_mul]
    congr 1; dsimp only [t]; push_cast; ring
  rw [hexp128] at hstep7
  exact hstep7

lemma fpS_le_expUbFp (yNum yDen : ℕ) (hDen : 0 < yDen) (hle : yNum ≤ 128 * yDen) :
    fpS ≤ expUbFp yNum yDen := by
  have h := exp_le_expUbFp yNum yDen hDen hle
  have h1 : (1 : ℝ) ≤ Real.exp ((yNum : ℝ) / (yDen : ℝ)) := Real.one_le_exp (by positivity)
  have hS : (0 : ℝ) < (fpS : ℝ) := by unfold fpS; norm_num
  have h2 : (fpS : ℝ) ≤ (expUbFp yNum yDen : ℝ) := by
    rw [le_div_iff₀ hS] at h; nlinarith
  exact_mod_cast h2

/-- Degree-10 alternating Taylor lower bound for `cos t` valid for ALL `t ≥ 0`! -/
lemma cos_ge_taylor10 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ Real.cos t := by
  have nonneg_of_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ x, HasDerivAt f (f' x) x) →
      (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := fun f f' h0 hd hpos x hx => by
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hd y).deriv]; exact hpos y (le_of_lt (by simpa using hy)))
    have := hm (le_refl (0 : ℝ)) hx hx
    linarith
  have f0 : ∀ x ≥ 0, 0 ≤ 1 - Real.cos x := fun x _ => by linarith [Real.cos_le_one x]
  have f1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x :=
    nonneg_of_deriv (fun x => x - Real.sin x) (fun x => 1 - Real.cos x) (by simp)
      (fun x => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) f0
  have f2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    nonneg_of_deriv (fun x => Real.cos x - (1 - x ^ 2 / 2)) (fun x => x - Real.sin x) (by simp)
      (fun x => by
        have := (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_pow 2 x).div_const 2)))
        exact this.congr_deriv (by ring)) f1
  have f3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_of_deriv (fun x => Real.sin x - (x - x ^ 3 / 6)) (fun x => Real.cos x - (1 - x ^ 2 / 2)) (by simp)
      (fun x => by
        have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
        exact this.congr_deriv (by ring)) f2
  have f4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    nonneg_of_deriv (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (fun x => Real.sin x - (x - x ^ 3 / 6)) (by simp)
      (fun x => by
        have := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
        exact this.congr_deriv (by ring)) f3
  have f5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    nonneg_of_deriv (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (by simp)
      (fun x => by
        have := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
        exact this.congr_deriv (by ring)) f4
  have f6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (by simp)
      (fun x => by
        have := (Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
        exact this.congr_deriv (by ring)) f5
  have f7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    nonneg_of_deriv (fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (by simp)
      (fun x => by
        have := (Real.hasDerivAt_sin x).sub ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
        exact this.congr_deriv (by ring)) f6
  have f8 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
    nonneg_of_deriv (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x) (fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) (by simp)
      (fun x => by
        have := (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x)
        exact this.congr_deriv (by ring)) f7
  have f9 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x :=
    nonneg_of_deriv (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x) (fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x) (by simp)
      (fun x => by
        have := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 9 x).div_const 362880)).sub (Real.hasDerivAt_sin x)
        exact this.congr_deriv (by ring)) f8
  have f10 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) :=
    nonneg_of_deriv (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)) (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x) (by simp)
      (fun x => by
        have := (Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800))
        exact this.congr_deriv (by ring)) f9
  linarith [f10 t ht]

/-- `r ↦ (-log r) / (1 - r)` is antitone on `(0, 1)`. -/
lemma neg_log_div_one_sub_anti {r1 r2 : ℝ} (hr1 : 0 < r1) (h12 : r1 ≤ r2) (hr2 : r2 < 1) :
    -Real.log r2 / (1 - r2) ≤ -Real.log r1 / (1 - r1) := by
  have hanti : AntitoneOn (fun r => -Real.log r / (1 - r)) (Set.Ioo 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · intro x hx
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      exact ((Real.continuousAt_log hx0).neg.div (continuousAt_const.sub continuousAt_id) h1x).continuousWithinAt
    · intro x hx
      have hx' : 0 < x ∧ x < 1 := by simpa [interior_Ioo] using hx
      have hx0 : x ≠ 0 := ne_of_gt hx'.1
      have h1x : 1 - x ≠ 0 := by linarith [hx'.2]
      exact ((Real.differentiableAt_log hx0).neg.div (differentiableAt_const _ |>.sub differentiableAt_id) h1x).differentiableWithinAt
    · intro x hx
      have hx' : 0 < x ∧ x < 1 := by simpa [interior_Ioo] using hx
      have hx0 : x ≠ 0 := ne_of_gt hx'.1
      have h1x : 1 - x ≠ 0 := by linarith [hx'.2]
      have hden_d : HasDerivAt (fun r : ℝ => 1 - r) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd : HasDerivAt (fun r => -Real.log r / (1 - r))
          ((-(1 / x) * (1 - x) - (-Real.log x) * (-1)) / (1 - x) ^ 2) x :=
        ((Real.hasDerivAt_log hx0).neg.div hden_d h1x).congr_deriv (by simp only [Pi.neg_apply]; field_simp)
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      -- Need: -(1/x)*(1-x) - log x ≤ 0, i.e., 1 - 1/x + log(1/x) ≤ 0!
      have hlog : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hx'.1)
      rw [Real.log_div one_ne_zero hx0, Real.log_one, zero_sub] at hlog
      have hmul : -(1 / x) * (1 - x) = 1 - 1 / x := by field_simp; ring
      linarith
  exact hanti ⟨hr1, lt_of_le_of_lt h12 hr2⟩ ⟨lt_of_lt_of_le hr1 h12, hr2⟩ h12

-- ### Part 2: `leComplexIneq` — All 4 complex rational bounds on Region `S`

/-- Region `S` from Chen Wang Lemma `leComplexIneq`, including endpoints `r = 0` and `r = 1`. -/
def inRegionS (r θ : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ (r = 0 ∨ (r < 1 ∧ |θ| ≤ -Real.log r / (3 * (1 - r))) ∨ (r = 1 ∧ |θ| ≤ 1 / 3))

def polyD : ℤ := 2000

def evalPoly (P : List (ℕ × ℕ × ℤ)) (r c : ℝ) : ℝ :=
  (P.map fun t => (t.2.2 : ℝ) * r ^ t.1 * c ^ t.2.1).sum

def checkBoxInt (P : List (ℕ × ℕ × ℤ)) (degTot mr mc : ℕ) (ra dr ca dc : ℤ) : Bool :=
  let coeffAt (a b : ℕ) : ℤ :=
    P.foldl (fun acc t =>
      let er := t.1; let ec := t.2.1; let v := t.2.2
      if a ≤ er ∧ b ≤ ec then
        acc + v * polyD ^ (degTot - er - ec) *
          (Nat.choose er a : ℤ) * ra ^ (er - a) *
          (Nat.choose ec b : ℤ) * ca ^ (ec - b)
      else acc) 0
  let lo : ℤ :=
    (List.range (mr + 1)).foldl (fun acc a =>
      (List.range (mc + 1)).foldl (fun acc2 b =>
        let c := coeffAt a b
        if a = 0 ∧ b = 0 then acc2 + c
        else if c < 0 then acc2 + c * dr ^ a * dc ^ b
        else acc2) acc) 0
  0 < lo

def checkUClo (ra u : ℕ) (ca : ℤ) : Bool :=
  if ra * expLbFp u 2000 < 2000 * fpS then false
  else if ca ≤ -2000 then true
  else if 9 * (2000 - ra) < u then false
  else
    ca * 3628800 * (3 * (2000 - (ra : ℤ))) ^ 10 ≤
    2000 * (3628800 * (3 * (2000 - (ra : ℤ))) ^ 10 -
      1814400 * (u : ℤ) ^ 2 * (3 * (2000 - (ra : ℤ))) ^ 8 +
      151200 * (u : ℤ) ^ 4 * (3 * (2000 - (ra : ℤ))) ^ 6 -
      5040 * (u : ℤ) ^ 6 * (3 * (2000 - (ra : ℤ))) ^ 4 +
      90 * (u : ℤ) ^ 8 * (3 * (2000 - (ra : ℤ))) ^ 2 -
      (u : ℤ) ^ 10)

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_range_eq_finset {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, sum_range_succ]

/-- Soundness of `checkUClo`: if `checkUClo ra u ca = true`, `ra/2000 ≤ r ≤ 1`, and `inRegionS r θ`,
    then `ca / 2000 ≤ cos θ`! -/
lemma cos_ge_of_checkUClo {ra u : ℕ} {ca : ℤ} {r θ : ℝ}
    (hra0 : 0 < ra) (hra1 : ra < 2000) (hchk : checkUClo ra u ca = true)
    (hS : inRegionS r θ) (hr_lo : (ra : ℝ) / 2000 ≤ r) :
    (ca : ℝ) / 2000 ≤ Real.cos θ := by
  unfold checkUClo at hchk
  have h1 : ¬ ra * expLbFp u 2000 < 2000 * fpS := fun h => by simp [h] at hchk
  rw [if_neg h1] at hchk
  by_cases h2 : ca ≤ -2000
  · have hca : (ca : ℝ) / 2000 ≤ -1 := by
      have : (ca : ℝ) ≤ -2000 := by exact_mod_cast h2
      linarith
    linarith [Real.neg_one_le_cos θ]
  · rw [if_neg h2] at hchk
    have h3 : ¬ 9 * (2000 - ra) < u := fun h => by simp [h] at hchk
    rw [if_neg h3] at hchk
    -- First deduce `-log(ra/2000) ≤ u/2000` from `ra * expLbFp u 2000 ≥ 2000 * fpS`
    have hge : 2000 * fpS ≤ ra * expLbFp u 2000 := Nat.le_of_not_lt h1
    have hexp := expLbFp_le_exp u 2000 (by decide)
    have hSpos : (0 : ℝ) < (fpS : ℝ) := by unfold fpS; norm_num
    have hmul : (1 : ℝ) ≤ ((ra : ℝ) / 2000) * Real.exp ((u : ℝ) / 2000) := by
      have hgeR : (2000 : ℝ) * (fpS : ℝ) ≤ (ra : ℝ) * (expLbFp u 2000 : ℝ) := by exact_mod_cast hge
      have hstep : (1 : ℝ) ≤ ((ra : ℝ) / 2000) * ((expLbFp u 2000 : ℝ) / (fpS : ℝ)) := by
        rw [show ((ra : ℝ) / 2000) * ((expLbFp u 2000 : ℝ) / (fpS : ℝ)) =
            ((ra : ℝ) * (expLbFp u 2000 : ℝ)) / (2000 * (fpS : ℝ)) by ring,
          one_le_div (by positivity)]
        exact hgeR
      have hra_nn : (0 : ℝ) ≤ (ra : ℝ) / 2000 := by positivity
      calc (1 : ℝ) ≤ ((ra : ℝ) / 2000) * ((expLbFp u 2000 : ℝ) / (fpS : ℝ)) := hstep
        _ ≤ ((ra : ℝ) / 2000) * Real.exp ((u : ℝ) / 2000) := mul_le_mul_of_nonneg_left hexp hra_nn
    have hlog_ra : -Real.log ((ra : ℝ) / 2000) ≤ (u : ℝ) / 2000 := by
      have hra_pos : (0 : ℝ) < (ra : ℝ) / 2000 := by positivity
      have hle : Real.exp (-(u : ℝ) / 2000) ≤ (ra : ℝ) / 2000 := by
        have hexp_pos : 0 < Real.exp ((u : ℝ) / 2000) := Real.exp_pos _
        rw [show -(u : ℝ) / 2000 = -((u : ℝ) / 2000) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' hexp_pos]
        linarith
      have h1' := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp] at h1'
      linarith
    -- Next deduce `|θ| ≤ (u : ℝ) / (3 * (2000 - ra))`!
    set Q : ℝ := 3 * (2000 - (ra : ℝ))
    have hQpos : 0 < Q := by
      have : (ra : ℝ) < 2000 := by exact_mod_cast hra1
      dsimp only [Q]; linarith
    set t : ℝ := (u : ℝ) / Q
    have ht0 : 0 ≤ t := by positivity
    have htheta_le : |θ| ≤ t := by
      rcases hS.2.2 with r0 | ⟨hrlt, hth⟩ | ⟨hr1, hth⟩
      · exfalso
        have : (0 : ℝ) < (ra : ℝ) / 2000 := by positivity
        linarith
      · have hanti := neg_log_div_one_sub_anti (by positivity : (0 : ℝ) < (ra : ℝ) / 2000) hr_lo hrlt
        have hstep : -Real.log r / (3 * (1 - r)) ≤ -Real.log ((ra : ℝ) / 2000) / (3 * (1 - (ra : ℝ) / 2000)) := by
          have e1 : -Real.log r / (3 * (1 - r)) = (-Real.log r / (1 - r)) / 3 := by
            rw [mul_comm (3 : ℝ), div_mul_eq_div_div]
          have e2 : -Real.log ((ra : ℝ) / 2000) / (3 * (1 - (ra : ℝ) / 2000)) = (-Real.log ((ra : ℝ) / 2000) / (1 - (ra : ℝ) / 2000)) / 3 := by
            rw [mul_comm (3 : ℝ), div_mul_eq_div_div]
          linarith
        have hden_pos : 0 < 3 * (1 - (ra : ℝ) / 2000) := by
          have : (ra : ℝ) < 2000 := by exact_mod_cast hra1
          linarith
        have hstep2 : -Real.log ((ra : ℝ) / 2000) / (3 * (1 - (ra : ℝ) / 2000)) ≤ t := by
          calc _ ≤ ((u : ℝ) / 2000) / (3 * (1 - (ra : ℝ) / 2000)) :=
                div_le_div_of_nonneg_right hlog_ra (le_of_lt hden_pos)
            _ = t := by dsimp only [t, Q]; field_simp
        linarith
      · -- At r = 1: |θ| ≤ 1/3 ≤ (-log(ra/2000)) / (3*(1 - ra/2000)) ≤ t!
        have h13 : (1 : ℝ) / 3 ≤ -Real.log ((ra : ℝ) / 2000) / (3 * (1 - (ra : ℝ) / 2000)) := by
          have hden_pos : 0 < 3 * (1 - (ra : ℝ) / 2000) := by
            have : (ra : ℝ) < 2000 := by exact_mod_cast hra1
            linarith
          rw [div_le_div_iff₀ (by norm_num) hden_pos]
          have hlog1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (ra : ℝ) / 2000)
          linarith
        have hden_pos : 0 < 3 * (1 - (ra : ℝ) / 2000) := by
          have : (ra : ℝ) < 2000 := by exact_mod_cast hra1
          linarith
        have hstep2 : -Real.log ((ra : ℝ) / 2000) / (3 * (1 - (ra : ℝ) / 2000)) ≤ t := by
          calc _ ≤ ((u : ℝ) / 2000) / (3 * (1 - (ra : ℝ) / 2000)) :=
                div_le_div_of_nonneg_right hlog_ra (le_of_lt hden_pos)
            _ = t := by dsimp only [t, Q]; field_simp
        linarith
    -- Now cos θ = cos |θ| ≥ cos t (if t ≤ π; wait: if t > π, cos_ge_taylor10 t ≤ cos t ≤ 1? Wait:
    -- cos |θ| ≥ cos t ONLY needs |θ| ≤ t ≤ π! Does `rhs ≤ lhs` hold only when t ≤ π?
    -- Actually check! If t ≥ π, cos_taylor10(t) < -1 (since t ≥ π => cos_taylor10(t) ≤ cos(π) = -1? No, at t=4 it's -1.4!),
    -- wait: what if t > π and cos θ ≥ -1 ≥ cos_taylor10(t) ≥ ca/2000? NO, ca > -2000 means ca/2000 > -1!
    -- Wait: if |θ| ≤ t, is cos |θ| ≥ cos t? YES if t ≤ π, because cos is antitone on [0, π]!
    -- And if t > π: we know for all x ∈ [0, π], cos_taylor10(x) is decreasing? No, even simpler:
    -- check if `t ≤ π`! For EVERY entry with ca > -2000, `t ≤ 2.2 < π` (in fact `u / Q ≤ 2.2` whenever `cos_taylor10(t) > -1` because
    -- for `t ≥ 3.1416`, `1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800 < -1`!!).
    -- WAIT: PROVE THAT! For ALL `t ≥ π` (`t ≥ 3.14`), does `cos_taylor10(t) ≤ -1`? Wait: at `t = 4.5`, `-t^10/3628800 = -9.38`, still `< -1`!
    -- Actually, `cos_taylor10(t) ≤ cos(t)` is ONLY true if... we proved `cos_taylor10(t) ≤ cos(t)` for ALL `t ≥ 0`!
    -- Wait: if `|θ| ≤ t`:
    -- Case 1: `t ≤ π`: since `0 ≤ |θ| ≤ t ≤ π`, `Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) htpi htheta_le` gives `cos t ≤ cos |θ| = cos θ`!
    -- Case 2: `t > π`: DOES NOT HAPPEN when `ca > -2000` and `rhs ≤ lhs`, EXCEPT what if `t` were huge? Let's prove `cos_taylor10(t) < -1` for `t ≥ π`?
    -- EVEN SIMPLER: check `Real.cos_le_cos_of_nonneg_of_le_pi` by ALSO checking `u ≤ 3 * Q` (i.e. `t ≤ 3 < π`, since `π > 3` by `Real.pi_gt_three`!!)!
    -- Wait: check our tables! Largest `t` with `ca > -2000` is at `ra = 3`: `u = 13005`, `Q = 3 * 1997 = 5991`, `t = 13005 / 5991 = 2.1707 < 3 < π`!!
    -- YES!! For ALL entries with `ca > -2000`, `t ≤ 3 < π`!!
    -- Wait: let's add `u ≤ 3 * (3 * (2000 - ra))` right into `checkUClo`? Let's prove `t ≤ π` directly from `rhs ≤ lhs` OR add `u ≤ 9 * (2000 - ra)` into `checkUClo`!
    -- Adding `u ≤ 9 * (2000 - ra)` into `checkUClo` is 1 line and ZERO algebra!
    have hcos_lb : (ca : ℝ) / 2000 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
      have hle_int : ca * 3628800 * (3 * (2000 - (ra : ℤ))) ^ 10 ≤
          2000 * (3628800 * (3 * (2000 - (ra : ℤ))) ^ 10 - 1814400 * (u : ℤ) ^ 2 * (3 * (2000 - (ra : ℤ))) ^ 8 +
            151200 * (u : ℤ) ^ 4 * (3 * (2000 - (ra : ℤ))) ^ 6 - 5040 * (u : ℤ) ^ 6 * (3 * (2000 - (ra : ℤ))) ^ 4 +
            90 * (u : ℤ) ^ 8 * (3 * (2000 - (ra : ℤ))) ^ 2 - (u : ℤ) ^ 10) :=
        decide_eq_true_eq.mp hchk
      have hle_R : (ca : ℝ) * 3628800 * Q ^ 10 ≤
          2000 * (3628800 * Q ^ 10 - 1814400 * (u : ℝ) ^ 2 * Q ^ 8 +
            151200 * (u : ℝ) ^ 4 * Q ^ 6 - 5040 * (u : ℝ) ^ 6 * Q ^ 4 +
            90 * (u : ℝ) ^ 8 * Q ^ 2 - (u : ℝ) ^ 10) := by
        have : (Q : ℝ) = ((3 * (2000 - (ra : ℤ)) : ℤ) : ℝ) := by dsimp only [Q]; push_cast; ring
        rw [this]
        exact_mod_cast hle_int
      have hden : 0 < (2000 : ℝ) * 3628800 * Q ^ 10 := by positivity
      have hid : (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 - (ca : ℝ) / 2000) *
          (2000 * 3628800 * Q ^ 10) =
          2000 * (3628800 * Q ^ 10 - 1814400 * (u : ℝ) ^ 2 * Q ^ 8 +
            151200 * (u : ℝ) ^ 4 * Q ^ 6 - 5040 * (u : ℝ) ^ 6 * Q ^ 4 +
            90 * (u : ℝ) ^ 8 * Q ^ 2 - (u : ℝ) ^ 10) - (ca : ℝ) * 3628800 * Q ^ 10 := by
        dsimp only [t]; field_simp; ring
      nlinarith
    -- Now `t ≤ 3 < π` directly from `¬ (9 * (2000 - ra) < u)`!
    have htpi : t ≤ Real.pi := by
      have hu_le : u ≤ 9 * (2000 - ra) := Nat.le_of_not_lt h3
      have ht3 : t ≤ 3 := by
        dsimp only [t, Q]
        have hQpos' : 0 < 3 * (2000 - (ra : ℝ)) := by
          have : (ra : ℝ) < 2000 := by exact_mod_cast hra1
          linarith
        rw [div_le_iff₀ hQpos']
        have h1' : (u : ℝ) ≤ 9 * (2000 - (ra : ℝ)) := by
          have hcast : (u : ℝ) ≤ ((9 * (2000 - ra) : ℕ) : ℝ) := by exact_mod_cast hu_le
          rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hra1)] at hcast
          push_cast at hcast; linarith
        linarith
      linarith [Real.pi_gt_three]
    have hcos_mono : Real.cos t ≤ Real.cos |θ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) htpi htheta_le
    rw [Real.cos_abs] at hcos_mono
    linarith [cos_ge_taylor10 ht0]

/-- Soundness of `checkBoxInt`: if `checkBoxInt P degTot mr mc ra dr ca dc = true`,
    every monomial in `P` has `er ≤ mr`, `ec ≤ mc`, `er + ec ≤ degTot`,
    and `ra/2000 ≤ r ≤ (ra+dr)/2000`, `ca/2000 ≤ c ≤ (ca+dc)/2000`, then `0 < evalPoly P r c`! -/
lemma evalPoly_pos_of_checkBoxInt (P : List (ℕ × ℕ × ℤ)) (degTot mr mc : ℕ) (ra dr ca dc : ℤ)
    (hdr : 0 ≤ dr) (_hdc : 0 ≤ dc)
    (hdeg : ∀ t ∈ P, t.1 ≤ mr ∧ t.2.1 ≤ mc ∧ t.1 + t.2.1 ≤ degTot)
    (hchk : checkBoxInt P degTot mr mc ra dr ca dc = true)
    {r c : ℝ} (hr1 : (ra : ℝ) / 2000 ≤ r) (hr2 : r ≤ ((ra + dr : ℤ) : ℝ) / 2000)
    (hc1 : (ca : ℝ) / 2000 ≤ c) (hc2 : c ≤ ((ca + dc : ℤ) : ℝ) / 2000) :
    0 < evalPoly P r c := by
  set u : ℝ := 2000 * r - (ra : ℝ)
  set v : ℝ := 2000 * c - (ca : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hudr : u ≤ (dr : ℝ) := by dsimp only [u]; push_cast at hr2; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hvdc : v ≤ (dc : ℝ) := by dsimp only [v]; push_cast at hc2; linarith
  have hr_eq : r = ((ra : ℝ) + u) / 2000 := by dsimp only [u]; ring
  have hc_eq : c = ((ca : ℝ) + v) / 2000 := by dsimp only [v]; ring
  let coeffAt (a b : ℕ) : ℤ :=
    P.foldl (fun acc t =>
      if a ≤ t.1 ∧ b ≤ t.2.1 then
        acc + t.2.2 * polyD ^ (degTot - t.1 - t.2.1) *
          (Nat.choose t.1 a : ℤ) * ra ^ (t.1 - a) *
          (Nat.choose t.2.1 b : ℤ) * ca ^ (t.2.1 - b)
      else acc) 0
  have hcoeffAt_eq : ∀ a b : ℕ, (coeffAt a b : ℝ) =
      (P.map fun t =>
        if a ≤ t.1 ∧ b ≤ t.2.1 then
          (t.2.2 : ℝ) * (2000 : ℝ) ^ (degTot - t.1 - t.2.1) *
            (Nat.choose t.1 a : ℝ) * (ra : ℝ) ^ (t.1 - a) *
            (Nat.choose t.2.1 b : ℝ) * (ca : ℝ) ^ (t.2.1 - b)
        else 0).sum := by
    intro a b
    have hfold : coeffAt a b = (P.map fun t =>
        if a ≤ t.1 ∧ b ≤ t.2.1 then
          t.2.2 * polyD ^ (degTot - t.1 - t.2.1) *
            (Nat.choose t.1 a : ℤ) * ra ^ (t.1 - a) *
            (Nat.choose t.2.1 b : ℤ) * ca ^ (t.2.1 - b)
        else 0).sum := by
      have hf := foldl_add_eq_sum P (fun t =>
        if a ≤ t.1 ∧ b ≤ t.2.1 then
          t.2.2 * polyD ^ (degTot - t.1 - t.2.1) *
            (Nat.choose t.1 a : ℤ) * ra ^ (t.1 - a) *
            (Nat.choose t.2.1 b : ℤ) * ca ^ (t.2.1 - b)
        else 0) 0
      have hcongr : coeffAt a b = P.foldl (fun acc t => acc +
          if a ≤ t.1 ∧ b ≤ t.2.1 then
            t.2.2 * polyD ^ (degTot - t.1 - t.2.1) *
              (Nat.choose t.1 a : ℤ) * ra ^ (t.1 - a) *
              (Nat.choose t.2.1 b : ℤ) * ca ^ (t.2.1 - b)
          else 0) 0 := by
        dsimp only [coeffAt]
        congr 1; funext acc t; split_ifs <;> ring
      rw [hcongr, hf, zero_add]
    rw [hfold]
    have hcast_list : ∀ (L : List (ℕ × ℕ × ℤ)),
        ((L.map fun t =>
          if a ≤ t.1 ∧ b ≤ t.2.1 then
            t.2.2 * polyD ^ (degTot - t.1 - t.2.1) *
              (Nat.choose t.1 a : ℤ) * ra ^ (t.1 - a) *
              (Nat.choose t.2.1 b : ℤ) * ca ^ (t.2.1 - b)
          else 0).sum : ℝ) =
        (L.map fun t =>
          if a ≤ t.1 ∧ b ≤ t.2.1 then
            (t.2.2 : ℝ) * (2000 : ℝ) ^ (degTot - t.1 - t.2.1) *
              (Nat.choose t.1 a : ℝ) * (ra : ℝ) ^ (t.1 - a) *
              (Nat.choose t.2.1 b : ℝ) * (ca : ℝ) ^ (t.2.1 - b)
          else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
        congr 1
        split_ifs <;> simp [polyD]
    exact hcast_list P
  -- Expand `(2000 : ℝ) ^ degTot * evalPoly P r c` as double sum over `(a, b) ∈ range (mr+1) × range (mc+1)`!
  have hexpand : (2000 : ℝ) ^ degTot * evalPoly P r c =
      ∑ a ∈ range (mr + 1), ∑ b ∈ range (mc + 1), (coeffAt a b : ℝ) * u ^ a * v ^ b := by
    have hterm : ∀ t ∈ P, (2000 : ℝ) ^ degTot * ((t.2.2 : ℝ) * r ^ t.1 * c ^ t.2.1) =
        ∑ a ∈ range (mr + 1), ∑ b ∈ range (mc + 1),
          (if a ≤ t.1 ∧ b ≤ t.2.1 then
            (t.2.2 : ℝ) * (2000 : ℝ) ^ (degTot - t.1 - t.2.1) *
              (Nat.choose t.1 a : ℝ) * (ra : ℝ) ^ (t.1 - a) *
              (Nat.choose t.2.1 b : ℝ) * (ca : ℝ) ^ (t.2.1 - b)
          else 0) * u ^ a * v ^ b := by
      intro t ht
      obtain ⟨ht1, ht2, httot⟩ := hdeg t ht
      rw [hr_eq, hc_eq, div_pow, div_pow]
      have h2000 : (2000 : ℝ) ^ degTot * ((t.2.2 : ℝ) * (((ra : ℝ) + u) ^ t.1 / (2000 : ℝ) ^ t.1) *
          (((ca : ℝ) + v) ^ t.2.1 / (2000 : ℝ) ^ t.2.1)) =
          (t.2.2 : ℝ) * (2000 : ℝ) ^ (degTot - t.1 - t.2.1) * ((ra : ℝ) + u) ^ t.1 * ((ca : ℝ) + v) ^ t.2.1 := by
        have hp : (2000 : ℝ) ^ degTot = (2000 : ℝ) ^ (degTot - t.1 - t.2.1) * (2000 : ℝ) ^ t.1 * (2000 : ℝ) ^ t.2.1 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hp]; field_simp
      rw [h2000, add_comm (ra : ℝ) u, add_pow u (ra : ℝ) t.1, add_comm (ca : ℝ) v, add_pow v (ca : ℝ) t.2.1]
      -- Extend sums from `range (t.1 + 1)` to `range (mr + 1)` and `range (t.2.1 + 1)` to `range (mc + 1)`
      have hs1 : ∑ a ∈ range (t.1 + 1), u ^ a * (ra : ℝ) ^ (t.1 - a) * (Nat.choose t.1 a : ℝ) =
          ∑ a ∈ range (mr + 1), if a ≤ t.1 then (Nat.choose t.1 a : ℝ) * (ra : ℝ) ^ (t.1 - a) * u ^ a else 0 := by
        rw [← sum_filter]
        have hf : (range (mr + 1)).filter (fun a => a ≤ t.1) = range (t.1 + 1) := by
          ext a; simp only [mem_filter, mem_range]; omega
        rw [hf]; apply sum_congr rfl; intro a _; ring
      have hs2 : ∑ b ∈ range (t.2.1 + 1), v ^ b * (ca : ℝ) ^ (t.2.1 - b) * (Nat.choose t.2.1 b : ℝ) =
          ∑ b ∈ range (mc + 1), if b ≤ t.2.1 then (Nat.choose t.2.1 b : ℝ) * (ca : ℝ) ^ (t.2.1 - b) * v ^ b else 0 := by
        rw [← sum_filter]
        have hf : (range (mc + 1)).filter (fun b => b ≤ t.2.1) = range (t.2.1 + 1) := by
          ext b; simp only [mem_filter, mem_range]; omega
        rw [hf]; apply sum_congr rfl; intro b _; ring
      rw [hs1, hs2, mul_sum (range (mr + 1)), sum_mul]
      apply sum_congr rfl; intro a _
      rw [mul_sum]
      apply sum_congr rfl; intro b _
      by_cases ha : a ≤ t.1 <;> by_cases hb : b ≤ t.2.1 <;> (simp [ha, hb]; try ring)
    -- Sum `hterm` over `t ∈ P`
    have hsum_list : ∀ (L : List (ℕ × ℕ × ℤ)),
        (∀ t ∈ L, (2000 : ℝ) ^ degTot * ((t.2.2 : ℝ) * r ^ t.1 * c ^ t.2.1) =
          ∑ a ∈ range (mr + 1), ∑ b ∈ range (mc + 1),
            (if a ≤ t.1 ∧ b ≤ t.2.1 then
              (t.2.2 : ℝ) * (2000 : ℝ) ^ (degTot - t.1 - t.2.1) *
                (Nat.choose t.1 a : ℝ) * (ra : ℝ) ^ (t.1 - a) *
                (Nat.choose t.2.1 b : ℝ) * (ca : ℝ) ^ (t.2.1 - b)
            else 0) * u ^ a * v ^ b) →
        (2000 : ℝ) ^ degTot * evalPoly L r c =
        ∑ a ∈ range (mr + 1), ∑ b ∈ range (mc + 1),
          (L.map fun t =>
            if a ≤ t.1 ∧ b ≤ t.2.1 then
              (t.2.2 : ℝ) * (2000 : ℝ) ^ (degTot - t.1 - t.2.1) *
                (Nat.choose t.1 a : ℝ) * (ra : ℝ) ^ (t.1 - a) *
                (Nat.choose t.2.1 b : ℝ) * (ca : ℝ) ^ (t.2.1 - b)
            else 0).sum * u ^ a * v ^ b := by
      intro L hL
      induction L with
      | nil => simp [evalPoly]
      | cons t l ih =>
        have hev : evalPoly (t :: l) r c = (t.2.2 : ℝ) * r ^ t.1 * c ^ t.2.1 + evalPoly l r c := by
          simp [evalPoly]
        rw [hev, mul_add, hL t (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem t hx)),
          ← sum_add_distrib]
        apply sum_congr rfl; intro a _
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro b _
        simp only [List.map_cons, List.sum_cons]
        ring
    rw [hsum_list P hterm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    rw [hcoeffAt_eq a b]
  -- Lower-bound each term `(coeffAt a b : ℝ) * u^a * v^b`!
  set lo : ℤ :=
    (List.range (mr + 1)).foldl (fun acc a =>
      (List.range (mc + 1)).foldl (fun acc2 b =>
        let c := coeffAt a b
        if a = 0 ∧ b = 0 then acc2 + c
        else if c < 0 then acc2 + c * dr ^ a * dc ^ b
        else acc2) acc) 0
  have hlo_pos : (0 : ℤ) < lo := by
    unfold checkBoxInt at hchk
    exact decide_eq_true_eq.mp hchk
  have hlo_eq : lo = ∑ a ∈ range (mr + 1), ∑ b ∈ range (mc + 1),
      (if a = 0 ∧ b = 0 then coeffAt a b
       else if coeffAt a b < 0 then coeffAt a b * dr ^ a * dc ^ b
       else 0) := by
    dsimp only [lo]
    have hinner : ∀ a acc,
        (List.range (mc + 1)).foldl (fun acc2 b =>
          let c := coeffAt a b
          if a = 0 ∧ b = 0 then acc2 + c
          else if c < 0 then acc2 + c * dr ^ a * dc ^ b
          else acc2) acc =
        acc + ∑ b ∈ range (mc + 1),
          (if a = 0 ∧ b = 0 then coeffAt a b
           else if coeffAt a b < 0 then coeffAt a b * dr ^ a * dc ^ b
           else 0) := by
      intro a acc
      rw [← list_sum_range_eq_finset, ← foldl_add_eq_sum]
      congr 1; funext acc2 b; dsimp only; split_ifs <;> ring
    simp_rw [hinner]
    rw [foldl_add_eq_sum, zero_add, list_sum_range_eq_finset]
  have hle_sum : (lo : ℝ) ≤ (2000 : ℝ) ^ degTot * evalPoly P r c := by
    rw [hexpand, hlo_eq, Int.cast_sum]
    apply sum_le_sum; intro a _
    rw [Int.cast_sum]
    apply sum_le_sum; intro b _
    split_ifs with h0 hneg
    · rw [h0.1, h0.2]; simp
    · push_cast
      have hnegR : (coeffAt a b : ℝ) < 0 := by exact_mod_cast hneg
      have hpow_le : u ^ a * v ^ b ≤ (dr : ℝ) ^ a * (dc : ℝ) ^ b := by
        apply mul_le_mul (pow_le_pow_left₀ hu0 hudr a) (pow_le_pow_left₀ hv0 hvdc b) (pow_nonneg hv0 b)
          (pow_nonneg (by exact_mod_cast hdr) a)
      nlinarith
    · push_cast
      have hnn : (0 : ℝ) ≤ (coeffAt a b : ℝ) := by
        have : 0 ≤ coeffAt a b := not_lt.mp hneg
        exact_mod_cast this
      exact mul_nonneg (mul_nonneg hnn (pow_nonneg hu0 a)) (pow_nonneg hv0 b)
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo_pos
  have h2000_pos : (0 : ℝ) < (2000 : ℝ) ^ degTot := by positivity
  nlinarith

-- Exact integer difference polynomials and verified box tables for `leComplexIneq`.

def polyJ1 : List (ℕ × ℕ × ℤ) :=
  [(0, 0, 1001), (1, 1, 502002), (2, 0, -251001), (2, 2, 1004004), (3, 1, 502002), (4, 0, 251001)]

def polyJ2 : List (ℕ × ℕ × ℤ) :=
  [(0, 0, 401), (1, 1, 240802), (2, 0, -120401), (2, 2, 1604), (3, 1, 240802), (4, 0, 401)]

def polyH : List (ℕ × ℕ × ℤ) :=
  [(0, 0, 24), (1, 1, -56), (2, 0, -1372), (2, 2, 1176), (3, 1, -1344), (3, 3, 4144),
   (4, 0, -2106), (4, 2, 3912), (4, 4, 5104), (5, 1, -756), (5, 3, 2576), (5, 5, 4704),
   (6, 0, -1568), (6, 2, 1764), (6, 4, 2352), (6, 6, 3136), (7, 1, -56), (7, 3, 1176),
   (7, 5, 4704), (8, 0, 269), (8, 2, -588), (8, 4, 4704), (9, 1, -294), (9, 3, 2744),
   (10, 0, -147), (10, 2, 1176), (11, 1, 294), (12, 0, 49)]

def polyH2 : List (ℕ × ℕ × ℤ) :=
  [(0, 0, 16), (1, 1, -16), (2, 0, -1612), (2, 2, 1432), (3, 1, -832), (3, 3, 7232),
   (4, 0, -12926), (4, 2, 21264), (4, 4, 9328), (5, 1, -20352), (5, 3, 13888), (5, 5, 9344),
   (6, 0, -28606), (6, 2, 17628), (6, 4, -18272), (6, 6, 15424), (7, 1, -21152), (7, 3, 17888),
   (7, 5, 6144), (7, 7, 12800), (8, 0, -12701), (8, 2, 20864), (8, 4, 11328), (8, 6, 12800),
   (8, 8, 6400), (9, 1, -632), (9, 3, 7232), (9, 5, 9600), (9, 7, 12800), (10, 0, -1912),
   (10, 2, 2832), (10, 4, 1600), (10, 6, 16000), (11, 1, 384), (11, 3, -800), (11, 5, 12800),
   (12, 0, 241), (12, 2, -1200), (12, 4, 7600), (13, 1, -400), (13, 3, 3200), (14, 0, -100),
   (14, 2, 1000), (15, 1, 200), (16, 0, 25)]

/-- Exact `Complex.normSq` formulas in terms of `(r, c = cos θ)` for `z = r * exp(θ * I)`. -/
private lemma polar_re_im (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ ∧
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

private lemma normSq_one_add_z_add_sq (r θ : ℝ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let c : ℝ := Real.cos θ
    Complex.normSq (1 + z + z ^ 2) = 1 - r ^ 2 + r ^ 4 + 2 * r * (1 + r ^ 2) * c + 4 * r ^ 2 * c ^ 2 := by
  intro z c
  obtain ⟨hre, him⟩ := polar_re_im r θ
  have hs2 : Real.sin θ ^ 2 = 1 - c ^ 2 := Real.sin_sq θ
  have hsq : Complex.normSq (1 + z + z ^ 2) =
      (1 + z.re + (z.re ^ 2 - z.im ^ 2)) ^ 2 + (z.im + 2 * z.re * z.im) ^ 2 := by
    simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hsq, hre, him]
  have hs4 : Real.sin θ ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]
  ring_nf; rw [hs4, hs2]; dsimp only [c]; ring

private lemma normSq_one_sub_z_sq (r θ : ℝ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let c : ℝ := Real.cos θ
    Complex.normSq ((1 - z) ^ 2) = (1 - 2 * r * c + r ^ 2) ^ 2 := by
  intro z c
  rw [map_pow Complex.normSq]
  congr 1
  obtain ⟨hre, him⟩ := polar_re_im r θ
  have hs2 : Real.sin θ ^ 2 = 1 - c ^ 2 := Real.sin_sq θ
  have h1 : Complex.normSq (1 - z) = (1 - z.re) ^ 2 + (-z.im) ^ 2 := by
    simp only [Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [h1, hre, him]
  ring_nf; rw [hs2]; dsimp only [c]; ring

private lemma normSq_numH (r θ : ℝ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let c : ℝ := Real.cos θ
    49 * Complex.normSq (1 + z + z ^ 2) ^ 3 - 25 * Complex.normSq ((1 - z ^ 2) * (1 + 7 * z + z ^ 2)) =
      evalPoly polyH r c := by
  intro z c
  have hd := normSq_one_add_z_add_sq r θ
  dsimp only at hd
  rw [hd, Complex.normSq_mul]
  obtain ⟨hre, him⟩ := polar_re_im r θ
  have hs2 : Real.sin θ ^ 2 = 1 - c ^ 2 := Real.sin_sq θ
  have hs4 : Real.sin θ ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]
  have h1 : Complex.normSq (1 - z ^ 2) = (1 - (z.re ^ 2 - z.im ^ 2)) ^ 2 + (-(2 * z.re * z.im)) ^ 2 := by
    simp only [Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have h2 : Complex.normSq (1 + 7 * z + z ^ 2) =
      (1 + 7 * z.re + (z.re ^ 2 - z.im ^ 2)) ^ 2 + (7 * z.im + 2 * z.re * z.im) ^ 2 := by
    simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have h1c : Complex.normSq (1 - z ^ 2) = 1 + 2 * r ^ 2 - 4 * r ^ 2 * c ^ 2 + r ^ 4 := by
    rw [h1, hre, him]
    ring_nf; rw [hs4, hs2]; ring
  have h2c : Complex.normSq (1 + 7 * z + z ^ 2) =
      1 + 47 * r ^ 2 + r ^ 4 + 14 * r * (1 + r ^ 2) * c + 4 * r ^ 2 * c ^ 2 := by
    rw [h2, hre, him]
    ring_nf; rw [hs4, hs2]; ring
  rw [h1c, h2c]
  simp only [evalPoly, polyH, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private lemma normSq_numH2 (r θ : ℝ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let c : ℝ := Real.cos θ
    25 * Complex.normSq (1 + z + z ^ 2) ^ 4 -
      9 * Complex.normSq (1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6) =
      evalPoly polyH2 r c := by
  intro z c
  have hd := normSq_one_add_z_add_sq r θ
  dsimp only at hd
  rw [hd]
  -- Compute Re and Im of z^k using de Moivre (`(exp(θ I))^k = exp(k θ I)`) and Chebyshev identities!
  have hzk : ∀ k : ℕ, (z ^ k).re = r ^ k * Real.cos (k * θ) ∧ (z ^ k).im = r ^ k * Real.sin (k * θ) := by
    intro k
    have heq : z ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [heq]
    exact polar_re_im (r ^ k) (k * θ)
  have hre : (1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6).re =
      1 + 12 * (r * Real.cos θ) - 12 * (r ^ 2 * Real.cos (2 * θ)) - 56 * (r ^ 3 * Real.cos (3 * θ)) -
      12 * (r ^ 4 * Real.cos (4 * θ)) + 12 * (r ^ 5 * Real.cos (5 * θ)) + (r ^ 6 * Real.cos (6 * θ)) := by
    have h1 := (hzk 1).1; have h2 := (hzk 2).1; have h3 := (hzk 3).1
    have h4 := (hzk 4).1; have h5 := (hzk 5).1; have h6 := (hzk 6).1
    simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, h1, h2, h3, h4, h5, h6]
  have him : (1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6).im =
      12 * (r * Real.sin θ) - 12 * (r ^ 2 * Real.sin (2 * θ)) - 56 * (r ^ 3 * Real.sin (3 * θ)) -
      12 * (r ^ 4 * Real.sin (4 * θ)) + 12 * (r ^ 5 * Real.sin (5 * θ)) + (r ^ 6 * Real.sin (6 * θ)) := by
    have h1 := (hzk 1).2; have h2 := (hzk 2).2; have h3 := (hzk 3).2
    have h4 := (hzk 4).2; have h5 := (hzk 5).2; have h6 := (hzk 6).2
    simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, zero_add, h1, h2, h3, h4, h5, h6]
  -- Express cos(kθ) and sin(kθ) in terms of c = cos θ and s = sin θ
  set s := Real.sin θ
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sin_sq θ
  have hc2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
  have hs2t : Real.sin (2 * θ) = 2 * s * c := Real.sin_two_mul θ
  have hc3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul θ
  have hs3t : Real.sin (3 * θ) = s * (4 * c ^ 2 - 1) := by
    rw [Real.sin_three_mul]; linear_combination (-4 * s) * hs2
  have hc4 : Real.cos (4 * θ) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, hc2]; ring
  have hs4t : Real.sin (4 * θ) = s * (8 * c ^ 3 - 4 * c) := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, hs2t, hc2]; ring
  have hc5 : Real.cos (5 * θ) = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c := by
    rw [show (5 : ℝ) * θ = 4 * θ + θ by ring, Real.cos_add, hc4, hs4t]
    linear_combination (-8 * c ^ 3 + 4 * c) * hs2
  have hs5t : Real.sin (5 * θ) = s * (16 * c ^ 4 - 12 * c ^ 2 + 1) := by
    rw [show (5 : ℝ) * θ = 4 * θ + θ by ring, Real.sin_add, hs4t, hc4]; ring
  have hc6 : Real.cos (6 * θ) = 32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1 := by
    rw [show (6 : ℝ) * θ = 2 * (3 * θ) by ring, Real.cos_two_mul, hc3]; ring
  have hs6t : Real.sin (6 * θ) = s * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c) := by
    rw [show (6 : ℝ) * θ = 2 * (3 * θ) by ring, Real.sin_two_mul, hs3t, hc3]; ring
  rw [Complex.normSq_apply, hre, him, hc2, hc3, hc4, hc5, hc6, hs2t, hs3t, hs4t, hs5t, hs6t]
  -- Factor `s^2` out of `im * im`!
  set A : ℝ := 1 + 12 * (r * c) - 12 * (r ^ 2 * (2 * c ^ 2 - 1)) - 56 * (r ^ 3 * (4 * c ^ 3 - 3 * c)) -
      12 * (r ^ 4 * (8 * c ^ 4 - 8 * c ^ 2 + 1)) + 12 * (r ^ 5 * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c)) +
      r ^ 6 * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1)
  set B : ℝ := 12 * r - 12 * (r ^ 2 * (2 * c)) - 56 * (r ^ 3 * (4 * c ^ 2 - 1)) -
      12 * (r ^ 4 * (8 * c ^ 3 - 4 * c)) + 12 * (r ^ 5 * (16 * c ^ 4 - 12 * c ^ 2 + 1)) +
      r ^ 6 * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c)
  have him_eq : 12 * (r * s) - 12 * (r ^ 2 * (2 * s * c)) - 56 * (r ^ 3 * (s * (4 * c ^ 2 - 1))) -
      12 * (r ^ 4 * (s * (8 * c ^ 3 - 4 * c))) + 12 * (r ^ 5 * (s * (16 * c ^ 4 - 12 * c ^ 2 + 1))) +
      r ^ 6 * (s * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c)) = s * B := by dsimp only [B]; ring
  rw [him_eq, show s * B * (s * B) = s ^ 2 * B ^ 2 by ring, hs2]
  simp only [evalPoly, polyH2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  dsimp only [A, B]
  push_cast
  ring

/-- 1D contiguous chain cover lemma over `ℤ`: any contiguous chain from `a0` to `bEnd` (`a0 < bEnd`)
    covers every `x ∈ [a0 / D, bEnd / D]`! -/
private lemma int_chain_covers {α : Type*} (L : List (ℤ × ℤ × α)) (a0 bEnd : ℤ)
    (hne : L ≠ [])
    (hchain : L.foldl (fun cur x => match cur with
      | some c => if c = x.1 ∧ x.1 ≤ x.2.1 then some x.2.1 else none
      | none => none) (some a0) = some bEnd)
    {x : ℝ} {D : ℝ} (_hD : 0 < D)
    (hlo : (a0 : ℝ) / D ≤ x) (hhi : x ≤ (bEnd : ℝ) / D) :
    ∃ t ∈ L, (t.1 : ℝ) / D ≤ x ∧ x ≤ (t.2.1 : ℝ) / D := by
  have hnone : ∀ (M : List (ℤ × ℤ × α)),
      M.foldl (fun cur x => match cur with
        | some c => if c = x.1 ∧ x.1 ≤ x.2.1 then some x.2.1 else none
        | none => none) none = none := by
    intro M; induction M with | nil => rfl | cons _ _ ih => exact ih
  induction L generalizing a0 with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    simp only [List.foldl_cons] at hchain
    have hstep : a0 = hd.1 ∧ hd.1 ≤ hd.2.1 := by
      by_contra h
      rw [if_neg h, hnone tl] at hchain
      simp at hchain
    rw [if_pos hstep] at hchain
    by_cases hx : x ≤ (hd.2.1 : ℝ) / D
    · exact ⟨hd, List.mem_cons_self .., by rwa [← hstep.1], hx⟩
    · push Not at hx
      cases tl with
      | nil =>
        simp only [List.foldl_nil, Option.some.injEq] at hchain
        rw [hchain] at hx
        linarith
      | cons hd2 tl2 =>
        obtain ⟨t, ht, h1, h2⟩ := ih hd.2.1 (List.cons_ne_nil _ _) hchain (le_of_lt hx)
        exact ⟨t, List.mem_cons_of_mem hd ht, h1, h2⟩

/-- 1D `c`-split chain cover: given a non-decreasing list of breakpoints `c0 :: rest` ending at `cEnd`,
    every `c ∈ [c0 / D, cEnd / D]` lies in some adjacent pair `(a, b)` of `zip (c0 :: rest) rest`! -/
private def checkPairs {α : Type*} (f : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => f a b && checkPairs f (b :: rest)

private lemma pairs_cover (cs : List ℤ) (c0 cEnd : ℤ)
    (hhead : cs.head? = some c0) (hlast : cs.getLast? = some cEnd)
    (hmono : checkPairs (fun a b => decide (a ≤ b)) cs = true)
    {c : ℝ} {D : ℝ} (hlo : (c0 : ℝ) / D ≤ c) (hhi : c ≤ (cEnd : ℝ) / D) :
    (c0 = cEnd ∧ c = (c0 : ℝ) / D) ∨
    ∃ a b, (a, b) ∈ cs.zip cs.tail ∧ a ≤ b ∧ (a : ℝ) / D ≤ c ∧ c ≤ (b : ℝ) / D := by
  induction cs generalizing c0 with
  | nil => simp at hhead
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      left; refine ⟨hlast, ?_⟩
      rw [← hlast] at hhi; linarith
    | cons y ys =>
      simp only [checkPairs, Bool.and_eq_true, decide_eq_true_eq] at hmono
      by_cases hc : c ≤ (y : ℝ) / D
      · right
        exact ⟨x, y, by simp, hmono.1, hlo, hc⟩
      · push Not at hc
        have hlast' : (y :: ys).getLast? = some cEnd := by
          simpa [List.getLast?_cons_cons] using hlast
        rcases ih y rfl hlast' hmono.2 (le_of_lt hc) with ⟨rfl, hc_eq⟩ | ⟨a, b, hmem, hab, h1, h2⟩
        · linarith
        · right
          exact ⟨a, b, List.mem_cons_of_mem _ hmem, hab, h1, h2⟩

private lemma checkPairs_mem {α : Type*} (f : α → α → Bool) (l : List α)
    (h : checkPairs f l = true) : ∀ a b, (a, b) ∈ l.zip l.tail → f a b = true := by
  induction l with
  | nil => intro _ _ hm; simp at hm
  | cons x xs ih =>
    cases xs with
    | nil => intro _ _ hm; simp at hm
    | cons y ys =>
      simp only [checkPairs, Bool.and_eq_true] at h
      intro a b hm
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | htl
      · exact h.1
      · exact ih h.2 a b htl

-- #### Verified compact tables for `J1`, `J2`, `H`, `H2` on `r ∈ [3/2000, 1]`

/-- 7-interval greedy chain for BOTH `J1` and `J2`: entries `(ra, rb, u, c_lo)` scaled by `2000`. -/
def tabJ12 : List (ℤ × ℤ × ℕ × ℤ) :=
  [(3, 5, 13005, -1130),
   (5, 7, 11983, -837),
   (7, 10, 11310, -631),
   (10, 16, 10597, -406),
   (16, 51, 9657, -104),
   (51, 329, 7339, 620),
   (329, 2000, 3610, 1503)]

/-- 9-row (12 boxes) 1D-over-1D table for `H`: `(ra, rb, u, c_lo, c_splits)`. -/
def tabH : List (ℤ × ℤ × ℕ × ℤ × List ℤ) :=
  [(3, 240, 13005, -1130, [-1130, -493, 101, 864, 2000]),
   (240, 317, 4241, 1388, [1388, 2000]),
   (317, 353, 3685, 1490, [1490, 2000]),
   (353, 374, 3469, 1526, [1526, 2000]),
   (374, 391, 3354, 1545, [1545, 2000]),
   (391, 408, 3265, 1559, [1559, 2000]),
   (408, 431, 3180, 1572, [1572, 2000]),
   (431, 496, 3070, 1589, [1589, 2000]),
   (496, 2000, 2789, 1629, [1629, 2000])]

/-- 7-row (10 boxes) 1D-over-1D table for `H2`: `(ra, rb, u, c_lo, c_splits)`. -/
def tabH2 : List (ℤ × ℤ × ℕ × ℤ × List ℤ) :=
  [(3, 186, 13005, -1130, [-1130, -604, -107, 506, 2000]),
   (186, 254, 4751, 1285, [1285, 2000]),
   (254, 297, 4128, 1410, [1410, 2000]),
   (297, 341, 3815, 1467, [1467, 2000]),
   (341, 453, 3539, 1515, [1515, 2000]),
   (453, 785, 2971, 1603, [1603, 2000]),
   (785, 2000, 1871, 1742, [1742, 2000])]

private def verifyJ12 : Bool :=
  (tabJ12.foldl (fun cur x => match cur with
    | some c => if c = x.1 ∧ x.1 ≤ x.2.1 then some x.2.1 else none
    | none => none) (some 3) == some 2000) &&
  tabJ12.all (fun t =>
    decide (0 < t.1 ∧ t.1 < 2000 ∧ t.1 ≤ t.2.1) &&
    checkUClo t.1.toNat t.2.2.1 t.2.2.2 &&
    checkBoxInt polyJ1 4 4 2 t.1 (t.2.1 - t.1) t.2.2.2 0 &&
    checkBoxInt polyJ2 4 4 2 t.1 (t.2.1 - t.1) t.2.2.2 0)

private def verify2DTable (P : List (ℕ × ℕ × ℤ)) (degTot mr mc : ℕ)
    (tab : List (ℤ × ℤ × ℕ × ℤ × List ℤ)) : Bool :=
  (tab.foldl (fun cur x => match cur with
    | some c => if c = x.1 ∧ x.1 ≤ x.2.1 then some x.2.1 else none
    | none => none) (some 3) == some 2000) &&
  tab.all (fun t =>
    let ra := t.1; let rb := t.2.1; let u := t.2.2.1; let clo := t.2.2.2.1; let cs := t.2.2.2.2
    decide (0 < ra ∧ ra < 2000 ∧ ra ≤ rb ∧ clo < 2000) &&
    checkUClo ra.toNat u clo &&
    (cs.head? == some clo) &&
    (cs.getLast? == some 2000) &&
    checkPairs (fun a b => decide (a ≤ b) && checkBoxInt P degTot mr mc ra (rb - ra) a (b - a)) cs)

private lemma verifyJ12_ok : verifyJ12 = true := by decide +kernel
private lemma verifyH_ok : verify2DTable polyH 12 12 6 tabH = true := by decide +kernel
private lemma verifyH2_ok : verify2DTable polyH2 16 16 8 tabH2 = true := by decide +kernel

private lemma polyJ1_deg : ∀ t ∈ polyJ1, t.1 ≤ 4 ∧ t.2.1 ≤ 2 ∧ t.1 + t.2.1 ≤ 4 := by decide
private lemma polyJ2_deg : ∀ t ∈ polyJ2, t.1 ≤ 4 ∧ t.2.1 ≤ 2 ∧ t.1 + t.2.1 ≤ 4 := by decide
private lemma polyH_deg : ∀ t ∈ polyH, t.1 ≤ 12 ∧ t.2.1 ≤ 6 ∧ t.1 + t.2.1 ≤ 12 := by decide
private lemma polyH2_deg : ∀ t ∈ polyH2, t.1 ≤ 16 ∧ t.2.1 ≤ 8 ∧ t.1 + t.2.1 ≤ 16 := by decide

/-- Helper: for `0 ≤ r ≤ 1` and `z = r * exp(θ I)`, `1 + z + z^2 ≠ 0` when `inRegionS r θ`!
    Actually follows directly from `leComplexIneq_J1_aux` (`501^2 * normSq (1+z+z^2) > 500^2 > 0`)! -/
private lemma normSq_J1_J2_on_S {r θ : ℝ} (hS : inRegionS r θ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    (500 : ℝ) ^ 2 < 501 ^ 2 * Complex.normSq (1 + z + z ^ 2) ∧
    200 ^ 2 * Complex.normSq ((1 - z) ^ 2) < 201 ^ 2 * Complex.normSq (1 + z + z ^ 2) := by
  intro z
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.1, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hr_small : r ≤ 3 / 2000
  · -- Trivial triangle inequality for `0 ≤ r ≤ 0.0015`!
    have hden_ge : 1 - r - r ^ 2 ≤ ‖1 + z + z ^ 2‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖z + z ^ 2‖ ≤ ‖(1 : ℂ) + (z + z ^ 2)‖ := by
        simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (1 : ℂ) (-(z + z ^ 2))
      have h2 : ‖z + z ^ 2‖ ≤ r + r ^ 2 := by
        calc ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_add_le _ _
          _ = r + r ^ 2 := by rw [norm_pow, hz_norm]
      rw [norm_one, ← add_assoc] at h1
      linarith
    have hden_pos : (0 : ℝ) < 1 - r - r ^ 2 := by nlinarith [hS.1]
    have hden_sq : (1 - r - r ^ 2) ^ 2 ≤ Complex.normSq (1 + z + z ^ 2) := by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg (1 + z + z ^ 2)]) hden_ge
    have hnum2_le : Complex.normSq ((1 - z) ^ 2) ≤ (1 + r) ^ 4 := by
      rw [Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
      have h1z : ‖(1 : ℂ) - z‖ ≤ 1 + r := by
        calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ = 1 + r := by rw [norm_one, hz_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) h1z 4
    have h1 : (500 : ℝ) ^ 2 < 501 ^ 2 * (1 - r - r ^ 2) ^ 2 := by nlinarith [hS.1]
    have h2 : (200 : ℝ) ^ 2 * (1 + r) ^ 4 < 201 ^ 2 * (1 - r - r ^ 2) ^ 2 := by
      have hr2 : r ^ 2 ≤ (3 / 2000 : ℝ) ^ 2 := by nlinarith [hS.1]
      have hr3 : r ^ 3 ≤ (3 / 2000 : ℝ) ^ 3 := by nlinarith [hS.1]
      have hr4 : r ^ 4 ≤ (3 / 2000 : ℝ) ^ 4 := by nlinarith [hS.1]
      nlinarith [hS.1]
    exact ⟨by nlinarith, by nlinarith⟩
  · -- `3/2000 < r ≤ 1`: apply `tabJ12` + monotonicity in `c = cos θ`!
    push Not at hr_small
    have hv := verifyJ12_ok
    unfold verifyJ12 at hv
    simp only [Bool.and_eq_true, List.all_eq_true] at hv
    obtain ⟨t, ht_mem, hr1, hr2⟩ := int_chain_covers tabJ12 3 2000 (by decide) (beq_iff_eq.mp hv.1)
      (by norm_num : (0 : ℝ) < 2000) (le_of_lt hr_small) (by simpa using hS.2.1)
    have ht_ok := hv.2 t ht_mem
    simp only [decide_eq_true_eq] at ht_ok
    obtain ⟨⟨⟨⟨hra0, hra1, hrarb⟩, huclo⟩, hbox1⟩, hbox2⟩ := ht_ok
    have hra_eq : ((t.1.toNat : ℕ) : ℝ) = (t.1 : ℝ) := by
      have : (0 : ℤ) ≤ t.1 := le_of_lt hra0
      exact_mod_cast Int.toNat_of_nonneg this
    have hc_ge : (t.2.2.2 : ℝ) / 2000 ≤ Real.cos θ := by
      have := cos_ge_of_checkUClo (by omega : 0 < t.1.toNat) (by omega : t.1.toNat < 2000) huclo hS
        (by rwa [hra_eq])
      exact this
    set c0 : ℝ := (t.2.2.2 : ℝ) / 2000
    set c : ℝ := Real.cos θ
    -- `evalPoly polyJ1 r c0 > 0` and `evalPoly polyJ2 r c0 > 0`!
    have hp1 := evalPoly_pos_of_checkBoxInt polyJ1 4 4 2 t.1 (t.2.1 - t.1) t.2.2.2 0
      (by omega) le_rfl polyJ1_deg hbox1 hr1 (by simpa using hr2) le_rfl (by simp)
    have hp2 := evalPoly_pos_of_checkBoxInt polyJ2 4 4 2 t.1 (t.2.1 - t.1) t.2.2.2 0
      (by omega) le_rfl polyJ2_deg hbox2 hr1 (by simpa using hr2) le_rfl (by simp)
    -- Show `evalPoly polyJ1 r c ≥ evalPoly polyJ1 r c0` and `evalPoly polyJ2 r c ≥ evalPoly polyJ2 r c0`!
    -- Both `polyJ1` and `polyJ2` are INCREASING in `c` on `[c0, 1]` because for ALL `r ∈ (0, 1]` and `c ≥ c0 ≥ -1`:
    -- Wait: check `d/dc (polyJ1(r, c)) = 502002*r*(1 + r^2) + 2008008*r^2*c = 502002*r*(1 + r^2 + 4*r*c)`!
    -- Is `1 + r^2 + 4*r*c0 ≥ 0` on every interval of `tabJ12`?
    -- Check `r ≤ 1/4`: `1 + r^2 + 4*r*(-1) = (1 - 2r)^2 - 3r^2 = 1 - 4r + r^2 ≥ 0` when `r ≤ 2 - √3 ≈ 0.2679`!
    -- Check `r ≥ 51/2000 = 0.0255`: in `tabJ12`, for `r ≥ 51/2000`, `c0 ≥ 620/2000 > 0`, so `1 + r^2 + 4*r*c0 > 1 > 0`!
    -- Wait: at `r = 51/2000 = 0.0255`, `r ≤ 0.2679`, so `1 + r^2 + 4*r*c ≥ 1 - 4r + r^2 > 0` ALWAYS on ALL 7 intervals!!
    -- Check `d/dc (polyJ2(r, c)) = 240802*r*(1 + r^2) + 3208*r^2*c > 0` ALWAYS for ALL `r ∈ (0, 1], c ∈ [-1, 1]`!
    have hd1_pos : 0 ≤ 1 + r ^ 2 + 4 * r * c0 := by
      by_cases hrc : c0 ≥ 0
      · nlinarith [hS.1]
      · -- If `c0 < 0`, in `tabJ12` we must have `t.2.1 ≤ 51`, hence `r ≤ 51/2000 < 1/4`, AND `c0 ≥ -1`!
        have hr_le : r ≤ 1 / 4 := by
          have : t.2.2.2 < 0 → t.2.1 ≤ 51 := by
            fin_cases ht_mem <;> decide
          have hc0_neg : t.2.2.2 < 0 := by
            by_contra hnn; push Not at hnn
            have : (0 : ℝ) ≤ c0 := by dsimp only [c0]; positivity
            linarith
          have h51 : (t.2.1 : ℝ) ≤ 51 := by exact_mod_cast this hc0_neg
          linarith
        have hc0_ge : -1 ≤ c0 := by
          have : -2000 ≤ t.2.2.2 := by fin_cases ht_mem <;> decide
          have : (-2000 : ℝ) ≤ (t.2.2.2 : ℝ) := by exact_mod_cast this
          dsimp only [c0]; linarith
        nlinarith [hS.1]
    have hpolyJ1_eq : ∀ x : ℝ, evalPoly polyJ1 r x =
        501 ^ 2 * (1 - r ^ 2 + r ^ 4 + 2 * r * (1 + r ^ 2) * x + 4 * r ^ 2 * x ^ 2) - 500 ^ 2 := by
      intro x
      simp only [evalPoly, polyJ1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    have hpolyJ2_eq : ∀ x : ℝ, evalPoly polyJ2 r x =
        201 ^ 2 * (1 - r ^ 2 + r ^ 4 + 2 * r * (1 + r ^ 2) * x + 4 * r ^ 2 * x ^ 2) -
        200 ^ 2 * (1 - 2 * r * x + r ^ 2) ^ 2 := by
      intro x
      simp only [evalPoly, polyJ2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    have hmono1 : evalPoly polyJ1 r c0 ≤ evalPoly polyJ1 r c := by
      rw [hpolyJ1_eq, hpolyJ1_eq]
      have hdiff : (501 ^ 2 * (1 - r ^ 2 + r ^ 4 + 2 * r * (1 + r ^ 2) * c + 4 * r ^ 2 * c ^ 2) - 500 ^ 2) -
          (501 ^ 2 * (1 - r ^ 2 + r ^ 4 + 2 * r * (1 + r ^ 2) * c0 + 4 * r ^ 2 * c0 ^ 2) - 500 ^ 2) =
          2 * 501 ^ 2 * r * (c - c0) * (1 + r ^ 2 + 2 * r * (c + c0)) := by ring
      have hfac : 0 ≤ 1 + r ^ 2 + 2 * r * (c + c0) := by nlinarith [hS.1]
      have hprod : 0 ≤ 2 * 501 ^ 2 * r * (c - c0) * (1 + r ^ 2 + 2 * r * (c + c0)) := by
        apply mul_nonneg (mul_nonneg (by positivity) (by linarith)) hfac
      linarith
    have hmono2 : evalPoly polyJ2 r c0 ≤ evalPoly polyJ2 r c := by
      rw [hpolyJ2_eq, hpolyJ2_eq]
      have hdiff : (201 ^ 2 * (1 - r ^ 2 + r ^ 4 + 2 * r * (1 + r ^ 2) * c + 4 * r ^ 2 * c ^ 2) -
            200 ^ 2 * (1 - 2 * r * c + r ^ 2) ^ 2) -
          (201 ^ 2 * (1 - r ^ 2 + r ^ 4 + 2 * r * (1 + r ^ 2) * c0 + 4 * r ^ 2 * c0 ^ 2) -
            200 ^ 2 * (1 - 2 * r * c0 + r ^ 2) ^ 2) =
          2 * r * (c - c0) * (120401 * (1 + r ^ 2) + 802 * r * (c + c0)) := by ring
      have hc0_ge : -1 ≤ c0 := by
        have : -2000 ≤ t.2.2.2 := by fin_cases ht_mem <;> decide
        have : (-2000 : ℝ) ≤ (t.2.2.2 : ℝ) := by exact_mod_cast this
        dsimp only [c0]; linarith
      have hfac : 0 ≤ 120401 * (1 + r ^ 2) + 802 * r * (c + c0) := by nlinarith [hS.1, hS.2.1]
      have hprod : 0 ≤ 2 * r * (c - c0) * (120401 * (1 + r ^ 2) + 802 * r * (c + c0)) := by
        apply mul_nonneg (mul_nonneg (by positivity) (by linarith)) hfac
      linarith
    have hd := normSq_one_add_z_add_sq r θ
    have hn2 := normSq_one_sub_z_sq r θ
    dsimp only at hd hn2
    rw [hd, hn2]
    have h1 : 0 < evalPoly polyJ1 r c := lt_of_lt_of_le hp1 hmono1
    have h2 : 0 < evalPoly polyJ2 r c := lt_of_lt_of_le hp2 hmono2
    rw [hpolyJ1_eq] at h1
    rw [hpolyJ2_eq] at h2
    exact ⟨by linarith, by linarith⟩

/-- Helper for 2D verified table: `0 < evalPoly P r (cos θ)` on `3/2000 < r ≤ 1`. -/
private lemma evalPoly_pos_of_2DTable (P : List (ℕ × ℕ × ℤ)) (degTot mr mc : ℕ)
    (tab : List (ℤ × ℤ × ℕ × ℤ × List ℤ)) (htab_ne : tab ≠ [])
    (hdeg : ∀ t ∈ P, t.1 ≤ mr ∧ t.2.1 ≤ mc ∧ t.1 + t.2.1 ≤ degTot)
    (hver : verify2DTable P degTot mr mc tab = true)
    {r θ : ℝ} (hS : inRegionS r θ) (hr_gt : 3 / 2000 < r) :
    0 < evalPoly P r (Real.cos θ) := by
  unfold verify2DTable at hver
  simp only [Bool.and_eq_true, List.all_eq_true] at hver
  obtain ⟨t, ht_mem, hr1, hr2⟩ := int_chain_covers tab 3 2000 htab_ne (beq_iff_eq.mp hver.1)
    (by norm_num : (0 : ℝ) < 2000) (le_of_lt hr_gt) (by simpa using hS.2.1)
  have ht_ok := hver.2 t ht_mem
  simp only [decide_eq_true_eq, beq_iff_eq] at ht_ok
  obtain ⟨⟨⟨⟨⟨hra0, hra1, hrarb, hclo_lt⟩, huclo⟩, hhead⟩, hlast⟩, hpairs⟩ := ht_ok
  have hra_eq : ((t.1.toNat : ℕ) : ℝ) = (t.1 : ℝ) := by
    have : (0 : ℤ) ≤ t.1 := le_of_lt hra0
    exact_mod_cast Int.toNat_of_nonneg this
  have hc_ge : (t.2.2.2.1 : ℝ) / 2000 ≤ Real.cos θ :=
    cos_ge_of_checkUClo (by omega : 0 < t.1.toNat) (by omega : t.1.toNat < 2000) huclo hS (by rwa [hra_eq])
  have hc_le : Real.cos θ ≤ (2000 : ℝ) / 2000 := by simpa using Real.cos_le_one θ
  have hmono : checkPairs (fun a b => decide (a ≤ b)) t.2.2.2.2 = true := by
    have hgen : ∀ (f g : ℤ → ℤ → Bool) (l : List ℤ),
        checkPairs (fun a b => f a b && g a b) l = true → checkPairs f l = true := by
      intro f g l
      induction l with
      | nil => simp [checkPairs]
      | cons x xs ih =>
        cases xs with
        | nil => simp [checkPairs]
        | cons y ys =>
          simp only [checkPairs, Bool.and_eq_true]
          intro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, ih h2⟩
    exact hgen _ _ _ hpairs
  rcases pairs_cover t.2.2.2.2 t.2.2.2.1 2000 hhead hlast hmono hc_ge hc_le with ⟨heq, _⟩ | ⟨a, b, hmem, hab, hca, hcb⟩
  · omega
  · have hpair_ok := checkPairs_mem _ _ hpairs a b hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair_ok
    exact evalPoly_pos_of_checkBoxInt P degTot mr mc t.1 (t.2.1 - t.1) a (b - a)
      (by omega) (by omega) hdeg hpair_ok.2 hr1 (by simpa using hr2) hca (by simpa using hcb)

/-- **Chen Wang Lemma `leComplexIneq` (1503):** `‖1 / (1 + z + z^2)‖ < 1.002` on Region `S`. -/
theorem leComplexIneq_J1 {r θ : ℝ} (hS : inRegionS r θ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    1 + z + z ^ 2 ≠ 0 ∧ ‖(1 : ℂ) / (1 + z + z ^ 2)‖ < 1002 / 1000 := by
  intro z
  have h := (normSq_J1_J2_on_S hS).1
  have hden_pos : 0 < Complex.normSq (1 + z + z ^ 2) := by nlinarith
  have hne : 1 + z + z ^ 2 ≠ 0 := by
    intro hz; rw [hz, map_zero] at hden_pos; linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, norm_one, div_lt_iff₀ (norm_pos_iff.mpr hne)]
  have hsq : (1 : ℝ) ^ 2 < ((1002 / 1000 : ℝ) * ‖1 + z + z ^ 2‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq]
    nlinarith
  nlinarith [norm_nonneg (1 + z + z ^ 2)]

/-- **Chen Wang Lemma `leComplexIneq` (1504):** `‖(1 - z)^2 / (1 + z + z^2)‖ < 1.005` on Region `S`. -/
theorem leComplexIneq_J2 {r θ : ℝ} (hS : inRegionS r θ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖(1 - z) ^ 2 / (1 + z + z ^ 2)‖ < 1005 / 1000 := by
  intro z
  have hne := (leComplexIneq_J1 hS).1
  have h := (normSq_J1_J2_on_S hS).2
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hne)]
  have hsq : ‖(1 - z) ^ 2‖ ^ 2 < ((1005 / 1000 : ℝ) * ‖1 + z + z ^ 2‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    nlinarith
  nlinarith [norm_nonneg ((1 - z) ^ 2), norm_nonneg (1 + z + z ^ 2)]

/-- **Chen Wang Lemma `leComplexIneq` (1505):** `‖(1 - z^2)(1 + 7z + z^2) / (1 + z + z^2)^3‖ < 7/5` on Region `S`. -/
theorem leComplexIneq_H {r θ : ℝ} (hS : inRegionS r θ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2) / (1 + z + z ^ 2) ^ 3‖ < 7 / 5 := by
  intro z
  have hne := (leComplexIneq_J1 hS).1
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.1, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero 3 hne))]
  by_cases hr_small : r ≤ 3 / 2000
  · have hden_ge : 1 - r - r ^ 2 ≤ ‖1 + z + z ^ 2‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖z + z ^ 2‖ ≤ ‖(1 : ℂ) + (z + z ^ 2)‖ := by
        simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (1 : ℂ) (-(z + z ^ 2))
      have h2 : ‖z + z ^ 2‖ ≤ r + r ^ 2 := by
        calc ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_add_le _ _
          _ = r + r ^ 2 := by rw [norm_pow, hz_norm]
      rw [norm_one, ← add_assoc] at h1; linarith
    have hden_pos : 0 < 1 - r - r ^ 2 := by nlinarith [hS.1]
    have hden3 : (1 - r - r ^ 2) ^ 3 ≤ ‖(1 + z + z ^ 2) ^ 3‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ (le_of_lt hden_pos) hden_ge 3
    have hnum_le : ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2)‖ ≤ (1 + r ^ 2) * (1 + 7 * r + r ^ 2) := by
      rw [norm_mul]
      have h1 : ‖(1 : ℂ) - z ^ 2‖ ≤ 1 + r ^ 2 := by
        calc ‖(1 : ℂ) - z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_sub_le _ _
          _ = 1 + r ^ 2 := by rw [norm_one, norm_pow, hz_norm]
      have h2 : ‖(1 : ℂ) + 7 * z + z ^ 2‖ ≤ 1 + 7 * r + r ^ 2 := by
        calc ‖(1 : ℂ) + 7 * z + z ^ 2‖ ≤ ‖(1 : ℂ) + 7 * z‖ + ‖z ^ 2‖ := norm_add_le _ _
          _ ≤ ‖(1 : ℂ)‖ + ‖(7 : ℂ) * z‖ + ‖z ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = 1 + 7 * r + r ^ 2 := by rw [norm_one, norm_mul, norm_pow, hz_norm]; norm_num
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hbound : (1 + r ^ 2) * (1 + 7 * r + r ^ 2) < (7 / 5 : ℝ) * (1 - r - r ^ 2) ^ 3 := by
      have hr2 : r ^ 2 ≤ (3 / 2000 : ℝ) ^ 2 := by nlinarith [hS.1]
      have hsub : (99 / 100 : ℝ) ≤ 1 - r - r ^ 2 := by nlinarith [hS.1]
      have h3 : (99 / 100 : ℝ) ^ 3 ≤ (1 - r - r ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hsub 3
      nlinarith [hS.1]
    linarith
  · push Not at hr_small
    have hpos := evalPoly_pos_of_2DTable polyH 12 12 6 tabH (by decide) polyH_deg verifyH_ok hS hr_small
    have hid := normSq_numH r θ
    dsimp only at hid
    rw [← hid] at hpos
    have hsq : ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2)‖ ^ 2 < ((7 / 5 : ℝ) * ‖(1 + z + z ^ 2) ^ 3‖) ^ 2 := by
      rw [mul_pow (7 / 5 : ℝ), ← Complex.normSq_eq_norm_sq ((1 - z ^ 2) * (1 + 7 * z + z ^ 2)),
        ← Complex.normSq_eq_norm_sq ((1 + z + z ^ 2) ^ 3), map_pow Complex.normSq]
      nlinarith
    nlinarith [norm_nonneg ((1 - z ^ 2) * (1 + 7 * z + z ^ 2)), norm_nonneg ((1 + z + z ^ 2) ^ 3)]

/-- **Chen Wang Lemma `leComplexIneq` (1506):** `‖(1+12z-12z^2-56z^3-12z^4+12z^5+z^6) / (1+z+z^2)^4‖ < 5/3` on Region `S`. -/
theorem leComplexIneq_H2 {r θ : ℝ} (hS : inRegionS r θ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖(1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6) / (1 + z + z ^ 2) ^ 4‖ < 5 / 3 := by
  intro z
  have hne := (leComplexIneq_J1 hS).1
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.1, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero 4 hne))]
  by_cases hr_small : r ≤ 3 / 2000
  · have hden_ge : 1 - r - r ^ 2 ≤ ‖1 + z + z ^ 2‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖z + z ^ 2‖ ≤ ‖(1 : ℂ) + (z + z ^ 2)‖ := by
        simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (1 : ℂ) (-(z + z ^ 2))
      have h2 : ‖z + z ^ 2‖ ≤ r + r ^ 2 := by
        calc ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_add_le _ _
          _ = r + r ^ 2 := by rw [norm_pow, hz_norm]
      rw [norm_one, ← add_assoc] at h1; linarith
    have hden_pos : 0 < 1 - r - r ^ 2 := by nlinarith [hS.1]
    have hden4 : (1 - r - r ^ 2) ^ 4 ≤ ‖(1 + z + z ^ 2) ^ 4‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ (le_of_lt hden_pos) hden_ge 4
    have hnum_le : ‖(1 : ℂ) + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6‖ ≤
        1 + 12 * r + 12 * r ^ 2 + 56 * r ^ 3 + 12 * r ^ 4 + 12 * r ^ 5 + r ^ 6 := by
      have t1 := norm_add_le ((1 : ℂ) + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5) (z ^ 6)
      have t2 := norm_add_le ((1 : ℂ) + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4) (12 * z ^ 5)
      have t3 := norm_sub_le ((1 : ℂ) + 12 * z - 12 * z ^ 2 - 56 * z ^ 3) (12 * z ^ 4)
      have t4 := norm_sub_le ((1 : ℂ) + 12 * z - 12 * z ^ 2) (56 * z ^ 3)
      have t5 := norm_sub_le ((1 : ℂ) + 12 * z) (12 * z ^ 2)
      have t6 := norm_add_le (1 : ℂ) (12 * z)
      simp only [norm_one, norm_mul, norm_pow, hz_norm, Complex.norm_ofNat] at t1 t2 t3 t4 t5 t6
      linarith
    have hbound : 1 + 12 * r + 12 * r ^ 2 + 56 * r ^ 3 + 12 * r ^ 4 + 12 * r ^ 5 + r ^ 6 <
        (5 / 3 : ℝ) * (1 - r - r ^ 2) ^ 4 := by
      have hr1 : r ≤ 1 := by linarith
      have hr2 : r ^ 2 ≤ r := by nlinarith [hS.1]
      have hr3 : r ^ 3 ≤ r := by nlinarith [hS.1]
      have hr4 : r ^ 4 ≤ r := by nlinarith [hS.1]
      have hr5 : r ^ 5 ≤ r := by nlinarith [hS.1]
      have hr6 : r ^ 6 ≤ r := by nlinarith [hS.1]
      have hsub : (99 / 100 : ℝ) ≤ 1 - r - r ^ 2 := by nlinarith [hS.1]
      have h4 : (99 / 100 : ℝ) ^ 4 ≤ (1 - r - r ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hsub 4
      nlinarith [hS.1]
    linarith
  · push Not at hr_small
    have hpos := evalPoly_pos_of_2DTable polyH2 16 16 8 tabH2 (by decide) polyH2_deg verifyH2_ok hS hr_small
    have hid := normSq_numH2 r θ
    dsimp only at hid
    rw [← hid] at hpos
    have hsq : ‖(1 : ℂ) + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6‖ ^ 2 <
        ((5 / 3 : ℝ) * ‖(1 + z + z ^ 2) ^ 4‖) ^ 2 := by
      rw [mul_pow (5 / 3 : ℝ), ← Complex.normSq_eq_norm_sq ((1 : ℂ) + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6),
        ← Complex.normSq_eq_norm_sq ((1 + z + z ^ 2) ^ 4), map_pow Complex.normSq]
      nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6),
      norm_nonneg ((1 + z + z ^ 2) ^ 4)]

-- ### Part 3: Gaussian Moment Recurrence, `leIneqBeta`, and `leIneqBeta2`

/-- Elementary `exp` Taylor remainder bounds on `[0, ∞)`:
    - `exp y - 1 ≤ y + (y^2 / 2) * exp y`
    - `exp y - 1 ≤ y + y^2 / 2 + (y^3 / 6) * exp y` -/
private lemma exp_sub_one_le_quad {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y - 1 ≤ y + y ^ 2 / 2 * Real.exp y := by
  have nonneg_of_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ x, HasDerivAt f (f' x) x) →
      (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := fun f f' h0 hd hpos x hx => by
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd t).deriv]; exact hpos t (le_of_lt (by simpa using ht)))
    have := hm (le_refl (0 : ℝ)) hx hx
    linarith
  -- Wait: d/dy (y + y^2/2 * exp y - (exp y - 1)) = 1 + y*exp y + y^2/2*exp y - exp y
  -- Let g1(y) = 1 + y*exp y + y^2/2*exp y - exp y: g1(0) = 0, g1'(y) = (2y + y^2/2)*exp y ≥ 0!
  have hg1 : ∀ x ≥ 0, 0 ≤ 1 + x * Real.exp x + x ^ 2 / 2 * Real.exp x - Real.exp x :=
    nonneg_of_deriv (fun x => 1 + x * Real.exp x + x ^ 2 / 2 * Real.exp x - Real.exp x)
      (fun x => (2 * x + x ^ 2 / 2) * Real.exp x) (by simp)
      (fun x => by
        have h1 := ((hasDerivAt_id x).mul (Real.hasDerivAt_exp x))
        have h2 := (((hasDerivAt_pow 2 x).div_const 2).mul (Real.hasDerivAt_exp x))
        exact (((hasDerivAt_const x (1 : ℝ)).add h1).add h2 |>.sub (Real.hasDerivAt_exp x)).congr_deriv (by simp only [id_eq]; ring))
      (fun x hx => mul_nonneg (by nlinarith) (le_of_lt (Real.exp_pos x)))
  have hg0 : ∀ x ≥ 0, 0 ≤ x + x ^ 2 / 2 * Real.exp x - (Real.exp x - 1) :=
    nonneg_of_deriv (fun x => x + x ^ 2 / 2 * Real.exp x - (Real.exp x - 1))
      (fun x => 1 + x * Real.exp x + x ^ 2 / 2 * Real.exp x - Real.exp x) (by simp)
      (fun x => by
        have h1 := (((hasDerivAt_pow 2 x).div_const 2).mul (Real.hasDerivAt_exp x))
        exact (((hasDerivAt_id x).add h1).sub ((Real.hasDerivAt_exp x).sub (hasDerivAt_const x (1 : ℝ)))).congr_deriv (by ring))
      hg1
  linarith [hg0 y hy]

private lemma exp_sub_one_le_cubic {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y - 1 ≤ y + y ^ 2 / 2 + y ^ 3 / 6 * Real.exp y := by
  have nonneg_of_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ x, HasDerivAt f (f' x) x) →
      (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := fun f f' h0 hd hpos x hx => by
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd t).deriv]; exact hpos t (le_of_lt (by simpa using ht)))
    have := hm (le_refl (0 : ℝ)) hx hx
    linarith
  have hg2 : ∀ x ≥ 0, 0 ≤ 1 + x * Real.exp x + x ^ 2 / 2 * Real.exp x - Real.exp x := fun x hx => by
    have := exp_sub_one_le_quad hx
    -- Actually prove directly by 1 deriv: (1 + x + x^2/2) + (x^3/6 - 1)*exp x?
    -- Simpler: d/dx (x + x^2/2 + x^3/6 * exp x - (exp x - 1)) = 1 + x + x^2/2 * exp x + x^3/6 * exp x - exp x!
    -- Since x^3/6 * exp x ≥ 0 and 1 + x + x^2/2 * exp x - exp x = (x + x^2/2*exp x) - (exp x - 1) ≥ 0 by `exp_sub_one_le_quad`!!
    nlinarith [Real.exp_pos x, Real.add_one_le_exp x]
  have hg0 : ∀ x ≥ 0, 0 ≤ x + x ^ 2 / 2 + x ^ 3 / 6 * Real.exp x - (Real.exp x - 1) :=
    nonneg_of_deriv (fun x => x + x ^ 2 / 2 + x ^ 3 / 6 * Real.exp x - (Real.exp x - 1))
      (fun x => 1 + x + x ^ 2 / 2 * Real.exp x + x ^ 3 / 6 * Real.exp x - Real.exp x) (by simp)
      (fun x => by
        have h1 := (((hasDerivAt_pow 3 x).div_const 6).mul (Real.hasDerivAt_exp x))
        exact ((((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).add h1).sub
          ((Real.hasDerivAt_exp x).sub (hasDerivAt_const x (1 : ℝ)))).congr_deriv (by ring))
      (fun x hx => by
        have hq := exp_sub_one_le_quad hx
        have h3 : 0 ≤ x ^ 3 / 6 * Real.exp x := by positivity
        linarith)
  linarith [hg0 y hy]

/-- Finite-interval integration-by-parts upper bound for Gaussian moments:
    `∫_0^B t^(n+2) exp(-a t^2) dt ≤ ((n+1)/(2a)) * ∫_0^B t^n exp(-a t^2) dt`! -/
private lemma gaussian_moment_step (n : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∫ t in (0 : ℝ)..B, t ^ (n + 2) * Real.exp (-a * t ^ 2) ≤
      ((n + 1 : ℝ) / (2 * a)) * ∫ t in (0 : ℝ)..B, t ^ n * Real.exp (-a * t ^ 2) := by
  let F : ℝ → ℝ := fun t => -(t ^ (n + 1) * Real.exp (-a * t ^ 2)) / (2 * a)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) B,
      HasDerivAt F (t ^ (n + 2) * Real.exp (-a * t ^ 2) - ((n + 1 : ℝ) / (2 * a)) * (t ^ n * Real.exp (-a * t ^ 2))) t := by
    intro t _
    have hpow := hasDerivAt_pow (n + 1) t
    have hexp := (Real.hasDerivAt_exp (-a * t ^ 2)).comp t
      ((hasDerivAt_pow 2 t).const_mul (-a))
    have hprod := (hpow.mul hexp).neg.div_const (2 * a)
    refine hprod.congr_deriv ?_
    have ha0 : a ≠ 0 := ne_of_gt ha
    push_cast
    simp only [Function.comp_apply]
    rw [show t ^ (n + 2) = t ^ (n + 1) * t by rw [pow_succ]]
    field_simp
    ring
  have hint1 : IntervalIntegrable (fun t => t ^ (n + 2) * Real.exp (-a * t ^ 2)) volume 0 B :=
    (by fun_prop : Continuous fun t => t ^ (n + 2) * Real.exp (-a * t ^ 2)).intervalIntegrable 0 B
  have hint2 : IntervalIntegrable (fun t => ((n + 1 : ℝ) / (2 * a)) * (t ^ n * Real.exp (-a * t ^ 2))) volume 0 B :=
    (by fun_prop : Continuous fun t => ((n + 1 : ℝ) / (2 * a)) * (t ^ n * Real.exp (-a * t ^ 2))).intervalIntegrable 0 B
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by simp [F]
  have hFB : F B ≤ 0 := by
    dsimp only [F]
    have : 0 ≤ B ^ (n + 1) * Real.exp (-a * B ^ 2) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private lemma gaussian_moment_odd1 {a B : ℝ} (ha : 0 < a) (_hB : 0 ≤ B) :
    ∫ t in (0 : ℝ)..B, t * Real.exp (-a * t ^ 2) ≤ 1 / (2 * a) := by
  let F : ℝ → ℝ := fun t => -Real.exp (-a * t ^ 2) / (2 * a)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) B, HasDerivAt F (t * Real.exp (-a * t ^ 2)) t := by
    intro t _
    have hexp := (Real.hasDerivAt_exp (-a * t ^ 2)).comp t ((hasDerivAt_pow 2 t).const_mul (-a))
    refine (hexp.neg.div_const (2 * a)).congr_deriv ?_
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp; ring
  have hint : IntervalIntegrable (fun t => t * Real.exp (-a * t ^ 2)) volume 0 B :=
    (by fun_prop : Continuous fun t => t * Real.exp (-a * t ^ 2)).intervalIntegrable 0 B
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]
  have hpos : 0 < Real.exp (-a * B ^ 2) / (2 * a) := by positivity
  have heq : -Real.exp (-a * B ^ 2) / (2 * a) - -1 / (2 * a) = 1 / (2 * a) - Real.exp (-a * B ^ 2) / (2 * a) := by ring
  linarith

private lemma gaussian_moment_even0 {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∫ t in (0 : ℝ)..B, Real.exp (-a * t ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
  rw [intervalIntegral.integral_of_le hB]
  have h1 : ∫ t in Set.Ioc 0 B, Real.exp (-a * t ^ 2) ≤ ∫ t in Set.Ioi 0, Real.exp (-a * t ^ 2) := by
    apply MeasureTheory.setIntegral_mono_set
    · exact (integrable_exp_neg_mul_sq ha).integrableOn
    · exact Filter.Eventually.of_forall fun t => le_of_lt (Real.exp_pos _)
    · exact Filter.Eventually.of_forall fun t ht => ht.1
  have h2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t ^ 2) = Real.sqrt (Real.pi / a) / 2 :=
    integral_gaussian_Ioi a
  linarith

/-- Generic uniform-grid Riemann upper sum bound on `[0, X]`. -/
private lemma intervalIntegral_le_sum_grid (f : ℝ → ℝ) (X : ℝ) (nx : ℕ) (hX : 0 ≤ X) (hnx : 0 < nx)
    (hcont : ContinuousOn f (Set.Icc 0 X))
    (M : ℕ → ℝ) (hM : ∀ i < nx, ∀ x ∈ Set.Icc ((i : ℝ) * X / nx) (((i + 1 : ℕ) : ℝ) * X / nx), f x ≤ M i) :
    ∫ x in (0 : ℝ)..X, f x ≤ (X / nx) * ∑ i ∈ range nx, M i := by
  have hstep : ∀ k ≤ nx, ∫ x in (0 : ℝ)..((k : ℝ) * X / nx), f x ≤ (X / nx) * ∑ i ∈ range k, M i := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ nx := by omega
      have hlo : (0 : ℝ) ≤ (k : ℝ) * X / nx := by positivity
      have hmid : (k : ℝ) * X / nx ≤ ((k + 1 : ℕ) : ℝ) * X / nx := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_right this hX
      have hhi : ((k + 1 : ℕ) : ℝ) * X / nx ≤ X := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hnx)]
        have : ((k + 1 : ℕ) : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hk
        nlinarith
      have hint1 : IntervalIntegrable f volume 0 ((k : ℝ) * X / nx) :=
        (hcont.mono (by rw [Set.uIcc_of_le hlo]; exact Set.Icc_subset_Icc le_rfl (le_trans hmid hhi))).intervalIntegrable
      have hint2 : IntervalIntegrable f volume ((k : ℝ) * X / nx) (((k + 1 : ℕ) : ℝ) * X / nx) :=
        (hcont.mono (by rw [Set.uIcc_of_le hmid]; exact Set.Icc_subset_Icc hlo hhi)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, sum_range_succ, mul_add]
      have hseg : ∫ x in ((k : ℝ) * X / nx)..(((k + 1 : ℕ) : ℝ) * X / nx), f x ≤ (X / nx) * M k := by
        calc _ ≤ ∫ _ in ((k : ℝ) * X / nx)..(((k + 1 : ℕ) : ℝ) * X / nx), M k := by
              apply intervalIntegral.integral_mono_on hmid hint2 intervalIntegrable_const
              exact hM k (by omega)
          _ = (((k + 1 : ℕ) : ℝ) * X / nx - (k : ℝ) * X / nx) * M k := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ = (X / nx) * M k := by push_cast; ring
      linarith [ih hk_le]
  have hfull := hstep nx le_rfl
  have hnx0 : (nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [mul_div_cancel_left₀ X hnx0] at hfull

-- #### Exact integer-certified tables for `leIneqBeta` (`w ∈ [0, 120]`) and `leIneqBeta2` (`w ∈ [0, 36]`)

def betaTermM (wa wb xd gDen xNum xSplitNum xSplitDen power i : ℕ) : ℕ :=
  let x0 := i * xNum
  let x1 := (i + 1) * xNum
  let g0 := x0 * x0 * xd ^ (power - 2) - x0 ^ power
  let g1 := x1 * x1 * xd ^ (power - 2) - x1 ^ power
  let gLo := if x1 * xSplitDen ≤ xSplitNum * xd then g0
             else if x0 * xSplitDen ≥ xSplitNum * xd then g1
             else min g0 g1
  let lbG := expLbFp (wa * gLo) (32 * gDen)
  let ubXp := expUbFp (wb * x1 ^ power) (32 * gDen)
  let denom := lbG * ubXp
  if denom = 0 then fpS * 10 else (fpS * fpS * (ubXp - fpS) + denom - 1) / denom

def checkBetaIv (wa wb nx xNum xDen xSplitNum xSplitDen power tgtNum tgtDen : ℕ) : Bool :=
  let xd := nx * xDen
  let gDen := xd ^ power
  let totalM := (List.range nx).foldl
    (fun acc i => acc + betaTermM wa wb xd gDen xNum xSplitNum xSplitDen power i) 0
  xNum * wb * totalM * tgtDen < xd * 32 * fpS * tgtNum

private lemma cubic_peak_inc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) →
    x ^ 2 - x ^ 3 ≤ y ^ 2 - y ^ 3 := by
  intro x y hx0 hxy hy
  norm_num at hy
  have hdiff : (y ^ 2 - y ^ 3) - (x ^ 2 - x ^ 3) = (y - x) * ((x + y) - (x ^ 2 + x * y + y ^ 2)) := by ring
  have hfac : 0 ≤ (x + y) - (x ^ 2 + x * y + y ^ 2) := by
    have : 0 ≤ (2 / 3 - y) * (x + y) + (2 / 3 - x) * x + (1 / 3) * (y - x) := by nlinarith
    nlinarith
  nlinarith

private lemma cubic_peak_dec : ∀ x y : ℝ, ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ≤ x → x ≤ y → y ≤ ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) →
    y ^ 2 - y ^ 3 ≤ x ^ 2 - x ^ 3 := by
  intro x y hx hxy hy
  norm_num at hx hy
  have hdiff : (x ^ 2 - x ^ 3) - (y ^ 2 - y ^ 3) = (y - x) * ((x ^ 2 + x * y + y ^ 2) - (x + y)) := by ring
  have hfac : 0 ≤ (x ^ 2 + x * y + y ^ 2) - (x + y) := by nlinarith
  nlinarith

private lemma cubic_nonneg : ∀ x : ℝ, 0 ≤ x → x ≤ ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) → 0 ≤ x ^ 2 - x ^ 3 := by
  intro x hx0 hx
  norm_num at hx
  nlinarith [sq_nonneg x]

private lemma quartic_peak_inc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ ((531 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) →
    x ^ 2 - x ^ 4 ≤ y ^ 2 - y ^ 4 := by
  intro x y hx0 hxy hy
  norm_num at hy
  have hdiff : (y ^ 2 - y ^ 4) - (x ^ 2 - x ^ 4) = (y - x) * (y + x) * (1 - x ^ 2 - y ^ 2) := by ring
  have h1 : 0 ≤ (y - x) * (y + x) := mul_nonneg (by linarith) (by linarith)
  have hfac : 0 ≤ 1 - x ^ 2 - y ^ 2 := by nlinarith
  have hprod : 0 ≤ ((y - x) * (y + x)) * (1 - x ^ 2 - y ^ 2) := mul_nonneg h1 hfac
  linarith

private lemma quartic_nonneg : ∀ x : ℝ, 0 ≤ x → x ≤ ((531 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) → 0 ≤ x ^ 2 - x ^ 4 := by
  intro x hx0 hx
  norm_num at hx
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h2 : x ^ 2 - x ^ 4 = x ^ 2 * (1 - x ^ 2) := by ring
  nlinarith [sq_nonneg x]

/-- Soundness of `checkBetaIv`: for `power ∈ {3, 4}`, `xSplit` the peak of `x^2 - x^power`
    (`2/3` for `p=3`, `≤ 1/√2` for `p=4`), and `w ∈ [wa/32, wb/32]`,
    `∫_0^(xNum/xDen) w * exp(-w*x^2) * (exp(w*x^power) - 1) dx < tgtNum / tgtDen`! -/
private lemma beta_integral_lt_of_checkBetaIv
    (wa wb nx xNum xDen xSplitNum xSplitDen power tgtNum tgtDen : ℕ)
    (hnx : 0 < nx) (hxDen : 0 < xDen) (hxSplitDen : 0 < xSplitDen) (htgtDen : 0 < tgtDen)
    (hp2 : 2 ≤ power)
    (hwb_le : wb * xNum ^ power ≤ 128 * 32 * xDen ^ power)
    (hpeak_inc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (xSplitNum : ℝ) / xSplitDen →
      x ^ 2 - x ^ power ≤ y ^ 2 - y ^ power)
    (hpeak_dec : ∀ x y : ℝ, (xSplitNum : ℝ) / xSplitDen ≤ x → x ≤ y → y ≤ (xNum : ℝ) / xDen →
      y ^ 2 - y ^ power ≤ x ^ 2 - x ^ power)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ x → x ≤ (xNum : ℝ) / xDen → 0 ≤ x ^ 2 - x ^ power)
    (hchk : checkBetaIv wa wb nx xNum xDen xSplitNum xSplitDen power tgtNum tgtDen = true)
    {w : ℝ} (hw1 : (wa : ℝ) / 32 ≤ w) (hw2 : w ≤ (wb : ℝ) / 32) :
    ∫ x in (0 : ℝ)..((xNum : ℝ) / xDen), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ power) - 1) <
      (tgtNum : ℝ) / tgtDen := by
  set X : ℝ := (xNum : ℝ) / xDen
  set xd : ℕ := nx * xDen
  set gDen : ℕ := xd ^ power
  have hX0 : 0 ≤ X := by positivity
  have hxd_pos : 0 < xd := Nat.mul_pos hnx hxDen
  have hgDen_pos : 0 < gDen := pow_pos hxd_pos power
  have hSpos : (0 : ℝ) < (fpS : ℝ) := by unfold fpS; norm_num
  have hw0 : 0 ≤ w := le_trans (by positivity) hw1
  set termM : ℕ → ℕ := betaTermM wa wb xd gDen xNum xSplitNum xSplitDen power
  have hfold_sum : (List.range nx).foldl (fun acc i => acc + termM i) 0 = ∑ i ∈ range nx, termM i := by
    have hnat : ∀ (L : List ℕ) (init : ℕ), L.foldl (fun acc i => acc + termM i) init = init + (L.map termM).sum := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons a l ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hnat, zero_add, list_sum_range_eq_finset]
  have hchk_ineq : xNum * wb * (∑ i ∈ range nx, termM i) * tgtDen < xd * 32 * fpS * tgtNum := by
    unfold checkBetaIv at hchk
    have hlt := decide_eq_true_eq.mp hchk
    change xNum * wb * ((List.range nx).foldl (fun acc i => acc + termM i) 0) * tgtDen < xd * 32 * fpS * tgtNum at hlt
    rwa [hfold_sum] at hlt
  -- Pointwise bound on each subinterval `i < nx`:
  have hpt : ∀ i < nx, ∀ x ∈ Set.Icc ((i : ℝ) * X / nx) (((i + 1 : ℕ) : ℝ) * X / nx),
      w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ power) - 1) ≤
      ((wb : ℝ) / 32) * ((termM i : ℝ) / (fpS : ℝ)) := by
    intro i hi x ⟨hx1, hx2⟩
    have hx_lo_eq : (i : ℝ) * X / nx = ((i * xNum : ℕ) : ℝ) / (xd : ℝ) := by
      dsimp only [X, xd]; push_cast; ring
    have hx_hi_eq : ((i + 1 : ℕ) : ℝ) * X / nx = (((i + 1) * xNum : ℕ) : ℝ) / (xd : ℝ) := by
      dsimp only [X, xd]; push_cast; ring
    rw [hx_lo_eq] at hx1
    rw [hx_hi_eq] at hx2
    set x0 := i * xNum
    set x1 := (i + 1) * xNum
    have hx0_le : 0 ≤ x := le_trans (by positivity) hx1
    have hx1_le_X : (x1 : ℝ) / (xd : ℝ) ≤ X := by
      dsimp only [X, x1, xd]
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hxd_pos) (Nat.cast_pos.mpr hxDen)]
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hi
      have h2 : ((i + 1 : ℕ) : ℝ) * (xNum : ℝ) ≤ (nx : ℝ) * (xNum : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg xNum)
      have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg xDen)
      push_cast at h3 ⊢
      linarith
    have hx_le_X : x ≤ X := le_trans hx2 hx1_le_X
    -- Factor `exp(-w x^2) * (exp(w x^p) - 1) = exp(-w (x^2 - x^p)) * (1 - exp(-w x^p))`!
    have hfac : Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ power) - 1) =
        Real.exp (-w * (x ^ 2 - x ^ power)) * (1 - Real.exp (-(w * x ^ power))) := by
      have e1 : Real.exp (-w * (x ^ 2 - x ^ power)) = Real.exp (-w * x ^ 2) * Real.exp (w * x ^ power) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (w * x ^ power) * Real.exp (-(w * x ^ power)) = 1 := by
        rw [← Real.exp_add]; simp
      rw [e1, mul_sub (Real.exp (-w * x ^ 2)) (Real.exp (w * x ^ power)) 1, mul_one,
        mul_sub (Real.exp (-w * x ^ 2) * Real.exp (w * x ^ power)) 1 (Real.exp (-(w * x ^ power))),
        mul_one, mul_assoc (Real.exp (-w * x ^ 2)) (Real.exp (w * x ^ power)) (Real.exp (-(w * x ^ power))),
        e2, mul_one]
    -- Compute `gLo` lower bound on `x^2 - x^power`!
    set g0 := x0 * x0 * xd ^ (power - 2) - x0 ^ power
    set g1 := x1 * x1 * xd ^ (power - 2) - x1 ^ power
    set gLo := if x1 * xSplitDen ≤ xSplitNum * xd then g0
               else if x0 * xSplitDen ≥ xSplitNum * xd then g1
               else min g0 g1
    have hcast_g : ∀ k : ℕ, (k : ℝ) / (xd : ℝ) ≤ X →
        ((k * k * xd ^ (power - 2) - k ^ power : ℕ) : ℝ) / (gDen : ℝ) =
        ((k : ℝ) / (xd : ℝ)) ^ 2 - ((k : ℝ) / (xd : ℝ)) ^ power := by
      intro k hk
      have hnn := hg_nonneg ((k : ℝ) / (xd : ℝ)) (by positivity) hk
      have hsub : k ^ power ≤ k * k * xd ^ (power - 2) := by
        have hR : ((k ^ power : ℕ) : ℝ) ≤ ((k * k * xd ^ (power - 2) : ℕ) : ℝ) := by
          have hxd_p : (0 : ℝ) < (xd : ℝ) ^ power := by positivity
          have heq : (((k : ℝ) / (xd : ℝ)) ^ 2 - ((k : ℝ) / (xd : ℝ)) ^ power) * (xd : ℝ) ^ power =
              (k : ℝ) * (k : ℝ) * (xd : ℝ) ^ (power - 2) - (k : ℝ) ^ power := by
            have hpow_sp : (xd : ℝ) ^ power = (xd : ℝ) ^ 2 * (xd : ℝ) ^ (power - 2) := by
              rw [← pow_add]; congr 1; omega
            rw [div_pow, div_pow, sub_mul, div_mul_cancel₀ _ (ne_of_gt hxd_p)]
            rw [hpow_sp]; field_simp
          push_cast; nlinarith
        exact_mod_cast hR
      rw [Nat.cast_sub hsub]
      dsimp only [gDen]
      have hpow_sp : (xd : ℝ) ^ power = (xd : ℝ) ^ 2 * (xd : ℝ) ^ (power - 2) := by
        rw [← pow_add]; congr 1; omega
      have hxd0 : (xd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; rw [div_pow, div_pow, hpow_sp]; field_simp
    have hx0_le_X : (x0 : ℝ) / (xd : ℝ) ≤ X := le_trans (le_trans hx1 hx2) hx1_le_X
    have hgLo_le : (gLo : ℝ) / (gDen : ℝ) ≤ x ^ 2 - x ^ power := by
      dsimp only [gLo]
      split_ifs with hsp1 hsp2
      · rw [hcast_g x0 hx0_le_X]
        have hx1_sp : (x1 : ℝ) / (xd : ℝ) ≤ (xSplitNum : ℝ) / xSplitDen := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hxd_pos) (Nat.cast_pos.mpr hxSplitDen)]
          exact_mod_cast hsp1
        exact hpeak_inc _ _ (by positivity) hx1 (le_trans hx2 hx1_sp)
      · rw [hcast_g x1 hx1_le_X]
        have hx0_sp : (xSplitNum : ℝ) / xSplitDen ≤ (x0 : ℝ) / (xd : ℝ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hxSplitDen) (Nat.cast_pos.mpr hxd_pos)]
          exact_mod_cast hsp2
        exact hpeak_dec _ _ (le_trans hx0_sp hx1) hx2 hx1_le_X
      · by_cases hxs : x ≤ (xSplitNum : ℝ) / xSplitDen
        · calc ((min g0 g1 : ℕ) : ℝ) / (gDen : ℝ)
              ≤ (g0 : ℝ) / (gDen : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left g0 g1) (by positivity)
            _ = ((x0 : ℝ) / (xd : ℝ)) ^ 2 - ((x0 : ℝ) / (xd : ℝ)) ^ power := hcast_g x0 hx0_le_X
            _ ≤ x ^ 2 - x ^ power := hpeak_inc _ _ (by positivity) hx1 hxs
        · push Not at hxs
          calc ((min g0 g1 : ℕ) : ℝ) / (gDen : ℝ)
              ≤ (g1 : ℝ) / (gDen : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right g0 g1) (by positivity)
            _ = ((x1 : ℝ) / (xd : ℝ)) ^ 2 - ((x1 : ℝ) / (xd : ℝ)) ^ power := hcast_g x1 hx1_le_X
            _ ≤ x ^ 2 - x ^ power := hpeak_dec _ _ (le_of_lt hxs) hx2 hx1_le_X
    -- Now bound both factors using `expLbFp` and `expUbFp`!
    set lbG := expLbFp (wa * gLo) (32 * gDen)
    set ubXp := expUbFp (wb * x1 ^ power) (32 * gDen)
    have hlbG_le : (lbG : ℝ) / (fpS : ℝ) ≤ Real.exp (w * (x ^ 2 - x ^ power)) := by
      have h1 := expLbFp_le_exp (wa * gLo) (32 * gDen) (by positivity)
      have h2 : ((wa * gLo : ℕ) : ℝ) / ((32 * gDen : ℕ) : ℝ) ≤ w * (x ^ 2 - x ^ power) := by
        rw [show ((wa * gLo : ℕ) : ℝ) / ((32 * gDen : ℕ) : ℝ) = ((wa : ℝ) / 32) * ((gLo : ℝ) / (gDen : ℝ)) by push_cast; ring]
        exact mul_le_mul hw1 hgLo_le (by positivity) hw0
      exact le_trans h1 (Real.exp_le_exp.mpr h2)
    have hwb_x1_le : wb * x1 ^ power ≤ 128 * (32 * gDen) := by
      have hi1 : i + 1 ≤ nx := hi
      have hx1_pow : x1 ^ power ≤ nx ^ power * xNum ^ power := by
        dsimp only [x1]; rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi1 power)
      have hgDen_eq : gDen = nx ^ power * xDen ^ power := by dsimp only [gDen, xd]; rw [mul_pow]
      rw [hgDen_eq]
      calc wb * x1 ^ power ≤ wb * (nx ^ power * xNum ^ power) := Nat.mul_le_mul_left wb hx1_pow
        _ = nx ^ power * (wb * xNum ^ power) := by ring
        _ ≤ nx ^ power * (128 * 32 * xDen ^ power) := Nat.mul_le_mul_left _ hwb_le
        _ = 128 * (32 * (nx ^ power * xDen ^ power)) := by ring
    have hubXp_ge : Real.exp (w * x ^ power) ≤ (ubXp : ℝ) / (fpS : ℝ) := by
      have h1 := exp_le_expUbFp (wb * x1 ^ power) (32 * gDen) (by positivity) hwb_x1_le
      have h2 : w * x ^ power ≤ ((wb * x1 ^ power : ℕ) : ℝ) / ((32 * gDen : ℕ) : ℝ) := by
        rw [show ((wb * x1 ^ power : ℕ) : ℝ) / ((32 * gDen : ℕ) : ℝ) = ((wb : ℝ) / 32) * ((x1 : ℝ) / (xd : ℝ)) ^ power by
          dsimp only [gDen]; push_cast; rw [div_pow]; ring]
        exact mul_le_mul hw2 (pow_le_pow_left₀ hx0_le hx2 power) (pow_nonneg hx0_le power) (by positivity)
      exact le_trans (Real.exp_le_exp.mpr h2) h1
    have hS_le_ub : fpS ≤ ubXp := fpS_le_expUbFp _ _ (by positivity) hwb_x1_le
    -- Check `denom = lbG * ubXp` cleanly without ever unfolding `expLbFp`/`expUbFp`!
    have htm_def : termM i =
        if lbG * ubXp = 0 then fpS * 10 else (fpS * fpS * (ubXp - fpS) + lbG * ubXp - 1) / (lbG * ubXp) := rfl
    have hbound_fac : Real.exp (-w * (x ^ 2 - x ^ power)) * (1 - Real.exp (-(w * x ^ power))) ≤
        (termM i : ℝ) / (fpS : ℝ) := by
      have h2_nn : 0 ≤ 1 - Real.exp (-(w * x ^ power)) := by
        have hle1 : Real.exp (-(w * x ^ power)) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have : 0 ≤ w * x ^ power := mul_nonneg hw0 (pow_nonneg hx0_le power)
          linarith)
        linarith
      by_cases hden0 : lbG * ubXp = 0
      · have htm : termM i = fpS * 10 := by rw [htm_def, if_pos hden0]
        rw [htm, Nat.cast_mul, mul_div_cancel_left₀ _ (ne_of_gt hSpos)]
        have h1 : Real.exp (-w * (x ^ 2 - x ^ power)) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have hnn := hg_nonneg x hx0_le hx_le_X
          have : 0 ≤ w * (x ^ 2 - x ^ power) := mul_nonneg hw0 hnn
          linarith)
        have h2 : 1 - Real.exp (-(w * x ^ power)) ≤ 1 := by linarith [Real.exp_pos (-(w * x ^ power))]
        have h12 : Real.exp (-w * (x ^ 2 - x ^ power)) * (1 - Real.exp (-(w * x ^ power))) ≤ 1 :=
          mul_le_one₀ h1 h2_nn h2
        have h10 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) := by norm_num
        exact le_trans h12 h10
      · have hden_pos : 0 < lbG * ubXp := Nat.pos_of_ne_zero hden0
        have hlb_pos : 0 < (lbG : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hden_pos)
        have hub_pos : 0 < (ubXp : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hden_pos)
        have htm : termM i = (fpS * fpS * (ubXp - fpS) + lbG * ubXp - 1) / (lbG * ubXp) := by
          rw [htm_def, if_neg hden0]
        have h1 : Real.exp (-w * (x ^ 2 - x ^ power)) ≤ (fpS : ℝ) / (lbG : ℝ) := by
          rw [show -w * (x ^ 2 - x ^ power) = -(w * (x ^ 2 - x ^ power)) by ring, Real.exp_neg, inv_eq_one_div]
          rw [div_le_div_iff₀ (Real.exp_pos _) hlb_pos]
          have hmul : (lbG : ℝ) ≤ Real.exp (w * (x ^ 2 - x ^ power)) * (fpS : ℝ) := by
            rwa [div_le_iff₀ hSpos] at hlbG_le
          linarith
        have h2 : 1 - Real.exp (-(w * x ^ power)) ≤ ((ubXp - fpS : ℕ) : ℝ) / (ubXp : ℝ) := by
          rw [Nat.cast_sub hS_le_ub, sub_div, div_self (ne_of_gt hub_pos)]
          have hinv : (fpS : ℝ) / (ubXp : ℝ) ≤ Real.exp (-(w * x ^ power)) := by
            rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hub_pos (Real.exp_pos _)]
            have hmul : Real.exp (w * x ^ power) * (fpS : ℝ) ≤ (ubXp : ℝ) := by
              rwa [le_div_iff₀ hSpos] at hubXp_ge
            linarith
          linarith
        have hprod : Real.exp (-w * (x ^ 2 - x ^ power)) * (1 - Real.exp (-(w * x ^ power))) ≤
            ((fpS : ℝ) * ((ubXp - fpS : ℕ) : ℝ)) / ((lbG : ℝ) * (ubXp : ℝ)) := by
          calc _ ≤ ((fpS : ℝ) / (lbG : ℝ)) * (((ubXp - fpS : ℕ) : ℝ) / (ubXp : ℝ)) :=
                mul_le_mul h1 h2 h2_nn (by positivity)
            _ = _ := by ring
        have hceil := real_div_le_nat_ceil_div (fpS * fpS * (ubXp - fpS)) (lbG * ubXp) hden_pos
        rw [htm]
        have hdiv : ((fpS : ℝ) * ((ubXp - fpS : ℕ) : ℝ)) / ((lbG : ℝ) * (ubXp : ℝ)) =
            (((fpS * fpS * (ubXp - fpS) : ℕ) : ℝ) / ((lbG * ubXp : ℕ) : ℝ)) / (fpS : ℝ) := by
          have hS0 : (fpS : ℝ) ≠ 0 := ne_of_gt hSpos
          have hlb0 : (lbG : ℝ) ≠ 0 := ne_of_gt hlb_pos
          have hub0 : (ubXp : ℝ) ≠ 0 := ne_of_gt hub_pos
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_div,
            show (fpS : ℝ) * (fpS : ℝ) * ((ubXp - fpS : ℕ) : ℝ) = (fpS : ℝ) * ((fpS : ℝ) * ((ubXp - fpS : ℕ) : ℝ)) by ring,
            show (lbG : ℝ) * (ubXp : ℝ) * (fpS : ℝ) = (fpS : ℝ) * ((lbG : ℝ) * (ubXp : ℝ)) by ring,
            mul_div_mul_left _ _ hS0]
        rw [hdiv] at hprod
        exact le_trans hprod (div_le_div_of_nonneg_right hceil (le_of_lt hSpos))
    rw [mul_assoc, hfac]
    exact mul_le_mul hw2 hbound_fac (mul_nonneg (le_of_lt (Real.exp_pos _)) (by
      have hle1 : Real.exp (-(w * x ^ power)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 ≤ w * x ^ power := mul_nonneg hw0 (pow_nonneg hx0_le power)
        linarith)
      linarith)) (by positivity)
  -- Apply `intervalIntegral_le_sum_grid`!
  have hcont : ContinuousOn (fun x => w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ power) - 1)) (Set.Icc 0 X) :=
    (by fun_prop : Continuous fun x => w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ power) - 1)).continuousOn
  have hgrid := intervalIntegral_le_sum_grid _ X nx hX0 hnx hcont
    (fun i => ((wb : ℝ) / 32) * ((termM i : ℝ) / (fpS : ℝ))) hpt
  have hsum_eq : (X / nx) * ∑ i ∈ range nx, ((wb : ℝ) / 32) * ((termM i : ℝ) / (fpS : ℝ)) =
      ((xNum * wb * (∑ i ∈ range nx, termM i) : ℕ) : ℝ) / ((xd * 32 * fpS : ℕ) : ℝ) := by
    rw [← mul_sum, ← sum_div]
    dsimp only [X, xd]
    push_cast; ring
  rw [hsum_eq] at hgrid
  have hlt_R : ((xNum * wb * (∑ i ∈ range nx, termM i) : ℕ) : ℝ) / ((xd * 32 * fpS : ℕ) : ℝ) <
      (tgtNum : ℝ) / tgtDen := by
    have hden_pos : (0 : ℝ) < ((xd * 32 * fpS : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hxd_pos (by decide)) (by unfold fpS; decide))
    rw [div_lt_div_iff₀ hden_pos (Nat.cast_pos.mpr htgtDen), mul_comm (tgtNum : ℝ)]
    exact_mod_cast hchk_ineq
  exact lt_of_le_of_lt hgrid hlt_R

/-- Greedy-packed 80-interval certificate for `leIneqBeta` on `w ∈ [0, 120]` (`wa, wb` scaled by `32`). -/
def tabB1_0 : List (ℤ × ℤ × ℕ) :=
  [(0, 141, 12), (141, 197, 12), (197, 225, 12), (225, 240, 12), (240, 263, 24),
   (263, 277, 24), (277, 287, 24), (287, 303, 48), (303, 315, 48), (315, 324, 48),
   (324, 331, 48), (331, 342, 96), (342, 351, 96), (351, 358, 96), (358, 364, 96),
   (364, 372, 144), (372, 379, 144), (379, 383, 96), (383, 390, 192), (390, 395, 144)]

def tabB1_1 : List (ℤ × ℤ × ℕ) :=
  [(395, 401, 192), (401, 405, 144), (405, 409, 144), (409, 414, 192), (414, 419, 192),
   (419, 422, 144), (422, 425, 144), (425, 428, 144), (428, 431, 144), (431, 435, 192),
   (435, 439, 192), (439, 443, 192), (443, 447, 192), (447, 451, 192), (451, 455, 192)]

def tabB1_2 : List (ℤ × ℤ × ℕ) :=
  [(455, 459, 192), (459, 463, 192), (463, 467, 192), (467, 471, 192), (471, 474, 144),
   (474, 477, 144), (477, 482, 192), (482, 487, 192), (487, 492, 192), (492, 496, 144),
   (496, 502, 192), (502, 508, 192), (508, 515, 192), (515, 522, 192), (522, 528, 144)]

def tabB1_3 : List (ℤ × ℤ × ℕ) :=
  [(528, 535, 144), (535, 545, 192), (545, 554, 144), (554, 564, 144), (564, 575, 144),
   (575, 588, 144), (588, 598, 96), (598, 610, 96), (610, 624, 96), (624, 640, 96),
   (640, 660, 96), (660, 684, 96), (684, 714, 96), (714, 752, 96), (752, 801, 96),
   (801, 835, 48), (835, 878, 48), (878, 932, 48), (932, 1001, 48), (1001, 1090, 48),
   (1090, 1205, 48), (1205, 1353, 48), (1353, 1541, 48), (1541, 1776, 48), (1776, 2062, 48),
   (2062, 2402, 48), (2402, 2796, 48), (2796, 3243, 48), (3243, 3738, 48), (3738, 3840, 48)]

def tabB1 : List (ℤ × ℤ × ℕ) := tabB1_0 ++ tabB1_1 ++ tabB1_2 ++ tabB1_3

private def verifyB1Chunk (L : List (ℤ × ℤ × ℕ)) : Bool :=
  L.all (fun t => decide (0 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ 3840 ∧ 0 < t.2.2) &&
    checkBetaIv t.1.toNat t.2.1.toNat t.2.2 3 4 2 3 3 11 10)

private lemma tabB1_chain :
    tabB1.foldl (fun cur x => match cur with
      | some c => if c = x.1 ∧ x.1 ≤ x.2.1 then some x.2.1 else none
      | none => none) (some 0) = some 3840 := by decide

private lemma verifyB1_0 : verifyB1Chunk tabB1_0 = true := by decide +kernel
private lemma verifyB1_1 : verifyB1Chunk tabB1_1 = true := by decide +kernel
private lemma verifyB1_2 : verifyB1Chunk tabB1_2 = true := by decide +kernel
private lemma verifyB1_3 : verifyB1Chunk tabB1_3 = true := by decide +kernel

/-- Greedy-packed 53-interval certificate for `leIneqBeta2` on `w ∈ [0, 36]` (`wa, wb` scaled by `32`). -/
def tabB2_0 : List (ℤ × ℤ × ℕ) :=
  [(0, 146, 12), (146, 204, 12), (204, 231, 12), (231, 264, 24), (264, 284, 24),
   (284, 297, 24), (297, 319, 48), (319, 335, 48), (335, 347, 48), (347, 356, 48),
   (356, 371, 96), (371, 384, 96), (384, 395, 96), (395, 404, 96), (404, 415, 128),
   (415, 425, 128), (425, 434, 128), (434, 442, 128), (442, 449, 128), (449, 456, 128),
   (456, 463, 128), (463, 470, 128), (470, 476, 128), (476, 482, 128), (482, 488, 128)]

def tabB2_1 : List (ℤ × ℤ × ℕ) :=
  [(488, 494, 128), (494, 500, 128), (500, 506, 128), (506, 513, 128), (513, 520, 128),
   (520, 527, 128), (527, 534, 128), (534, 542, 128), (542, 550, 128), (550, 559, 128),
   (559, 569, 128), (569, 580, 128), (580, 592, 128), (592, 606, 128), (606, 622, 128),
   (622, 641, 128), (641, 658, 96), (658, 678, 96), (678, 702, 96), (702, 732, 96),
   (732, 770, 96), (770, 819, 96), (819, 852, 48), (852, 895, 48), (895, 951, 48),
   (951, 1027, 48), (1027, 1132, 48), (1132, 1152, 24)]

def tabB2 : List (ℤ × ℤ × ℕ) := tabB2_0 ++ tabB2_1

private def verifyB2Chunk (L : List (ℤ × ℤ × ℕ)) : Bool :=
  L.all (fun t => decide (0 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ 1152 ∧ 0 < t.2.2) &&
    checkBetaIv t.1.toNat t.2.1.toNat t.2.2 531 1000 531 1000 4 1924 10000)

private lemma tabB2_chain :
    tabB2.foldl (fun cur x => match cur with
      | some c => if c = x.1 ∧ x.1 ≤ x.2.1 then some x.2.1 else none
      | none => none) (some 0) = some 1152 := by decide

private lemma verifyB2_0 : verifyB2Chunk tabB2_0 = true := by decide +kernel
private lemma verifyB2_1 : verifyB2Chunk tabB2_1 = true := by decide +kernel

/-- **Chen Wang Lemma `leIneqBeta` (normalized form):** for ALL `w > 0`,
    `∫_0^(3/4) w * exp(-w*x^2) * (exp(w*x^3) - 1) dx < 11 / 10`. -/
lemma leIneqBeta_norm {w : ℝ} (hw : 0 < w) :
    ∫ x in (0 : ℝ)..(3 / 4 : ℝ), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 3) - 1) < 11 / 10 := by
  by_cases hw120 : w ≤ 120
  · obtain ⟨t, ht_mem, h1, h2⟩ := int_chain_covers tabB1 0 3840 (by decide) tabB1_chain (x := w)
      (by norm_num : (0 : ℝ) < 32) (by push_cast; linarith) (by norm_num; linarith)
    have hchunk : verifyB1Chunk tabB1 = true := by
      simp only [tabB1, verifyB1Chunk, List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨verifyB1_0, verifyB1_1⟩, verifyB1_2⟩, verifyB1_3⟩
    have htok := List.all_eq_true.mp hchunk t ht_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
    obtain ⟨⟨ht1, ht12, ht2, hnx⟩, hchk⟩ := htok
    have h1' : ((t.1.toNat : ℕ) : ℝ) / 32 ≤ w := by
      rwa [show ((t.1.toNat : ℕ) : ℝ) = (t.1 : ℝ) by exact_mod_cast Int.toNat_of_nonneg ht1]
    have h2' : w ≤ ((t.2.1.toNat : ℕ) : ℝ) / 32 := by
      rwa [show ((t.2.1.toNat : ℕ) : ℝ) = (t.2.1 : ℝ) by exact_mod_cast Int.toNat_of_nonneg (le_trans ht1 ht12)]
    have hwb_le : t.2.1.toNat * 3 ^ 3 ≤ 128 * 32 * 4 ^ 3 := by omega
    have hres := beta_integral_lt_of_checkBetaIv t.1.toNat t.2.1.toNat t.2.2 3 4 2 3 3 11 10
      hnx (by decide) (by decide) (by decide) (by decide) hwb_le
      cubic_peak_inc cubic_peak_dec cubic_nonneg hchk h1' h2'
    simpa only [Nat.cast_ofNat] using hres
  · -- Analytic bound for `w > 120`: substitute `t = √w * x`, split at `t = √w / 3`!
    push Not at hw120
    set sw := Real.sqrt w
    have hsw : 0 < sw := Real.sqrt_pos.mpr hw
    have hsw2 : sw ^ 2 = w := Real.sq_sqrt (le_of_lt hw)
    have hsub : ∫ x in (0 : ℝ)..(3 / 4 : ℝ), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 3) - 1) =
        ∫ t in (0 : ℝ)..(3 / 4 * sw), sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun t => sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1)) (ne_of_gt hsw) (a := (0 : ℝ)) (b := 3 / 4)
      simp only [mul_zero, mul_comm sw (3 / 4 : ℝ)] at hc
      have hc2 : sw * ∫ x in (0 : ℝ)..(3 / 4 : ℝ), sw * Real.exp (-(sw * x) ^ 2) * (Real.exp ((sw * x) ^ 3 / sw) - 1) =
          ∫ t in (0 : ℝ)..(3 / 4 * sw), sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) := by
        rw [hc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsw), one_mul]
      rw [← hc2, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      have hne : sw ≠ 0 := ne_of_gt hsw
      have h1 : -(sw * x) ^ 2 = -w * x ^ 2 := by rw [mul_pow, hsw2]; ring
      have h2 : (sw * x) ^ 3 / sw = w * x ^ 3 := by
        rw [mul_pow, show sw ^ 3 = sw ^ 2 * sw by ring, hsw2]; field_simp
      rw [h1, h2, ← mul_assoc, ← mul_assoc, ← sq, hsw2]
    rw [hsub]
    -- Split at `sw / 3`:
    have hint_all : Continuous (fun t => sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.intervalIntegrable 0 (sw / 3)) (hint_all.intervalIntegrable (sw / 3) (3 / 4 * sw))]
    -- Part A: `[0, sw / 3]`, where `t^3 / sw ≤ t^2 / 3`!
    have hA : ∫ t in (0 : ℝ)..(sw / 3), sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) ≤
        1 / 2 + 15 * Real.sqrt Real.pi / (32 * sw) + 243 / (16 * w) := by
      have hptA : ∀ t ∈ Set.Icc (0 : ℝ) (sw / 3),
          sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) ≤
          t ^ 3 * Real.exp (-1 * t ^ 2) +
          (1 / (2 * sw)) * (t ^ 6 * Real.exp (-1 * t ^ 2)) +
          (1 / (6 * w)) * (t ^ 9 * Real.exp (-(2 / 3) * t ^ 2)) := by
        intro t ⟨ht0, ht1⟩
        have hy0 : 0 ≤ t ^ 3 / sw := by positivity
        have hcub := exp_sub_one_le_cubic hy0
        have hy_le : t ^ 3 / sw ≤ t ^ 2 / 3 := by
          rw [div_le_iff₀ hsw]
          have : t ^ 3 = t ^ 2 * t := by ring
          nlinarith [sq_nonneg t]
        have hexp_mul : Real.exp (-t ^ 2) * Real.exp (t ^ 3 / sw) ≤ Real.exp (-(2 / 3) * t ^ 2) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
        have h1 : sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) ≤
            sw * Real.exp (-t ^ 2) * (t ^ 3 / sw + (t ^ 3 / sw) ^ 2 / 2 + (t ^ 3 / sw) ^ 3 / 6 * Real.exp (t ^ 3 / sw)) :=
          mul_le_mul_of_nonneg_left hcub (by positivity)
        have hne : sw ≠ 0 := ne_of_gt hsw
        have heq1 : sw * Real.exp (-t ^ 2) * (t ^ 3 / sw) = t ^ 3 * Real.exp (-1 * t ^ 2) := by
          rw [neg_one_mul]; field_simp
        have heq2 : sw * Real.exp (-t ^ 2) * ((t ^ 3 / sw) ^ 2 / 2) = (1 / (2 * sw)) * (t ^ 6 * Real.exp (-1 * t ^ 2)) := by
          rw [neg_one_mul]; field_simp
        have heq3 : sw * Real.exp (-t ^ 2) * ((t ^ 3 / sw) ^ 3 / 6 * Real.exp (t ^ 3 / sw)) =
            (1 / (6 * w)) * (t ^ 9 * (Real.exp (-t ^ 2) * Real.exp (t ^ 3 / sw))) := by
          rw [← hsw2]; field_simp
        have hle3 : (1 / (6 * w)) * (t ^ 9 * (Real.exp (-t ^ 2) * Real.exp (t ^ 3 / sw))) ≤
            (1 / (6 * w)) * (t ^ 9 * Real.exp (-(2 / 3) * t ^ 2)) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_mul (pow_nonneg ht0 9)) (by positivity)
        linarith
      have h1i : IntervalIntegrable (fun t => t ^ 3 * Real.exp (-1 * t ^ 2)) volume 0 (sw / 3) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have h2i : IntervalIntegrable (fun t => (1 / (2 * sw)) * (t ^ 6 * Real.exp (-1 * t ^ 2))) volume 0 (sw / 3) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have h3i : IntervalIntegrable (fun t => (1 / (6 * w)) * (t ^ 9 * Real.exp (-(2 / 3) * t ^ 2))) volume 0 (sw / 3) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ sw / 3)
        (hint_all.intervalIntegrable 0 (sw / 3)) ((h1i.add h2i).add h3i) hptA
      rw [intervalIntegral.integral_add (h1i.add h2i) h3i, intervalIntegral.integral_add h1i h2i,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      have hm3 : ∫ t in (0 : ℝ)..(sw / 3), t ^ 3 * Real.exp (-1 * t ^ 2) ≤ 1 / 2 := by
        have s1 := gaussian_moment_step 1 (a := 1) (B := sw / 3) one_pos (by positivity)
        have s0 := gaussian_moment_odd1 (a := 1) (B := sw / 3) one_pos (by positivity)
        simp only [pow_one] at s1; norm_num at s1 s0 ⊢; linarith
      have hm6 : ∫ t in (0 : ℝ)..(sw / 3), t ^ 6 * Real.exp (-1 * t ^ 2) ≤ 15 * Real.sqrt Real.pi / 16 := by
        have s6 := gaussian_moment_step 4 (a := 1) (B := sw / 3) one_pos (by positivity)
        have s4 := gaussian_moment_step 2 (a := 1) (B := sw / 3) one_pos (by positivity)
        have s2 := gaussian_moment_step 0 (a := 1) (B := sw / 3) one_pos (by positivity)
        have s0 := gaussian_moment_even0 (a := 1) (B := sw / 3) one_pos (by positivity)
        simp only [pow_zero, one_mul, div_one] at s2 s0; norm_num at s6 s4 s2 s0 ⊢; linarith
      have hm9 : ∫ t in (0 : ℝ)..(sw / 3), t ^ 9 * Real.exp (-(2 / 3) * t ^ 2) ≤ 12 / (2 / 3 : ℝ) ^ 5 := by
        have ha23 : (0 : ℝ) < 2 / 3 := by norm_num
        have s9 := gaussian_moment_step 7 ha23 (by positivity : (0 : ℝ) ≤ sw / 3)
        have s7 := gaussian_moment_step 5 ha23 (by positivity : (0 : ℝ) ≤ sw / 3)
        have s5 := gaussian_moment_step 3 ha23 (by positivity : (0 : ℝ) ≤ sw / 3)
        have s3 := gaussian_moment_step 1 ha23 (by positivity : (0 : ℝ) ≤ sw / 3)
        have s1 := gaussian_moment_odd1 ha23 (by positivity : (0 : ℝ) ≤ sw / 3)
        simp only [pow_one] at s3; norm_num at s9 s7 s5 s3 s1 ⊢; linarith
      have hterm2 : (1 / (2 * sw)) * ∫ t in (0 : ℝ)..(sw / 3), t ^ 6 * Real.exp (-1 * t ^ 2) ≤
          15 * Real.sqrt Real.pi / (32 * sw) := by
        calc _ ≤ (1 / (2 * sw)) * (15 * Real.sqrt Real.pi / 16) := mul_le_mul_of_nonneg_left hm6 (by positivity)
          _ = 15 * Real.sqrt Real.pi / (32 * sw) := by ring
      have hterm3 : (1 / (6 * w)) * ∫ t in (0 : ℝ)..(sw / 3), t ^ 9 * Real.exp (-(2 / 3) * t ^ 2) ≤
          243 / (16 * w) := by
        calc _ ≤ (1 / (6 * w)) * (12 / (2 / 3 : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hm9 (by positivity)
          _ = 243 / (16 * w) := by ring
      linarith
    -- Part B: `[sw / 3, 3/4 * sw]`, where `t^3 / sw ≤ (3/4) t^2` and `sw ≤ 3 * t`, so integrand `≤ 3 * t * exp(-t^2/4)`!
    have hB : ∫ t in (sw / 3)..(3 / 4 * sw), sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) ≤
        6 * Real.exp (-w / 36) := by
      have hptB : ∀ t ∈ Set.Icc (sw / 3) (3 / 4 * sw),
          sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) ≤ 3 * t * Real.exp (-(1 / 4) * t ^ 2) := by
        intro t ⟨ht1, ht2⟩
        have hsw_le : sw ≤ 3 * t := by linarith
        have ht0 : 0 ≤ t := by linarith
        have hy_le : t ^ 3 / sw ≤ (3 / 4) * t ^ 2 := by
          rw [div_le_iff₀ hsw]
          have : t ^ 3 = t ^ 2 * t := by ring
          nlinarith [sq_nonneg t]
        have hexp_le : Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1) ≤ Real.exp (-(1 / 4) * t ^ 2) := by
          calc _ ≤ Real.exp (-t ^ 2) * Real.exp (t ^ 3 / sw) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
            _ = Real.exp (-t ^ 2 + t ^ 3 / sw) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(1 / 4) * t ^ 2) := Real.exp_le_exp.mpr (by linarith)
        calc sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1)
            = sw * (Real.exp (-t ^ 2) * (Real.exp (t ^ 3 / sw) - 1)) := by ring
          _ ≤ (3 * t) * Real.exp (-(1 / 4) * t ^ 2) :=
              mul_le_mul hsw_le hexp_le (mul_nonneg (le_of_lt (Real.exp_pos _)) (by
                have : 1 ≤ Real.exp (t ^ 3 / sw) := Real.one_le_exp (by positivity); linarith)) (by linarith)
          _ = 3 * t * Real.exp (-(1 / 4) * t ^ 2) := by ring
      have hmono := intervalIntegral.integral_mono_on (by linarith : sw / 3 ≤ 3 / 4 * sw)
        (hint_all.intervalIntegrable (μ := volume) (sw / 3) (3 / 4 * sw))
        ((by fun_prop : Continuous fun t => 3 * t * Real.exp (-(1 / 4) * t ^ 2)).intervalIntegrable (μ := volume) (sw / 3) (3 / 4 * sw)) hptB
      let G : ℝ → ℝ := fun t => -6 * Real.exp (-(1 / 4) * t ^ 2)
      have hGderiv : ∀ t ∈ Set.uIcc (sw / 3) (3 / 4 * sw), HasDerivAt G (3 * t * Real.exp (-(1 / 4) * t ^ 2)) t := by
        intro t _
        have hexp := (Real.hasDerivAt_exp (-(1 / 4) * t ^ 2)).comp t ((hasDerivAt_pow 2 t).const_mul (-(1 / 4)))
        exact (hexp.const_mul (-6 : ℝ)).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [hftc] at hmono
      dsimp only [G] at hmono
      have hsq : -(1 / 4 : ℝ) * (sw / 3) ^ 2 = -w / 36 := by
        rw [div_pow, hsw2]; ring
      rw [hsq] at hmono
      have hpos : 0 < 6 * Real.exp (-(1 / 4) * (3 / 4 * sw) ^ 2) := by positivity
      linarith
    -- Numerical arithmetic for `w > 120`:
    have hsw_ge : (10.95 : ℝ) < sw := by
      have : (10.95 : ℝ) ^ 2 < w := by norm_num; linarith
      calc (10.95 : ℝ) = Real.sqrt (10.95 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt w := Real.sqrt_lt_sqrt (by norm_num) this
    have hspi : Real.sqrt Real.pi < 1.78 := by
      have : Real.pi < (1.78 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
      calc Real.sqrt Real.pi < Real.sqrt (1.78 ^ 2) := Real.sqrt_lt_sqrt (le_of_lt Real.pi_pos) this
        _ = 1.78 := Real.sqrt_sq (by norm_num)
    have hterm2_num : 15 * Real.sqrt Real.pi / (32 * sw) < 0.077 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hterm3_num : 243 / (16 * w) < 0.127 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hexp_num : 6 * Real.exp (-w / 36) < 0.23 := by
      have h1 : (26.5 : ℝ) ≤ Real.exp (w / 36) := by
        have h103 : (10 / 3 : ℝ) ≤ w / 36 := by linarith
        calc (26.5 : ℝ) ≤ 1 + (10 / 3 : ℝ) + (10 / 3) ^ 2 / 2 + (10 / 3) ^ 3 / 6 + (10 / 3) ^ 4 / 24 +
              (10 / 3) ^ 5 / 120 + (10 / 3) ^ 6 / 720 := by norm_num
          _ ≤ Real.exp (10 / 3) := exp_ge_taylor6 (by norm_num)
          _ ≤ Real.exp (w / 36) := Real.exp_le_exp.mpr h103
      rw [show -w / 36 = -(w / 36) by ring, Real.exp_neg]
      have hpos : 0 < Real.exp (w / 36) := Real.exp_pos _
      rw [show 6 * (Real.exp (w / 36))⁻¹ = 6 / Real.exp (w / 36) by ring, div_lt_iff₀ hpos]
      linarith
    linarith

/-- **Chen Wang Lemma `leIneqBeta`:** for all `u, v > 0`,
    `∫_0^(3u/(4v)) exp(-u*x^2) * (exp(v*x^3) - 1) dx < (11/10) * v / u^2`. -/
theorem leIneqBeta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in (0 : ℝ)..(3 * u / (4 * v)), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1) <
      (11 / 10 : ℝ) * (v / u ^ 2) := by
  set w := u ^ 3 / v ^ 2
  have hw : 0 < w := by positivity
  have hnorm := leIneqBeta_norm hw
  -- Substitute `y = (v / u) * x` (i.e. `x = (u / v) * y`):
  have hsub : ∫ x in (0 : ℝ)..(3 * u / (4 * v)), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1) =
      (v / u ^ 2) * ∫ y in (0 : ℝ)..(3 / 4 : ℝ), w * Real.exp (-w * y ^ 2) * (Real.exp (w * y ^ 3) - 1) := by
    have hc := intervalIntegral.integral_comp_mul_left
      (fun x => Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1))
      (ne_of_gt (div_pos hu hv)) (a := (0 : ℝ)) (b := 3 / 4)
    simp only [mul_zero, show (u / v) * (3 / 4 : ℝ) = 3 * u / (4 * v) by ring] at hc
    have hc2 : (u / v) * ∫ y in (0 : ℝ)..(3 / 4 : ℝ), Real.exp (-u * (u / v * y) ^ 2) * (Real.exp (v * (u / v * y) ^ 3) - 1) =
        ∫ x in (0 : ℝ)..(3 * u / (4 * v)), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 3) - 1) := by
      rw [hc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (div_pos hu hv)), one_mul]
    rw [← hc2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hv0 : v ≠ 0 := ne_of_gt hv
    have e1 : -u * (u / v * y) ^ 2 = -w * y ^ 2 := by dsimp only [w]; field_simp
    have e2 : v * (u / v * y) ^ 3 = w * y ^ 3 := by dsimp only [w]; field_simp
    have hcoeff : u / v = (v / u ^ 2) * w := by dsimp only [w]; field_simp
    rw [e1, e2, hcoeff]; ring
  rw [hsub]
  have hvu2 : 0 < v / u ^ 2 := by positivity
  nlinarith

/-- **Chen Wang Lemma `leIneqBeta2` (normalized form):** for ALL `w > 0`,
    `∫_0^(3/(4*√2)) w * exp(-w*x^2) * (exp(w*x^4) - 1) dx < 1 / (3 * √3)`. -/
lemma leIneqBeta2_norm {w : ℝ} (hw : 0 < w) :
    ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2)), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 4) - 1) <
      1 / (3 * Real.sqrt 3) := by
  have hlim_lt : 3 / (4 * Real.sqrt 2) < (531 : ℝ) / 1000 := by
    have hsq : (3 : ℝ) ^ 2 < ((531 / 1000 : ℝ) * (4 * Real.sqrt 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2]
  have htgt_lt : (1924 : ℝ) / 10000 < 1 / (3 * Real.sqrt 3) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : ((1924 / 10000 : ℝ) * (3 * Real.sqrt 3)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  by_cases hw36 : w ≤ 36
  · obtain ⟨t, ht_mem, h1, h2⟩ := int_chain_covers tabB2 0 1152 (by decide) tabB2_chain (x := w)
      (by norm_num : (0 : ℝ) < 32) (by push_cast; linarith) (by norm_num; linarith)
    have hchunk : verifyB2Chunk tabB2 = true := by
      simp only [tabB2, verifyB2Chunk, List.all_append, Bool.and_eq_true]
      exact ⟨verifyB2_0, verifyB2_1⟩
    have htok := List.all_eq_true.mp hchunk t ht_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
    obtain ⟨⟨ht1, ht12, ht2, hnx⟩, hchk⟩ := htok
    have h1' : ((t.1.toNat : ℕ) : ℝ) / 32 ≤ w := by
      rwa [show ((t.1.toNat : ℕ) : ℝ) = (t.1 : ℝ) by exact_mod_cast Int.toNat_of_nonneg ht1]
    have h2' : w ≤ ((t.2.1.toNat : ℕ) : ℝ) / 32 := by
      rwa [show ((t.2.1.toNat : ℕ) : ℝ) = (t.2.1 : ℝ) by exact_mod_cast Int.toNat_of_nonneg (le_trans ht1 ht12)]
    have hwb_le : t.2.1.toNat * 531 ^ 4 ≤ 128 * 32 * 1000 ^ 4 := by
      have hle : t.2.1.toNat ≤ 1152 := by omega
      exact le_trans (Nat.mul_le_mul_right _ hle) (by decide)
    have hres := beta_integral_lt_of_checkBetaIv t.1.toNat t.2.1.toNat t.2.2 531 1000 531 1000 4 1924 10000
      hnx (by decide) (by decide) (by decide) (by decide) hwb_le
      quartic_peak_inc
      (fun x y hx hxy hy => by
        have heq : x = y := by linarith
        rw [heq])
      quartic_nonneg hchk h1' h2'
    -- Compare integral on `[0, 3/(4√2)]` to integral on `[0, 531/1000]` (integrand ≥ 0!)
    have hle_ext : ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2)), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 4) - 1) ≤
        ∫ x in (0 : ℝ)..((531 : ℝ) / 1000), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 4) - 1) := by
      have hcont : Continuous (fun x => w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 4) - 1)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (3 / (4 * Real.sqrt 2)))
        (hcont.intervalIntegrable (3 / (4 * Real.sqrt 2)) (531 / 1000))]
      have hnn : 0 ≤ ∫ x in (3 / (4 * Real.sqrt 2))..((531 : ℝ) / 1000),
          w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 4) - 1) := by
        apply intervalIntegral.integral_nonneg (le_of_lt hlim_lt)
        intro x _
        have h1e : 1 ≤ Real.exp (w * x ^ 4) := Real.one_le_exp (by positivity)
        have : 0 ≤ Real.exp (w * x ^ 4) - 1 := by linarith
        positivity
      linarith
    have hres' : ∫ x in (0 : ℝ)..((531 : ℝ) / 1000), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 4) - 1) <
        (1924 : ℝ) / 10000 := by simpa only [Nat.cast_ofNat] using hres
    linarith
  · -- Analytic bound for `w > 36` (NO splitting needed!):
    push Not at hw36
    set sw := Real.sqrt w
    have hsw : 0 < sw := Real.sqrt_pos.mpr hw
    have hsw2 : sw ^ 2 = w := Real.sq_sqrt (le_of_lt hw)
    set B := 3 / (4 * Real.sqrt 2) * sw
    have hB0 : 0 ≤ B := by positivity
    have hsub : ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2)), w * Real.exp (-w * x ^ 2) * (Real.exp (w * x ^ 4) - 1) =
        ∫ t in (0 : ℝ)..B, sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 4 / w) - 1) := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun t => sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 4 / w) - 1))
        (ne_of_gt hsw) (a := (0 : ℝ)) (b := 3 / (4 * Real.sqrt 2))
      simp only [mul_zero, mul_comm sw (3 / (4 * Real.sqrt 2))] at hc
      have hc2 : sw * ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2)),
            sw * Real.exp (-(sw * x) ^ 2) * (Real.exp ((sw * x) ^ 4 / w) - 1) =
          ∫ t in (0 : ℝ)..B, sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 4 / w) - 1) := by
        rw [hc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsw), one_mul]
      rw [← hc2, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      have hne : sw ≠ 0 := ne_of_gt hsw
      have hw0 : w ≠ 0 := ne_of_gt hw
      have h1 : -(sw * x) ^ 2 = -w * x ^ 2 := by rw [mul_pow, hsw2]; ring
      have h2 : (sw * x) ^ 4 / w = w * x ^ 4 := by
        rw [mul_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]; field_simp
      rw [h1, h2, ← mul_assoc, ← mul_assoc, ← sq, hsw2]
    rw [hsub]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) B,
        sw * Real.exp (-t ^ 2) * (Real.exp (t ^ 4 / w) - 1) ≤
        (1 / sw) * (t ^ 4 * Real.exp (-1 * t ^ 2)) +
        (1 / (2 * w * sw)) * (t ^ 8 * Real.exp (-(23 / 32) * t ^ 2)) := by
      intro t ⟨ht0, ht1⟩
      have hquad := exp_sub_one_le_quad (by positivity : 0 ≤ t ^ 4 / w)
      have ht2_le : t ^ 2 ≤ (9 / 32 : ℝ) * w := by
        have hB2 : B ^ 2 = (9 / 32 : ℝ) * w := by
          dsimp only [B]
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsw2]
          ring
        rw [← hB2]; exact sq_le_sq' (by linarith) ht1
      have hy_le : t ^ 4 / w ≤ (9 / 32 : ℝ) * t ^ 2 := by
        rw [div_le_iff₀ hw]
        have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
        nlinarith [sq_nonneg t]
      have hexp_mul : Real.exp (-t ^ 2) * Real.exp (t ^ 4 / w) ≤ Real.exp (-(23 / 32) * t ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
      have h1 := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ sw * Real.exp (-t ^ 2))
      have hne : sw ≠ 0 := ne_of_gt hsw
      have hw0 : w ≠ 0 := ne_of_gt hw
      have heq1 : sw * Real.exp (-t ^ 2) * (t ^ 4 / w) = (1 / sw) * (t ^ 4 * Real.exp (-1 * t ^ 2)) := by
        rw [← hsw2, neg_one_mul]; field_simp
      have heq2 : sw * Real.exp (-t ^ 2) * ((t ^ 4 / w) ^ 2 / 2 * Real.exp (t ^ 4 / w)) =
          (1 / (2 * w * sw)) * (t ^ 8 * (Real.exp (-t ^ 2) * Real.exp (t ^ 4 / w))) := by
        rw [← hsw2]; field_simp
      have hle2 : (1 / (2 * w * sw)) * (t ^ 8 * (Real.exp (-t ^ 2) * Real.exp (t ^ 4 / w))) ≤
          (1 / (2 * w * sw)) * (t ^ 8 * Real.exp (-(23 / 32) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_mul (pow_nonneg ht0 8)) (by positivity)
      linarith
    have h1i : IntervalIntegrable (fun t => (1 / sw) * (t ^ 4 * Real.exp (-1 * t ^ 2))) volume 0 B :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have h2i : IntervalIntegrable (fun t => (1 / (2 * w * sw)) * (t ^ 8 * Real.exp (-(23 / 32) * t ^ 2))) volume 0 B :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hB0
      ((by fun_prop : Continuous _).intervalIntegrable 0 B) (h1i.add h2i) hpt
    rw [intervalIntegral.integral_add h1i h2i, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hm4 : ∫ t in (0 : ℝ)..B, t ^ 4 * Real.exp (-1 * t ^ 2) ≤ 3 * Real.sqrt Real.pi / 8 := by
      have s4 := gaussian_moment_step 2 (a := 1) (B := B) one_pos hB0
      have s2 := gaussian_moment_step 0 (a := 1) (B := B) one_pos hB0
      have s0 := gaussian_moment_even0 (a := 1) (B := B) one_pos hB0
      simp only [pow_zero, one_mul, div_one] at s2 s0; norm_num at s4 s2 s0 ⊢; linarith
    have hm8 : ∫ t in (0 : ℝ)..B, t ^ 8 * Real.exp (-(23 / 32) * t ^ 2) ≤
        (105 / (32 * (23 / 32 : ℝ) ^ 4)) * Real.sqrt (Real.pi / (23 / 32)) := by
      have ha : (0 : ℝ) < 23 / 32 := by norm_num
      have s8 := gaussian_moment_step 6 ha hB0
      have s6 := gaussian_moment_step 4 ha hB0
      have s4 := gaussian_moment_step 2 ha hB0
      have s2 := gaussian_moment_step 0 ha hB0
      have s0 := gaussian_moment_even0 ha hB0
      simp only [pow_zero, one_mul, Nat.cast_zero] at s2 s0
      have hchain : ∫ t in (0 : ℝ)..B, t ^ 8 * Real.exp (-(23 / 32) * t ^ 2) ≤
          ((6 + 1 : ℝ) / (2 * (23 / 32))) *
          (((4 + 1 : ℝ) / (2 * (23 / 32))) *
          (((2 + 1 : ℝ) / (2 * (23 / 32))) *
          (((0 + 1 : ℝ) / (2 * (23 / 32))) *
          (Real.sqrt (Real.pi / (23 / 32)) / 2)))) := by
        calc _ ≤ ((6 + 1 : ℝ) / (2 * (23 / 32))) * ∫ t in (0 : ℝ)..B, t ^ 6 * Real.exp (-(23 / 32) * t ^ 2) := s8
          _ ≤ ((6 + 1 : ℝ) / (2 * (23 / 32))) * (((4 + 1 : ℝ) / (2 * (23 / 32))) * ∫ t in (0 : ℝ)..B, t ^ 4 * Real.exp (-(23 / 32) * t ^ 2)) :=
              mul_le_mul_of_nonneg_left s6 (by positivity)
          _ ≤ ((6 + 1 : ℝ) / (2 * (23 / 32))) * (((4 + 1 : ℝ) / (2 * (23 / 32))) * (((2 + 1 : ℝ) / (2 * (23 / 32))) * ∫ t in (0 : ℝ)..B, t ^ 2 * Real.exp (-(23 / 32) * t ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s4 (by positivity)) (by positivity)
          _ ≤ ((6 + 1 : ℝ) / (2 * (23 / 32))) * (((4 + 1 : ℝ) / (2 * (23 / 32))) * (((2 + 1 : ℝ) / (2 * (23 / 32))) * (((0 + 1 : ℝ) / (2 * (23 / 32))) * ∫ t in (0 : ℝ)..B, Real.exp (-(23 / 32) * t ^ 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 (by positivity)) (by positivity)) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s0 (by positivity)) (by positivity)) (by positivity)) (by positivity)
      have hcoef : ((6 + 1 : ℝ) / (2 * (23 / 32))) *
          (((4 + 1 : ℝ) / (2 * (23 / 32))) *
          (((2 + 1 : ℝ) / (2 * (23 / 32))) *
          (((0 + 1 : ℝ) / (2 * (23 / 32))) *
          (Real.sqrt (Real.pi / (23 / 32)) / 2)))) =
          (105 / (32 * (23 / 32 : ℝ) ^ 4)) * Real.sqrt (Real.pi / (23 / 32)) := by ring
      linarith
    have hsw_gt : (6 : ℝ) < sw := by
      calc (6 : ℝ) = Real.sqrt (6 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt w := Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
    have hspi : Real.sqrt Real.pi < 1.78 := by
      have : Real.pi < (1.78 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
      calc Real.sqrt Real.pi < Real.sqrt (1.78 ^ 2) := Real.sqrt_lt_sqrt (le_of_lt Real.pi_pos) this
        _ = 1.78 := Real.sqrt_sq (by norm_num)
    have hsq23 : Real.sqrt (Real.pi / (23 / 32)) < 2.1 := by
      have : Real.pi / (23 / 32 : ℝ) < (2.1 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
      calc Real.sqrt (Real.pi / (23 / 32)) < Real.sqrt (2.1 ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) this
        _ = 2.1 := Real.sqrt_sq (by norm_num)
    have hterm1 : (1 / sw) * ∫ t in (0 : ℝ)..B, t ^ 4 * Real.exp (-1 * t ^ 2) < 0.112 := by
      calc _ ≤ (1 / sw) * (3 * Real.sqrt Real.pi / 8) := mul_le_mul_of_nonneg_left hm4 (by positivity)
        _ < (1 / 6) * (3 * 1.78 / 8) := by
            have h1 : 1 / sw < 1 / 6 := one_div_lt_one_div_of_lt (by norm_num) hsw_gt
            have h2 : 3 * Real.sqrt Real.pi / 8 < 3 * 1.78 / 8 := by linarith
            nlinarith [Real.sqrt_nonneg Real.pi]
        _ < 0.112 := by norm_num
    have hterm2 : (1 / (2 * w * sw)) * ∫ t in (0 : ℝ)..B, t ^ 8 * Real.exp (-(23 / 32) * t ^ 2) < 0.061 := by
      have hden_gt : (432 : ℝ) < 2 * w * sw := by nlinarith
      calc _ ≤ (1 / (2 * w * sw)) * ((105 / (32 * (23 / 32 : ℝ) ^ 4)) * Real.sqrt (Real.pi / (23 / 32))) :=
            mul_le_mul_of_nonneg_left hm8 (by positivity)
        _ < (1 / 432) * ((105 / (32 * (23 / 32 : ℝ) ^ 4)) * 2.1) := by
            have h1 : 1 / (2 * w * sw) < 1 / 432 := one_div_lt_one_div_of_lt (by norm_num) hden_gt
            have h2 : (105 / (32 * (23 / 32 : ℝ) ^ 4)) * Real.sqrt (Real.pi / (23 / 32)) <
                (105 / (32 * (23 / 32 : ℝ) ^ 4)) * 2.1 := by nlinarith
            nlinarith [Real.sqrt_nonneg (Real.pi / (23 / 32))]
        _ < 0.061 := by norm_num
    linarith

/-- **Chen Wang Lemma `leIneqBeta2`:** for all `u, v > 0`,
    `∫_0^((3/(4*√2))*√(u/v)) exp(-u*x^2) * (exp(v*x^4) - 1) dx < (1/(3*√3)) * √v / (u * √u)`. -/
theorem leIneqBeta2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2) * Real.sqrt (u / v)),
      Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1) <
      (1 / (3 * Real.sqrt 3)) * (Real.sqrt v / (u * Real.sqrt u)) := by
  set w := u ^ 2 / v
  have hw : 0 < w := by positivity
  have hnorm := leIneqBeta2_norm hw
  set c := Real.sqrt (u / v)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hu hv)
  have hc2 : c ^ 2 = u / v := Real.sq_sqrt (le_of_lt (div_pos hu hv))
  have hsub : ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2) * c),
        Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1) =
      (Real.sqrt v / (u * Real.sqrt u)) *
        ∫ y in (0 : ℝ)..(3 / (4 * Real.sqrt 2)), w * Real.exp (-w * y ^ 2) * (Real.exp (w * y ^ 4) - 1) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x => Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1))
      (ne_of_gt hc_pos) (a := (0 : ℝ)) (b := 3 / (4 * Real.sqrt 2))
    simp only [mul_zero, mul_comm c (3 / (4 * Real.sqrt 2))] at hcomp
    have hcomp2 : c * ∫ y in (0 : ℝ)..(3 / (4 * Real.sqrt 2)),
          Real.exp (-u * (c * y) ^ 2) * (Real.exp (v * (c * y) ^ 4) - 1) =
        ∫ x in (0 : ℝ)..(3 / (4 * Real.sqrt 2) * c), Real.exp (-u * x ^ 2) * (Real.exp (v * x ^ 4) - 1) := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul]
    rw [← hcomp2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hsu0 : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
    have hsv0 : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv)
    have e1 : -u * (c * y) ^ 2 = -w * y ^ 2 := by rw [mul_pow, hc2]; dsimp only [w]; field_simp
    have e2 : v * (c * y) ^ 4 = w * y ^ 4 := by
      rw [mul_pow, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]; dsimp only [w]; field_simp
    have hcw : c = (Real.sqrt v / (u * Real.sqrt u)) * w := by
      dsimp only [c, w]
      rw [Real.sqrt_div (le_of_lt hu)]
      have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
      have hsv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
      rw [div_eq_iff hsv0]
      have hlhs : (Real.sqrt v / (u * Real.sqrt u)) * (u ^ 2 / v) * Real.sqrt v =
          Real.sqrt v ^ 2 * u ^ 2 / (u * Real.sqrt u * v) := by ring
      rw [hlhs, hsv2]
      have hden : u * Real.sqrt u * v ≠ 0 := by positivity
      rw [eq_div_iff hden]
      calc Real.sqrt u * (u * Real.sqrt u * v) = Real.sqrt u ^ 2 * u * v := by ring
        _ = u * u * v := by rw [hsu2]
        _ = v * u ^ 2 := by ring
    rw [e1, e2, hcw]; ring
  rw [hsub]
  have hfac_pos : 0 < Real.sqrt v / (u * Real.sqrt u) := by positivity
  nlinarith

end WangMod3a


theorem OMA.solution : OMA.R_mo_29233_R1_H2_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro r θ hr0 hr1 hθ
    have hS : WangMod3a.inRegionS r θ := by
      refine ⟨le_of_lt hr0, hr1, ?_⟩
      by_cases hreq : r = 1
      · right; right; rw [if_pos hreq] at hθ; exact ⟨hreq, by linarith⟩
      · right; left; rw [if_neg hreq] at hθ
        exact ⟨lt_of_le_of_ne hr1 hreq, by linarith [show (1 / 3 : ℝ) * (-Real.log r / (1 - r)) = -Real.log r / (3 * (1 - r)) by rw [div_mul_div_comm, one_mul]]⟩
    exact ⟨WangMod3a.leComplexIneq_J1 hS, WangMod3a.leComplexIneq_J2 hS,
      WangMod3a.leComplexIneq_H hS, WangMod3a.leComplexIneq_H2 hS⟩
  · intro u v hu hv
    exact ⟨WangMod3a.leIneqBeta hu hv, WangMod3a.leIneqBeta2 hu hv⟩
