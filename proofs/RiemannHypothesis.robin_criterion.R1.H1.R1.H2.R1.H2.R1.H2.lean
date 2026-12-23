import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
Ported from kimihiro64/Robin1984 at e3697139babfe0f6cc7a76a08bf41a92aa7a2978
under Apache-2.0: ZeroConstantBound, ExplicitLogBounds, PrimePowerFirstWeightBounds,
LargeHeightExplicitBounds, WeightedPsiError, and PrimeCostExplicitCoefficient. -/
namespace Robin1984
noncomputable section
theorem q1 : (69314 / 100000 : Real) <= Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : Real)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem q2 : (253 / 100 : Real) <= Real.log (4 * Real.pi) := by
  have z56 := Real.sum_range_le_log_div (x := (57 / 257 : Real)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at z56
  have z36 : (8 : Real) * (157 / 100) <= 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have z15 := Real.log_le_log (by norm_num : (0 : Real) < 8 * (157 / 100)) z36
  rw [Real.log_mul (by norm_num : Not ((8 : Real) = 0))
    (by norm_num : Not ((157 / 100 : Real) = 0))] at z15
  have z52 : Real.log (8 : Real) = 3 * Real.log 2 := by
    rw [show (8 : Real) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [z52] at z15
  linarith [q1]

set_option maxRecDepth 2048 in
theorem q3 : (harmonic 256 : Real) <= (15311 / 2500 : Real) := by
  have z71 : harmonic 256 <= (15311 / 2500 : Rat) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have z41 : (harmonic 256 : Real) <= ((15311 / 2500 : Rat) : Real) :=
    Rat.cast_mono z71
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at z41
  exact z41

theorem q4 :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) <= (1 / 20 : Real) := by
  have z31 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change Real.eulerMascheroniConstant < (harmonic 256 : Real) - Real.log (256 : Real) at z31
  have z45 : Real.log (256 : Real) = 8 * Real.log 2 := by
    rw [show (256 : Real) = 2^8 by norm_num, Real.log_pow]
    norm_num
  rw [z45] at z31
  linarith [q3, q1, q2]

theorem q5 : Real.log 2 <= (69315 / 100000 : Real) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : Real)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem q19 :
    And ((23 / 10 : Real) <= Real.log 10) (Real.log 10 <= (288 / 125 : Real)) := by
  have z38 := Real.sum_range_le_log_div (x := (1 / 9 : Real)) (by norm_num) (by norm_num) 2
  have z26 := Real.log_div_le_sum_range_add (x := (1 / 9 : Real)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at z38 z26
  have z81 : Real.log (10 : Real) = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : Real) = 2^3 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num : Not ((2 : Real)^3 = 0))
        (by norm_num : Not ((5 / 4 : Real) = 0)), Real.log_pow]
    norm_num
  constructor <;> linarith [q1, q5]

theorem q20 :
    And ((2 : Real) <= Real.log (149 / 20 : Real))
      (Real.log (149 / 20 : Real) <= (201 / 100 : Real)) := by
  have z38 := Real.sum_range_le_log_div
    (x := (129 / 169 : Real)) (by norm_num) (by norm_num) 15
  have z26 := Real.log_div_le_sum_range_add
    (x := (129 / 169 : Real)) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at z38 z26
  constructor <;> linarith

theorem q21 :
    And ((56 / 5 : Real) <= Real.log 74500)
      (Real.log 74500 <= (1123 / 100 : Real)) := by
  have z53 : Real.log (74500 : Real) =
      4 * Real.log 10 + Real.log (149 / 20 : Real) := by
    rw [show (74500 : Real) = 10^4 * (149 / 20) by norm_num,
      Real.log_mul (by norm_num : Not ((10 : Real)^4 = 0))
        (by norm_num : Not ((149 / 20 : Real) = 0)), Real.log_pow]
    norm_num
  rw [z53]
  constructor
  . linarith [q19.1, q20.1]
  . linarith [q19.2, q20.2]

theorem q6 :
    Real.log (2 * Real.pi) <= (46 / 25 : Real) := by
  have z49 := Real.log_div_le_sum_range_add
    (x := (1651 / 2276 : Real)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at z49
  have z36 : 2 * Real.pi <= (3927 / 625 : Real) := by
    linarith [Real.pi_lt_d4]
  have z15 := Real.log_le_log
    (mul_pos (by norm_num : (0 : Real) < 2) Real.pi_pos) z36
  linarith

theorem q7
    {x b : Real} {a d : Nat} (hx : 0 < x) (hb : 0 <= b) (hd : 0 < d)
    (h : 1 <= b^d * x^a) : x^(-((a : Real) / (d : Real))) <= b := by
  have z64 : (0 : Real) < d := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le _) hb z64).mp
  rw [<- Real.rpow_mul hx.le]
  have z70 : (-((a : Real) / (d : Real))) * (d : Real) = -(a : Real) := by
    field_simp
  rw [z70, Real.rpow_neg hx.le, Real.rpow_natCast, Real.rpow_natCast]
  have z55 := pow_pos hx a
  have z74 : Inv.inv (x^a) * x^a = 1 := by field_simp
  nlinarith

theorem q8
    {b x r : Real} (hb : 1 < b) (hbx : b <= x) (hr : 0 < r)
    (hStart : 1 <= r * Real.log b) :
    Real.log x * x^(-r) <= Real.log b * b^(-r) := by
  have z13 : 0 < b := by linarith
  have z8 : 0 < x := by linarith
  let t : Real := (x / b)^r
  have ht : 1 <= t := Real.one_le_rpow ((one_le_div z13).mpr hbx) hr.le
  have z65 : 0 < t := by linarith
  have z76 : Real.log t = r * (Real.log x - Real.log b) := by
    dsimp [t]
    rw [Real.log_rpow (div_pos z8 z13), Real.log_div z8.ne' z13.ne']
  have z15 := Real.log_le_sub_one_of_pos z65
  have z20 : Real.log x <= Real.log b * t := by nlinarith
  have z53 : t * x^(-r) = b^(-r) := by
    dsimp [t]
    rw [Real.div_rpow z8.le z13.le, Real.rpow_neg z8.le, Real.rpow_neg z13.le]
    have z80 : Not (x^r = 0) := (Real.rpow_pos_of_pos z8 r).ne'
    field_simp
  have h := mul_le_mul_of_nonneg_right z20 (Real.rpow_nonneg z8.le (-r))
  calc
    _ <= (Real.log b * t) * x^(-r) := h
    _ = _ := by rw [mul_assoc, z53]

theorem q9 :
    (74500 : Real)^(-(1 / 6 : Real)) <= (1549 / 10000 : Real) := by
  have h := q7 (x := (74500 : Real)) (a := 1) (d := 6)
    (b := (1549 / 10000 : Real)) (by norm_num) (by norm_num) (by omega) (by norm_num)
  norm_num at h
  exact h


theorem q22 {H : Real} (hH : 74500 <= H) :
    And ((56 / 5 : Real) <= Real.log H)
      (And (H^(-(1 / 4 : Real)) <= (61 / 1000 : Real))
        (H^(-(1 / 2 : Real)) <= (1 / 272 : Real))) := by
  have z0 : 0 < H := by linarith
  have z15 := Real.log_le_log (by norm_num : (0 : Real) < 74500) hH
  have z3 := q7 (a := 1) (d := 4) (b := (61 / 1000 : Real))
    z0 (by norm_num) (by omega) (by norm_num; linarith)
  have z19 := q7 (a := 1) (d := 2) (b := (1 / 272 : Real))
    z0 (by norm_num) (by omega) (by norm_num; linarith)
  norm_num at z3 z19
  exact And.intro (q21.1.trans z15) (And.intro z3 z19)

theorem q23 : (7071 / 5000 : Real) <= Real.sqrt 2 := by
  have z50 := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
  have z46 := Real.sqrt_nonneg (2 : Real)
  nlinarith

theorem q24 : (2 : Real)^(1 / 4 : Real) <= (119 / 100 : Real) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : Real) < 4)).mp
  rw [<- Real.rpow_mul (by norm_num : (0 : Real) <= 2)]
  norm_num [Real.rpow_natCast]

def q25 (n : Nat) (x : Real) : Real :=
  (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
    (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
      ((n : Real) + Inv.inv (Real.log x) +
        4 * Inv.inv (((2 * n - 1 : Nat) : Real) * (Real.log x)^2)))

theorem q26 {H : Real} (hH : 74500 <= H) :
    And ((16 / 17 : Real) <= Real.log H / (Real.log H + Real.log 2))
      (And (Real.log H / (Real.log H + Real.log 2) <= 1)
        (And (Inv.inv (Real.log H + Real.log 2) <= (17 / 202 : Real))
          (Real.log H / (Real.log H - Real.log 2) <= (107 / 100 : Real)))) := by
  have hL := (q22 hH).1
  have z67 : (69 / 100 : Real) <= Real.log 2 := by linarith [q1]
  have z68 : Real.log 2 <= (7 / 10 : Real) := by linarith [q5]
  have z7 : 0 < Real.log H + Real.log 2 := by linarith
  have z5 : 0 < Real.log H - Real.log 2 := by linarith
  have z82 : (Real.log H / (Real.log H + Real.log 2)) *
      (Real.log H + Real.log 2) = Real.log H := by field_simp
  have z83 : (Real.log H / (Real.log H - Real.log 2)) *
      (Real.log H - Real.log 2) = Real.log H := by field_simp
  have z73 : (16 / 17 : Real) <= Real.log H / (Real.log H + Real.log 2) := by
    nlinarith
  have z72 : Real.log H / (Real.log H + Real.log 2) <= 1 := by
    apply (div_le_one z7).mpr
    linarith
  have hV := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 202 / 17)
    (show (202 / 17 : Real) <= Real.log H + Real.log 2 by linarith)
  norm_num only [one_div, inv_div, inv_inv] at hV
  have hW : Real.log H / (Real.log H - Real.log 2) <= (107 / 100 : Real) := by
    nlinarith
  exact And.intro z73 (And.intro z72 (And.intro hV hW))

theorem q27 {H : Real} (hH : 74500 <= H) :
    And
      (H^(-(1 / 4 : Real)) * (Real.log H / (Real.log H + Real.log 2)) <=
        (573 / 10000 : Real))
      (And
        (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H + Real.log 2)) <=
          (7 / 2000 : Real))
        (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H - Real.log 2)) <=
          (197 / 50000 : Real))) := by
  have z0 : 0 < H := by linarith
  have z1 := q26 hH
  have z11 :
      (74500 : Real)^(-(1 / 4 : Real)) <= (303 / 5000 : Real) := by
    have h := q7
      (x := (74500 : Real)) (a := 1) (d := 4) (b := (303 / 5000 : Real))
      (by norm_num) (by norm_num) (by omega) (by norm_num)
    norm_num at h
    exact h
  have z23 := q8
    (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 4 : Real)) (by norm_num)
    (by nlinarith [q21.1])
  have z9 : Real.log H * H^(-(1 / 4 : Real)) <=
      (1123 / 100 : Real) * (303 / 5000 : Real) := by
    have z4 : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 4 : Real)) <=
        (1123 / 100 : Real) * (303 / 5000 : Real) := by
      exact mul_le_mul q21.2 z11
        (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
        (by norm_num : (0 : Real) <= 1123 / 100)
    exact z23.trans z4
  have z32 := q8
    (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 2 : Real)) (by norm_num)
    (by nlinarith [q21.1])
  have z14 : Real.log H * H^(-(1 / 2 : Real)) <=
      (1123 / 100 : Real) * (1 / 272 : Real) := by
    have z4 : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 2 : Real)) <=
        (1123 / 100 : Real) * (1 / 272 : Real) := by
      exact mul_le_mul q21.2
        ((q22 (show (74500 : Real) <= 74500 by norm_num)).2.2)
        (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
        (by norm_num : (0 : Real) <= 1123 / 100)
    exact z32.trans z4
  have z7 : 0 < Real.log H + Real.log 2 := by
    nlinarith [(q22 hH).1, q1]
  have z5 : 0 < Real.log H - Real.log 2 := by
    nlinarith [(q22 hH).1, q5]
  have hW : 0 <= Real.log H / (Real.log H - Real.log 2) := by
    exact div_nonneg (Real.log_nonneg (by linarith)) z5.le
  have z27 : H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H^(-(1 / 4 : Real))) * Inv.inv (Real.log H + Real.log 2) := by
    field_simp
  have z44 : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H^(-(1 / 2 : Real))) * Inv.inv (Real.log H + Real.log 2) := by
    field_simp
  have z3 : H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <= (573 / 10000 : Real) := by
    rw [z27]
    calc
      _ <= ((1123 / 100 : Real) * (303 / 5000 : Real)) * (17 / 202 : Real) := by
        exact mul_le_mul z9 z1.2.2.1 (inv_nonneg.mpr z7.le)
          (by positivity)
      _ <= _ := by norm_num
  have z19 : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <= (7 / 2000 : Real) := by
    rw [z44]
    calc
      _ <= ((1123 / 100 : Real) * (1 / 272 : Real)) * (17 / 202 : Real) := by
        exact mul_le_mul z14 z1.2.2.1 (inv_nonneg.mpr z7.le)
          (by positivity)
      _ <= _ := by norm_num
  have z54 : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) <= (197 / 50000 : Real) := by
    calc
      _ <= (1 / 272 : Real) * (107 / 100 : Real) := by
        exact mul_le_mul (q22 hH).2.2 z1.2.2.2
          hW (by norm_num)
      _ <= _ := by norm_num
  exact And.intro z3 (And.intro z19 z54)

def q16 (H : Real) : Real :=
  2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
      (1 - Inv.inv (Real.log H + Real.log 2)) -
    (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) * H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    4 * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) -
    (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (2 * Real.sqrt 2) * H^(-(1 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) *
      (2 + Inv.inv (Real.log H - Real.log 2) +
        (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2)

theorem q28
    {H : Real} (hH : 74500 <= H) :
    (113 / 50 : Real) <= q16 H := by
  have z0 : 0 < H := by linarith
  have z18 := q22 hH
  have z1 := q26 hH
  have z6 := q27 hH
  have z63 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have z22 : 0 < Real.log H := by linarith [z18.1]
  have hU : 0 <= Real.log H / (Real.log H + Real.log 2) := by positivity
  have hW : 0 <= Real.log H / (Real.log H - Real.log 2) := by
    have z5 : 0 < Real.log H - Real.log 2 := by linarith [z18.1, q5]
    positivity
  have hV : 0 <= 1 - Inv.inv (Real.log H + Real.log 2) := by linarith [z1.2.2.1]
  have z77 : 2 * (7071 / 5000 : Real) * (16 / 17 : Real) *
      (1 - (17 / 202 : Real)) <=
      2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
        (1 - Inv.inv (Real.log H + Real.log 2)) := by
    have z39 := mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : Real) <= 2)
    have z40 := mul_le_mul z39 z1.1 (by norm_num : (0 : Real) <= 16 / 17)
      (by positivity : (0 : Real) <= 2 * Real.sqrt 2)
    exact mul_le_mul z40 (sub_le_sub_left z1.2.2.1 1)
      (by norm_num : (0 : Real) <= 1 - 17 / 202) (by positivity)
  have z78 : (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) * H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <=
        (9 / 4 : Real) * (119 / 100 : Real) * (573 / 10000 : Real) := by
    calc
      _ = (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) *
          (H^(-(1 / 4 : Real)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ <= _ := by
        have z51 : (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) <=
            (9 / 4 : Real) * (119 / 100 : Real) :=
          mul_le_mul_of_nonneg_left q24 (by norm_num)
        exact mul_le_mul z51 z6.1
          (mul_nonneg (Real.rpow_nonneg z0.le _) hU)
          (by positivity)
  have z84 : Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <=
        (46 / 25 : Real) * (7 / 2000 : Real) := by
    calc
      _ = Real.log (2 * Real.pi) *
          (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ <= _ := by
        exact mul_le_mul q6 z6.2.1
          (mul_nonneg (Real.rpow_nonneg z0.le _) hU)
          (by norm_num)
  have z54 : 4 * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) <=
        4 * (197 / 50000 : Real) := by nlinarith [z6.2.2]
  have z28 : Real.sqrt 2 <= (3 / 2 : Real) := by
    have z50 := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have z46 := Real.sqrt_nonneg (2 : Real)
    nlinarith
  have z60 : H^(-(1 : Real)) <= (1 / 74500 : Real) := by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 74500) hH
  have z47 : Inv.inv (Real.log H - Real.log 2) <= (2 / 21 : Real) := by
    have z69 : (21 / 2 : Real) <= Real.log H - Real.log 2 := by
      nlinarith [z18.1, q5]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 21 / 2) z69
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have z16 : 0 <= Inv.inv (Real.log H - Real.log 2) := by
    exact inv_nonneg.mpr (by nlinarith [z18.1, q5])
  have z66 : (Inv.inv (Real.log H - Real.log 2))^2 <= (2 / 21 : Real)^2 := by
    nlinarith [mul_self_le_mul_self z16 z47]
  have z33 : 2 + Inv.inv (Real.log H - Real.log 2) +
      (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2 <= (211 / 100 : Real) := by
    nlinarith
  have z2 : 0 <= 2 + Inv.inv (Real.log H - Real.log 2) +
      (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2 := by positivity
  have z10 : 0 <= H^(-(1 : Real)) :=
    Real.rpow_nonneg z0.le (-(1 : Real))
  have z79 :
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) *
        (2 + Inv.inv (Real.log H - Real.log 2) +
          (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) <=
          (1 / 10000 : Real) := by
    have z20 := mul_le_mul_of_nonneg_right q4
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 <= 2 * Real.sqrt 2)
        z10) hW) z2)
    have z25 : (1 / 20 : Real) * (2 * Real.sqrt 2) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left z28 (by norm_num)) (by norm_num)
    have z58 : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) := by
      exact mul_le_mul z25 z60 z10 (by positivity)
    have z59 : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) := by
      exact mul_le_mul z58 z1.2.2.2 hW (by positivity)
    have z35 : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) *
        (2 + Inv.inv (Real.log H - Real.log 2) +
          (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) * (211 / 100 : Real) := by
      exact mul_le_mul z59 z33 z2 (by positivity)
    calc
      _ <= (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
          (Real.log H / (Real.log H - Real.log 2)) *
          (2 + Inv.inv (Real.log H - Real.log 2) +
            (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) := by
        simpa only [mul_assoc] using z20
      _ <= (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) * (211 / 100 : Real) := by
        exact z35
      _ <= _ := by norm_num
  unfold q16
  nlinarith

theorem q29 {H : Real} (hH : 74500 <= H) :
    (let s := Real.sqrt (2 * H)
     let b := H / 2
     2 * s^(-(1 : Real)) * Inv.inv (Real.log s) -
       s^(-(1 : Real)) * Inv.inv ((Real.log s)^2) -
       (9 / 4 : Real) * s^(-(3 / 2 : Real)) * Inv.inv (Real.log s) -
       Real.log (2 * Real.pi) * s^(-(2 : Real)) * Inv.inv (Real.log s) -
       2 * b^(-(1 : Real)) * Inv.inv (Real.log b) -
       q25 2 b) =
      (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) *
        q16 H := by
  have z0 : 0 < H := by linarith
  have z22 : 0 < Real.log H := Real.log_pos (by linarith)
  have z7 : Not (Real.log H + Real.log 2 = 0) := by positivity
  have z5 : Not (Real.log H - Real.log 2 = 0) := by
    have hL := (q22 hH).1
    have hU := q5
    linarith
  have z12 (r : Real) : (Real.sqrt (2 * H))^r =
      (2 : Real)^(r / 2) * H^(r / 2) := by
    rw [Real.sqrt_eq_rpow, <- Real.rpow_mul (show 0 <= 2 * H by linarith),
      show (1 / 2 : Real) * r = r / 2 by ring,
      Real.mul_rpow (by norm_num) z0.le]
  have z21 : (2 : Real)^(-(1 / 2 : Real)) = Real.sqrt 2 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : Real) <= 2), <- Real.sqrt_eq_rpow]
    have z75 := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have z55 := Real.sqrt_pos.mpr (by norm_num : (0 : Real) < 2)
    field_simp
    nlinarith
  have z24 : (2 : Real)^(-(3 / 4 : Real)) =
      (2 : Real)^(1 / 4 : Real) / 2 := by
    have h := Real.rpow_add (by norm_num : (0 : Real) < 2)
      (1 / 4 : Real) (-1 : Real)
    norm_num at h
    linarith
  have z17 : H^(-(3 / 4 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 / 4 : Real)) := by
    rw [<- Real.rpow_add z0]
    norm_num
  have z42 : H^(-(1 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real)) := by
    rw [<- Real.rpow_add z0]
    norm_num
  have z29 : H^(-(3 / 2 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 : Real)) := by
    rw [<- Real.rpow_add z0]
    norm_num
  have z39 : (Real.sqrt (2 * H))^(-(1 : Real)) =
      (Real.sqrt 2 / 2) * H^(-(1 / 2 : Real)) := by
    have h := z12 (-1)
    rw [show (-1 : Real) / 2 = -(1 / 2 : Real) by norm_num, z21] at h
    exact h
  have z57 : (Real.sqrt (2 * H))^(-(3 / 2 : Real)) =
      ((2 : Real)^(1 / 4 : Real) / 2) *
        (H^(-(1 / 2 : Real)) * H^(-(1 / 4 : Real))) := by
    have h := z12 (-(3 / 2 : Real))
    rw [show (-(3 / 2 : Real)) / 2 = -(3 / 4 : Real) by norm_num,
      z24, z17] at h
    exact h
  have z40 : (Real.sqrt (2 * H))^(-(2 : Real)) =
      (1 / 2 : Real) * H^(-(1 : Real)) := by
    have h := z12 (-2)
    norm_num at h
    norm_num
    exact h
  have hB : (H / 2)^(-(1 : Real)) = 2 * H^(-(1 : Real)) := by
    rw [Real.div_rpow z0.le (by norm_num)]
    norm_num
    ring
  have z30 : (Real.sqrt (2 * H))^(-(2 : Real)) =
      (1 / 2 : Real) *
        (H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real))) := by
    rw [z40, z42]
  have z37 : (H / 2)^(-(1 : Real)) =
      2 * (H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real))) := by
    rw [hB, z42]
  have z34 : (2 : Real)^(-(3 / 2 : Real)) = Real.sqrt 2 / 4 := by
    rw [show (-(3 / 2 : Real)) = -(1 / 2 : Real) + (-1 : Real) by ring,
      Real.rpow_add (by norm_num : (0 : Real) < 2), z21]
    norm_num
    ring
  have z43 : (H / 2)^(-(3 / 2 : Real)) =
      (2 * Real.sqrt 2) * (H^(-(1 / 2 : Real)) * H^(-(1 : Real))) := by
    rw [Real.div_rpow z0.le (by norm_num), z34, z29]
    have z75 := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have z55 := Real.sqrt_pos.mpr (by norm_num : (0 : Real) < 2)
    field_simp
    nlinarith
  have z62 : Real.log (Real.sqrt (2 * H)) =
      (1 / 2 : Real) * (Real.log H + Real.log 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (show 0 < 2 * H by linarith),
      Real.log_mul (by norm_num : Not ((2 : Real) = 0)) z0.ne']
    ring
  have z61 : Real.log (H / 2) = Real.log H - Real.log 2 :=
    Real.log_div z0.ne' (by norm_num)
  have z48 : q25 2 (H / 2) =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        ((H / 2)^(-(3 / 2 : Real)) * Inv.inv (Real.log (H / 2)) *
          (2 + Inv.inv (Real.log (H / 2)) +
            4 * Inv.inv (3 * (Real.log (H / 2))^2))) := by
    unfold q25
    norm_num
  dsimp only
  rw [z48, z39, z57, z30, z37, z43, z62, z61]
  unfold q16
  field_simp [z22.ne', z7, z5]
  ring

end
end Robin1984

open Real Robin1984 in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro H hH
  have z0 : 74500 ≤ H := by
    have h : (2:ℝ)^30 ≤ (exp 1)^30 := by gcongr; exact exp_one_gt_two.le
    have he : (exp 1)^30 = exp 30 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he] at h
    linarith
  have z4 : 0 < H := by linarith
  have z3 : 0 < log H := log_pos (by linarith)
  have z1 : 0 ≤ H^(-(1/2:ℝ)) * (log H)⁻¹ := by positivity
  have h := mul_le_mul_of_nonneg_right (q28 z0) z1
  have z2 := q29 z0
  dsimp only at z2
  rw [mul_comm (q16 H), ← z2] at h
  simpa only [q25, Nat.cast_ofNat, Nat.reduceMul,
    Nat.reduceSub, Nat.cast_one, div_eq_mul_inv] using h
