import OMAReductions.R_oeis_a033810_R1_H1_R1
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A certified analytic bound for the birthday threshold
For any integer headcount at least x³/50 above Brink's four-term expression,
where x = 1 / sqrt (2 d log 2), the collision probability exceeds one half.
The first six terms of the logarithm series give a lower bound on minus the
logarithm of the survival probability. After rescaling, positivity is checked
by rational coefficient bounds. The final near-integer test is a separate step.
-/

namespace BirthdayGapAnalytic

/-- Polynomial extensions of the sums of powers from 0 through k-1. -/
noncomputable def moment : ℕ → ℝ → ℝ
  | 1, k => (k^2 - k) / 2
  | 2, k => (2*k^3 - 3*k^2 + k) / 6
  | 3, k => (k^4 - 2*k^3 + k^2) / 4
  | 4, k => (6*k^5 - 15*k^4 + 10*k^3 - k) / 30
  | 5, k => (2*k^6 - 6*k^5 + 5*k^4 - k^2) / 12
  | 6, k => (6*k^7 - 21*k^6 + 21*k^5 - 7*k^3 + k) / 42
  | _, _ => 0

theorem sum_moment {j : ℕ} (h1 : 1 ≤ j) (h6 : j ≤ 6) (k : ℕ) :
    ∑ i ∈ Finset.range k, (i:ℝ)^j = moment j k := by
  induction k with
  | zero => interval_cases j <;> norm_num [moment]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    interval_cases j <;> norm_num [moment, Nat.cast_succ] <;> ring

theorem moment_mono {j : ℕ} (h1 : 1 ≤ j) (h6 : j ≤ 6)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : moment j x ≤ moment j y := by
  have hx0 : 0 ≤ x - 2 := sub_nonneg.mpr hx
  have hy0 : 0 ≤ y - 2 := sub_nonneg.mpr (hx.trans hxy)
  have hshift : x - 2 ≤ y - 2 := sub_le_sub_right hxy 2
  interval_cases j
  · calc
      moment 1 x = 1 + (3/2)*(x-2)^1 + (1/2)*(x-2)^2 := by norm_num [moment] <;> ring
      _ ≤ 1 + (3/2)*(y-2)^1 + (1/2)*(y-2)^2 := by gcongr
      _ = moment 1 y := by norm_num [moment] <;> ring
  · calc
      moment 2 x = 1 + (13/6)*(x-2)^1 + (3/2)*(x-2)^2 + (1/3)*(x-2)^3 := by norm_num [moment] <;> ring
      _ ≤ 1 + (13/6)*(y-2)^1 + (3/2)*(y-2)^2 + (1/3)*(y-2)^3 := by gcongr
      _ = moment 2 y := by norm_num [moment] <;> ring
  · calc
      moment 3 x = 1 + (3)*(x-2)^1 + (13/4)*(x-2)^2 + (3/2)*(x-2)^3 + (1/4)*(x-2)^4 := by norm_num [moment] <;> ring
      _ ≤ 1 + (3)*(y-2)^1 + (13/4)*(y-2)^2 + (3/2)*(y-2)^3 + (1/4)*(y-2)^4 := by gcongr
      _ = moment 3 y := by norm_num [moment] <;> ring
  · calc
      moment 4 x = 1 + (119/30)*(x-2)^1 + (6)*(x-2)^2 + (13/3)*(x-2)^3 + (3/2)*(x-2)^4 + (1/5)*(x-2)^5 := by norm_num [moment] <;> ring
      _ ≤ 1 + (119/30)*(y-2)^1 + (6)*(y-2)^2 + (13/3)*(y-2)^3 + (3/2)*(y-2)^4 + (1/5)*(y-2)^5 := by gcongr
      _ = moment 4 y := by norm_num [moment] <;> ring
  · calc
      moment 5 x = 1 + (5)*(x-2)^1 + (119/12)*(x-2)^2 + (10)*(x-2)^3 + (65/12)*(x-2)^4 + (3/2)*(x-2)^5 + (1/6)*(x-2)^6 := by norm_num [moment] <;> ring
      _ ≤ 1 + (5)*(y-2)^1 + (119/12)*(y-2)^2 + (10)*(y-2)^3 + (65/12)*(y-2)^4 + (3/2)*(y-2)^5 + (1/6)*(y-2)^6 := by gcongr
      _ = moment 5 y := by norm_num [moment] <;> ring
  · calc
      moment 6 x = 1 + (253/42)*(x-2)^1 + (15)*(x-2)^2 + (119/6)*(x-2)^3 + (15)*(x-2)^4 + (13/2)*(x-2)^5 + (3/2)*(x-2)^6 + (1/7)*(x-2)^7 := by norm_num [moment] <;> ring
      _ ≤ 1 + (253/42)*(y-2)^1 + (15)*(y-2)^2 + (119/6)*(y-2)^3 + (15)*(y-2)^4 + (13/2)*(y-2)^5 + (3/2)*(y-2)^6 + (1/7)*(y-2)^7 := by gcongr
      _ = moment 6 y := by norm_num [moment] <;> ring

noncomputable def shape (L x : ℝ) : ℝ :=
  1 + (3-2*L)/6*x + (9-4*L^2)/72*x^2 - (4*L^3/135)*x^3

noncomputable def body (L x y : ℝ) : ℝ :=
  (2*L) * (y^2 - y*x) / 2 +
  (2*L)^2 * (2*y^3*x - 3*y^2*x^2 + y*x^3) / 12 +
  (2*L)^3 * (y^4*x^2 - 2*y^3*x^3 + y^2*x^4) / 12 +
  (2*L)^4 * (6*y^5*x^3 - 15*y^4*x^4 + 10*y^3*x^5 - y*x^7) / 120 +
  (2*L)^5 * (2*y^6*x^4 - 6*y^5*x^5 + 5*y^4*x^6 - y^2*x^8) / 60 +
  (2*L)^6 * (6*y^7*x^5 - 21*y^6*x^6 + 21*y^5*x^7 - 7*y^3*x^9 + y*x^11) / 252

end BirthdayGapAnalytic

namespace BirthdayGapRange

theorem log_bounds : (69 : ℝ)/100 ≤ Real.log 2 ∧ Real.log 2 ≤ 7/10 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

noncomputable def center (d L : ℝ) : ℝ :=
  Real.sqrt (2*d*L) + (3-2*L)/6 +
    (9-4*L^2)/(72*Real.sqrt (2*d*L)) - 2*L^2/(135*d)

theorem range_bounds (d L : ℝ) (hd : 1000 ≤ d)
    (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    let x := 1 / Real.sqrt (2*d*L)
    let b := center d L
    0 < x ∧ x ≤ 1/37 ∧ d = 1/(2*L*x^2) ∧
      b = 1/x+(3-2*L)/6+(9-4*L^2)*x/72-4*L^3*x^2/135 ∧
      3 ≤ b ∧ b < d := by
  let s := Real.sqrt (2*d*L)
  have hp : 0 < d := by linarith
  have hL : 0 < L := by linarith
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s^2 = 2*d*L := Real.sq_sqrt (by positivity)
  have hs37 : 37 ≤ s := by
    by_contra! h
    have h' := mul_pos (sub_pos.mpr h) (show 0 < 37+s by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hL.le]
  have hsd : s+2 < d := by
    by_contra! h
    have h' : d-2 ≤ s := by linarith
    have h'' := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ s+(d-2) by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) hp.le, mul_le_mul_of_nonneg_left hu hp.le]
  have h1 : (1/s) ≤ 1/37 := (div_le_div_iff₀ hs (by norm_num : (0:ℝ)<37)).mpr (by linarith)
  have hval : d = 1/(2*L*(1/s)^2) := by
    field_simp [ne_of_gt hs, ne_of_gt hL]
    nlinarith
  have hcenter : center d L = 1/(1/s)+(3-2*L)/6+
      (9-4*L^2)*(1/s)/72-4*L^3*(1/s)^2/135 := by
    change s + _ + _ / (72*s) - _ = _
    have hcorr : 2*L^2/(135*d) = 4*L^3*(1/s)^2/135 := by
      field_simp [ne_of_gt hs, ne_of_gt hp]
      rw [hss]
      ring
    rw [hcorr]
    field_simp [ne_of_gt hs]
  have hL2 : L^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-L by linarith) (show 0 ≤ 1+L by linarith)]
  have ht : 0 ≤ (9-4*L^2)/(72*s) := div_nonneg (by linarith) (by positivity)
  have ht' : (9-4*L^2)/(72*s) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg L])
  have hc : 0 ≤ 2*L^2/(135*d) := by positivity
  have hc' : 2*L^2/(135*d) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨by change 0 < 1/s; positivity, h1, hval, hcenter, ?_, ?_⟩
  · change 3 ≤ s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*d)
    linarith
  · change s + (3-2*L)/6 + (9-4*L^2)/(72*s) - 2*L^2/(135*d) < d
    linarith

end BirthdayGapRange

namespace BirthdayGapAnalytic.Lower

private theorem lowerPower (L : ℝ) (h : 69/100 ≤ L) (j : ℕ) :
    (69/100 : ℝ)^j ≤ L^j := pow_le_pow_left₀ (by norm_num) h j

private theorem upperPower (L : ℝ) (hl : 69/100 ≤ L) (h : L ≤ 7/10) (j : ℕ) :
    L^j ≤ (7/10 : ℝ)^j := pow_le_pow_left₀ (by linarith) h j

private noncomputable def c0 (L : ℝ) : ℝ :=
  (89 / 1600 : ℝ) * L - (1 / 8 : ℝ) * L^3 + (23 / 540 : ℝ) * L^5

private theorem b0 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (1 / 500 : ℝ) ≤ c0 L := by
  unfold c0
  have z1 := lowerPower L hl 1
  have z3 := upperPower L hl hu 3
  have z5 := lowerPower L hl 5
  norm_num1 at z1 z3 z5
  linarith only [z1, z3, z5]

private noncomputable def c1 (L : ℝ) : ℝ :=
  (89 / 2400 : ℝ) * L^2 - (149 / 540 : ℝ) * L^4 + (1091 / 17010 : ℝ) * L^6

private theorem b1 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 20 : ℝ) ≤ c1 L := by
  unfold c1
  have z2 := lowerPower L hl 2
  have z4 := upperPower L hl hu 4
  have z6 := lowerPower L hl 6
  norm_num1 at z2 z4 z6
  linarith only [z2, z4, z6]

private noncomputable def c2 (L : ℝ) : ℝ :=
  (1 / 200 : ℝ) * L + (251 / 7200 : ℝ) * L^3 - (155 / 324 : ℝ) * L^5 - (80293 / 36450 : ℝ) * L^7

private theorem b2 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c2 L := by
  unfold c2
  have z1 := lowerPower L hl 1
  have z3 := lowerPower L hl 3
  have z5 := upperPower L hl hu 5
  have z7 := upperPower L hl hu 7
  norm_num1 at z1 z3 z5 z7
  linarith only [z1, z3, z5, z7]

private noncomputable def c3 (L : ℝ) : ℝ :=
  (51 / 6400 : ℝ) * L^2 + (329 / 216000 : ℝ) * L^4 - (4987 / 6480 : ℝ) * L^6 + (578087 / 218700 : ℝ) * L^8

private theorem b3 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c3 L := by
  unfold c3
  have z2 := lowerPower L hl 2
  have z4 := lowerPower L hl 4
  have z6 := upperPower L hl hu 6
  have z8 := lowerPower L hl 8
  norm_num1 at z2 z4 z6 z8
  linarith only [z2, z4, z6, z8]

private noncomputable def c4 (L : ℝ) : ℝ :=
  (1 / 2500 : ℝ) * L + (1 / 300 : ℝ) * L^3 + (2317 / 27000 : ℝ) * L^5 + (749 / 405 : ℝ) * L^7 - (3602 / 3645 : ℝ) * L^9

private theorem b4 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c4 L := by
  unfold c4
  have z1 := lowerPower L hl 1
  have z3 := lowerPower L hl 3
  have z5 := lowerPower L hl 5
  have z7 := lowerPower L hl 7
  have z9 := upperPower L hl hu 9
  norm_num1 at z1 z3 z5 z7 z9
  linarith only [z1, z3, z5, z7, z9]

private noncomputable def c5 (L : ℝ) : ℝ :=
  (57 / 40000 : ℝ) * L^2 - (11 / 900 : ℝ) * L^4 + (104 / 225 : ℝ) * L^6 - (9136 / 18225 : ℝ) * L^8 + (15524 / 54675 : ℝ) * L^10

private theorem b5 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c5 L := by
  unfold c5
  have z2 := lowerPower L hl 2
  have z4 := upperPower L hl hu 4
  have z6 := lowerPower L hl 6
  have z8 := upperPower L hl hu 8
  have z10 := lowerPower L hl 10
  norm_num1 at z2 z4 z6 z8 z10
  linarith only [z2, z4, z6, z8, z10]

private noncomputable def c6 (L : ℝ) : ℝ :=
  (1789 / 768000 : ℝ) * L^3 - (24413 / 432000 : ℝ) * L^5 - (944297 / 1944000 : ℝ) * L^7 - (16883 / 145800 : ℝ) * L^9 - (15209929 / 59049000 : ℝ) * L^11

private theorem b6 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c6 L := by
  unfold c6
  have z3 := lowerPower L hl 3
  have z5 := upperPower L hl hu 5
  have z7 := upperPower L hl hu 7
  have z9 := upperPower L hl hu 9
  have z11 := upperPower L hl hu 11
  norm_num1 at z3 z5 z7 z9 z11
  linarith only [z3, z5, z7, z9, z11]

private noncomputable def c7 (L : ℝ) : ℝ :=
  (1 / 10000 : ℝ) * L^2 + (4397 / 5760000 : ℝ) * L^4 - (107183 / 1512000 : ℝ) * L^6 + (2853347 / 14580000 : ℝ) * L^8 - (18977 / 218700 : ℝ) * L^10 + (2667857 / 29524500 : ℝ) * L^12

private theorem b7 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c7 L := by
  unfold c7
  have z2 := lowerPower L hl 2
  have z4 := lowerPower L hl 4
  have z6 := upperPower L hl hu 6
  have z8 := lowerPower L hl 8
  have z10 := upperPower L hl hu 10
  have z12 := lowerPower L hl 12
  norm_num1 at z2 z4 z6 z8 z10 z12
  linarith only [z2, z4, z6, z8, z10, z12]

private noncomputable def c8 (L : ℝ) : ℝ :=
  (89 / 240000 : ℝ) * L^3 + (42607 / 86400000 : ℝ) * L^5 + (359981 / 4536000 : ℝ) * L^7 - (4111591 / 43740000 : ℝ) * L^9 + (415 / 26244 : ℝ) * L^11 - (5327023 / 620014500 : ℝ) * L^13

private theorem b8 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c8 L := by
  unfold c8
  have z3 := lowerPower L hl 3
  have z5 := lowerPower L hl 5
  have z7 := lowerPower L hl 7
  have z9 := upperPower L hl hu 9
  have z11 := lowerPower L hl 11
  have z13 := upperPower L hl hu 13
  norm_num1 at z3 z5 z7 z9 z11 z13
  linarith only [z3, z5, z7, z9, z11, z13]

private noncomputable def c9 (L : ℝ) : ℝ :=
  (1 / 187500 : ℝ) * L^2 + (4471 / 15360000 : ℝ) * L^4 + (23713447 / 1209600000 : ℝ) * L^6 + (38893 / 10886400 : ℝ) * L^8 + (809071 / 29160000 : ℝ) * L^10 + (5185957 / 236196000 : ℝ) * L^12 + (5843039 / 531441000 : ℝ) * L^14

private theorem b9 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c9 L := by
  unfold c9
  have z2 := lowerPower L hl 2
  have z4 := lowerPower L hl 4
  have z6 := lowerPower L hl 6
  have z8 := lowerPower L hl 8
  have z10 := lowerPower L hl 10
  have z12 := lowerPower L hl 12
  have z14 := lowerPower L hl 14
  norm_num1 at z2 z4 z6 z8 z10 z12 z14
  linarith only [z2, z4, z6, z8, z10, z12, z14]

private noncomputable def c10 (L : ℝ) : ℝ :=
  (139 / 3000000 : ℝ) * L^3 - (611 / 576000 : ℝ) * L^5 - (886709 / 64800000 : ℝ) * L^7 - (103643 / 6378750 : ℝ) * L^9 - (593143 / 32805000 : ℝ) * L^11 + (47983 / 14762250 : ℝ) * L^13 - (3596203 / 996451875 : ℝ) * L^15

private theorem b10 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c10 L := by
  unfold c10
  have z3 := lowerPower L hl 3
  have z5 := upperPower L hl hu 5
  have z7 := upperPower L hl hu 7
  have z9 := upperPower L hl hu 9
  have z11 := upperPower L hl hu 11
  have z13 := lowerPower L hl 13
  have z15 := upperPower L hl hu 15
  norm_num1 at z3 z5 z7 z9 z11 z13 z15
  linarith only [z3, z5, z7, z9, z11, z13, z15]

private noncomputable def c11 (L : ℝ) : ℝ :=
  (36409 / 288000000 : ℝ) * L^4 - (97901 / 75600000 : ℝ) * L^6 + (110557 / 12150000 : ℝ) * L^8 - (18709 / 3645000 : ℝ) * L^10 + (12168697 / 1476225000 : ℝ) * L^12 + (4696 / 7381125 : ℝ) * L^14 - (62956 / 332150625 : ℝ) * L^16

private theorem b11 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c11 L := by
  unfold c11
  have z4 := lowerPower L hl 4
  have z6 := upperPower L hl hu 6
  have z8 := lowerPower L hl 8
  have z10 := upperPower L hl hu 10
  have z12 := lowerPower L hl 12
  have z14 := lowerPower L hl 14
  have z16 := upperPower L hl hu 16
  norm_num1 at z4 z6 z8 z10 z12 z14 z16
  linarith only [z4, z6, z8, z10, z12, z14, z16]

private noncomputable def c12 (L : ℝ) : ℝ :=
  (1 / 375000 : ℝ) * L^3 + (106909 / 6912000000 : ℝ) * L^5 + (305573 / 172800000 : ℝ) * L^7 - (55280831 / 11664000000 : ℝ) * L^9 - (79763 / 29160000 : ℝ) * L^11 + (567509 / 1312200000 : ℝ) * L^13 - (6857 / 6561000 : ℝ) * L^15 - (1288819 / 3985807500 : ℝ) * L^17

private theorem b12 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c12 L := by
  unfold c12
  have z3 := lowerPower L hl 3
  have z5 := lowerPower L hl 5
  have z7 := lowerPower L hl 7
  have z9 := upperPower L hl hu 9
  have z11 := upperPower L hl hu 11
  have z13 := lowerPower L hl 13
  have z15 := upperPower L hl hu 15
  have z17 := upperPower L hl hu 17
  norm_num1 at z3 z5 z7 z9 z11 z13 z15 z17
  linarith only [z3, z5, z7, z9, z11, z13, z15, z17]

private noncomputable def c13 (L : ℝ) : ℝ :=
  (203 / 12000000 : ℝ) * L^4 + (2272897 / 51840000000 : ℝ) * L^6 + (63047 / 28800000 : ℝ) * L^8 - (1715993 / 5832000000 : ℝ) * L^10 + (68747 / 43740000 : ℝ) * L^12 + (6530951 / 5904900000 : ℝ) * L^14 - (308453 / 1328602500 : ℝ) * L^16 + (426329 / 5978711250 : ℝ) * L^18

private theorem b13 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c13 L := by
  unfold c13
  have z4 := lowerPower L hl 4
  have z6 := lowerPower L hl 6
  have z8 := lowerPower L hl 8
  have z10 := upperPower L hl hu 10
  have z12 := lowerPower L hl 12
  have z14 := lowerPower L hl 14
  have z16 := upperPower L hl hu 16
  have z18 := lowerPower L hl 18
  norm_num1 at z4 z6 z8 z10 z12 z14 z16 z18
  linarith only [z4, z6, z8, z10, z12, z14, z16, z18]

private noncomputable def c14 (L : ℝ) : ℝ :=
  (1 / 9375000 : ℝ) * L^3 + (637 / 32000000 : ℝ) * L^5 - (1762877 / 5760000000 : ℝ) * L^7 - (60673 / 259200000 : ℝ) * L^9 - (8839751 / 5832000000 : ℝ) * L^11 + (971047 / 1968300000 : ℝ) * L^13 - (3740417 / 17714700000 : ℝ) * L^15 - (332503 / 3985807500 : ℝ) * L^17 + (7420933 / 448403343750 : ℝ) * L^19

private theorem b14 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c14 L := by
  unfold c14
  have z3 := lowerPower L hl 3
  have z5 := lowerPower L hl 5
  have z7 := upperPower L hl hu 7
  have z9 := upperPower L hl hu 9
  have z11 := upperPower L hl hu 11
  have z13 := lowerPower L hl 13
  have z15 := upperPower L hl hu 15
  have z17 := upperPower L hl hu 17
  have z19 := lowerPower L hl 19
  norm_num1 at z3 z5 z7 z9 z11 z13 z15 z17 z19
  linarith only [z3, z5, z7, z9, z11, z13, z15, z17, z19]

private noncomputable def c15 (L : ℝ) : ℝ :=
  (41 / 25000000 : ℝ) * L^4 - (630653 / 7168000000 : ℝ) * L^6 + (18573011 / 34560000000 : ℝ) * L^8 - (1150981 / 15552000000 : ℝ) * L^10 + (1025779 / 34992000000 : ℝ) * L^12 + (5028937 / 15746400000 : ℝ) * L^14 - (35008657 / 531441000000 : ℝ) * L^16 + (154321 / 15943230000 : ℝ) * L^18 + (162238213 / 18832940437500 : ℝ) * L^20

private theorem b15 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c15 L := by
  unfold c15
  have z4 := lowerPower L hl 4
  have z6 := upperPower L hl hu 6
  have z8 := lowerPower L hl 8
  have z10 := upperPower L hl hu 10
  have z12 := lowerPower L hl 12
  have z14 := lowerPower L hl 14
  have z16 := upperPower L hl hu 16
  have z18 := lowerPower L hl 18
  have z20 := lowerPower L hl 20
  norm_num1 at z4 z6 z8 z10 z12 z14 z16 z18 z20
  linarith only [z4, z6, z8, z10, z12, z14, z16, z18, z20]

private noncomputable def c16 (L : ℝ) : ℝ :=
  (7891 / 1200000000 : ℝ) * L^5 - (183629 / 2160000000 : ℝ) * L^7 + (1967213 / 38880000000 : ℝ) * L^9 - (775961 / 2916000000 : ℝ) * L^11 - (333109 / 196830000000 : ℝ) * L^13 + (35711 / 1476225000 : ℝ) * L^15 - (3257827 / 66430125000 : ℝ) * L^17 + (629 / 110716875 : ℝ) * L^19 + (28598 / 672605015625 : ℝ) * L^21

private theorem b16 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c16 L := by
  unfold c16
  have z5 := lowerPower L hl 5
  have z7 := upperPower L hl hu 7
  have z9 := lowerPower L hl 9
  have z11 := upperPower L hl hu 11
  have z13 := upperPower L hl hu 13
  have z15 := lowerPower L hl 15
  have z17 := upperPower L hl hu 17
  have z19 := lowerPower L hl 19
  have z21 := lowerPower L hl 21
  norm_num1 at z5 z7 z9 z11 z13 z15 z17 z19 z21
  linarith only [z5, z7, z9, z11, z13, z15, z17, z19, z21]

private noncomputable def c17 (L : ℝ) : ℝ :=
  (1 / 12500000 : ℝ) * L^4 - (66757 / 57600000000 : ℝ) * L^6 + (771427 / 12960000000 : ℝ) * L^8 + (17531509 / 291600000000 : ℝ) * L^10 - (43697 / 1093500000 : ℝ) * L^12 + (6029519 / 98415000000 : ℝ) * L^14 + (6293 / 4428675000 : ℝ) * L^16 - (646439 / 99645187500 : ℝ) * L^18 + (641404 / 224201671875 : ℝ) * L^20 - (146192 / 672605015625 : ℝ) * L^22

private theorem b17 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c17 L := by
  unfold c17
  have z4 := lowerPower L hl 4
  have z6 := upperPower L hl hu 6
  have z8 := lowerPower L hl 8
  have z10 := lowerPower L hl 10
  have z12 := upperPower L hl hu 12
  have z14 := lowerPower L hl 14
  have z16 := lowerPower L hl 16
  have z18 := upperPower L hl hu 18
  have z20 := lowerPower L hl 20
  have z22 := upperPower L hl hu 22
  norm_num1 at z4 z6 z8 z10 z12 z14 z16 z18 z20 z22
  linarith only [z4, z6, z8, z10, z12, z14, z16, z18, z20, z22]

private noncomputable def c18 (L : ℝ) : ℝ :=
  (19 / 25000000 : ℝ) * L^5 - (623537 / 27000000000 : ℝ) * L^7 + (18053 / 1620000000 : ℝ) * L^9 - (1452619 / 54675000000 : ℝ) * L^11 - (1391 / 91125000 : ℝ) * L^13 + (103463 / 9226406250 : ℝ) * L^15 - (45163 / 8303765625 : ℝ) * L^17 - (76628 / 74733890625 : ℝ) * L^19 + (25472 / 44840334375 : ℝ) * L^21 - (12654464 / 90801677109375 : ℝ) * L^23

private theorem b18 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c18 L := by
  unfold c18
  have z5 := lowerPower L hl 5
  have z7 := upperPower L hl hu 7
  have z9 := lowerPower L hl 9
  have z11 := upperPower L hl hu 11
  have z13 := upperPower L hl hu 13
  have z15 := lowerPower L hl 15
  have z17 := upperPower L hl hu 17
  have z19 := upperPower L hl hu 19
  have z21 := lowerPower L hl 21
  have z23 := upperPower L hl hu 23
  norm_num1 at z5 z7 z9 z11 z13 z15 z17 z19 z21 z23
  linarith only [z5, z7, z9, z11, z13, z15, z17, z19, z21, z23]

private noncomputable def c19 (L : ℝ) : ℝ :=
  (1 / 390625000 : ℝ) * L^4 + (5971 / 4800000000 : ℝ) * L^6 + (174053 / 54000000000 : ℝ) * L^8 + (3163 / 270000000 : ℝ) * L^10 - (50987 / 9112500000 : ℝ) * L^12 + (80227 / 24603750000 : ℝ) * L^14 + (183953 / 55358437500 : ℝ) * L^16 - (2144 / 1660753125 : ℝ) * L^18 + (1453616 / 5605041796875 : ℝ) * L^20 + (4864 / 44840334375 : ℝ) * L^22 - (54272 / 2017815046875 : ℝ) * L^24

private theorem b19 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c19 L := by
  unfold c19
  have z4 := lowerPower L hl 4
  have z6 := lowerPower L hl 6
  have z8 := lowerPower L hl 8
  have z10 := lowerPower L hl 10
  have z12 := upperPower L hl hu 12
  have z14 := lowerPower L hl 14
  have z16 := lowerPower L hl 16
  have z18 := upperPower L hl hu 18
  have z20 := lowerPower L hl 20
  have z22 := lowerPower L hl 22
  have z24 := upperPower L hl hu 24
  norm_num1 at z4 z6 z8 z10 z12 z14 z16 z18 z20 z22 z24
  linarith only [z4, z6, z8, z10, z12, z14, z16, z18, z20, z22, z24]

private noncomputable def c20 (L : ℝ) : ℝ :=
  (189 / 3125000000 : ℝ) * L^5 - (289 / 112500000 : ℝ) * L^7 + (361 / 2250000000 : ℝ) * L^9 - (1097 / 2278125000 : ℝ) * L^11 - (11147 / 3417187500 : ℝ) * L^13 + (878 / 922640625 : ℝ) * L^15 - (14726 / 207594140625 : ℝ) * L^17 - (1664 / 4982259375 : ℝ) * L^19 + (234496 / 3363025078125 : ℝ) * L^21 + (4096 / 403563009375 : ℝ) * L^23 - (253952 / 54481006265625 : ℝ) * L^25

private theorem b20 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c20 L := by
  unfold c20
  have z5 := lowerPower L hl 5
  have z7 := upperPower L hl hu 7
  have z9 := lowerPower L hl 9
  have z11 := upperPower L hl hu 11
  have z13 := upperPower L hl hu 13
  have z15 := lowerPower L hl 15
  have z17 := upperPower L hl hu 17
  have z19 := upperPower L hl hu 19
  have z21 := lowerPower L hl 21
  have z23 := lowerPower L hl 23
  have z25 := upperPower L hl hu 25
  norm_num1 at z5 z7 z9 z11 z13 z15 z17 z19 z21 z23 z25
  linarith only [z5, z7, z9, z11, z13, z15, z17, z19, z21, z23, z25]

private noncomputable def c21 (L : ℝ) : ℝ :=
  (49961 / 150000000000 : ℝ) * L^6 - (289 / 3375000000 : ℝ) * L^8 + (20483 / 15187500000 : ℝ) * L^10 - (11 / 75937500 : ℝ) * L^12 - (63173 / 461320312500 : ℝ) * L^14 + (376 / 922640625 : ℝ) * L^16 - (2272 / 41518828125 : ℝ) * L^18 - (512 / 14946778125 : ℝ) * L^20 + (19456 / 1121008359375 : ℝ) * L^22 + (16384 / 18160335421875 : ℝ) * L^24 - (65536 / 163443018796875 : ℝ) * L^26

private theorem b21 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c21 L := by
  unfold c21
  have z6 := lowerPower L hl 6
  have z8 := upperPower L hl hu 8
  have z10 := lowerPower L hl 10
  have z12 := upperPower L hl hu 12
  have z14 := upperPower L hl hu 14
  have z16 := lowerPower L hl 16
  have z18 := upperPower L hl hu 18
  have z20 := upperPower L hl hu 20
  have z22 := lowerPower L hl 22
  have z24 := lowerPower L hl 24
  have z26 := upperPower L hl hu 26
  norm_num1 at z6 z8 z10 z12 z14 z16 z18 z20 z22 z24 z26
  linarith only [z6, z8, z10, z12, z14, z16, z18, z20, z22, z24, z26]

private noncomputable def c22 (L : ℝ) : ℝ :=
  (1 / 390625000 : ℝ) * L^5 - (2851 / 14062500000 : ℝ) * L^7 - (1 / 9375000 : ℝ) * L^9 + (766 / 7119140625 : ℝ) * L^11 - (14 / 56953125 : ℝ) * L^13 - (104 / 23066015625 : ℝ) * L^15 + (128 / 2767921875 : ℝ) * L^17 - (3328 / 124556484375 : ℝ) * L^19 - (4096 / 1121008359375 : ℝ) * L^21 + (16384 / 10089075234375 : ℝ) * L^23 - (524288 / 17161516973671875 : ℝ) * L^27

private theorem b22 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c22 L := by
  unfold c22
  have z5 := lowerPower L hl 5
  have z7 := upperPower L hl hu 7
  have z9 := upperPower L hl hu 9
  have z11 := lowerPower L hl 11
  have z13 := upperPower L hl hu 13
  have z15 := upperPower L hl hu 15
  have z17 := lowerPower L hl 17
  have z19 := upperPower L hl hu 19
  have z21 := upperPower L hl hu 21
  have z23 := lowerPower L hl 23
  have z27 := upperPower L hl hu 27
  norm_num1 at z5 z7 z9 z11 z13 z15 z17 z19 z21 z23 z27
  linarith only [z5, z7, z9, z11, z13, z15, z17, z19, z21, z23, z27]

private noncomputable def c23 (L : ℝ) : ℝ :=
  (253 / 7500000000 : ℝ) * L^6 - (9631 / 421875000000 : ℝ) * L^8 + (37 / 506250000 : ℝ) * L^10 + (479 / 17085937500 : ℝ) * L^12 - (16 / 512578125 : ℝ) * L^14 + (1504 / 69198046875 : ℝ) * L^16 + (256 / 41518828125 : ℝ) * L^18 - (1024 / 373669453125 : ℝ) * L^20 + (65536 / 454008385546875 : ℝ) * L^24

private theorem b23 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c23 L := by
  unfold c23
  have z6 := lowerPower L hl 6
  have z8 := upperPower L hl hu 8
  have z10 := lowerPower L hl 10
  have z12 := lowerPower L hl 12
  have z14 := upperPower L hl hu 14
  have z16 := lowerPower L hl 16
  have z18 := lowerPower L hl 18
  have z20 := upperPower L hl hu 20
  have z24 := lowerPower L hl 24
  norm_num1 at z6 z8 z10 z12 z14 z16 z18 z20 z24
  linarith only [z6, z8, z10, z12, z14, z16, z18, z20, z24]

private noncomputable def c24 (L : ℝ) : ℝ :=
  (1 / 14648437500 : ℝ) * L^5 - (1 / 117187500 : ℝ) * L^7 - (149 / 10546875000 : ℝ) * L^9 + (1 / 94921875 : ℝ) * L^11 - (14 / 1423828125 : ℝ) * L^13 - (128 / 23066015625 : ℝ) * L^15 + (512 / 207594140625 : ℝ) * L^17 - (8192 / 28025208984375 : ℝ) * L^21

private theorem b24 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c24 L := by
  unfold c24
  have z5 := lowerPower L hl 5
  have z7 := upperPower L hl hu 7
  have z9 := upperPower L hl hu 9
  have z11 := lowerPower L hl 11
  have z13 := upperPower L hl hu 13
  have z15 := upperPower L hl hu 15
  have z17 := lowerPower L hl 17
  have z21 := upperPower L hl hu 21
  norm_num1 at z5 z7 z9 z11 z13 z15 z17 z21
  linarith only [z5, z7, z9, z11, z13, z15, z17, z21]

private noncomputable def c25 (L : ℝ) : ℝ :=
  (107 / 46875000000 : ℝ) * L^6 - (1 / 703125000 : ℝ) * L^8 + (37 / 15820312500 : ℝ) * L^10 + (4 / 1423828125 : ℝ) * L^12 - (16 / 12814453125 : ℝ) * L^14 + (1024 / 3113912109375 : ℝ) * L^18

private theorem b25 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c25 L := by
  unfold c25
  have z6 := lowerPower L hl 6
  have z8 := upperPower L hl hu 8
  have z10 := lowerPower L hl 10
  have z12 := lowerPower L hl 12
  have z14 := upperPower L hl hu 14
  have z18 := lowerPower L hl 18
  norm_num1 at z6 z8 z10 z12 z14 z18
  linarith only [z6, z8, z10, z12, z14, z18]

private noncomputable def c26 (L : ℝ) : ℝ :=
  - (1 / 4394531250 : ℝ) * L^7 - (1 / 1318359375 : ℝ) * L^9 + (4 / 11865234375 : ℝ) * L^11 - (128 / 576650390625 : ℝ) * L^15

private theorem b26 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c26 L := by
  unfold c26
  have z7 := upperPower L hl hu 7
  have z9 := upperPower L hl hu 9
  have z11 := lowerPower L hl 11
  have z15 := upperPower L hl hu 15
  norm_num1 at z7 z9 z11 z15
  linarith only [z7, z9, z11, z15]

private noncomputable def c27 (L : ℝ) : ℝ :=
  (1 / 11718750000 : ℝ) * L^6 - (1 / 26367187500 : ℝ) * L^8 + (16 / 177978515625 : ℝ) * L^12

private theorem b27 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c27 L := by
  unfold c27
  have z6 := lowerPower L hl 6
  have z8 := upperPower L hl hu 8
  have z12 := lowerPower L hl 12
  norm_num1 at z6 z8 z12
  linarith only [z6, z8, z12]

private noncomputable def c28 (L : ℝ) : ℝ :=
  - (2 / 98876953125 : ℝ) * L^9

private theorem b28 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c28 L := by
  unfold c28
  have z9 := upperPower L hl hu 9
  norm_num1 at z9
  linarith only [z9]

private noncomputable def c29 (L : ℝ) : ℝ :=
  (1 / 512695312500 : ℝ) * L^6

private theorem b29 (L : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10) :
    (-1 / 4 : ℝ) ≤ c29 L := by
  unfold c29
  have z6 := lowerPower L hl 6
  norm_num1 at z6
  linarith only [z6]

private noncomputable def polynomial (L x : ℝ) : ℝ :=
  c0 L + x*(c1 L + x*(c2 L + x*(c3 L + x*(c4 L + x*(c5 L + x*(c6 L + x*(c7 L + x*(c8 L + x*(c9 L + x*(c10 L + x*(c11 L + x*(c12 L + x*(c13 L + x*(c14 L + x*(c15 L + x*(c16 L + x*(c17 L + x*(c18 L + x*(c19 L + x*(c20 L + x*(c21 L + x*(c22 L + x*(c23 L + x*(c24 L + x*(c25 L + x*(c26 L + x*(c27 L + x*(c28 L + x*(c29 L)))))))))))))))))))))))))))))

private theorem step (c x h : ℝ) (hc : -1/4 ≤ c) (hx : 0 < x)
    (hx' : x ≤ 1/37) (hh : -1/3 ≤ h) : -1/3 ≤ c + x*h := by
  have hm := mul_nonneg hx.le (show 0 ≤ h+1/3 by linarith)
  nlinarith only [hc, hx', hm]

private theorem positive (L x : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10)
    (hx : 0 < x) (hx' : x ≤ 1/37) : 0 < polynomial L x := by
  have h29 := b29 L hl hu
  have r29 : -1/3 ≤ c29 L := by linarith only [h29]
  have r28 := step _ _ _ (b28 L hl hu) hx hx' r29
  have r27 := step _ _ _ (b27 L hl hu) hx hx' r28
  have r26 := step _ _ _ (b26 L hl hu) hx hx' r27
  have r25 := step _ _ _ (b25 L hl hu) hx hx' r26
  have r24 := step _ _ _ (b24 L hl hu) hx hx' r25
  have r23 := step _ _ _ (b23 L hl hu) hx hx' r24
  have r22 := step _ _ _ (b22 L hl hu) hx hx' r23
  have r21 := step _ _ _ (b21 L hl hu) hx hx' r22
  have r20 := step _ _ _ (b20 L hl hu) hx hx' r21
  have r19 := step _ _ _ (b19 L hl hu) hx hx' r20
  have r18 := step _ _ _ (b18 L hl hu) hx hx' r19
  have r17 := step _ _ _ (b17 L hl hu) hx hx' r18
  have r16 := step _ _ _ (b16 L hl hu) hx hx' r17
  have r15 := step _ _ _ (b15 L hl hu) hx hx' r16
  have r14 := step _ _ _ (b14 L hl hu) hx hx' r15
  have r13 := step _ _ _ (b13 L hl hu) hx hx' r14
  have r12 := step _ _ _ (b12 L hl hu) hx hx' r13
  have r11 := step _ _ _ (b11 L hl hu) hx hx' r12
  have r10 := step _ _ _ (b10 L hl hu) hx hx' r11
  have r9 := step _ _ _ (b9 L hl hu) hx hx' r10
  have r8 := step _ _ _ (b8 L hl hu) hx hx' r9
  have r7 := step _ _ _ (b7 L hl hu) hx hx' r8
  have r6 := step _ _ _ (b6 L hl hu) hx hx' r7
  have r5 := step _ _ _ (b5 L hl hu) hx hx' r6
  have r4 := step _ _ _ (b4 L hl hu) hx hx' r5
  have r3 := step _ _ _ (b3 L hl hu) hx hx' r4
  have r2 := step _ _ _ (b2 L hl hu) hx hx' r3
  have r1 := mul_le_mul_of_nonneg_left r2 hx.le
  have r0 := mul_le_mul_of_nonneg_left (add_le_add (b1 L hl hu) r1) hx.le
  have z0 := b0 L hl hu
  have hsq := mul_self_le_mul_self hx.le hx'
  unfold polynomial
  nlinarith only [r0, z0, hsq, hx']

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem expanded (L x : ℝ) :
    polynomial L x * x^4 = body L x (shape L x+x^4/50)-L := by
  unfold polynomial body shape
  unfold c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29
  ring

noncomputable def minorant (k d : ℝ) : ℝ :=
  moment 1 k / d + moment 2 k / (2*d^2) + moment 3 k / (3*d^3) +
  moment 4 k / (4*d^4) + moment 5 k / (5*d^5) + moment 6 k / (6*d^6)

private theorem scale (L x d z f : ℝ) (hL : 0 < L) (hx : 0 < x)
    (hd : d = 1/(2*L*x^2)) (hz : z = f/x) : minorant z d = body L x f := by
  subst z; subst d; simp only [minorant, moment, body]
  field_simp [hx.ne', hL.ne'] <;> ring

/-- A participant count at least x³/50 above Brink's prediction has
a six-term logarithmic Taylor lower bound strictly larger than L. -/
theorem certified (L x d b : ℝ) (hl : 69/100 ≤ L) (hu : L ≤ 7/10)
    (hx : 0 < x) (hx' : x ≤ 1/37) (hd : d = 1/(2*L*x^2))
    (hb : b = 1/x+(3-2*L)/6+(9-4*L^2)*x/72-4*L^3*x^2/135) :
    L < minorant (b+x^3/50) d := by
  have hy : b+x^3/50 = (shape L x+x^4/50)/x := by
    rw [hb, shape]; field_simp [hx.ne'] <;> ring
  have h := mul_pos (positive L x hl hu hx hx') (pow_pos hx 4)
  rw [expanded] at h
  rw [scale L x d (b+x^3/50) _ (by linarith) hx hd hy]
  exact sub_pos.mp h

end BirthdayGapAnalytic.Lower

namespace BirthdayGapAnalytic.Lower

open OMA.S_oeis_a033810

private theorem taylor_lower {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) :
    u+u^2/2+u^3/3+u^4/4+u^5/5+u^6/6 ≤ -Real.log (1-u) := by
  let f := fun i : ℕ => u^(i+1)/((i:ℝ)+1)
  have hsum : HasSum f (-Real.log (1-u)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg hu])
  have hfin : (∑ i ∈ Finset.range 6, f i) =
      u+u^2/2+u^3/3+u^4/4+u^5/5+u^6/6 := by
    norm_num [f, Finset.sum_range_succ]
  rw [← hfin, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add 6]
  apply le_add_of_nonneg_right
  apply tsum_nonneg
  intro i
  dsimp [f]
  positivity

/-- The Taylor minorant at z is valid whenever k is an integer in [z,d]. -/
theorem above_of_minorant (d k : ℕ) (z : ℝ) (hz : 2 ≤ z)
    (hzk : z ≤ (k:ℝ)) (hkd : k ≤ d) (hcert : Real.log 2 < minorant z d) :
    (1:ℝ)/2 < 1-pDistinct d k := by
  have hkr : (k:ℝ) ≤ d := by exact_mod_cast hkd
  have hd : 0 < (d:ℝ) := by linarith
  have hf : ∀ i ∈ Finset.range k, 0 < ((d:ℝ)-i)/d := by
    intro i hi
    have h : (i:ℝ) < k := by exact_mod_cast Finset.mem_range.mp hi
    exact div_pos (sub_pos.mpr (h.trans_le hkr)) hd
  have hpoint (i : ℕ) (hi : i ∈ Finset.range k) :
      (i:ℝ)/d+(i:ℝ)^2/(2*(d:ℝ)^2)+(i:ℝ)^3/(3*(d:ℝ)^3)+
      (i:ℝ)^4/(4*(d:ℝ)^4)+(i:ℝ)^5/(5*(d:ℝ)^5)+(i:ℝ)^6/(6*(d:ℝ)^6) ≤
      -Real.log (((d:ℝ)-i)/d) := by
    have h : (i:ℝ) < k := by exact_mod_cast Finset.mem_range.mp hi
    have ht := taylor_lower (div_nonneg (Nat.cast_nonneg i) hd.le)
      ((div_lt_one₀ hd).mpr (h.trans_le hkr))
    rw [sub_div, div_self hd.ne']
    convert ht using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun i hi => (hf i hi).ne')] at hs
  change _ ≤ -Real.log (pDistinct d k) at hs
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hs
  have hfirst : ∑ i ∈ Finset.range k, (i:ℝ) = moment 1 k := by
    simpa only [pow_one] using sum_moment (j:=1) (by decide) (by decide) k
  rw [hfirst, sum_moment (j:=2) (by decide) (by decide),
      sum_moment (j:=3) (by decide) (by decide), sum_moment (j:=4) (by decide) (by decide),
      sum_moment (j:=5) (by decide) (by decide), sum_moment (j:=6) (by decide) (by decide)] at hs
  have hcost : minorant z d ≤ -Real.log (pDistinct d k) := by
    refine le_trans ?_ hs
    unfold minorant
    gcongr <;> apply moment_mono (by decide) (by decide) hz hzk
  have hp : 0 < pDistinct d k := Finset.prod_pos hf
  have hlog : Real.log (pDistinct d k) < Real.log ((2:ℝ)⁻¹) := by
    rw [Real.log_inv]
    linarith
  have h := (Real.log_lt_log_iff hp (by norm_num : 0 < (2:ℝ)⁻¹)).mp hlog
  linarith

theorem h1_away_from_integer (d k : ℕ) (x b : ℝ) (hl : 69/100 ≤ Real.log 2)
    (hu : Real.log 2 ≤ 7/10) (hx : 0 < x) (hx' : x ≤ 1/37)
    (hd : (d:ℝ) = 1/(2*Real.log 2*x^2))
    (hb : b = 1/x+(3-2*Real.log 2)/6+(9-4*(Real.log 2)^2)*x/72-4*(Real.log 2)^3*x^2/135)
    (hb2 : 2 ≤ b+x^3/50) (hgap : b+x^3/50 ≤ k) (hkd : k ≤ d) :
    (1:ℝ)/2 < 1-pDistinct d k := by
  apply above_of_minorant d k (b+x^3/50) hb2 hgap hkd
  exact certified (Real.log 2) x d b hl hu hx hx' hd hb

end BirthdayGapAnalytic.Lower

theorem OMA.solution : OMA.R_oeis_a033810_R1_H1_R1.H1 := by
  intro d k hd hkd
  let L := Real.log 2
  let x := 1 / Real.sqrt (2*(d:ℝ)*L)
  let b := BirthdayGapRange.center d L
  change b + x^3/50 ≤ (k:ℝ) → _
  intro hgap
  obtain ⟨hl, hu⟩ := BirthdayGapRange.log_bounds
  obtain ⟨hx, hxm, hde, hb, hb3, _⟩ :=
    BirthdayGapRange.range_bounds d L (by exact_mod_cast hd) hl hu
  have hb2 : 2 ≤ b + x^3/50 := by
    change 2 ≤ BirthdayGapRange.center d L + (1 / Real.sqrt (2*(d:ℝ)*L))^3/50
    linarith [le_of_lt (pow_pos hx 3)]
  exact BirthdayGapAnalytic.Lower.h1_away_from_integer d k x b hl hu hx hxm hde hb hb2 hgap hkd
