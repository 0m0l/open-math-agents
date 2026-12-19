import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
import Mathlib

/-!
Closed-form rational certificate for Erdos 114 leaf H4.
-/

open Real Finset

lemma pow_le_even {x bm c : ℝ} {m : ℕ} (hx : (0 : ℝ) ≤ x) (hm : x ^ m ≤ bm) (hbb : bm * bm ≤ c) :
    x ^ (2 * m) ≤ c := by
  have hxm : 0 ≤ x ^ m := pow_nonneg hx m
  have hbm : 0 ≤ bm := le_trans hxm hm
  calc
    x ^ (2 * m) = x ^ (m * 2) := by rw [Nat.mul_comm]
    _ = (x ^ m) ^ 2 := by rw [pow_mul]
    _ = x ^ m * x ^ m := by rw [pow_two]
    _ ≤ bm * bm := mul_le_mul hm hm hxm hbm
    _ ≤ c := hbb

lemma pow_le_odd {x bm c : ℝ} {m : ℕ} (hx : (0 : ℝ) ≤ x) (hm : x ^ m ≤ bm) (hbb : bm * bm * x ≤ c) :
    x ^ (2 * m + 1) ≤ c := by
  have hsq : x ^ (2 * m) ≤ bm * bm := pow_le_even hx hm le_rfl
  calc
    x ^ (2 * m + 1) = x ^ (2 * m) * x := by rw [pow_succ]
    _ ≤ bm * bm * x := mul_le_mul_of_nonneg_right hsq hx
    _ ≤ c := hbb

lemma pow_ge_even {x bm c : ℝ} {m : ℕ} (hbm : (0 : ℝ) ≤ bm) (hm : bm ≤ x ^ m) (hbb : c ≤ bm * bm) :
    c ≤ x ^ (2 * m) := by
  have hxm : 0 ≤ x ^ m := le_trans hbm hm
  calc
    c ≤ bm * bm := hbb
    _ ≤ x ^ m * x ^ m := mul_le_mul hm hm hbm hxm
    _ = (x ^ m) ^ 2 := by rw [pow_two]
    _ = x ^ (m * 2) := by rw [pow_mul]
    _ = x ^ (2 * m) := by rw [Nat.mul_comm]

lemma pow_ge_odd {x bm c : ℝ} {m : ℕ} (hbm : (0 : ℝ) ≤ bm) (hx : (0 : ℝ) ≤ x) (hm : bm ≤ x ^ m)
    (hbb : c ≤ bm * bm * x) : c ≤ x ^ (2 * m + 1) := by
  have hxm : 0 ≤ x ^ m := le_trans hbm hm
  calc
    c ≤ bm * bm * x := hbb
    _ ≤ x ^ m * x ^ m * x := mul_le_mul_of_nonneg_right (mul_le_mul hm hm hbm hxm) hx
    _ = x ^ (2 * m) * x := by rw [← pow_two, ← pow_mul, Nat.mul_comm]
    _ = x ^ (2 * m + 1) := by rw [pow_succ]

lemma pi_gt : (3141592653589793 / 10 ^ 15 : ℝ) < Real.pi := by
  calc
    (3141592653589793 / 10 ^ 15 : ℝ) < 3.14159265358979323846 := by norm_num
    _ < Real.pi := Real.pi_gt_d20

lemma pi_lt : Real.pi < (3141592653589794 / 10 ^ 15 : ℝ) := by
  calc
    Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
    _ < (3141592653589794 / 10 ^ 15 : ℝ) := by norm_num

lemma hasDerivAt_sq_div_two (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
  exact ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).congr_deriv (by simp)

lemma hasDerivAt_cube_div_six (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
  exact ((hasDerivAt_pow 3 x).div_const (6 : ℝ)).congr_deriv (by ring)

lemma hasDerivAt_fourth_div_24 (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x := by
  exact ((hasDerivAt_pow 4 x).div_const (24 : ℝ)).congr_deriv (by ring)

lemma hasDerivAt_fifth_div_120 (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 5 / 120) (x ^ 4 / 24) x := by
  exact ((hasDerivAt_pow 5 x).div_const (120 : ℝ)).congr_deriv (by ring)

lemma cos_add_sq_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ -1 + t ^ 2 / 2 + Real.cos t := by
  let f : ℝ → ℝ := ((fun _ : ℝ => (-1 : ℝ)) + fun y => y ^ 2 / 2) + Real.cos
  have hd : ∀ x, HasDerivAt f (x - Real.sin x) x := by
    intro x
    exact (((hasDerivAt_const x (-1 : ℝ)).add (hasDerivAt_sq_div_two x)).add (hasDerivAt_cos x)).congr_deriv
      (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (((continuous_const.add ((continuous_id.pow 2).div_const 2)).add continuous_cos).continuousOn)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        have hx0 : 0 < x := by simpa using hx
        exact sub_nonneg.mpr (Real.sin_le hx0.le))
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  have h0 : f 0 = 0 := by simp [f, Pi.add_apply]
  have hft : f t = -1 + t ^ 2 / 2 + Real.cos t := by simp [f, Pi.add_apply]
  exact hft.symm ▸ le_trans (le_of_eq h0.symm) hle

lemma sin_sub_sq_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ -t + t ^ 3 / 6 + Real.sin t := by
  let f : ℝ → ℝ := ((fun y : ℝ => -y) + fun y => y ^ 3 / 6) + Real.sin
  have hd : ∀ x, HasDerivAt f (-1 + x ^ 2 / 2 + Real.cos x) x := by
    intro x
    exact ((((hasDerivAt_id x).neg).add (hasDerivAt_cube_div_six x)).add (hasDerivAt_sin x)).congr_deriv
      (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (((continuous_id.neg.add ((continuous_id.pow 3).div_const 6)).add continuous_sin).continuousOn)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        have hx0 : 0 < x := by simpa using hx
        exact cos_add_sq_nonneg hx0.le)
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  have h0 : f 0 = 0 := by simp [f, Pi.add_apply]
  have hft : f t = -t + t ^ 3 / 6 + Real.sin t := by simp [f, Pi.add_apply]
  exact hft.symm ▸ le_trans (le_of_eq h0.symm) hle

lemma one_sub_cos_pow_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
  let f : ℝ → ℝ := ((fun y : ℝ => (1 : ℝ) - y ^ 2 / 2) + fun y => y ^ 4 / 24) - Real.cos
  have hd : ∀ x, HasDerivAt f (-x + x ^ 3 / 6 + Real.sin x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) - y ^ 2 / 2) (0 - x) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_sq_div_two x)
    exact ((h1.add (hasDerivAt_fourth_div_24 x)).sub (hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((((continuous_const.sub ((continuous_id.pow 2).div_const 2)).add
        ((continuous_id.pow 4).div_const 24)).sub continuous_cos).continuousOn)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        have hx0 : 0 < x := by simpa using hx
        exact sin_sub_sq_nonneg hx0.le)
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  have h0 : f 0 = 0 := by simp [f, Pi.add_apply, Pi.sub_apply]
  have hft : f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by simp [f, Pi.add_apply, Pi.sub_apply]
  exact hft.symm ▸ le_trans (le_of_eq h0.symm) hle

lemma sin_taylor5_ge {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let f : ℝ → ℝ := ((fun y : ℝ => y - y ^ 3 / 6) + fun y => y ^ 5 / 120) - Real.sin
  have hd : ∀ x, HasDerivAt f (1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x :=
      (hasDerivAt_id x).sub (hasDerivAt_cube_div_six x)
    exact ((h1.add (hasDerivAt_fifth_div_120 x)).sub (hasDerivAt_sin x)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((((continuous_id.sub ((continuous_id.pow 3).div_const 6)).add
        ((continuous_id.pow 5).div_const 120)).sub continuous_sin).continuousOn)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        have hx0 : 0 < x := by simpa using hx
        exact one_sub_cos_pow_nonneg hx0.le)
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  have h0 : f 0 = 0 := by simp [f, Pi.add_apply, Pi.sub_apply]
  have hf : 0 ≤ f t := le_trans (le_of_eq h0.symm) hle
  have hft : f t = t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := by simp [f, Pi.add_apply, Pi.sub_apply]
  have hgoal : 0 ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := by rwa [← hft]
  linarith

lemma sin_le_poly {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    Real.sin φ ≤ φ - φ ^ 3 / 8 + φ ^ 5 / 384 := by
  have hT : Real.sin φ ≤ φ - φ ^ 3 / 6 + φ ^ 5 / 120 := sin_taylor5_ge h0
  have hdiff : φ - φ ^ 3 / 8 + φ ^ 5 / 384 - (φ - φ ^ 3 / 6 + φ ^ 5 / 120) =
      φ ^ 3 * (80 - 11 * φ ^ 2) / 1920 := by ring
  have hnum : 0 ≤ φ ^ 3 * (80 - 11 * φ ^ 2) := by
    have hφ2 : φ ^ 2 ≤ 1 := by nlinarith
    have h80 : 0 ≤ 80 - 11 * φ ^ 2 := by nlinarith
    have hφ3 : 0 ≤ φ ^ 3 := pow_nonneg h0 3
    nlinarith
  have hden : 0 ≤ φ ^ 3 * (80 - 11 * φ ^ 2) / 1920 := div_nonneg hnum (by norm_num)
  linarith

lemma exp_taylor5_le {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 ≤ Real.exp y := by
  have hsum : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 =
      ∑ i ∈ range 6, y ^ i / i.factorial := by
    simp [sum_range_succ, Nat.factorial]
  rw [hsum]
  exact Real.sum_le_exp_of_nonneg hy 6

lemma sin_ge_poly {φ : ℝ} (h0 : 0 ≤ φ) (_h1 : φ ≤ 1) : φ - φ ^ 3 / 6 ≤ Real.sin φ :=
  Real.sin_ge_sub_cube h0

lemma cos_ge_poly {φ : ℝ} (_h0 : 0 ≤ φ) : 1 - φ ^ 2 / 2 ≤ Real.cos φ :=
  Real.one_sub_sq_div_two_le_cos

noncomputable section

def q0 : ℝ → ℝ := fun t => t
def q1 : ℝ → ℝ := fun t => (-4704844 / 14348907) * t ^ 3
def q2 : ℝ → ℝ := fun t => (1422448 / 7971615) * t ^ 5
def q3 : ℝ → ℝ := fun t => (-1072448 / 11160261) * t ^ 7
def q4 : ℝ → ℝ := fun t => (1817344 / 43046721) * t ^ 9
def q5 : ℝ → ℝ := fun t => (-232448 / 17537553) * t ^ 11
def q6 : ℝ → ℝ := fun t => (4096 / 1594323) * t ^ 13
def q7 : ℝ → ℝ := fun t => (-16384 / 71744535) * t ^ 15
def evalQ : ℝ → ℝ := q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7

def d0 : ℝ → ℝ := fun _ => (1 : ℝ)
def d1 : ℝ → ℝ := fun t => (-4704844 / 14348907) * ((3 : ℝ) * t ^ (3 - 1))
def d2 : ℝ → ℝ := fun t => (1422448 / 7971615) * ((5 : ℝ) * t ^ (5 - 1))
def d3 : ℝ → ℝ := fun t => (-1072448 / 11160261) * ((7 : ℝ) * t ^ (7 - 1))
def d4 : ℝ → ℝ := fun t => (1817344 / 43046721) * ((9 : ℝ) * t ^ (9 - 1))
def d5 : ℝ → ℝ := fun t => (-232448 / 17537553) * ((11 : ℝ) * t ^ (11 - 1))
def d6 : ℝ → ℝ := fun t => (4096 / 1594323) * ((13 : ℝ) * t ^ (13 - 1))
def d7 : ℝ → ℝ := fun t => (-16384 / 71744535) * ((15 : ℝ) * t ^ (15 - 1))
def evalP : ℝ → ℝ := d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7

def r0 : ℝ → ℝ := fun t => t ^ 2
def r1 : ℝ → ℝ := fun t => (-2352422 / 14348907) * t ^ 4
def r2 : ℝ → ℝ := fun t => (1422448 / 23914845) * t ^ 6
def r3 : ℝ → ℝ := fun t => (-268112 / 11160261) * t ^ 8
def r4 : ℝ → ℝ := fun t => (1817344 / 215233605) * t ^ 10
def r5 : ℝ → ℝ := fun t => (-116224 / 52612659) * t ^ 12
def r6 : ℝ → ℝ := fun t => (4096 / 11160261) * t ^ 14
def r7 : ℝ → ℝ := fun t => (-2048 / 71744535) * t ^ 16
def evalR : ℝ → ℝ := r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7

def e0 : ℝ → ℝ := fun t => (2 : ℝ) * t ^ (2 - 1)
def e1 : ℝ → ℝ := fun t => (-2352422 / 14348907) * ((4 : ℝ) * t ^ (4 - 1))
def e2 : ℝ → ℝ := fun t => (1422448 / 23914845) * ((6 : ℝ) * t ^ (6 - 1))
def e3 : ℝ → ℝ := fun t => (-268112 / 11160261) * ((8 : ℝ) * t ^ (8 - 1))
def e4 : ℝ → ℝ := fun t => (1817344 / 215233605) * ((10 : ℝ) * t ^ (10 - 1))
def e5 : ℝ → ℝ := fun t => (-116224 / 52612659) * ((12 : ℝ) * t ^ (12 - 1))
def e6 : ℝ → ℝ := fun t => (4096 / 11160261) * ((14 : ℝ) * t ^ (14 - 1))
def e7 : ℝ → ℝ := fun t => (-2048 / 71744535) * ((16 : ℝ) * t ^ (16 - 1))
def evalR' : ℝ → ℝ := e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7

lemma hasDerivAt_evalQ (x : ℝ) : HasDerivAt evalQ (evalP x) x := by
  unfold evalQ evalP q0 q1 q2 q3 q4 q5 q6 q7 d0 d1 d2 d3 d4 d5 d6 d7
  have h0 := hasDerivAt_id x
  have h1 := (hasDerivAt_pow 3 x).const_mul (-4704844 / 14348907 : ℝ)
  have h2 := (hasDerivAt_pow 5 x).const_mul (1422448 / 7971615 : ℝ)
  have h3 := (hasDerivAt_pow 7 x).const_mul (-1072448 / 11160261 : ℝ)
  have h4 := (hasDerivAt_pow 9 x).const_mul (1817344 / 43046721 : ℝ)
  have h5 := (hasDerivAt_pow 11 x).const_mul (-232448 / 17537553 : ℝ)
  have h6 := (hasDerivAt_pow 13 x).const_mul (4096 / 1594323 : ℝ)
  have h7 := (hasDerivAt_pow 15 x).const_mul (-16384 / 71744535 : ℝ)
  exact (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7)

lemma hasDerivAt_evalR_raw (x : ℝ) : HasDerivAt evalR (evalR' x) x := by
  unfold evalR evalR' r0 r1 r2 r3 r4 r5 r6 r7 e0 e1 e2 e3 e4 e5 e6 e7
  have h0 := hasDerivAt_pow 2 x
  have h1 := (hasDerivAt_pow 4 x).const_mul (-2352422 / 14348907 : ℝ)
  have h2 := (hasDerivAt_pow 6 x).const_mul (1422448 / 23914845 : ℝ)
  have h3 := (hasDerivAt_pow 8 x).const_mul (-268112 / 11160261 : ℝ)
  have h4 := (hasDerivAt_pow 10 x).const_mul (1817344 / 215233605 : ℝ)
  have h5 := (hasDerivAt_pow 12 x).const_mul (-116224 / 52612659 : ℝ)
  have h6 := (hasDerivAt_pow 14 x).const_mul (4096 / 11160261 : ℝ)
  have h7 := (hasDerivAt_pow 16 x).const_mul (-2048 / 71744535 : ℝ)
  exact (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7)

lemma continuous_evalQ : Continuous evalQ := by
  unfold evalQ q0 q1 q2 q3 q4 q5 q6 q7
  exact (((((((continuous_id.add (continuous_const.mul (continuous_id.pow 3))).add
    (continuous_const.mul (continuous_id.pow 5))).add
    (continuous_const.mul (continuous_id.pow 7))).add
    (continuous_const.mul (continuous_id.pow 9))).add
    (continuous_const.mul (continuous_id.pow 11))).add
    (continuous_const.mul (continuous_id.pow 13))).add
    (continuous_const.mul (continuous_id.pow 15)))

lemma continuous_evalR : Continuous evalR := by
  unfold evalR r0 r1 r2 r3 r4 r5 r6 r7
  exact (((((((continuous_id.pow 2).add (continuous_const.mul (continuous_id.pow 4))).add
    (continuous_const.mul (continuous_id.pow 6))).add (continuous_const.mul (continuous_id.pow 8))).add
    (continuous_const.mul (continuous_id.pow 10))).add (continuous_const.mul (continuous_id.pow 12))).add
    (continuous_const.mul (continuous_id.pow 14))).add (continuous_const.mul (continuous_id.pow 16))

lemma evalP_gap (t : ℝ) :
    (1 + t ^ 2) * evalP t - 1 = ((5 - 4 * t ^ 2) / 9) ^ 7 * t ^ 2 := by
  unfold evalP d0 d1 d2 d3 d4 d5 d6 d7
  simp only [Pi.add_apply]
  field_simp
  ring

lemma evalP_sub_inv_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (16 / 15 : ℝ)) :
    0 ≤ evalP t - 1 / (1 + t ^ 2) := by
  have hgap := evalP_gap t
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsq : t ^ 2 ≤ (16 / 15 : ℝ) ^ 2 := by nlinarith
  have hz : 0 ≤ (5 - 4 * t ^ 2) / 9 := by
    have : (0 : ℝ) ≤ 5 - 4 * t ^ 2 := by nlinarith
    exact div_nonneg this (by norm_num)
  have hnum : 0 ≤ ((5 - 4 * t ^ 2) / 9) ^ 7 * t ^ 2 := by positivity
  have : 1 / (1 + t ^ 2) ≤ evalP t := by
    rw [div_le_iff₀ hden]
    linarith
  linarith

lemma arctan_le_evalQ {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (16 / 15 : ℝ)) :
    Real.arctan x ≤ evalQ x := by
  let f : ℝ → ℝ := evalQ - Real.arctan
  have hd : ∀ y, HasDerivAt f (evalP y - 1 / (1 + y ^ 2)) y := by
    intro y
    exact (hasDerivAt_evalQ y).sub (hasDerivAt_arctan y)
  have hmono : MonotoneOn f (Set.Icc 0 (16 / 15)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (16 / 15))
      ((continuous_evalQ.sub continuous_arctan).continuousOn)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        obtain ⟨hy0, hy1⟩ := hy
        exact evalP_sub_inv_nonneg hy0.le hy1.le)
  have hle : f 0 ≤ f x := hmono (by norm_num) ⟨hx0, hx1⟩ hx0
  have h0 : f 0 = 0 := by
    simp [f, evalQ, q0, q1, q2, q3, q4, q5, q6, q7, Pi.add_apply, Pi.sub_apply, arctan_zero]
  have hfx : f x = evalQ x - Real.arctan x := by simp [f, Pi.sub_apply]
  have : 0 ≤ f x := le_trans (le_of_eq h0.symm) hle
  linarith

def oneSq : ℝ → ℝ := (fun _ : ℝ => (1 : ℝ)) + fun y => y ^ 2
def prodAtan : ℝ → ℝ := (fun y : ℝ => 2 * y) * Real.arctan
def logOneSq : ℝ → ℝ := fun y => Real.log (oneSq y)
def targetFun : ℝ → ℝ := prodAtan - logOneSq

lemma hasDerivAt_target (x : ℝ) : HasDerivAt targetFun (2 * Real.arctan x) x := by
  unfold targetFun prodAtan logOneSq
  have hp := (hasDerivAt_const_mul (2 : ℝ)).mul (hasDerivAt_arctan x)
  have hone0 := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
  have hone : HasDerivAt oneSq ((2 : ℝ) * x) x := hone0.congr_deriv (by simp [pow_one])
  have hne : oneSq x ≠ 0 := by
    have : (0 : ℝ) < 1 + x ^ 2 := by positivity
    simpa [oneSq, Pi.add_apply] using this.ne'
  have hdiv : (2 * x) / oneSq x = 2 * x / (1 + x ^ 2) := by
    simp [oneSq, Pi.add_apply]
  have hlog := (hone.log hne).congr_deriv hdiv
  exact (hp.sub hlog).congr_deriv (by ring)

lemma evalR'_eq (x : ℝ) : evalR' x = 2 * evalQ x := by
  unfold evalR' evalQ e0 e1 e2 e3 e4 e5 e6 e7 q0 q1 q2 q3 q4 q5 q6 q7
  simp only [Pi.add_apply]
  ring

lemma hasDerivAt_evalR (x : ℝ) : HasDerivAt evalR (2 * evalQ x) x :=
  (hasDerivAt_evalR_raw x).congr_deriv (evalR'_eq x)

lemma continuous_target : Continuous targetFun := by
  have hone : Continuous oneSq := continuous_const.add (continuous_id.pow 2)
  have hlog : Continuous logOneSq := by
    unfold logOneSq
    exact hone.log fun y => by
      have : (0 : ℝ) < oneSq y := by
        simp [oneSq, Pi.add_apply]
        nlinarith [sq_nonneg y]
      exact this.ne'
  have hprod : Continuous prodAtan := (continuous_const.mul continuous_id).mul continuous_arctan
  exact hprod.sub hlog

lemma two_mul_arctan_sub_log_le_evalR {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (16 / 15 : ℝ)) :
    2 * x * Real.arctan x - Real.log (1 + x ^ 2) ≤ evalR x := by
  let f : ℝ → ℝ := evalR - targetFun
  have hd : ∀ y, HasDerivAt f (2 * evalQ y - 2 * Real.arctan y) y := by
    intro y
    exact (hasDerivAt_evalR y).sub (hasDerivAt_target y)
  have hmono : MonotoneOn f (Set.Icc 0 (16 / 15)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (16 / 15))
      ((continuous_evalR.sub continuous_target).continuousOn)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        obtain ⟨hy0, hy1⟩ := hy
        have hqa : Real.arctan y ≤ evalQ y := arctan_le_evalQ hy0.le hy1.le
        linarith)
  have hle : f 0 ≤ f x := hmono (by norm_num) ⟨hx0, hx1⟩ hx0
  have h0 : f 0 = 0 := by
    simp [f, evalR, targetFun, prodAtan, logOneSq, oneSq, r0, r1, r2, r3, r4, r5, r6, r7,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, arctan_zero, Real.log_one]
  have htarget : targetFun x = 2 * x * Real.arctan x - Real.log (1 + x ^ 2) := by
    simp [targetFun, prodAtan, logOneSq, oneSq, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  have hfx : f x = evalR x - targetFun x := by simp [f, Pi.sub_apply]
  have : 0 ≤ f x := le_trans (le_of_eq h0.symm) hle
  linarith

end

lemma energy_le
    {n k : ℕ} {A m al be p95 Ehi : ℝ}
    (hk : 0 < k) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hφhi1 : (3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) ≤ 1)
    (hslo : 0 < (3141592653589793 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) -
      ((3141592653589793 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 3 / 6)
    (hshi : 0 < (3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) -
      ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 3 / 8 +
      ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 5 / 384)
    (hclo : 0 < 1 - ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 2 / 2)
    (hal : 1 / ((k : ℝ) * ((3141592653589793 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) -
      ((3141592653589793 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 3 / 6)) -
      2 / (3141592653589794 / 10 ^ 15 : ℝ) ≤ al)
    (hbe : 2 / (3141592653589793 / 10 ^ 15 : ℝ) -
      (1 - ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 2 / 2) /
      ((k : ℝ) * ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) -
        ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 3 / 8 +
        ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 5 / 384)) ≤ be)
    (hp95 : (95 / 117 : ℝ) ^ n ≤ p95) (hp95n : 0 ≤ p95) (hben : 0 ≤ be) (haln : 0 ≤ al)
    (hden : 0 < 2 * (n : ℝ) - 1)
    (hE : 2 * (3141592653589794 / 10 ^ 15 : ℝ) * m *
      (al + 4 / (2 * (n : ℝ) - 1) * be * p95) ≤ Ehi)
    (hAE : 4 / 5 + A * Ehi ≤ 913 / 500 * A) :
    4 / 5 + A * (2 * Real.pi * m * (1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) - 2 / Real.pi +
      4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan (Real.pi / (2 * (k : ℝ))))) / (2 * (n : ℝ) - 1) *
        (95 / 117 : ℝ) ^ n)) ≤ 913 / 500 * A := by
  set PI_LO : ℝ := 3141592653589793 / 10 ^ 15
  set PI_HI : ℝ := 3141592653589794 / 10 ^ 15
  have hPI_LO : PI_LO < Real.pi := by simpa [PI_LO] using pi_gt
  have hPI_HI : Real.pi < PI_HI := by simpa [PI_HI] using pi_lt
  set φ : ℝ := Real.pi / (2 * (k : ℝ))
  set φlo : ℝ := PI_LO / (2 * (k : ℝ))
  set φhi : ℝ := PI_HI / (2 * (k : ℝ))
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2k : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hφlo_le : φlo ≤ φ := by
    dsimp [φlo, φ]
    exact div_le_div_of_nonneg_right hPI_LO.le h2k.le
  have hφ_le : φ ≤ φhi := by
    dsimp [φ, φhi]
    exact div_le_div_of_nonneg_right hPI_HI.le h2k.le
  have hφlo0 : 0 ≤ φlo := by dsimp [φlo]; positivity
  have hφhi0 : 0 ≤ φhi := by dsimp [φhi]; positivity
  have hφ0 : 0 ≤ φ := le_trans hφlo0 hφlo_le
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by
    have h3 : (3 : ℝ) < PI_LO := by
      dsimp [PI_LO]
      norm_num
    have : (3 : ℝ) < Real.pi := lt_trans h3 hPI_LO
    linarith
  have hφ_pi2 : φ ≤ Real.pi / 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    dsimp [φ]
    have hden : (0 : ℝ) < 2 := by norm_num
    have hnum : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have hcmp : (2 : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
    exact div_le_div_of_nonneg_left hnum hden hcmp
  have hφhi_pi2 : φhi ≤ Real.pi / 2 := by
    have : φhi ≤ 1 := by simpa [φhi, PI_HI] using hφhi1
    linarith
  let slo : ℝ := φlo - φlo ^ 3 / 6
  let shi : ℝ := φhi - φhi ^ 3 / 8 + φhi ^ 5 / 384
  let clo : ℝ := 1 - φhi ^ 2 / 2
  have hslo_def : slo = PI_LO / (2 * (k : ℝ)) - (PI_LO / (2 * (k : ℝ))) ^ 3 / 6 := by
    simp [slo, φlo, PI_LO]
  have hshi_def : shi = PI_HI / (2 * (k : ℝ)) - (PI_HI / (2 * (k : ℝ))) ^ 3 / 8 +
      (PI_HI / (2 * (k : ℝ))) ^ 5 / 384 := by simp [shi, φhi, PI_HI]
  have hclo_def : clo = 1 - (PI_HI / (2 * (k : ℝ))) ^ 2 / 2 := by simp [clo, φhi, PI_HI]
  have hslo_pos : 0 < slo := by simpa [hslo_def, PI_LO] using hslo
  have hshi_pos : 0 < shi := by simpa [hshi_def, PI_HI] using hshi
  have hclo_pos : 0 < clo := by simpa [hclo_def, PI_HI] using hclo
  have hslo_le_sin : slo ≤ Real.sin φ := by
    have h1 : slo ≤ Real.sin φlo := by
      simpa [slo] using Real.sin_ge_sub_cube hφlo0
    have h2 : Real.sin φlo ≤ Real.sin φ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ_pi2 hφlo_le
    exact le_trans h1 h2
  have hsin_le_shi : Real.sin φ ≤ shi := by
    have h1 : Real.sin φ ≤ Real.sin φhi :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφhi_pi2 hφ_le
    have h2 : Real.sin φhi ≤ shi := by
      have : φhi ≤ 1 := by simpa [φhi, PI_HI] using hφhi1
      simpa [shi] using sin_le_poly hφhi0 this
    exact le_trans h1 h2
  have hcos_ge : clo ≤ Real.cos φ := by
    have h1 : clo ≤ Real.cos φhi := by simpa [clo] using Real.one_sub_sq_div_two_le_cos (x := φhi)
    have h2 : Real.cos φhi ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [hφhi_pi2, Real.pi_pos]) hφ_le
    exact le_trans h1 h2
  have hsin_pos : 0 < Real.sin φ := lt_of_lt_of_le hslo_pos hslo_le_sin
  have hcos_pos : 0 < Real.cos φ := lt_of_lt_of_le hclo_pos hcos_ge
  have htan : Real.tan φ = Real.sin φ / Real.cos φ := Real.tan_eq_sin_div_cos φ
  have h_inv_sin : 1 / Real.sin φ ≤ 1 / slo :=
    one_div_le_one_div_of_le hslo_pos hslo_le_sin
  have h_ksin : 1 / ((k : ℝ) * Real.sin φ) ≤ 1 / ((k : ℝ) * slo) := by
    have hmul : (k : ℝ) * slo ≤ (k : ℝ) * Real.sin φ := mul_le_mul_of_nonneg_left hslo_le_sin hkR.le
    have hpos : 0 < (k : ℝ) * slo := mul_pos hkR hslo_pos
    exact one_div_le_one_div_of_le hpos hmul
  have h_two_pi : -(2 / Real.pi) ≤ -(2 / PI_HI) := by
    have hinv : 1 / PI_HI ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hPI_HI.le
    have : 2 / PI_HI ≤ 2 / Real.pi := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
    exact neg_le_neg this
  have h_alpha : 1 / ((k : ℝ) * Real.sin φ) - 2 / Real.pi ≤ al := by
    have hsum : 1 / ((k : ℝ) * Real.sin φ) + -(2 / Real.pi) ≤
        1 / ((k : ℝ) * slo) + -(2 / PI_HI) := add_le_add h_ksin h_two_pi
    have hrewrite : 1 / ((k : ℝ) * slo) - 2 / PI_HI ≤ al := by
      simpa [slo, φlo, PI_LO, PI_HI] using hal
    simpa [sub_eq_add_neg] using hsum.trans hrewrite
  have h_cos_sin : Real.cos φ / Real.sin φ ≥ clo / shi := by
    have h1 : clo / Real.sin φ ≤ Real.cos φ / Real.sin φ := by
      exact div_le_div_of_nonneg_right hcos_ge hsin_pos.le
    have h2 : clo / shi ≤ clo / Real.sin φ := by
      have hsin_le : Real.sin φ ≤ shi := hsin_le_shi
      exact div_le_div_of_nonneg_left hclo_pos.le hsin_pos hsin_le
    linarith
  have h_beta : 2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ) ≤ be := by
    have hform : 1 / ((k : ℝ) * Real.tan φ) = Real.cos φ / ((k : ℝ) * Real.sin φ) := by
      rw [htan, div_eq_mul_inv, mul_inv, inv_div]
      ring
    rw [hform]
    have hcosk : clo / ((k : ℝ) * shi) ≤ Real.cos φ / ((k : ℝ) * Real.sin φ) := by
      have hfrac : clo / shi ≤ Real.cos φ / Real.sin φ := h_cos_sin
      have h1 : clo * Real.sin φ ≤ Real.cos φ * shi := (div_le_div_iff₀ hshi_pos hsin_pos).1 hfrac
      have h2 : clo * ((k : ℝ) * Real.sin φ) ≤ Real.cos φ * ((k : ℝ) * shi) := by
        calc clo * ((k : ℝ) * Real.sin φ) = (k : ℝ) * (clo * Real.sin φ) := by ring
          _ ≤ (k : ℝ) * (Real.cos φ * shi) := mul_le_mul_of_nonneg_left h1 hkR.le
          _ = Real.cos φ * ((k : ℝ) * shi) := by ring
      exact (div_le_div_iff₀ (mul_pos hkR hshi_pos) (mul_pos hkR hsin_pos)).2 h2
    have h2pi : 2 / Real.pi ≤ 2 / PI_LO := by
      have hPI0 : (0 : ℝ) < PI_LO := by
        dsimp [PI_LO]
        norm_num
      have hinv : 1 / Real.pi ≤ 1 / PI_LO := one_div_le_one_div_of_le hPI0 hPI_LO.le
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
    have hright : 2 / PI_LO - clo / ((k : ℝ) * shi) ≤ be := by
      simpa [clo, shi, φhi, PI_LO, PI_HI] using hbe
    have hsub : 2 / Real.pi - Real.cos φ / ((k : ℝ) * Real.sin φ) ≤
        2 / PI_LO - clo / ((k : ℝ) * shi) := by
      simpa [sub_eq_add_neg] using add_le_add h2pi (neg_le_neg hcosk)
    exact hsub.trans hright
  have h_inner : 1 / ((k : ℝ) * Real.sin φ) - 2 / Real.pi +
      4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n ≤
      al + 4 / (2 * (n : ℝ) - 1) * be * p95 := by
    have hcoeff : 0 ≤ 4 / (2 * (n : ℝ) - 1) := div_nonneg (by norm_num) hden.le
    have hpow_nn : 0 ≤ (95 / 117 : ℝ) ^ n := by positivity
    have h1 : (2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) * (95 / 117 : ℝ) ^ n ≤ be * (95 / 117 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right h_beta hpow_nn
    have h2 : be * (95 / 117 : ℝ) ^ n ≤ be * p95 := mul_le_mul_of_nonneg_left hp95 hben
    have h3 : (2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) * (95 / 117 : ℝ) ^ n ≤ be * p95 := h1.trans h2
    have h4 : 4 / (2 * (n : ℝ) - 1) * ((2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) *
        (95 / 117 : ℝ) ^ n) ≤ 4 / (2 * (n : ℝ) - 1) * (be * p95) :=
      mul_le_mul_of_nonneg_left h3 hcoeff
    have hassoc : 4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) / (2 * (n : ℝ) - 1) *
        (95 / 117 : ℝ) ^ n = 4 / (2 * (n : ℝ) - 1) *
        ((2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) * (95 / 117 : ℝ) ^ n) := by ring
    have htail : 4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) / (2 * (n : ℝ) - 1) *
        (95 / 117 : ℝ) ^ n ≤ 4 / (2 * (n : ℝ) - 1) * be * p95 := by
      rw [hassoc]
      simpa [mul_assoc] using h4
    exact add_le_add h_alpha htail
  have hEin : 0 ≤ al + 4 / (2 * (n : ℝ) - 1) * be * p95 := by
    have hnn : 0 ≤ 4 / (2 * (n : ℝ) - 1) * be * p95 :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hden.le) hben) hp95n
    exact add_nonneg haln hnn
  have hscale : 2 * Real.pi * m * (1 / ((k : ℝ) * Real.sin φ) - 2 / Real.pi +
      4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) ≤ Ehi := by
    have hinner_le := h_inner
    have hpos_coeff : 0 ≤ 2 * Real.pi * m := by positivity
    have hstep1 : 2 * Real.pi * m * (1 / ((k : ℝ) * Real.sin φ) - 2 / Real.pi +
        4 * (2 / Real.pi - 1 / ((k : ℝ) * Real.tan φ)) / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) ≤
        2 * Real.pi * m * (al + 4 / (2 * (n : ℝ) - 1) * be * p95) :=
      mul_le_mul_of_nonneg_left hinner_le hpos_coeff
    set Ein : ℝ := al + 4 / (2 * (n : ℝ) - 1) * be * p95
    have hstep2 : 2 * Real.pi * m * Ein ≤ 2 * PI_HI * m * Ein := by
      have hfac : 0 ≤ (2 : ℝ) * m * Ein :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm) hEin
      have hmul : Real.pi * (2 * m * Ein) ≤ PI_HI * (2 * m * Ein) :=
        mul_le_mul_of_nonneg_right hPI_HI.le hfac
      simpa [Ein, mul_left_comm, mul_assoc, mul_comm] using hmul
    have hstep3 : 2 * PI_HI * m * Ein ≤ Ehi := by
      simpa [PI_HI, Ein] using hE
    exact hstep1.trans (hstep2.trans hstep3)
  exact (add_le_add (le_refl (4 / 5)) (mul_le_mul_of_nonneg_left hscale hA)).trans hAE


lemma chi_le
    {m S H γ x chi Srat target : ℝ}
    (hxpos : 0 < x) (hH : 0 < H) (hm : 0 ≤ m) (hγ : 0 < 1 - γ)
    (hnum_nn : 0 ≤ 2 * S + 4 / 5) (hRx : 0 ≤ evalR x)
    (hR : 2 * x * Real.arctan x - Real.log (1 + x ^ 2) ≤ evalR x)
    (hchi : evalR x / ((3141592653589793 / 10 ^ 15 : ℝ) * x) ≤ chi)
    (hS : (2 * S + 4 / 5) / ((3141592653589793 / 10 ^ 15 : ℝ) * H) ≤ Srat)
    (hfin : (m * chi + Srat) / (1 - γ) < target) :
    (m * ((2 * x * Real.arctan x - Real.log (1 + x ^ 2)) / (Real.pi * x)) +
        (2 * S + 4 / 5) / (Real.pi * H)) / (1 - γ) < target := by
  set PI_LO : ℝ := 3141592653589793 / 10 ^ 15
  have hPI : PI_LO < Real.pi := by simpa [PI_LO] using pi_gt
  have hPI0 : (0 : ℝ) < PI_LO := by
    dsimp [PI_LO]
    norm_num
  have hnum : 2 * x * Real.arctan x - Real.log (1 + x ^ 2) ≤ evalR x := hR
  have hdiv1 : (2 * x * Real.arctan x - Real.log (1 + x ^ 2)) / (Real.pi * x) ≤
      evalR x / (Real.pi * x) :=
    div_le_div_of_nonneg_right hnum (mul_pos Real.pi_pos hxpos).le
  have hpos_ex : 0 ≤ evalR x / x := div_nonneg hRx hxpos.le
  have hdiv2 : evalR x / (Real.pi * x) ≤ evalR x / (PI_LO * x) := by
    have hleft : (evalR x / x) / Real.pi ≤ (evalR x / x) / PI_LO :=
      div_le_div_of_nonneg_left hpos_ex hPI0 hPI.le
    simpa [div_div, mul_comm, mul_left_comm, mul_assoc] using hleft
  have hchi' : evalR x / (PI_LO * x) ≤ chi := by simpa [PI_LO] using hchi
  have hpart1 : (2 * x * Real.arctan x - Real.log (1 + x ^ 2)) / (Real.pi * x) ≤ chi :=
    hdiv1.trans (hdiv2.trans hchi')
  have hS1 : (2 * S + 4 / 5) / (Real.pi * H) ≤ (2 * S + 4 / 5) / (PI_LO * H) := by
    have hpos : 0 ≤ (2 * S + 4 / 5) / H := div_nonneg hnum_nn hH.le
    have hleft : ((2 * S + 4 / 5) / H) / Real.pi ≤ ((2 * S + 4 / 5) / H) / PI_LO :=
      div_le_div_of_nonneg_left hpos hPI0 hPI.le
    simpa [div_div, mul_comm, mul_left_comm, mul_assoc] using hleft
  have hS' : (2 * S + 4 / 5) / (PI_LO * H) ≤ Srat := by simpa [PI_LO] using hS
  have hpart2 : (2 * S + 4 / 5) / (Real.pi * H) ≤ Srat := hS1.trans hS'
  have hsum : m * ((2 * x * Real.arctan x - Real.log (1 + x ^ 2)) / (Real.pi * x)) +
      (2 * S + 4 / 5) / (Real.pi * H) ≤ m * chi + Srat :=
    add_le_add (mul_le_mul_of_nonneg_left hpart1 hm) hpart2
  have hdiv : (m * ((2 * x * Real.arctan x - Real.log (1 + x ^ 2)) / (Real.pi * x)) +
      (2 * S + 4 / 5) / (Real.pi * H)) / (1 - γ) ≤ (m * chi + Srat) / (1 - γ) :=
    div_le_div_of_nonneg_right hsum hγ.le
  exact lt_of_le_of_lt hdiv hfin


lemma fact_ratio (n k j : ℕ) (hjk : j ≤ k) (hkn : k ≤ n) :
    (n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) =
      (n.choose j : ℝ) * ((n - j).descFactorial (k - j) : ℝ) := by
  have hjn : j ≤ n := le_trans hjk hkn
  have hkj : k - j ≤ n - j := Nat.sub_le_sub_right hkn j
  have hsub : n - j - (k - j) = n - k := by omega
  have h1 : ((n - k).factorial : ℝ) * ((n - j).descFactorial (k - j) : ℝ) =
      ((n - j).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hkj
    rw [hsub] at h
    exact_mod_cast h
  have h2 : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have h3 : (n.factorial : ℝ) =
      (n.choose j : ℝ) * ((n - j).descFactorial (k - j) : ℝ) *
        (((n - k).factorial * j.factorial : ℕ) : ℝ) := by
    calc
      (n.factorial : ℝ) = (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by
        rw [← h2]
      _ = (n.choose j : ℝ) * (j.factorial : ℝ) *
          (((n - k).factorial : ℝ) * ((n - j).descFactorial (k - j) : ℝ)) := by
        rw [← h1]
      _ = (n.choose j : ℝ) * ((n - j).descFactorial (k - j) : ℝ) *
          ((j.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        ring
      _ = (n.choose j : ℝ) * ((n - j).descFactorial (k - j) : ℝ) *
          (((n - k).factorial * j.factorial : ℕ) : ℝ) := by
        simp [Nat.cast_mul, mul_comm]
  have hd : (((n - k).factorial * j.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [div_eq_iff hd]
  simpa [mul_assoc] using h3

lemma descFact_ratio (j r : ℕ) (hr : r ≤ j) :
    (j.factorial : ℝ) / ((j - r).factorial : ℝ) = (j.descFactorial r : ℝ) := by
  have h : ((j - r).factorial : ℝ) * (j.descFactorial r : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hr
  have hd : ((j - r).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (j - r)
  rw [div_eq_iff hd]
  linarith

-- Computable gcd-free rationals Q and scientific intervals Sci

structure Q where
  n : ℤ
  d : ℕ
deriving DecidableEq

noncomputable def Q.toReal (a : Q) : ℝ := (a.n : ℝ) / (a.d : ℝ)

def qOfNat (k : ℕ) : Q := ⟨(k : ℤ), 1⟩
def qAdd (a b : Q) : Q := ⟨a.n * (b.d : ℤ) + b.n * (a.d : ℤ), a.d * b.d⟩
def qSub (a b : Q) : Q := ⟨a.n * (b.d : ℤ) - b.n * (a.d : ℤ), a.d * b.d⟩
def qMul (a b : Q) : Q := ⟨a.n * b.n, a.d * b.d⟩
def qDivPos (a b : Q) : Q := ⟨a.n * (b.d : ℤ), a.d * b.n.toNat⟩
def qAbs (a : Q) : Q := ⟨(Int.natAbs a.n : ℤ), a.d⟩
def qLe (a b : Q) : Bool := decide (a.n * (b.d : ℤ) ≤ b.n * (a.d : ℤ))
def qLt (a b : Q) : Bool := decide (a.n * (b.d : ℤ) < b.n * (a.d : ℤ))
def qEq (a b : Q) : Bool := decide (a.n * (b.d : ℤ) = b.n * (a.d : ℤ))
def qPow (a : Q) : ℕ → Q
  | 0 => ⟨1, 1⟩
  | e + 1 => qMul (qPow a e) a

def upDecQ (a : Q) (k : ℕ) : Q :=
  let s : ℕ := 10 ^ k
  ⟨(a.n * (s : ℤ) + (a.d : ℤ) - 1) / (a.d : ℤ), s⟩

def dnDecQ (a : Q) (k : ℕ) : Q :=
  let s : ℕ := 10 ^ k
  ⟨(a.n * (s : ℤ)) / (a.d : ℤ), s⟩

lemma qOfNat_d (k : ℕ) : 0 < (qOfNat k).d := Nat.zero_lt_one
lemma qOfNat_n {k : ℕ} (hk : 0 < k) : 0 < (qOfNat k).n := Int.natCast_pos.mpr hk
lemma qOfNat_toReal (k : ℕ) : (qOfNat k).toReal = (k : ℝ) := by
  simp [Q.toReal, qOfNat]

lemma qAdd_d {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) : 0 < (qAdd a b).d := Nat.mul_pos ha hb
lemma qSub_d {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) : 0 < (qSub a b).d := Nat.mul_pos ha hb
lemma qMul_d {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) : 0 < (qMul a b).d := Nat.mul_pos ha hb
lemma qDivPos_d {a b : Q} (ha : 0 < a.d) (hbn : 0 < b.n) : 0 < (qDivPos a b).d := by
  exact Nat.mul_pos ha (by omega)
lemma qAbs_d {a : Q} (ha : 0 < a.d) : 0 < (qAbs a).d := ha
lemma qPow_d {a : Q} (ha : 0 < a.d) (e : ℕ) : 0 < (qPow a e).d := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ e ih => exact qMul_d ih ha
lemma upDecQ_d (a : Q) (k : ℕ) : 0 < (upDecQ a k).d := pow_pos (by decide : 0 < 10) k
lemma dnDecQ_d (a : Q) (k : ℕ) : 0 < (dnDecQ a k).d := pow_pos (by decide : 0 < 10) k

lemma qAdd_toReal {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) :
    (qAdd a b).toReal = a.toReal + b.toReal := by
  have haR : (a.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have hbR : (b.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  simp [Q.toReal, qAdd]
  field_simp [haR, hbR]

lemma qSub_toReal {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) :
    (qSub a b).toReal = a.toReal - b.toReal := by
  have haR : (a.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have hbR : (b.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  simp [Q.toReal, qSub]
  field_simp [haR, hbR]

lemma qMul_toReal {a b : Q} : (qMul a b).toReal = a.toReal * b.toReal := by
  simp [Q.toReal, qMul, div_mul_div_comm]

lemma qDivPos_toReal {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) (hbn : 0 < b.n) :
    (qDivPos a b).toReal = a.toReal / b.toReal := by
  have haR : (a.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have hbR : (b.d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have hbn_eq : ((b.n.toNat : ℕ) : ℝ) = (b.n : ℝ) := by
    have h1 : (b.n.toNat : ℤ) = b.n := Int.toNat_of_nonneg (le_of_lt hbn)
    exact_mod_cast h1
  have hbnR : (b.n : ℝ) ≠ 0 := (Int.cast_pos.mpr hbn).ne'
  simp [Q.toReal, qDivPos, hbn_eq]
  field_simp [haR, hbR, hbnR]

lemma qAbs_toReal {a : Q} (ha : 0 < a.d) : (qAbs a).toReal = |a.toReal| := by
  have haR : (0 : ℝ) < a.d := Nat.cast_pos.mpr ha
  rw [Q.toReal, Q.toReal, abs_div, abs_of_pos haR]
  dsimp [qAbs]
  congr 1
  rcases Int.natAbs_eq a.n with h | h
  · have hR : (a.n : ℝ) = ((Int.natAbs a.n : ℕ) : ℝ) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [hR, abs_of_nonneg (Nat.cast_nonneg _), Int.cast_natCast]
  · have hR : (a.n : ℝ) = -((Int.natAbs a.n : ℕ) : ℝ) := by
      conv_lhs => rw [h]
      simp [Int.cast_neg]
    rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), Int.cast_natCast]

lemma qPow_toReal (a : Q) (e : ℕ) : (qPow a e).toReal = a.toReal ^ e := by
  induction e with
  | zero => simp [qPow, Q.toReal]
  | succ e ih => rw [qPow, qMul_toReal, ih, pow_succ]

lemma qLe_sound {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) (h : qLe a b = true) :
    a.toReal ≤ b.toReal := by
  have hZ : a.n * (b.d : ℤ) ≤ b.n * (a.d : ℤ) := of_decide_eq_true h
  have hR : (a.n : ℝ) * (b.d : ℝ) ≤ (b.n : ℝ) * (a.d : ℝ) := by exact_mod_cast hZ
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)).2 hR

lemma qLt_sound {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) (h : qLt a b = true) :
    a.toReal < b.toReal := by
  have hZ : a.n * (b.d : ℤ) < b.n * (a.d : ℤ) := of_decide_eq_true h
  have hR : (a.n : ℝ) * (b.d : ℝ) < (b.n : ℝ) * (a.d : ℝ) := by exact_mod_cast hZ
  exact (div_lt_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)).2 hR

lemma qEq_sound {a b : Q} (ha : 0 < a.d) (hb : 0 < b.d) (h : qEq a b = true) :
    a.toReal = b.toReal := by
  have hZ : a.n * (b.d : ℤ) = b.n * (a.d : ℤ) := of_decide_eq_true h
  have hR : (a.n : ℝ) * (b.d : ℝ) = (b.n : ℝ) * (a.d : ℝ) := by exact_mod_cast hZ
  exact (div_eq_div_iff (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne').2 hR

lemma qLt_zero_n {a : Q} (h : qLt ⟨0, 1⟩ a = true) : 0 < a.n := by
  have hZ : (0 : ℤ) * (a.d : ℤ) < a.n * (1 : ℤ) := of_decide_eq_true h
  omega

lemma qLe_zero_n {a : Q} (h : qLe ⟨0, 1⟩ a = true) : 0 ≤ a.n := by
  have hZ : (0 : ℤ) * (a.d : ℤ) ≤ a.n * (1 : ℤ) := of_decide_eq_true h
  omega

lemma upDecQ_ge {a : Q} (ha : 0 < a.d) (k : ℕ) : a.toReal ≤ (upDecQ a k).toReal := by
  set s : ℕ := 10 ^ k
  have hs : 0 < s := pow_pos (by decide : 0 < 10) k
  have hda : (0 : ℤ) < (a.d : ℤ) := Int.natCast_pos.mpr ha
  have hdiv : a.n * (s : ℤ) ≤ ((a.n * (s : ℤ) + (a.d : ℤ) - 1) / (a.d : ℤ)) * (a.d : ℤ) := by
    have hrem := Int.emod_lt_of_pos (a.n * (s : ℤ) + (a.d : ℤ) - 1) hda
    have hmul := Int.mul_ediv_add_emod (a.n * (s : ℤ) + (a.d : ℤ) - 1) (a.d : ℤ)
    linarith
  have hR : (a.n : ℝ) * (s : ℝ) ≤ (((a.n * (s : ℤ) + (a.d : ℤ) - 1) / (a.d : ℤ) : ℤ) : ℝ) * (a.d : ℝ) := by
    exact_mod_cast hdiv
  simpa [Q.toReal, upDecQ, s] using
    (div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hs)).2 hR

lemma dnDecQ_le {a : Q} (ha : 0 < a.d) (k : ℕ) : (dnDecQ a k).toReal ≤ a.toReal := by
  set s : ℕ := 10 ^ k
  have hs : 0 < s := pow_pos (by decide : 0 < 10) k
  have hda : (0 : ℤ) < (a.d : ℤ) := Int.natCast_pos.mpr ha
  have hdiv : ((a.n * (s : ℤ)) / (a.d : ℤ)) * (a.d : ℤ) ≤ a.n * (s : ℤ) := by
    have hrem := Int.emod_nonneg (a.n * (s : ℤ)) hda.ne'
    have hmul := Int.mul_ediv_add_emod (a.n * (s : ℤ)) (a.d : ℤ)
    linarith
  have hR : (((a.n * (s : ℤ)) / (a.d : ℤ) : ℤ) : ℝ) * (a.d : ℝ) ≤ (a.n : ℝ) * (s : ℝ) := by
    exact_mod_cast hdiv
  simpa [Q.toReal, dnDecQ, s] using
    (div_le_div_iff₀ (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr ha)).2 hR

-- Scientific intervals Sci

structure Sci where
  m : ℕ
  ep : ℕ
  en : ℕ
deriving DecidableEq

noncomputable def Sci.toReal (s : Sci) : ℝ :=
  (s.m : ℝ) * (10 : ℝ) ^ s.ep / (10 : ℝ) ^ s.en

def Sci.toQ (s : Sci) : Q := ⟨(s.m * 10 ^ s.ep : ℕ), 10 ^ s.en⟩

lemma Sci.toReal_nonneg (s : Sci) : 0 ≤ s.toReal := by
  dsimp [Sci.toReal]; positivity

lemma Sci.toQ_d (s : Sci) : 0 < s.toQ.d := pow_pos (by decide : 0 < 10) s.en

lemma Sci.toQ_toReal (s : Sci) : s.toQ.toReal = s.toReal := by
  simp [Sci.toQ, Sci.toReal, Q.toReal, Nat.cast_mul, Nat.cast_pow]

def sciShift (m ep en k : ℕ) (up : Bool) : Sci :=
  let p := 10 ^ k
  let m1 := if up then (m + p - 1) / p else m / p
  if en ≥ k then ⟨m1, ep, en - k⟩ else ⟨m1, ep + (k - en), 0⟩

lemma nat_le_ceil_div_mul (m p : ℕ) (hp : 0 < p) : m ≤ ((m + p - 1) / p) * p := by
  have hmod : (m + p - 1) % p < p := Nat.mod_lt _ hp
  have hdiv : p * ((m + p - 1) / p) + (m + p - 1) % p = m + p - 1 := Nat.div_add_mod _ _
  have hcomm : ((m + p - 1) / p) * p = p * ((m + p - 1) / p) := Nat.mul_comm _ _
  omega

lemma sciShift_ge (m ep en k : ℕ) :
    (m : ℝ) * (10 : ℝ) ^ ep / (10 : ℝ) ^ en ≤ (sciShift m ep en k true).toReal := by
  have hp : 0 < 10 ^ k := pow_pos (by decide : 0 < 10) k
  have hm : (m : ℝ) ≤ (((m + 10 ^ k - 1) / 10 ^ k : ℕ) : ℝ) * (10 : ℝ) ^ k := by
    exact_mod_cast nat_le_ceil_div_mul m (10 ^ k) hp
  have h10 : (0 : ℝ) < 10 := by norm_num
  unfold sciShift
  simp only [↓reduceIte]
  split_ifs with h
  · dsimp [Sci.toReal]
    rw [div_le_div_iff₀ (pow_pos h10 en) (pow_pos h10 (en - k))]
    have heq : (10 : ℝ) ^ en = (10 : ℝ) ^ (en - k) * (10 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (pow_nonneg h10.le ep))
      (pow_nonneg h10.le (en - k))
    linarith
  · dsimp [Sci.toReal]
    rw [pow_zero, div_one, div_le_iff₀ (pow_pos h10 en)]
    have heq : (10 : ℝ) ^ (ep + (k - en)) * (10 : ℝ) ^ en = (10 : ℝ) ^ ep * (10 : ℝ) ^ k := by
      rw [pow_add, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [mul_assoc, heq]
    have hmul := mul_le_mul_of_nonneg_right hm (pow_nonneg h10.le ep)
    linarith

lemma sciShift_le (m ep en k : ℕ) :
    (sciShift m ep en k false).toReal ≤ (m : ℝ) * (10 : ℝ) ^ ep / (10 : ℝ) ^ en := by
  have hm : ((m / 10 ^ k : ℕ) : ℝ) * (10 : ℝ) ^ k ≤ (m : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self m (10 ^ k)
  have h10 : (0 : ℝ) < 10 := by norm_num
  unfold sciShift
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h
  · dsimp [Sci.toReal]
    rw [div_le_div_iff₀ (pow_pos h10 (en - k)) (pow_pos h10 en)]
    have heq : (10 : ℝ) ^ en = (10 : ℝ) ^ (en - k) * (10 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (pow_nonneg h10.le ep))
      (pow_nonneg h10.le (en - k))
    linarith
  · dsimp [Sci.toReal]
    rw [pow_zero, div_one, le_div_iff₀ (pow_pos h10 en)]
    have heq : (10 : ℝ) ^ (ep + (k - en)) * (10 : ℝ) ^ en = (10 : ℝ) ^ ep * (10 : ℝ) ^ k := by
      rw [pow_add, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [mul_assoc, heq]
    have hmul := mul_le_mul_of_nonneg_right hm (pow_nonneg h10.le ep)
    linarith

def sciRound (m ep en : ℕ) (up : Bool) : Sci :=
  if m ≤ 10 ^ 12 then ⟨m, ep, en⟩
  else if m ≤ 10 ^ 18 then sciShift m ep en 6 up
  else if m ≤ 10 ^ 24 then sciShift m ep en 12 up
  else if m ≤ 10 ^ 30 then sciShift m ep en 18 up
  else sciShift m ep en 24 up

lemma sciRound_ge (m ep en : ℕ) :
    (m : ℝ) * (10 : ℝ) ^ ep / (10 : ℝ) ^ en ≤ (sciRound m ep en true).toReal := by
  unfold sciRound
  split_ifs
  · exact le_rfl
  · exact sciShift_ge m ep en 6
  · exact sciShift_ge m ep en 12
  · exact sciShift_ge m ep en 18
  · exact sciShift_ge m ep en 24

lemma sciRound_le (m ep en : ℕ) :
    (sciRound m ep en false).toReal ≤ (m : ℝ) * (10 : ℝ) ^ ep / (10 : ℝ) ^ en := by
  unfold sciRound
  split_ifs
  · exact le_rfl
  · exact sciShift_le m ep en 6
  · exact sciShift_le m ep en 12
  · exact sciShift_le m ep en 18
  · exact sciShift_le m ep en 24

def sciMul (a b : Sci) (up : Bool) : Sci :=
  let ep := a.ep + b.ep
  let en := a.en + b.en
  if ep ≥ en then sciRound (a.m * b.m) (ep - en) 0 up
  else sciRound (a.m * b.m) 0 (en - ep) up

lemma sciMul_eq_raw (a b : Sci) :
    a.toReal * b.toReal =
      if a.ep + b.ep ≥ a.en + b.en then
        ((a.m * b.m : ℕ) : ℝ) * (10 : ℝ) ^ (a.ep + b.ep - (a.en + b.en)) / (10 : ℝ) ^ 0
      else
        ((a.m * b.m : ℕ) : ℝ) * (10 : ℝ) ^ 0 / (10 : ℝ) ^ (a.en + b.en - (a.ep + b.ep)) := by
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  dsimp [Sci.toReal]
  split_ifs with h
  · rw [pow_zero, div_one, div_mul_div_comm, ← pow_add, Nat.cast_mul]
    rw [div_eq_iff (pow_ne_zero _ h10)]
    have heq : (10 : ℝ) ^ (a.ep + b.ep - (a.en + b.en)) * (10 : ℝ) ^ (a.en + b.en) =
        (10 : ℝ) ^ a.ep * (10 : ℝ) ^ b.ep := by
      rw [← pow_add, Nat.sub_add_cancel h, pow_add]
    calc
      (a.m : ℝ) * (10 : ℝ) ^ a.ep * ((b.m : ℝ) * (10 : ℝ) ^ b.ep) =
          (a.m : ℝ) * (b.m : ℝ) * ((10 : ℝ) ^ a.ep * (10 : ℝ) ^ b.ep) := by ring
      _ = (a.m : ℝ) * (b.m : ℝ) * ((10 : ℝ) ^ (a.ep + b.ep - (a.en + b.en)) * (10 : ℝ) ^ (a.en + b.en)) := by
          rw [heq]
      _ = (a.m : ℝ) * (b.m : ℝ) * (10 : ℝ) ^ (a.ep + b.ep - (a.en + b.en)) * (10 : ℝ) ^ (a.en + b.en) := by
          ring
  · rw [pow_zero, mul_one, div_mul_div_comm, ← pow_add, Nat.cast_mul]
    rw [div_eq_div_iff (pow_ne_zero _ h10) (pow_ne_zero _ h10)]
    have heq : (10 : ℝ) ^ (a.ep + b.ep) * (10 : ℝ) ^ (a.en + b.en - (a.ep + b.ep)) =
        (10 : ℝ) ^ (a.en + b.en) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc
      (a.m : ℝ) * (10 : ℝ) ^ a.ep * ((b.m : ℝ) * (10 : ℝ) ^ b.ep) *
          (10 : ℝ) ^ (a.en + b.en - (a.ep + b.ep)) =
          (a.m : ℝ) * (b.m : ℝ) * ((10 : ℝ) ^ (a.ep + b.ep) * (10 : ℝ) ^ (a.en + b.en - (a.ep + b.ep))) := by
        rw [pow_add]; ring
      _ = (a.m : ℝ) * (b.m : ℝ) * (10 : ℝ) ^ (a.en + b.en) := by rw [heq]

lemma sciMul_ge (a b : Sci) : a.toReal * b.toReal ≤ (sciMul a b true).toReal := by
  rw [sciMul_eq_raw]; unfold sciMul; dsimp only; split_ifs
  · exact sciRound_ge _ _ _
  · exact sciRound_ge _ _ _

lemma sciMul_le (a b : Sci) : (sciMul a b false).toReal ≤ a.toReal * b.toReal := by
  rw [sciMul_eq_raw]; unfold sciMul; dsimp only; split_ifs
  · exact sciRound_le _ _ _
  · exact sciRound_le _ _ _

def sciLe (a b : Sci) : Bool :=
  let l := a.ep + b.en
  let r := b.ep + a.en
  if l ≥ r then
    let d := l - r
    if d > 30 then a.m == 0
    else a.m * 10 ^ d ≤ b.m
  else
    let d := r - l
    if d > 30 then (a.m == 0) || (a.m ≤ 10 ^ 30 && 0 < b.m)
    else a.m ≤ b.m * 10 ^ d

lemma sciLe_sound (a b : Sci) (h : sciLe a b = true) : a.toReal ≤ b.toReal := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  dsimp [Sci.toReal]
  rw [div_le_div_iff₀ (pow_pos h10 a.en) (pow_pos h10 b.en)]
  suffices hnat : a.m * 10 ^ (a.ep + b.en) ≤ b.m * 10 ^ (b.ep + a.en) by
    have hR : ((a.m * 10 ^ (a.ep + b.en) : ℕ) : ℝ) ≤ ((b.m * 10 ^ (b.ep + a.en) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_pow, pow_add, mul_assoc] using hR
  unfold sciLe at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · have hm : a.m = 0 := of_decide_eq_true h
    simp [hm]
  · have hm : a.m * 10 ^ (a.ep + b.en - (b.ep + a.en)) ≤ b.m := of_decide_eq_true h
    have hmul := Nat.mul_le_mul_right (10 ^ (b.ep + a.en)) hm
    rwa [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel h1] at hmul
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with hm0 | ⟨hm30, hbp⟩
    · simp [hm0]
    · have hd : 30 ≤ b.ep + a.en - (a.ep + b.en) := by omega
      have hp : 10 ^ 30 ≤ 10 ^ (b.ep + a.en - (a.ep + b.en)) := Nat.pow_le_pow_right (by decide) hd
      have hbm : 10 ^ (b.ep + a.en - (a.ep + b.en)) ≤ b.m * 10 ^ (b.ep + a.en - (a.ep + b.en)) :=
        Nat.le_mul_of_pos_left _ hbp
      have hm : a.m ≤ b.m * 10 ^ (b.ep + a.en - (a.ep + b.en)) := le_trans hm30 (le_trans hp hbm)
      have hmul := Nat.mul_le_mul_right (10 ^ (a.ep + b.en)) hm
      rwa [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at hmul
  · have hm : a.m ≤ b.m * 10 ^ (b.ep + a.en - (a.ep + b.en)) := of_decide_eq_true h
    have hmul := Nat.mul_le_mul_right (10 ^ (a.ep + b.en)) hm
    rwa [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at hmul

def sciAddUp (a b : Sci) : Sci :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else if sciLe b ⟨1, a.ep, a.en⟩ then sciRound (a.m + 1) a.ep a.en true
  else if sciLe a ⟨1, b.ep, b.en⟩ then sciRound (b.m + 1) b.ep b.en true
  else
    let l := a.ep + b.en
    let r := b.ep + a.en
    if l ≥ r then sciRound (a.m * 10 ^ (l - r) + b.m) b.ep b.en true
    else sciRound (a.m + b.m * 10 ^ (r - l)) a.ep a.en true

lemma sciAddUp_ge (a b : Sci) : a.toReal + b.toReal ≤ (sciAddUp a b).toReal := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  unfold sciAddUp
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · have hm : a.m = 0 := of_decide_eq_true h1
    simp [Sci.toReal, hm]
  · have hm : b.m = 0 := of_decide_eq_true h2
    simp [Sci.toReal, hm]
  · have hb := sciLe_sound b ⟨1, a.ep, a.en⟩ h3
    have hsum : a.toReal + b.toReal ≤ ((a.m + 1 : ℕ) : ℝ) * (10 : ℝ) ^ a.ep / (10 : ℝ) ^ a.en := by
      have : a.toReal + (⟨1, a.ep, a.en⟩ : Sci).toReal =
          ((a.m + 1 : ℕ) : ℝ) * (10 : ℝ) ^ a.ep / (10 : ℝ) ^ a.en := by
        simp [Sci.toReal, Nat.cast_add]; ring
      linarith
    exact hsum.trans (sciRound_ge _ _ _)
  · have ha := sciLe_sound a ⟨1, b.ep, b.en⟩ h4
    have hsum : a.toReal + b.toReal ≤ ((b.m + 1 : ℕ) : ℝ) * (10 : ℝ) ^ b.ep / (10 : ℝ) ^ b.en := by
      have : (⟨1, b.ep, b.en⟩ : Sci).toReal + b.toReal =
          ((b.m + 1 : ℕ) : ℝ) * (10 : ℝ) ^ b.ep / (10 : ℝ) ^ b.en := by
        simp [Sci.toReal, Nat.cast_add]; ring
      linarith
    exact hsum.trans (sciRound_ge _ _ _)
  · have heq : a.toReal + b.toReal =
        ((a.m * 10 ^ (a.ep + b.en - (b.ep + a.en)) + b.m : ℕ) : ℝ) * (10 : ℝ) ^ b.ep / (10 : ℝ) ^ b.en := by
      dsimp [Sci.toReal]
      have hpow : (10 : ℝ) ^ (a.ep + b.en - (b.ep + a.en)) * (10 : ℝ) ^ b.ep * (10 : ℝ) ^ a.en =
          (10 : ℝ) ^ a.ep * (10 : ℝ) ^ b.en := by
        rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel h5, pow_add]
      have hae : (10 : ℝ) ^ a.en ≠ 0 := (pow_pos h10 a.en).ne'
      have hbe : (10 : ℝ) ^ b.en ≠ 0 := (pow_pos h10 b.en).ne'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hae, hbe]
      linear_combination -(a.m : ℝ) * hpow
    rw [heq]; exact sciRound_ge _ _ _
  · have heq : a.toReal + b.toReal =
        ((a.m + b.m * 10 ^ (b.ep + a.en - (a.ep + b.en)) : ℕ) : ℝ) * (10 : ℝ) ^ a.ep / (10 : ℝ) ^ a.en := by
      dsimp [Sci.toReal]
      have hpow : (10 : ℝ) ^ (b.ep + a.en - (a.ep + b.en)) * (10 : ℝ) ^ a.ep * (10 : ℝ) ^ b.en =
          (10 : ℝ) ^ b.ep * (10 : ℝ) ^ a.en := by
        rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel (by omega), pow_add]
      have hae : (10 : ℝ) ^ a.en ≠ 0 := (pow_pos h10 a.en).ne'
      have hbe : (10 : ℝ) ^ b.en ≠ 0 := (pow_pos h10 b.en).ne'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hae, hbe]
      linear_combination -(b.m : ℝ) * hpow
    rw [heq]; exact sciRound_ge _ _ _

def ratToSci (a b : ℕ) (up : Bool) : Sci :=
  if up then sciRound ((a * 10 ^ 12 + b - 1) / b) 0 12 true
  else sciRound ((a * 10 ^ 12) / b) 0 12 false

lemma ratToSci_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (ratToSci a b true).toReal := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 12 := by positivity
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : (a : ℝ) / (b : ℝ) ≤ (((a * 10 ^ 12 + b - 1) / b : ℕ) : ℝ) * (10 : ℝ) ^ 0 / (10 : ℝ) ^ 12 := by
    rw [pow_zero, mul_one, div_le_div_iff₀ hbR h10]
    exact_mod_cast nat_le_ceil_div_mul (a * 10 ^ 12) b hb
  simpa [ratToSci] using h1.trans (sciRound_ge _ _ _)

lemma ratToSci_le (a b : ℕ) (hb : 0 < b) : (ratToSci a b false).toReal ≤ (a : ℝ) / (b : ℝ) := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 12 := by positivity
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1 : (((a * 10 ^ 12) / b : ℕ) : ℝ) * (10 : ℝ) ^ 0 / (10 : ℝ) ^ 12 ≤ (a : ℝ) / (b : ℝ) := by
    rw [pow_zero, mul_one, div_le_div_iff₀ h10 hbR]
    exact_mod_cast Nat.div_mul_le_self (a * 10 ^ 12) b
  simpa [ratToSci] using (sciRound_le _ _ _).trans h1

def sciDivNatUp (a : Sci) (d : ℕ) : Sci :=
  sciRound ((a.m * 10 ^ 12 + d - 1) / d) a.ep (a.en + 12) true

lemma sciDivNatUp_ge (a : Sci) (d : ℕ) (hd : 0 < d) :
    a.toReal / (d : ℝ) ≤ (sciDivNatUp a d).toReal := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : a.toReal / (d : ℝ) ≤
      (((a.m * 10 ^ 12 + d - 1) / d : ℕ) : ℝ) * (10 : ℝ) ^ a.ep / (10 : ℝ) ^ (a.en + 12) := by
    dsimp [Sci.toReal]
    rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos h10 a.en) hdR) (pow_pos h10 (a.en + 12))]
    have hnat : ((a.m * 10 ^ 12 : ℕ) : ℝ) ≤ (((a.m * 10 ^ 12 + d - 1) / d : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast nat_le_ceil_div_mul (a.m * 10 ^ 12) d hd
    have hmul := mul_le_mul_of_nonneg_right hnat (mul_nonneg (pow_nonneg h10.le a.ep) (pow_nonneg h10.le a.en))
    simp only [Nat.cast_mul, Nat.cast_pow, pow_add] at hmul ⊢
    linarith
  exact h1.trans (sciRound_ge _ _ _)

def powSciFuel : ℕ → Sci → ℕ → Bool → Sci
  | 0, _, _, _ => ⟨1, 0, 0⟩
  | fuel + 1, x, e, up =>
    if e == 0 then ⟨1, 0, 0⟩
    else if e == 1 then x
    else
      let h := powSciFuel fuel x (e / 2) up
      let sq := sciMul h h up
      if e % 2 == 0 then sq else sciMul sq x up

lemma powSciFuel_ge : ∀ (fuel : ℕ) (x : Sci) (y : ℝ) (e : ℕ),
    0 ≤ y → y ≤ x.toReal → e < 2 ^ fuel → y ^ e ≤ (powSciFuel fuel x e true).toReal
  | 0, _, _, e, _, _, hlt => by
    have he : e = 0 := by omega
    subst he; simp [powSciFuel, Sci.toReal]
  | fuel + 1, x, y, e, hy0, hxy, hlt => by
    unfold powSciFuel
    dsimp only
    split_ifs with h0 h1 h2
    · have he : e = 0 := of_decide_eq_true h0
      subst he; simp [Sci.toReal]
    · have he : e = 1 := of_decide_eq_true h1
      subst he; simpa using hxy
    · have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := powSciFuel_ge fuel x y (e / 2) hy0 hxy he2
      have hev : e = 2 * (e / 2) := by
        have : e % 2 = 0 := of_decide_eq_true h2
        omega
      conv_lhs => rw [hev]
      exact pow_le_even hy0 ih (sciMul_ge _ _)
    · have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := powSciFuel_ge fuel x y (e / 2) hy0 hxy he2
      have hodd : e = 2 * (e / 2) + 1 := by
        have : e % 2 ≠ 0 := by simpa using h2
        omega
      conv_lhs => rw [hodd]
      have hsq : y ^ (2 * (e / 2)) ≤ (sciMul (powSciFuel fuel x (e / 2) true) (powSciFuel fuel x (e / 2) true) true).toReal :=
        pow_le_even hy0 ih (sciMul_ge _ _)
      have hstep : y ^ (2 * (e / 2)) * y ≤
          (sciMul (powSciFuel fuel x (e / 2) true) (powSciFuel fuel x (e / 2) true) true).toReal * x.toReal :=
        mul_le_mul hsq hxy hy0 (Sci.toReal_nonneg _)
      rw [pow_succ]
      exact hstep.trans (sciMul_ge _ _)

lemma powSciFuel_le : ∀ (fuel : ℕ) (x : Sci) (y : ℝ) (e : ℕ),
    0 ≤ y → x.toReal ≤ y → e < 2 ^ fuel → (powSciFuel fuel x e false).toReal ≤ y ^ e
  | 0, _, _, e, _, _, hlt => by
    have he : e = 0 := by omega
    subst he; simp [powSciFuel, Sci.toReal]
  | fuel + 1, x, y, e, hy0, hxy, hlt => by
    unfold powSciFuel
    dsimp only
    split_ifs with h0 h1 h2
    · have he : e = 0 := of_decide_eq_true h0
      subst he; simp [Sci.toReal]
    · have he : e = 1 := of_decide_eq_true h1
      subst he; simpa using hxy
    · have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := powSciFuel_le fuel x y (e / 2) hy0 hxy he2
      have hev : e = 2 * (e / 2) := by
        have : e % 2 = 0 := of_decide_eq_true h2
        omega
      conv_rhs => rw [hev]
      exact pow_ge_even (Sci.toReal_nonneg _) ih (sciMul_le _ _)
    · have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := powSciFuel_le fuel x y (e / 2) hy0 hxy he2
      have hodd : e = 2 * (e / 2) + 1 := by
        have : e % 2 ≠ 0 := by simpa using h2
        omega
      conv_rhs => rw [hodd]
      have hsq : (sciMul (powSciFuel fuel x (e / 2) false) (powSciFuel fuel x (e / 2) false) false).toReal ≤
          y ^ (2 * (e / 2)) :=
        pow_ge_even (Sci.toReal_nonneg _) ih (sciMul_le _ _)
      have hstep : (sciMul (powSciFuel fuel x (e / 2) false) (powSciFuel fuel x (e / 2) false) false).toReal * x.toReal ≤
          y ^ (2 * (e / 2)) * y :=
        mul_le_mul hsq hxy (Sci.toReal_nonneg _) (pow_nonneg hy0 _)
      rw [pow_succ]
      exact (sciMul_le _ _).trans hstep

def powSci (a b e : ℕ) (up : Bool) : Sci := powSciFuel 9 (ratToSci a b up) e up
def powSciSmall (x : Sci) (e : ℕ) : Sci := powSciFuel 6 x e true
def powSciQ (q : Q) (e : ℕ) (up : Bool) : Sci := powSci q.n.toNat q.d e up

lemma powSciQ_ge {q : Q} (hqd : 0 < q.d) (hqn : 0 ≤ q.n) {e : ℕ} (he : e < 512) :
    q.toReal ^ e ≤ (powSciQ q e true).toReal := by
  have hqn_eq : ((q.n.toNat : ℕ) : ℝ) = (q.n : ℝ) := by
    have h1 : (q.n.toNat : ℤ) = q.n := Int.toNat_of_nonneg hqn
    exact_mod_cast h1
  have hq0 : 0 ≤ q.toReal := div_nonneg (Int.cast_nonneg hqn) (Nat.cast_pos.mpr hqd).le
  have hbase : q.toReal ≤ (ratToSci q.n.toNat q.d true).toReal := by
    have := ratToSci_ge q.n.toNat q.d hqd
    simpa [Q.toReal, hqn_eq] using this
  exact powSciFuel_ge 9 _ _ e hq0 hbase (by omega)

lemma powSciQ_le {q : Q} (hqd : 0 < q.d) (hqn : 0 ≤ q.n) {e : ℕ} (he : e < 512) :
    (powSciQ q e false).toReal ≤ q.toReal ^ e := by
  have hqn_eq : ((q.n.toNat : ℕ) : ℝ) = (q.n : ℝ) := by
    have h1 : (q.n.toNat : ℤ) = q.n := Int.toNat_of_nonneg hqn
    exact_mod_cast h1
  have hq0 : 0 ≤ q.toReal := div_nonneg (Int.cast_nonneg hqn) (Nat.cast_pos.mpr hqd).le
  have hbase : (ratToSci q.n.toNat q.d false).toReal ≤ q.toReal := by
    have := ratToSci_le q.n.toNat q.d hqd
    simpa [Q.toReal, hqn_eq] using this
  exact powSciFuel_le 9 _ _ e hq0 hbase (by omega)

-- Fast combinatorics

def chooseFast : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, j + 1 => chooseFast n j * (n - j) / (j + 1)

lemma chooseFast_eq (n j : ℕ) : chooseFast n j = n.choose j := by
  induction j with
  | zero => simp [chooseFast]
  | succ j ih =>
    rw [chooseFast, ih]
    have h := Nat.choose_succ_right_eq n j
    have hpos : 0 < j + 1 := Nat.succ_pos j
    rw [← h, Nat.mul_div_cancel _ hpos]

def descFactFast : ℕ → ℕ → ℕ
  | _, 0 => 1
  | m, r + 1 => descFactFast m r * (m - r)

lemma descFactFast_eq (m r : ℕ) : descFactFast m r = m.descFactorial r := by
  induction r with
  | zero => simp [descFactFast]
  | succ r ih =>
    rw [descFactFast, ih, Nat.descFactorial_succ, Nat.mul_comm]

def factFast : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factFast n

lemma factFast_eq (n : ℕ) : factFast n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factFast, ih, Nat.factorial_succ]

def dfProd (k j : ℕ) : ℕ :=
  factFast (min ((j + 1) * 1) (k + 1 - (j + 1) * 1)) *
  factFast (min ((j + 1) * 2) (k + 1 - (j + 1) * 2)) *
  factFast (min ((j + 1) * 4) (k + 1 - (j + 1) * 4)) *
  factFast (min ((j + 1) * 8) (k + 1 - (j + 1) * 8)) *
  factFast (min ((j + 1) * 16) (k + 1 - (j + 1) * 16))

lemma dfProd_eq (k j : ℕ) :
    dfProd k j = ∏ i ∈ range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial := by
  simp [dfProd, Finset.prod_range_succ, factFast_eq]

lemma dfProd_pos (k j : ℕ) : 0 < dfProd k j := by
  rw [dfProd_eq]
  exact Finset.prod_pos fun i _ => Nat.factorial_pos _

-- V0 sum soundness

def innerSumSci (j : ℕ) (hSci uSci : Sci) : ℕ → Sci
  | 0 => ⟨0, 0, 0⟩
  | i + 1 =>
    let prev := innerSumSci j hSci uSci i
    let coeff := ratToSci (6 * descFactFast j (2 * (i + 1))) (4 ^ (i + 1)) true
    let hp := powSciSmall hSci (2 * i + 1)
    let up := powSciSmall uSci (j - 2 * (i + 1))
    let term := sciMul (sciMul coeff hp true) up true
    sciAddUp prev term

lemma innerSumSci_ge (j : ℕ) (H u : ℝ) (hSci uSci : Sci)
    (hH0 : 0 ≤ H) (hH : H ≤ hSci.toReal) (hu0 : 0 ≤ u) (hu : u ≤ uSci.toReal)
    (hj : j < 64) :
    ∀ m : ℕ, 2 * m ≤ j →
      ∑ i ∈ range m, 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) *
        H ^ (2 * i + 1) * u ^ (j - 2 * (i + 1)) ≤ (innerSumSci j hSci uSci m).toReal
  | 0, _ => by simp [innerSumSci, Sci.toReal]
  | i + 1, hm => by
    rw [Finset.sum_range_succ]
    have ih := innerSumSci_ge j H u hSci uSci hH0 hH hu0 hu hj i (by omega)
    have hcoeff : 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) ≤
        (ratToSci (6 * descFactFast j (2 * (i + 1))) (4 ^ (i + 1)) true).toReal := by
      rw [descFact_ratio j (2 * (i + 1)) (by omega), ← descFactFast_eq]
      have hrat := ratToSci_ge (6 * descFactFast j (2 * (i + 1))) (4 ^ (i + 1)) (pow_pos (by decide) _)
      have heq : 6 / (4 : ℝ) ^ (i + 1) * (descFactFast j (2 * (i + 1)) : ℝ) =
          ((6 * descFactFast j (2 * (i + 1)) : ℕ) : ℝ) / ((4 ^ (i + 1) : ℕ) : ℝ) := by
        simp [Nat.cast_mul, Nat.cast_pow]; ring
      rwa [heq]
    have hhp : H ^ (2 * i + 1) ≤ (powSciSmall hSci (2 * i + 1)).toReal :=
      powSciFuel_ge 6 hSci H (2 * i + 1) hH0 hH (by omega)
    have hup : u ^ (j - 2 * (i + 1)) ≤ (powSciSmall uSci (j - 2 * (i + 1))).toReal :=
      powSciFuel_ge 6 uSci u (j - 2 * (i + 1)) hu0 hu (by omega)
    have hterm1 : 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) * H ^ (2 * i + 1) ≤
        (sciMul (ratToSci (6 * descFactFast j (2 * (i + 1))) (4 ^ (i + 1)) true)
          (powSciSmall hSci (2 * i + 1)) true).toReal := by
      have h1 := mul_le_mul hcoeff hhp (pow_nonneg hH0 _) (Sci.toReal_nonneg _)
      exact h1.trans (sciMul_ge _ _)
    have hterm : 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) *
        H ^ (2 * i + 1) * u ^ (j - 2 * (i + 1)) ≤
        (sciMul (sciMul (ratToSci (6 * descFactFast j (2 * (i + 1))) (4 ^ (i + 1)) true)
          (powSciSmall hSci (2 * i + 1)) true) (powSciSmall uSci (j - 2 * (i + 1))) true).toReal := by
      have h1 := mul_le_mul hterm1 hup (pow_nonneg hu0 _) (Sci.toReal_nonneg _)
      exact h1.trans (sciMul_ge _ _)
    exact (add_le_add ih hterm).trans (sciAddUp_ge _ _)

def v0SumSci (n k : ℕ) (sSci s2Sci hSci uSci hwSci invGH hw_mk B : Sci) : ℕ → Sci
  | 0 => ⟨0, 0, 0⟩
  | j + 1 =>
    let prev := v0SumSci n k sSci s2Sci hSci uSci hwSci invGH hw_mk B j
    let cj := chooseFast n j
    let fr := cj * descFactFast (n - j) (k - j)
    let l1 := min (1 + j) (k - j)
    let sp1 := powSciSmall sSci l1
    let sp2 := powSciSmall s2Sci (k - j - l1)
    let df := dfProd k j
    let dj := sciDivNatUp (sciMul sp1 sp2 true) df
    let t1 := sciMul (sciMul ⟨fr, 0, 0⟩ dj true) B true
    let hwkj := powSciSmall hwSci (k - j)
    let t2 := sciMul (sciMul ⟨cj, 0, 0⟩ hw_mk true) hwkj true
    let outer := sciAddUp t1 t2
    let inner0 := sciMul (powSciSmall uSci j) invGH true
    let inner := sciAddUp inner0 (innerSumSci j hSci uSci (j / 2))
    let term := sciMul outer inner true
    sciAddUp prev term

lemma v0SumSci_ge (n k : ℕ) (s H γ u hw : ℝ)
    (sSci s2Sci hSci uSci hwSci invGH hw_mk B : Sci)
    (hkn : k ≤ n) (hk64 : k < 64)
    (hs0 : 0 ≤ s) (hs : s ≤ sSci.toReal) (hs2 : 2 * s ≤ s2Sci.toReal)
    (hH0 : 0 ≤ H) (hH : H ≤ hSci.toReal)
    (hγH : 0 < γ * H) (hinv : 1 / (γ * H) ≤ invGH.toReal)
    (hu0 : 0 ≤ u) (hu : u ≤ uSci.toReal)
    (hhw0 : 0 ≤ hw) (hhw : hw ≤ hwSci.toReal)
    (hhwmk : hw ^ (n - k) ≤ hw_mk.toReal) :
    ∀ m : ℕ, m ≤ k →
      ∑ j ∈ range m, ((n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) *
        (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
          ((∏ i ∈ range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ)) * B.toReal +
        (n.choose j : ℝ) * hw ^ (n - j)) * (u ^ j / (γ * H) +
        ∑ i ∈ range (j / 2), 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) *
          H ^ (2 * i + 1) * u ^ (j - 2 * (i + 1))) ≤
      (v0SumSci n k sSci s2Sci hSci uSci hwSci invGH hw_mk B m).toReal
  | 0, _ => by simp [v0SumSci, Sci.toReal]
  | j + 1, hmk => by
    rw [Finset.sum_range_succ]
    have ih := v0SumSci_ge n k s H γ u hw sSci s2Sci hSci uSci hwSci invGH hw_mk B
      hkn hk64 hs0 hs hs2 hH0 hH hγH hinv hu0 hu hhw0 hhw hhwmk j (by omega)
    have hfr_eq : (n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) =
        ((⟨chooseFast n j * descFactFast (n - j) (k - j), 0, 0⟩ : Sci)).toReal := by
      rw [fact_ratio n k j (by omega) hkn, ← chooseFast_eq, ← descFactFast_eq]
      simp [Sci.toReal, Nat.cast_mul]
    have hsp1 : s ^ min (1 + j) (k - j) ≤ (powSciSmall sSci (min (1 + j) (k - j))).toReal :=
      powSciFuel_ge 6 sSci s _ hs0 hs (by omega)
    have hsp2 : (2 * s) ^ (k - j - min (1 + j) (k - j)) ≤
        (powSciSmall s2Sci (k - j - min (1 + j) (k - j))).toReal :=
      powSciFuel_ge 6 s2Sci (2 * s) _ (by linarith) hs2 (by omega)
    have hsp : s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) ≤
        (sciMul (powSciSmall sSci (min (1 + j) (k - j)))
          (powSciSmall s2Sci (k - j - min (1 + j) (k - j))) true).toReal :=
      (mul_le_mul hsp1 hsp2 (pow_nonneg (by linarith) _) (Sci.toReal_nonneg _)).trans (sciMul_ge _ _)
    have hdj : s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
        ((∏ i ∈ range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ) ≤
        (sciDivNatUp (sciMul (powSciSmall sSci (min (1 + j) (k - j)))
          (powSciSmall s2Sci (k - j - min (1 + j) (k - j))) true) (dfProd k j)).toReal := by
      rw [← dfProd_eq]
      have hdiv1 := div_le_div_of_nonneg_right hsp (Nat.cast_pos.mpr (dfProd_pos k j)).le
      exact hdiv1.trans (sciDivNatUp_ge _ _ (dfProd_pos k j))
    have ht1 : (n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) *
        (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
          ((∏ i ∈ range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ)) * B.toReal ≤
        (sciMul (sciMul ⟨chooseFast n j * descFactFast (n - j) (k - j), 0, 0⟩
          (sciDivNatUp (sciMul (powSciSmall sSci (min (1 + j) (k - j)))
            (powSciSmall s2Sci (k - j - min (1 + j) (k - j))) true) (dfProd k j)) true) B true).toReal := by
      rw [hfr_eq]
      have h1 := (mul_le_mul_of_nonneg_left hdj (Sci.toReal_nonneg ⟨chooseFast n j * descFactFast (n - j) (k - j), 0, 0⟩)).trans (sciMul_ge _ _)
      exact (mul_le_mul_of_nonneg_right h1 (Sci.toReal_nonneg _)).trans (sciMul_ge _ _)
    have ht2 : (n.choose j : ℝ) * hw ^ (n - j) ≤
        (sciMul (sciMul ⟨chooseFast n j, 0, 0⟩ hw_mk true) (powSciSmall hwSci (k - j)) true).toReal := by
      have hpow : hw ^ (n - j) = hw ^ (n - k) * hw ^ (k - j) := by
        rw [← pow_add, show (n - k) + (k - j) = n - j by omega]
      rw [hpow, ← mul_assoc, ← chooseFast_eq]
      have hcj : (chooseFast n j : ℝ) = (⟨chooseFast n j, 0, 0⟩ : Sci).toReal := by simp [Sci.toReal]
      rw [hcj]
      have h1 := (mul_le_mul_of_nonneg_left hhwmk (Sci.toReal_nonneg ⟨chooseFast n j, 0, 0⟩)).trans (sciMul_ge _ _)
      have h2 := powSciFuel_ge 6 hwSci hw (k - j) hhw0 hhw (by omega)
      exact (mul_le_mul h1 h2 (pow_nonneg hhw0 _) (Sci.toReal_nonneg _)).trans (sciMul_ge _ _)
    have houter := (add_le_add ht1 ht2).trans (sciAddUp_ge _ _)
    have hinner0 : u ^ j / (γ * H) ≤ (sciMul (powSciSmall uSci j) invGH true).toReal := by
      rw [div_eq_mul_one_div]
      have hu1 := powSciFuel_ge 6 uSci u j hu0 hu (by omega)
      exact (mul_le_mul hu1 hinv (by positivity) (Sci.toReal_nonneg _)).trans (sciMul_ge _ _)
    have hinner1 := innerSumSci_ge j H u hSci uSci hH0 hH hu0 hu (by omega) (j / 2) (by omega)
    have hinner := (add_le_add hinner0 hinner1).trans (sciAddUp_ge _ _)
    have hinner_nn : 0 ≤ u ^ j / (γ * H) +
        ∑ i ∈ range (j / 2), 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) *
          H ^ (2 * i + 1) * u ^ (j - 2 * (i + 1)) := by
      apply add_nonneg (div_nonneg (pow_nonneg hu0 _) hγH.le)
      exact Finset.sum_nonneg fun i _ => by positivity
    have hterm := (mul_le_mul houter hinner hinner_nn (Sci.toReal_nonneg _)).trans (sciMul_ge _ _)
    exact (add_le_add ih hterm).trans (sciAddUp_ge _ _)

-- Checker definitions

def isqrtAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, x, lo, hi =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi + 1) / 2
      if mid * mid ≤ x then isqrtAux fuel x mid hi
      else isqrtAux fuel x lo (mid - 1)

def ceilSqrtNat (fuel hi x : ℕ) : ℕ :=
  let s := isqrtAux fuel x 0 hi
  if s * s < x then s + 1 else s

def kForN (n : ℕ) : ℕ :=
  if n ≤ 31 then 7
  else if n ≤ 37 then 8
  else ceilSqrtNat 6 32 ((961 * n + 399) / 400)

def paramsForN (n : ℕ) : ℕ × Q × Q × Q × Q :=
  if n ≤ 29 then (7, ⟨1, 1⟩, ⟨11, 50⟩, ⟨9, 50⟩, ⟨1, 25⟩)
  else if n == 30 then (7, ⟨21, 20⟩, ⟨11, 50⟩, ⟨9, 50⟩, ⟨1, 25⟩)
  else if n == 31 then (7, ⟨26, 25⟩, ⟨17, 100⟩, ⟨4, 25⟩, ⟨1, 25⟩)
  else if n ≤ 37 then (8, ⟨24, 25⟩, ⟨3, 20⟩, ⟨4, 25⟩, ⟨3, 200⟩)
  else (kForN n, ⟨97, 100⟩, ⟨3, 20⟩, ⟨7, 50⟩, ⟨1, 25⟩)

def xForN (n : ℕ) : Q :=
  if n ≤ 30 then ⟨9, 11⟩
  else if n == 31 then ⟨16, 17⟩
  else if n ≤ 37 then ⟨16, 15⟩
  else ⟨14, 15⟩

def piLoQ : Q := ⟨3141592653589793, 10 ^ 15⟩
def piHiQ : Q := ⟨3141592653589794, 10 ^ 15⟩

lemma piLoQ_toReal : piLoQ.toReal = (3141592653589793 / 10 ^ 15 : ℝ) := by
  simp [piLoQ, Q.toReal]; norm_num
lemma piHiQ_toReal : piHiQ.toReal = (3141592653589794 / 10 ^ 15 : ℝ) := by
  simp [piHiQ, Q.toReal]; norm_num

def evalRQ (t : Q) : Q :=
  let t2 := qMul t t
  let t4 := qMul t2 t2
  let t6 := qMul t4 t2
  let t8 := qMul t4 t4
  let t10 := qMul t8 t2
  let t12 := qMul t8 t4
  let t14 := qMul t12 t2
  let t16 := qMul t8 t8
  let s1 := qAdd t2 (qMul ⟨-2352422, 14348907⟩ t4)
  let s2 := qAdd s1 (qMul ⟨1422448, 23914845⟩ t6)
  let s3 := qAdd s2 (qMul ⟨-268112, 11160261⟩ t8)
  let s4 := qAdd s3 (qMul ⟨1817344, 215233605⟩ t10)
  let s5 := qAdd s4 (qMul ⟨-116224, 52612659⟩ t12)
  let s6 := qAdd s5 (qMul ⟨4096, 11160261⟩ t14)
  qAdd s6 (qMul ⟨-2048, 71744535⟩ t16)

lemma evalRQ_d {t : Q} (ht : 0 < t.d) : 0 < (evalRQ t).d := by
  unfold evalRQ
  dsimp only
  repeat first | apply qAdd_d | apply qMul_d | exact ht | exact (by decide)

lemma evalRQ_toReal {t : Q} (ht : 0 < t.d) : (evalRQ t).toReal = evalR t.toReal := by
  unfold evalRQ evalR r0 r1 r2 r3 r4 r5 r6 r7
  have hd2 : 0 < (qMul t t).d := qMul_d ht ht
  have hd4 : 0 < (qMul (qMul t t) (qMul t t)).d := qMul_d hd2 hd2
  have hd6 : 0 < (qMul (qMul (qMul t t) (qMul t t)) (qMul t t)).d := qMul_d hd4 hd2
  have hd8 : 0 < (qMul (qMul (qMul t t) (qMul t t)) (qMul (qMul t t) (qMul t t))).d := qMul_d hd4 hd4
  have hd10 : 0 < (qMul (qMul (qMul (qMul t t) (qMul t t)) (qMul (qMul t t) (qMul t t))) (qMul t t)).d := qMul_d hd8 hd2
  have hd12 : 0 < (qMul (qMul (qMul (qMul t t) (qMul t t)) (qMul (qMul t t) (qMul t t))) (qMul (qMul t t) (qMul t t))).d := qMul_d hd8 hd4
  have hd14 : 0 < (qMul (qMul (qMul (qMul (qMul t t) (qMul t t)) (qMul (qMul t t) (qMul t t))) (qMul (qMul t t) (qMul t t))) (qMul t t)).d := qMul_d hd12 hd2
  have hd16 : 0 < (qMul (qMul (qMul (qMul t t) (qMul t t)) (qMul (qMul t t) (qMul t t))) (qMul (qMul (qMul t t) (qMul t t)) (qMul (qMul t t) (qMul t t)))).d := qMul_d hd8 hd8
  dsimp only
  rw [qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal]
  · simp only [qMul_toReal]
    simp only [Q.toReal, Pi.add_apply]
    norm_num
    ring
  all_goals repeat first | apply qAdd_d | apply qMul_d | exact ht | exact hd2 | exact hd4 | exact hd6 | exact hd8 | exact hd10 | exact hd12 | exact hd14 | exact hd16 | exact (by decide)

def chi1 : Q := upDecQ (qDivPos (evalRQ ⟨9, 11⟩) (qMul piLoQ ⟨9, 11⟩)) 10
def chi2 : Q := upDecQ (qDivPos (evalRQ ⟨16, 17⟩) (qMul piLoQ ⟨16, 17⟩)) 10
def chi3 : Q := upDecQ (qDivPos (evalRQ ⟨16, 15⟩) (qMul piLoQ ⟨16, 15⟩)) 10
def chi4 : Q := upDecQ (qDivPos (evalRQ ⟨14, 15⟩) (qMul piLoQ ⟨14, 15⟩)) 10

def chiForN (n : ℕ) : Q :=
  if n ≤ 30 then chi1
  else if n == 31 then chi2
  else if n ≤ 37 then chi3
  else chi4

lemma chiForN_ge (n : ℕ) :
    evalR (xForN n).toReal / ((3141592653589793 / 10 ^ 15 : ℝ) * (xForN n).toReal) ≤ (chiForN n).toReal := by
  unfold chiForN xForN
  split_ifs
  · have h := upDecQ_ge (a := qDivPos (evalRQ ⟨9, 11⟩) (qMul piLoQ ⟨9, 11⟩))
      (qDivPos_d (evalRQ_d (by decide)) (by decide)) 10
    rw [qDivPos_toReal (evalRQ_d (by decide)) (qMul_d (by decide) (by decide)) (by decide),
      evalRQ_toReal (by decide), qMul_toReal, piLoQ_toReal] at h
    exact h
  · have h := upDecQ_ge (a := qDivPos (evalRQ ⟨16, 17⟩) (qMul piLoQ ⟨16, 17⟩))
      (qDivPos_d (evalRQ_d (by decide)) (by decide)) 10
    rw [qDivPos_toReal (evalRQ_d (by decide)) (qMul_d (by decide) (by decide)) (by decide),
      evalRQ_toReal (by decide), qMul_toReal, piLoQ_toReal] at h
    exact h
  · have h := upDecQ_ge (a := qDivPos (evalRQ ⟨16, 15⟩) (qMul piLoQ ⟨16, 15⟩))
      (qDivPos_d (evalRQ_d (by decide)) (by decide)) 10
    rw [qDivPos_toReal (evalRQ_d (by decide)) (qMul_d (by decide) (by decide)) (by decide),
      evalRQ_toReal (by decide), qMul_toReal, piLoQ_toReal] at h
    exact h
  · have h := upDecQ_ge (a := qDivPos (evalRQ ⟨14, 15⟩) (qMul piLoQ ⟨14, 15⟩))
      (qDivPos_d (evalRQ_d (by decide)) (by decide)) 10
    rw [qDivPos_toReal (evalRQ_d (by decide)) (qMul_d (by decide) (by decide)) (by decide),
      evalRQ_toReal (by decide), qMul_toReal, piLoQ_toReal] at h
    exact h

lemma evalR_xForN_nonneg (n : ℕ) : 0 ≤ evalR (xForN n).toReal := by
  unfold xForN
  split_ifs
  · rw [← evalRQ_toReal (by decide)]; simpa [Q.toReal] using qLe_sound (a := ⟨0, 1⟩) (by decide) (evalRQ_d (by decide)) (by decide)
  · rw [← evalRQ_toReal (by decide)]; simpa [Q.toReal] using qLe_sound (a := ⟨0, 1⟩) (by decide) (evalRQ_d (by decide)) (by decide)
  · rw [← evalRQ_toReal (by decide)]; simpa [Q.toReal] using qLe_sound (a := ⟨0, 1⟩) (by decide) (evalRQ_d (by decide)) (by decide)
  · rw [← evalRQ_toReal (by decide)]; simpa [Q.toReal] using qLe_sound (a := ⟨0, 1⟩) (by decide) (evalRQ_d (by decide)) (by decide)

def ceilSqrtDec (v : Q) (k : ℕ) : Q :=
  let s : ℕ := 10 ^ k
  let s2 : ℕ := s * s
  let q := (v.n.toNat * s2 + v.d - 1) / v.d
  ⟨(ceilSqrtNat 34 (10 ^ 10) q : ℤ), s⟩

def checkDeg (n : ℕ) : Bool :=
  let (k, r, s, H, gam) := paramsForN n
  let mN := n - k
  let m : Q := qOfNat mN
  let a : Q := ⟨(n - 1 : ℕ), mN⟩
  let phiLo := qDivPos piLoQ (qOfNat (2 * k))
  let phiHi := qDivPos piHiQ (qOfNat (2 * k))
  let slo := qSub phiLo (qDivPos (qPow phiLo 3) ⟨6, 1⟩)
  let shi := qAdd (qSub phiHi (qDivPos (qPow phiHi 3) ⟨8, 1⟩)) (qDivPos (qPow phiHi 5) ⟨384, 1⟩)
  let clo := qSub ⟨1, 1⟩ (qDivPos (qPow phiHi 2) ⟨2, 1⟩)
  let al := upDecQ (qSub (qDivPos ⟨1, 1⟩ (qMul (qOfNat k) slo)) (qDivPos ⟨2, 1⟩ piHiQ)) 10
  let be := upDecQ (qSub (qDivPos ⟨2, 1⟩ piLoQ) (qDivPos clo (qMul (qOfNat k) shi))) 10
  let p95 := powSci 95 117 n true
  let Ehi := upDecQ (qMul (qMul (qMul ⟨2, 1⟩ piHiQ) m)
    (qAdd al (qMul (qMul (qDivPos ⟨4, 1⟩ (qOfNat (2 * n - 1))) be) p95.toQ))) 10
  let A := upDecQ (qDivPos ⟨4, 5⟩ (qSub ⟨913, 500⟩ Ehi)) 9
  let S := upDecQ (qMul ⟨1000, 433⟩ A) 9
  let D := upDecQ (qDivPos (qAdd S A) (qOfNat (mN - 1))) 9
  let w := qDivPos S m
  let q := qDivPos w r
  let x := xForN n
  let u := qAdd r H
  let p2 := qAdd (qMul A A) (qMul (qSub S A) D)
  let g2 := upDecQ (qDivPos p2 ⟨2, 1⟩) 10
  let g3 := upDecQ (qDivPos (qAdd (qPow A 3) (qMul (qSub S A) (qPow D 2))) ⟨3, 1⟩) 10
  let g4 := upDecQ (qDivPos (qAdd (qAdd (qMul p2 g2) (qPow A 4)) (qMul (qSub S A) (qPow D 3))) ⟨4, 1⟩) 10
  let chi := chiForN n
  let Srat := upDecQ (qDivPos (qAdd (qMul ⟨2, 1⟩ S) ⟨4, 5⟩) (qMul piLoQ H)) 10
  let v2 := qAdd (qAdd (qMul s s) (qMul H H)) (qDivPos p2 m)
  let uB := ceilSqrtDec v2 9
  let B := powSciQ uB mN true
  let hw := qAdd H w
  let hw_mk := powSciQ hw mN true
  let sSci := ratToSci s.n.toNat s.d true
  let s2Sci := ratToSci (2 * s.n.toNat) s.d true
  let hSci := ratToSci H.n.toNat H.d true
  let uSci := ratToSci u.n.toNat u.d true
  let hwSci := ratToSci hw.n.toNat hw.d true
  let gh := qMul gam H
  let invGH := ratToSci gh.d gh.n.toNat true
  let V0 := sciMul ⟨2, 0, 0⟩ (v0SumSci n k sSci s2Sci hSci uSci hwSci invGH hw_mk B k) true
  let ar := qDivPos a r
  let oneSubADr := qSub ⟨1, 1⟩ (qMul ar D)
  let yExact := qSub (qMul ar A) (qDivPos (qMul (qMul (qSub S A) D) (qPow ar 2)) (qMul ⟨2, 1⟩ oneSubADr))
  let y := dnDecQ yExact 10
  let expLo :=
    qAdd (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ y) (qDivPos (qPow y 2) ⟨2, 1⟩))
      (qDivPos (qPow y 3) ⟨6, 1⟩)) (qDivPos (qPow y 4) ⟨24, 1⟩)) (qDivPos (qPow y 5) ⟨120, 1⟩)
  let q1_hi := powSciQ (qAdd ⟨1, 1⟩ q) (n - 1) true
  let aq := qMul a q
  let q2_lo := powSciQ (qAdd ⟨1, 1⟩ aq) mN false
  let termZ (gj : Q) (j : ℕ) : Q :=
    qMul (qDivPos gj (qPow r j)) (qAbs (qSub ⟨chooseFast (n - 1) j, chooseFast mN j⟩ (qPow a j)))
  let sub1 := qAdd (qAdd (termZ g2 2) (termZ g3 3)) (termZ g4 4)
  let s1 := qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - 1) 1)) q))
    (qMul (qOfNat (chooseFast (n - 1) 2)) (qPow q 2)))
    (qMul (qOfNat (chooseFast (n - 1) 3)) (qPow q 3)))
    (qMul (qOfNat (chooseFast (n - 1) 4)) (qPow q 4))
  let s2 := qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast mN 1)) aq))
    (qMul (qOfNat (chooseFast mN 2)) (qPow aq 2)))
    (qMul (qOfNat (chooseFast mN 3)) (qPow aq 3)))
    (qMul (qOfNat (chooseFast mN 4)) (qPow aq 4))
  let Z_avail := qSub (qMul (qSub ⟨1, 1⟩ (qMul ar A)) expLo)
    (qSub (qAdd sub1 (qSub q1_hi.toQ s1)) (qSub q2_lo.toQ s2))
  let Z := dnDecQ Z_avail 9
  let rn1_lo := powSciQ r (n - 1) false
  let rw_hi := powSciQ (qAdd r w) (n - 1) true
  let rn4_lo := powSciQ r (n - 4) false
  let w2 := qSub (qPow w 2) (qDivPos g2 (qOfNat (chooseFast mN 2)))
  let w3 := qSub (qPow w 3) (qDivPos g3 (qOfNat (chooseFast mN 3)))
  let w4 := qSub (qPow w 4) (qDivPos g4 (qOfNat (chooseFast mN 4)))
  let subY :=
    qAdd (qAdd
      (qMul (qMul (qMul ⟨2, n⟩ (qOfNat (chooseFast n 2))) w2) (qMul rn4_lo.toQ (qPow r 2)))
      (qMul (qMul (qMul ⟨3, n⟩ (qOfNat (chooseFast n 3))) w3) (qMul rn4_lo.toQ r)))
      (qMul (qMul (qMul ⟨4, n⟩ (qOfNat (chooseFast n 4))) w4) rn4_lo.toQ)
  let Y0_hi := qAdd (qSub (qMul w (qSub rw_hi.toQ (qMul rn4_lo.toQ (qPow r 3)))) subY)
    (qMul (qMul r (qAdd ⟨1, 1⟩ ⟨1, n⟩)) V0.toQ)
  decide (7 ≤ k) && decide (k + 21 ≤ n) && decide (k < 64) &&
  qLt ⟨0, 1⟩ r && qLt ⟨0, 1⟩ s && qLt ⟨0, 1⟩ H &&
  qLt ⟨0, 1⟩ gam && qLt gam ⟨1, 1⟩ && qLt ⟨0, 1⟩ a &&
  qLt ⟨0, 1⟩ A && qLe A S && qLe ⟨0, 1⟩ D &&
  qLe ⟨0, 1⟩ uB && qLt ⟨0, 1⟩ Z &&
  qLt (qMul a A) r && qLt (qMul a D) r &&
  qEq x (qDivPos H s) &&
  qLe phiHi ⟨1, 1⟩ && qLt ⟨0, 1⟩ slo && qLt ⟨0, 1⟩ shi && qLt ⟨0, 1⟩ clo &&
  qLe ⟨0, 1⟩ al && qLe ⟨0, 1⟩ be && qLt Ehi ⟨913, 500⟩ &&
  qLe (qAdd ⟨4, 5⟩ (qMul A Ehi)) (qMul ⟨913, 500⟩ A) &&
  qLe (qMul ⟨1000, 433⟩ A) S &&
  qLe (qDivPos (qAdd S A) (qOfNat (mN - 1))) D &&
  qLe (qDivPos p2 ⟨2, 1⟩) g2 &&
  qLe (qDivPos (qAdd (qPow A 3) (qMul (qSub S A) (qPow D 2))) ⟨3, 1⟩) g3 &&
  qLe (qDivPos (qAdd (qAdd (qMul p2 g2) (qPow A 4)) (qMul (qSub S A) (qPow D 3))) ⟨4, 1⟩) g4 &&
  qLe x ⟨16, 15⟩ &&
  qLt (qDivPos (qAdd (qMul m chi) Srat) (qSub ⟨1, 1⟩ gam)) (qOfNat (n - 2 * k - 1)) &&
  qLe v2 (qMul uB uB) &&
  qLe ⟨0, 1⟩ y && qLe Z Z_avail &&
  qLt V0.toQ (qMul (qMul (qOfNat n) rn1_lo.toQ) Z) &&
  qLe ⟨0, 1⟩ w2 && qLe ⟨0, 1⟩ w3 && qLe ⟨0, 1⟩ w4 &&
  qLt Y0_hi ⟨1, 1⟩

lemma paramsForN_d (n : ℕ) :
    let (_, r, s, H, gam) := paramsForN n
    0 < r.d ∧ 0 < s.d ∧ 0 < H.d ∧ 0 < gam.d := by
  unfold paramsForN
  split_ifs <;> exact ⟨by decide, by decide, by decide, by decide⟩

lemma xForN_d (n : ℕ) : 0 < (xForN n).d := by
  unfold xForN; split_ifs <;> decide

lemma chiForN_d (n : ℕ) : 0 < (chiForN n).d := by
  unfold chiForN chi1 chi2 chi3 chi4
  split_ifs <;> exact upDecQ_d _ _


-- Modular soundness helper for Z bound (plain variables, no nested let-expansion)
set_option maxHeartbeats 800000 in
lemma z_bound_step {n k : ℕ} {aQ AQ SQ DQ rQ qQ g2Q g3Q g4Q yQ ZQ : Q} {q1_hi q2_lo : Sci}
    (_h28 : 28 ≤ n) (_h255 : n ≤ 255) (hk21 : k + 21 ≤ n)
    (had : 0 < aQ.d) (hAd : 0 < AQ.d) (_hSd : 0 < SQ.d) (_hDd : 0 < DQ.d)
    (hrd : 0 < rQ.d) (hrn : 0 < rQ.n) (hqd : 0 < qQ.d)
    (hg2d : 0 < g2Q.d) (hg3d : 0 < g3Q.d) (hg4d : 0 < g4Q.d)
    (hyd : 0 < yQ.d) (hZd : 0 < ZQ.d)
    (hr_pos : 0 < rQ.toReal) (haAr : aQ.toReal * AQ.toReal < rQ.toReal)
    (_haDr : aQ.toReal * DQ.toReal < rQ.toReal)
    (hy_nn : 0 ≤ yQ.toReal)
    (hy_le : yQ.toReal ≤ aQ.toReal * AQ.toReal / rQ.toReal -
      (SQ.toReal - AQ.toReal) * DQ.toReal * (aQ.toReal / rQ.toReal) ^ 2 /
        (2 * (1 - aQ.toReal * DQ.toReal / rQ.toReal)))
    (hq1_ge : (1 + qQ.toReal) ^ (n - 1) ≤ q1_hi.toReal)
    (hq2_le : q2_lo.toReal ≤ (1 + aQ.toReal * qQ.toReal) ^ (n - k))
    (hZb : qLe ZQ (qSub (qMul (qSub ⟨1, 1⟩ (qMul (qDivPos aQ rQ) AQ))
      (qAdd (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ yQ) (qDivPos (qPow yQ 2) ⟨2, 1⟩))
        (qDivPos (qPow yQ 3) ⟨6, 1⟩)) (qDivPos (qPow yQ 4) ⟨24, 1⟩)) (qDivPos (qPow yQ 5) ⟨120, 1⟩)))
      (qSub (qAdd (qAdd (qAdd
        (qMul (qDivPos g2Q (qPow rQ 2)) (qAbs (qSub ⟨chooseFast (n - 1) 2, chooseFast (n - k) 2⟩ (qPow aQ 2))))
        (qMul (qDivPos g3Q (qPow rQ 3)) (qAbs (qSub ⟨chooseFast (n - 1) 3, chooseFast (n - k) 3⟩ (qPow aQ 3)))))
        (qMul (qDivPos g4Q (qPow rQ 4)) (qAbs (qSub ⟨chooseFast (n - 1) 4, chooseFast (n - k) 4⟩ (qPow aQ 4)))))
        (qSub q1_hi.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - 1) 1)) qQ))
          (qMul (qOfNat (chooseFast (n - 1) 2)) (qPow qQ 2)))
          (qMul (qOfNat (chooseFast (n - 1) 3)) (qPow qQ 3)))
          (qMul (qOfNat (chooseFast (n - 1) 4)) (qPow qQ 4)))))
        (qSub q2_lo.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - k) 1)) (qMul aQ qQ)))
          (qMul (qOfNat (chooseFast (n - k) 2)) (qPow (qMul aQ qQ) 2)))
          (qMul (qOfNat (chooseFast (n - k) 3)) (qPow (qMul aQ qQ) 3)))
          (qMul (qOfNat (chooseFast (n - k) 4)) (qPow (qMul aQ qQ) 4)))))) = true) :
    ZQ.toReal ≤ (1 - aQ.toReal * AQ.toReal / rQ.toReal) *
      Real.exp (aQ.toReal * AQ.toReal / rQ.toReal -
        (SQ.toReal - AQ.toReal) * DQ.toReal * (aQ.toReal / rQ.toReal) ^ 2 /
          (2 * (1 - aQ.toReal * DQ.toReal / rQ.toReal))) -
      ((∑ j ∈ Icc (2 : ℕ) 4, (if j = 2 then g2Q.toReal else if j = 3 then g3Q.toReal else g4Q.toReal) / rQ.toReal ^ j *
          |((n - 1).choose j : ℝ) / (n - k).choose j - aQ.toReal ^ j|) +
       ((1 + qQ.toReal) ^ (n - 1) - ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * qQ.toReal ^ j) -
       ((1 + aQ.toReal * qQ.toReal) ^ (n - k) - ∑ j ∈ range 5, ((n - k).choose j : ℝ) * (aQ.toReal * qQ.toReal) ^ j)) := by
  have har_d : 0 < (qDivPos aQ rQ).d := qDivPos_d had hrn
  have har_R : (qDivPos aQ rQ).toReal = aQ.toReal / rQ.toReal := qDivPos_toReal had hrd hrn
  have haq_d : 0 < (qMul aQ qQ).d := qMul_d had hqd
  have hcm2 : 0 < chooseFast (n - k) 2 := by rw [chooseFast_eq]; exact Nat.choose_pos (by omega)
  have hcm3 : 0 < chooseFast (n - k) 3 := by rw [chooseFast_eq]; exact Nat.choose_pos (by omega)
  have hcm4 : 0 < chooseFast (n - k) 4 := by rw [chooseFast_eq]; exact Nat.choose_pos (by omega)
  have hrp2_n : 0 < (qPow rQ 2).n := by simp [qPow, qMul]; positivity
  have hrp3_n : 0 < (qPow rQ 3).n := by simp [qPow, qMul]; positivity
  have hrp4_n : 0 < (qPow rQ 4).n := by simp [qPow, qMul]; positivity
  have h1d : 0 < (⟨1, 1⟩ : Q).d := Nat.zero_lt_one
  have h2n : 0 < (⟨2, 1⟩ : Q).n := by decide
  have h6n : 0 < (⟨6, 1⟩ : Q).n := by decide
  have h24n : 0 < (⟨24, 1⟩ : Q).n := by decide
  have h120n : 0 < (⟨120, 1⟩ : Q).n := by decide
  have hZav_d : 0 < (qSub (qMul (qSub ⟨1, 1⟩ (qMul (qDivPos aQ rQ) AQ))
      (qAdd (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ yQ) (qDivPos (qPow yQ 2) ⟨2, 1⟩))
        (qDivPos (qPow yQ 3) ⟨6, 1⟩)) (qDivPos (qPow yQ 4) ⟨24, 1⟩)) (qDivPos (qPow yQ 5) ⟨120, 1⟩)))
      (qSub (qAdd (qAdd (qAdd
        (qMul (qDivPos g2Q (qPow rQ 2)) (qAbs (qSub ⟨chooseFast (n - 1) 2, chooseFast (n - k) 2⟩ (qPow aQ 2))))
        (qMul (qDivPos g3Q (qPow rQ 3)) (qAbs (qSub ⟨chooseFast (n - 1) 3, chooseFast (n - k) 3⟩ (qPow aQ 3)))))
        (qMul (qDivPos g4Q (qPow rQ 4)) (qAbs (qSub ⟨chooseFast (n - 1) 4, chooseFast (n - k) 4⟩ (qPow aQ 4)))))
        (qSub q1_hi.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - 1) 1)) qQ))
          (qMul (qOfNat (chooseFast (n - 1) 2)) (qPow qQ 2)))
          (qMul (qOfNat (chooseFast (n - 1) 3)) (qPow qQ 3)))
          (qMul (qOfNat (chooseFast (n - 1) 4)) (qPow qQ 4)))))
        (qSub q2_lo.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - k) 1)) (qMul aQ qQ)))
          (qMul (qOfNat (chooseFast (n - k) 2)) (qPow (qMul aQ qQ) 2)))
          (qMul (qOfNat (chooseFast (n - k) 3)) (qPow (qMul aQ qQ) 3)))
          (qMul (qOfNat (chooseFast (n - k) 4)) (qPow (qMul aQ qQ) 4)))))).d := by
    repeat first | exact h1d | exact h2n | exact h6n | exact h24n | exact h120n | exact hAd | exact hg2d | exact hg3d | exact hg4d | exact qOfNat_d _ | exact hqd | exact haq_d | exact had | exact hrd | exact hyd | exact q1_hi.toQ_d | exact q2_lo.toQ_d | exact hcm2 | exact hcm3 | exact hcm4 | exact hrp2_n | exact hrp3_n | exact hrp4_n | exact har_d | apply qSub_d | apply qAdd_d | apply qMul_d | apply qDivPos_d | apply qAbs_d | apply qPow_d
  have hZ_le := qLe_sound hZd hZav_d hZb
  have hexp_le : (1 + yQ.toReal + yQ.toReal ^ 2 / 2 + yQ.toReal ^ 3 / 6 + yQ.toReal ^ 4 / 24 + yQ.toReal ^ 5 / 120) ≤
      Real.exp (aQ.toReal * AQ.toReal / rQ.toReal -
        (SQ.toReal - AQ.toReal) * DQ.toReal * (aQ.toReal / rQ.toReal) ^ 2 /
          (2 * (1 - aQ.toReal * DQ.toReal / rQ.toReal))) :=
    (exp_taylor5_le hy_nn).trans (Real.exp_le_exp.mpr hy_le)
  have h1aAr : 0 < 1 - aQ.toReal * AQ.toReal / rQ.toReal := by
    have : aQ.toReal * AQ.toReal / rQ.toReal < 1 := (div_lt_one hr_pos).2 haAr; linarith
  have hexp_mul := mul_le_mul_of_nonneg_left hexp_le h1aAr.le
  have hIcc : ∀ f : ℕ → ℝ, ∑ j ∈ Icc (2 : ℕ) 4, f j = f 2 + f 3 + f 4 := fun f => by
    have : Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
    rw [this]; simp [Finset.sum_insert, add_assoc]
  have hRng5 : ∀ f : ℕ → ℝ, ∑ j ∈ range 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
    simp [Finset.sum_range_succ]
  rw [hIcc, hRng5, hRng5]
  have hZ_rhs :
      (qSub (qMul (qSub ⟨1, 1⟩ (qMul (qDivPos aQ rQ) AQ))
        (qAdd (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ yQ) (qDivPos (qPow yQ 2) ⟨2, 1⟩))
          (qDivPos (qPow yQ 3) ⟨6, 1⟩)) (qDivPos (qPow yQ 4) ⟨24, 1⟩)) (qDivPos (qPow yQ 5) ⟨120, 1⟩)))
        (qSub (qAdd (qAdd (qAdd
          (qMul (qDivPos g2Q (qPow rQ 2)) (qAbs (qSub ⟨chooseFast (n - 1) 2, chooseFast (n - k) 2⟩ (qPow aQ 2))))
          (qMul (qDivPos g3Q (qPow rQ 3)) (qAbs (qSub ⟨chooseFast (n - 1) 3, chooseFast (n - k) 3⟩ (qPow aQ 3)))))
          (qMul (qDivPos g4Q (qPow rQ 4)) (qAbs (qSub ⟨chooseFast (n - 1) 4, chooseFast (n - k) 4⟩ (qPow aQ 4)))))
          (qSub q1_hi.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - 1) 1)) qQ))
            (qMul (qOfNat (chooseFast (n - 1) 2)) (qPow qQ 2)))
            (qMul (qOfNat (chooseFast (n - 1) 3)) (qPow qQ 3)))
            (qMul (qOfNat (chooseFast (n - 1) 4)) (qPow qQ 4)))))
          (qSub q2_lo.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - k) 1)) (qMul aQ qQ)))
            (qMul (qOfNat (chooseFast (n - k) 2)) (qPow (qMul aQ qQ) 2)))
            (qMul (qOfNat (chooseFast (n - k) 3)) (qPow (qMul aQ qQ) 3)))
            (qMul (qOfNat (chooseFast (n - k) 4)) (qPow (qMul aQ qQ) 4)))))).toReal =
      (1 - aQ.toReal * AQ.toReal / rQ.toReal) *
        (1 + yQ.toReal + yQ.toReal ^ 2 / 2 + yQ.toReal ^ 3 / 6 + yQ.toReal ^ 4 / 24 + yQ.toReal ^ 5 / 120) -
        ((g2Q.toReal / rQ.toReal ^ 2 * |((n - 1).choose 2 : ℝ) / (n - k).choose 2 - aQ.toReal ^ 2| +
          g3Q.toReal / rQ.toReal ^ 3 * |((n - 1).choose 3 : ℝ) / (n - k).choose 3 - aQ.toReal ^ 3| +
          g4Q.toReal / rQ.toReal ^ 4 * |((n - 1).choose 4 : ℝ) / (n - k).choose 4 - aQ.toReal ^ 4|) +
         (q1_hi.toReal - (1 + ((n - 1).choose 1 : ℝ) * qQ.toReal + ((n - 1).choose 2 : ℝ) * qQ.toReal ^ 2 +
            ((n - 1).choose 3 : ℝ) * qQ.toReal ^ 3 + ((n - 1).choose 4 : ℝ) * qQ.toReal ^ 4)) -
         (q2_lo.toReal - (1 + ((n - k).choose 1 : ℝ) * (aQ.toReal * qQ.toReal) +
            ((n - k).choose 2 : ℝ) * (aQ.toReal * qQ.toReal) ^ 2 +
            ((n - k).choose 3 : ℝ) * (aQ.toReal * qQ.toReal) ^ 3 +
            ((n - k).choose 4 : ℝ) * (aQ.toReal * qQ.toReal) ^ 4))) := by
    rw [qSub_toReal, qMul_toReal, qSub_toReal, qMul_toReal,
      qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal,
      qDivPos_toReal (qPow_d hyd 2) (by decide) (by decide),
      qDivPos_toReal (qPow_d hyd 3) (by decide) (by decide),
      qDivPos_toReal (qPow_d hyd 4) (by decide) (by decide),
      qDivPos_toReal (qPow_d hyd 5) (by decide) (by decide),
      qSub_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal,
      qMul_toReal, qMul_toReal, qMul_toReal,
      qDivPos_toReal hg2d (qPow_d hrd 2) hrp2_n,
      qDivPos_toReal hg3d (qPow_d hrd 3) hrp3_n,
      qDivPos_toReal hg4d (qPow_d hrd 4) hrp4_n,
      qAbs_toReal (qSub_d hcm2 (qPow_d had 2)),
      qAbs_toReal (qSub_d hcm3 (qPow_d had 3)),
      qAbs_toReal (qSub_d hcm4 (qPow_d had 4)),
      qSub_toReal hcm2 (qPow_d had 2),
      qSub_toReal hcm3 (qPow_d had 3),
      qSub_toReal hcm4 (qPow_d had 4),
      qSub_toReal, qSub_toReal,
      qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal,
      qAdd_toReal, qAdd_toReal, qAdd_toReal, qAdd_toReal]
    · simp only [qMul_toReal, qPow_toReal, qOfNat_toReal, Sci.toQ_toReal, chooseFast_eq, har_R]
      simp only [Q.toReal, Int.cast_natCast, Int.cast_one, Int.cast_ofNat, Nat.cast_one, div_one]
      ring
    all_goals repeat first | exact h1d | exact h2n | exact h6n | exact h24n | exact h120n | exact hAd | exact hg2d | exact hg3d | exact hg4d | exact qOfNat_d _ | exact hqd | exact haq_d | exact had | exact hrd | exact hyd | exact q1_hi.toQ_d | exact q2_lo.toQ_d | exact hcm2 | exact hcm3 | exact hcm4 | exact hrp2_n | exact hrp3_n | exact hrp4_n | exact har_d | apply qSub_d | apply qAdd_d | apply qMul_d | apply qDivPos_d | apply qAbs_d | apply qPow_d
  rw [hZ_rhs] at hZ_le
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, pow_one, ↓reduceIte,
    show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
  linarith [hZ_le, hexp_mul, hq1_ge, hq2_le]

-- Modular soundness helper for Y0 bound (plain variables, no nested let-expansion)
lemma y0_bound_step {n k : ℕ} {rQ wQ g2Q g3Q g4Q : Q} {rw_hi rn4_lo V0S : Sci}
    (h28 : 28 ≤ n) (hk21 : k + 21 ≤ n)
    (hrd : 0 < rQ.d) (hwd : 0 < wQ.d) (hg2d : 0 < g2Q.d) (hg3d : 0 < g3Q.d) (hg4d : 0 < g4Q.d)
    (hr_pos : 0 < rQ.toReal) (hw_nn : 0 ≤ wQ.toReal)
    (hrw_ge : (rQ.toReal + wQ.toReal) ^ (n - 1) ≤ rw_hi.toReal)
    (hrn4_le : rn4_lo.toReal ≤ rQ.toReal ^ (n - 4))
    (hw2b : qLe ⟨0, 1⟩ (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))) = true)
    (hw3b : qLe ⟨0, 1⟩ (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))) = true)
    (hw4b : qLe ⟨0, 1⟩ (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))) = true)
    (hY0b : qLt (qAdd (qSub (qMul wQ (qSub rw_hi.toQ (qMul rn4_lo.toQ (qPow rQ 3))))
      (qAdd (qAdd
        (qMul (qMul (qMul ⟨2, n⟩ (qOfNat (chooseFast n 2))) (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))))
          (qMul rn4_lo.toQ (qPow rQ 2)))
        (qMul (qMul (qMul ⟨3, n⟩ (qOfNat (chooseFast n 3))) (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))))
          (qMul rn4_lo.toQ rQ)))
        (qMul (qMul (qMul ⟨4, n⟩ (qOfNat (chooseFast n 4))) (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))))
          rn4_lo.toQ)))
      (qMul (qMul rQ (qAdd ⟨1, 1⟩ ⟨1, n⟩)) V0S.toQ)) ⟨1, 1⟩ = true) :
    wQ.toReal * ((rQ.toReal + wQ.toReal) ^ (n - 1) - rQ.toReal ^ (n - 1)) -
      (∑ j ∈ Icc (2 : ℕ) 4, (j : ℝ) / n * (n.choose j : ℝ) *
        (wQ.toReal ^ j - (if j = 2 then g2Q.toReal else if j = 3 then g3Q.toReal else g4Q.toReal) / (n - k).choose j) *
        rQ.toReal ^ (n - j)) +
      rQ.toReal * (1 + 1 / (n : ℝ)) * V0S.toReal < 1 := by
  have hn_pos : 0 < n := by omega
  have h1d : 0 < (⟨1, 1⟩ : Q).d := Nat.zero_lt_one
  have hcm2 : 0 < chooseFast (n - k) 2 := by rw [chooseFast_eq]; exact Nat.choose_pos (by omega)
  have hcm3 : 0 < chooseFast (n - k) 3 := by rw [chooseFast_eq]; exact Nat.choose_pos (by omega)
  have hcm4 : 0 < chooseFast (n - k) 4 := by rw [chooseFast_eq]; exact Nat.choose_pos (by omega)
  have hw2_d : 0 < (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))).d :=
    qSub_d (qPow_d hwd 2) (qDivPos_d hg2d (qOfNat_n hcm2))
  have hw3_d : 0 < (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))).d :=
    qSub_d (qPow_d hwd 3) (qDivPos_d hg3d (qOfNat_n hcm3))
  have hw4_d : 0 < (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))).d :=
    qSub_d (qPow_d hwd 4) (qDivPos_d hg4d (qOfNat_n hcm4))
  have hw2_nn : 0 ≤ (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))).toReal := by
    simpa [Q.toReal] using qLe_sound (by decide) hw2_d hw2b
  have hw3_nn : 0 ≤ (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))).toReal := by
    simpa [Q.toReal] using qLe_sound (by decide) hw3_d hw3b
  have hw4_nn : 0 ≤ (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))).toReal := by
    simpa [Q.toReal] using qLe_sound (by decide) hw4_d hw4b
  have hw2_R : (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))).toReal =
      wQ.toReal ^ 2 - g2Q.toReal / ((n - k).choose 2 : ℝ) := by
    rw [qSub_toReal (qPow_d hwd 2) (qDivPos_d hg2d (qOfNat_n hcm2)),
      qPow_toReal, qDivPos_toReal hg2d (qOfNat_d _) (qOfNat_n hcm2), qOfNat_toReal, chooseFast_eq]
  have hw3_R : (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))).toReal =
      wQ.toReal ^ 3 - g3Q.toReal / ((n - k).choose 3 : ℝ) := by
    rw [qSub_toReal (qPow_d hwd 3) (qDivPos_d hg3d (qOfNat_n hcm3)),
      qPow_toReal, qDivPos_toReal hg3d (qOfNat_d _) (qOfNat_n hcm3), qOfNat_toReal, chooseFast_eq]
  have hw4_R : (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))).toReal =
      wQ.toReal ^ 4 - g4Q.toReal / ((n - k).choose 4 : ℝ) := by
    rw [qSub_toReal (qPow_d hwd 4) (qDivPos_d hg4d (qOfNat_n hcm4)),
      qPow_toReal, qDivPos_toReal hg4d (qOfNat_d _) (qOfNat_n hcm4), qOfNat_toReal, chooseFast_eq]
  have hY0_d : 0 < (qAdd (qSub (qMul wQ (qSub rw_hi.toQ (qMul rn4_lo.toQ (qPow rQ 3))))
      (qAdd (qAdd
        (qMul (qMul (qMul ⟨2, n⟩ (qOfNat (chooseFast n 2))) (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))))
          (qMul rn4_lo.toQ (qPow rQ 2)))
        (qMul (qMul (qMul ⟨3, n⟩ (qOfNat (chooseFast n 3))) (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))))
          (qMul rn4_lo.toQ rQ)))
        (qMul (qMul (qMul ⟨4, n⟩ (qOfNat (chooseFast n 4))) (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))))
          rn4_lo.toQ)))
      (qMul (qMul rQ (qAdd ⟨1, 1⟩ ⟨1, n⟩)) V0S.toQ)).d := by
    repeat first | exact h1d | exact hw2_d | exact hw3_d | exact hw4_d | exact hwd | exact rw_hi.toQ_d | exact rn4_lo.toQ_d | exact hrd | exact qOfNat_d _ | exact V0S.toQ_d | exact hn_pos | apply qAdd_d | apply qSub_d | apply qMul_d | apply qPow_d
  have hY0_lt1 : (qAdd (qSub (qMul wQ (qSub rw_hi.toQ (qMul rn4_lo.toQ (qPow rQ 3))))
      (qAdd (qAdd
        (qMul (qMul (qMul ⟨2, n⟩ (qOfNat (chooseFast n 2))) (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))))
          (qMul rn4_lo.toQ (qPow rQ 2)))
        (qMul (qMul (qMul ⟨3, n⟩ (qOfNat (chooseFast n 3))) (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))))
          (qMul rn4_lo.toQ rQ)))
        (qMul (qMul (qMul ⟨4, n⟩ (qOfNat (chooseFast n 4))) (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))))
          rn4_lo.toQ)))
      (qMul (qMul rQ (qAdd ⟨1, 1⟩ ⟨1, n⟩)) V0S.toQ)).toReal < 1 := by
    simpa [Q.toReal] using qLt_sound hY0_d (by decide) hY0b
  have hY0_R : (qAdd (qSub (qMul wQ (qSub rw_hi.toQ (qMul rn4_lo.toQ (qPow rQ 3))))
      (qAdd (qAdd
        (qMul (qMul (qMul ⟨2, n⟩ (qOfNat (chooseFast n 2))) (qSub (qPow wQ 2) (qDivPos g2Q (qOfNat (chooseFast (n - k) 2)))))
          (qMul rn4_lo.toQ (qPow rQ 2)))
        (qMul (qMul (qMul ⟨3, n⟩ (qOfNat (chooseFast n 3))) (qSub (qPow wQ 3) (qDivPos g3Q (qOfNat (chooseFast (n - k) 3)))))
          (qMul rn4_lo.toQ rQ)))
        (qMul (qMul (qMul ⟨4, n⟩ (qOfNat (chooseFast n 4))) (qSub (qPow wQ 4) (qDivPos g4Q (qOfNat (chooseFast (n - k) 4)))))
          rn4_lo.toQ)))
      (qMul (qMul rQ (qAdd ⟨1, 1⟩ ⟨1, n⟩)) V0S.toQ)).toReal =
      wQ.toReal * (rw_hi.toReal - rn4_lo.toReal * rQ.toReal ^ 3) -
        ((2 : ℝ) / (n : ℝ) * (n.choose 2 : ℝ) * (wQ.toReal ^ 2 - g2Q.toReal / ((n - k).choose 2 : ℝ)) * (rn4_lo.toReal * rQ.toReal ^ 2) +
         (3 : ℝ) / (n : ℝ) * (n.choose 3 : ℝ) * (wQ.toReal ^ 3 - g3Q.toReal / ((n - k).choose 3 : ℝ)) * (rn4_lo.toReal * rQ.toReal) +
         (4 : ℝ) / (n : ℝ) * (n.choose 4 : ℝ) * (wQ.toReal ^ 4 - g4Q.toReal / ((n - k).choose 4 : ℝ)) * rn4_lo.toReal) +
        rQ.toReal * (1 + 1 / (n : ℝ)) * V0S.toReal := by
    rw [qAdd_toReal, qSub_toReal, qMul_toReal, qSub_toReal, qAdd_toReal, qAdd_toReal]
    · simp only [qMul_toReal, hw2_R, hw3_R, hw4_R]
      simp only [qPow_toReal, qOfNat_toReal, Sci.toQ_toReal, chooseFast_eq]
      rw [qAdd_toReal h1d hn_pos]
      simp only [Q.toReal, Int.cast_ofNat, Int.cast_one, Nat.cast_one, div_one]
    all_goals repeat first | exact h1d | exact hw2_d | exact hw3_d | exact hw4_d | exact hwd | exact rw_hi.toQ_d | exact rn4_lo.toQ_d | exact hrd | exact qOfNat_d _ | exact V0S.toQ_d | exact hn_pos | apply qAdd_d | apply qSub_d | apply qMul_d | apply qPow_d
  rw [hY0_R] at hY0_lt1
  have hrn1_le : rn4_lo.toReal * rQ.toReal ^ 3 ≤ rQ.toReal ^ (n - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hrn4_le (pow_nonneg hr_pos.le 3)
    rwa [← pow_add, show (n - 4) + 3 = n - 1 by omega] at h1
  have hrn2_le : rn4_lo.toReal * rQ.toReal ^ 2 ≤ rQ.toReal ^ (n - 2) := by
    have h1 := mul_le_mul_of_nonneg_right hrn4_le (pow_nonneg hr_pos.le 2)
    rwa [← pow_add, show (n - 4) + 2 = n - 2 by omega] at h1
  have hrn3_le : rn4_lo.toReal * rQ.toReal ≤ rQ.toReal ^ (n - 3) := by
    have h1 := mul_le_mul_of_nonneg_right hrn4_le hr_pos.le
    rwa [← pow_succ, show (n - 4) + 1 = n - 3 by omega] at h1
  have hterm_w : wQ.toReal * ((rQ.toReal + wQ.toReal) ^ (n - 1) - rQ.toReal ^ (n - 1)) ≤
      wQ.toReal * (rw_hi.toReal - rn4_lo.toReal * rQ.toReal ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hw_nn
  rw [hw2_R] at hw2_nn; rw [hw3_R] at hw3_nn; rw [hw4_R] at hw4_nn
  have ht2 := mul_le_mul_of_nonneg_left hrn2_le
    (mul_nonneg (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)) (Nat.cast_nonneg (n.choose 2))) hw2_nn)
  have ht3 := mul_le_mul_of_nonneg_left hrn3_le
    (mul_nonneg (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg n)) (Nat.cast_nonneg (n.choose 3))) hw3_nn)
  have ht4 := mul_le_mul_of_nonneg_left hrn4_le
    (mul_nonneg (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg n)) (Nat.cast_nonneg (n.choose 4))) hw4_nn)
  have hIcc : ∀ f : ℕ → ℝ, ∑ j ∈ Icc (2 : ℕ) 4, f j = f 2 + f 3 + f 4 := fun f => by
    have : Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
    rw [this]; simp [Finset.sum_insert, add_assoc]
  rw [hIcc]
  simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
    Nat.cast_ofNat]
  linarith [hY0_lt1, hterm_w, ht2, ht3, ht4]

set_option maxHeartbeats 800000 in
lemma checkDeg_sound (n : ℕ) (h28 : 28 ≤ n) (h255 : n ≤ 255) (hchk : checkDeg n = true) :
    ∃ (k : ℕ) (r s H γ a A S D uB B V₀ Z : ℝ) (g : ℕ → ℝ),
    let m : ℝ := ((n - k : ℕ) : ℝ); let w := S / m; let q := w / r
    let x := H / s; let p₂ := A ^ 2 + (S - A) * D; let u := r + H
    7 ≤ k ∧ k + 21 ≤ n ∧ 0 < r ∧ 0 < s ∧ 0 < H ∧ 0 < γ ∧ γ < 1 ∧ 0 < a ∧ 0 < A ∧ A ≤ S ∧ 0 ≤ D ∧
    0 ≤ uB ∧ 0 ≤ V₀ ∧ 0 < Z ∧ a * A < r ∧ a * D < r ∧ a * m ≤ ((n - 1 : ℕ) : ℝ) ∧
    4 / 5 + A * (2 * Real.pi * m * (1 / (k * Real.sin (Real.pi / (2 * k))) - 2 / Real.pi +
      4 * (2 / Real.pi - 1 / (k * Real.tan (Real.pi / (2 * k)))) / (2 * n - 1) * (95 / 117 : ℝ) ^ n)) ≤ 913 / 500 * A ∧
    1000 / 433 * A ≤ S ∧ (S + A) / (m - 1) ≤ D ∧
    p₂ / 2 ≤ g 2 ∧ (A ^ 3 + (S - A) * D ^ 2) / 3 ≤ g 3 ∧ (p₂ * g 2 + A ^ 4 + (S - A) * D ^ 3) / 4 ≤ g 4 ∧
    (m * ((2 * x * Real.arctan x - Real.log (1 + x ^ 2)) / (Real.pi * x)) + (2 * S + 4 / 5) / (Real.pi * H)) / (1 - γ) <
      ((n - 2 * k - 1 : ℕ) : ℝ) ∧
    s ^ 2 + H ^ 2 + p₂ / m ≤ uB ^ 2 ∧ uB ^ (n - k) ≤ B ∧
    2 * ∑ j ∈ range k, ((n.factorial : ℝ) / (((n - k).factorial * j.factorial : ℕ) : ℝ) *
      (s ^ min (1 + j) (k - j) * (2 * s) ^ (k - j - min (1 + j) (k - j)) /
        ((∏ i ∈ range 5, (min ((j + 1) * 2 ^ i) (k + 1 - (j + 1) * 2 ^ i)).factorial : ℕ) : ℝ)) * B +
      (n.choose j : ℝ) * (H + w) ^ (n - j)) * (u ^ j / (γ * H) +
      ∑ i ∈ range (j / 2), 6 / (4 : ℝ) ^ (i + 1) * ((j.factorial : ℝ) / (j - 2 * (i + 1)).factorial) *
        H ^ (2 * i + 1) * u ^ (j - 2 * (i + 1))) ≤ V₀ ∧
    Z ≤ (1 - a * A / r) * Real.exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) -
      ((∑ j ∈ Icc (2 : ℕ) 4, g j / r ^ j * |((n - 1).choose j : ℝ) / (n - k).choose j - a ^ j|) +
       ((1 + q) ^ (n - 1) - ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * q ^ j) -
       ((1 + a * q) ^ (n - k) - ∑ j ∈ range 5, ((n - k).choose j : ℝ) * (a * q) ^ j)) ∧
    V₀ < n * r ^ (n - 1) * Z ∧
    w * ((r + w) ^ (n - 1) - r ^ (n - 1)) -
      (∑ j ∈ Icc (2 : ℕ) 4, (j : ℝ) / n * (n.choose j : ℝ) * (w ^ j - g j / (n - k).choose j) * r ^ (n - j)) +
      r * (1 + 1 / (n : ℝ)) * V₀ < 1 := by
  unfold checkDeg at hchk
  rcases hpd : paramsForN n with ⟨k, rQ, sQ, HQ, gamQ⟩
  have ⟨hrd, hsd, hHd, hgamd⟩ : 0 < rQ.d ∧ 0 < sQ.d ∧ 0 < HQ.d ∧ 0 < gamQ.d := by
    have := paramsForN_d n; rwa [hpd] at this
  rw [hpd] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk7, hk21⟩, hk64⟩,
      hr0b⟩, hs0b⟩, hH0b⟩, hgam0b⟩, hgam1b⟩, ha0b⟩,
      hA0b⟩, hASb⟩, hD0b⟩, huB0b⟩, hZ0b⟩,
      haArb⟩, haDrb⟩, hxEqb⟩,
      hphiHib⟩, hslob⟩, hshib⟩, hclob⟩,
      halb⟩, hbeb⟩, hEhib⟩, hAEb⟩,
      hAS2b⟩, hDb⟩, hg2b⟩, hg3b⟩, hg4b⟩,
      hx16b⟩, hchib⟩, huB2b⟩,
      hy0b⟩, hZb⟩, hVZb⟩,
      hw2b⟩, hw3b⟩, hw4b⟩, hY0b⟩
  set mN : ℕ := n - k
  have hmN_pos : 0 < mN := by omega
  set mQ : Q := qOfNat mN
  set aQ : Q := ⟨(n - 1 : ℕ), mN⟩
  set phiLo := qDivPos piLoQ (qOfNat (2 * k))
  set phiHi := qDivPos piHiQ (qOfNat (2 * k))
  set slo := qSub phiLo (qDivPos (qPow phiLo 3) ⟨6, 1⟩)
  set shi := qAdd (qSub phiHi (qDivPos (qPow phiHi 3) ⟨8, 1⟩)) (qDivPos (qPow phiHi 5) ⟨384, 1⟩)
  set clo := qSub ⟨1, 1⟩ (qDivPos (qPow phiHi 2) ⟨2, 1⟩)
  set alQ := upDecQ (qSub (qDivPos ⟨1, 1⟩ (qMul (qOfNat k) slo)) (qDivPos ⟨2, 1⟩ piHiQ)) 10
  set beQ := upDecQ (qSub (qDivPos ⟨2, 1⟩ piLoQ) (qDivPos clo (qMul (qOfNat k) shi))) 10
  set p95 := powSci 95 117 n true
  set EhiQ := upDecQ (qMul (qMul (qMul ⟨2, 1⟩ piHiQ) mQ)
    (qAdd alQ (qMul (qMul (qDivPos ⟨4, 1⟩ (qOfNat (2 * n - 1))) beQ) p95.toQ))) 10
  set AQ := upDecQ (qDivPos ⟨4, 5⟩ (qSub ⟨913, 500⟩ EhiQ)) 9
  set SQ := upDecQ (qMul ⟨1000, 433⟩ AQ) 9
  set DQ := upDecQ (qDivPos (qAdd SQ AQ) (qOfNat (mN - 1))) 9
  set wQ := qDivPos SQ mQ
  set qQ := qDivPos wQ rQ
  set xQ := xForN n
  set uQ := qAdd rQ HQ
  set p2Q := qAdd (qMul AQ AQ) (qMul (qSub SQ AQ) DQ)
  set g2Q := upDecQ (qDivPos p2Q ⟨2, 1⟩) 10
  set g3Q := upDecQ (qDivPos (qAdd (qPow AQ 3) (qMul (qSub SQ AQ) (qPow DQ 2))) ⟨3, 1⟩) 10
  set g4Q := upDecQ (qDivPos (qAdd (qAdd (qMul p2Q g2Q) (qPow AQ 4)) (qMul (qSub SQ AQ) (qPow DQ 3))) ⟨4, 1⟩) 10
  set chiQ := chiForN n
  set SratQ := upDecQ (qDivPos (qAdd (qMul ⟨2, 1⟩ SQ) ⟨4, 5⟩) (qMul piLoQ HQ)) 10
  set v2Q := qAdd (qAdd (qMul sQ sQ) (qMul HQ HQ)) (qDivPos p2Q mQ)
  set uBQ := ceilSqrtDec v2Q 9
  set BS := powSciQ uBQ mN true
  set hwQ := qAdd HQ wQ
  set hw_mk := powSciQ hwQ mN true
  set sSci := ratToSci sQ.n.toNat sQ.d true
  set s2Sci := ratToSci (2 * sQ.n.toNat) sQ.d true
  set hSci := ratToSci HQ.n.toNat HQ.d true
  set uSci := ratToSci uQ.n.toNat uQ.d true
  set hwSci := ratToSci hwQ.n.toNat hwQ.d true
  set ghQ := qMul gamQ HQ
  set invGH := ratToSci ghQ.d ghQ.n.toNat true
  set V0S := sciMul ⟨2, 0, 0⟩ (v0SumSci n k sSci s2Sci hSci uSci hwSci invGH hw_mk BS k) true
  set arQ := qDivPos aQ rQ
  set oneSubADrQ := qSub ⟨1, 1⟩ (qMul arQ DQ)
  set yExactQ := qSub (qMul arQ AQ) (qDivPos (qMul (qMul (qSub SQ AQ) DQ) (qPow arQ 2)) (qMul ⟨2, 1⟩ oneSubADrQ))
  set yQ := dnDecQ yExactQ 10
  set q1_hi := powSciQ (qAdd ⟨1, 1⟩ qQ) (n - 1) true
  set aqQ := qMul aQ qQ
  set q2_lo := powSciQ (qAdd ⟨1, 1⟩ aqQ) mN false
  set rn1_lo := powSciQ rQ (n - 1) false
  set rw_hi := powSciQ (qAdd rQ wQ) (n - 1) true
  set rn4_lo := powSciQ rQ (n - 4) false
  set ZQ := dnDecQ (qSub (qMul (qSub ⟨1, 1⟩ (qMul arQ AQ))
    (qAdd (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ yQ) (qDivPos (qPow yQ 2) ⟨2, 1⟩))
      (qDivPos (qPow yQ 3) ⟨6, 1⟩)) (qDivPos (qPow yQ 4) ⟨24, 1⟩)) (qDivPos (qPow yQ 5) ⟨120, 1⟩)))
    (qSub (qAdd (qAdd (qAdd
      (qMul (qDivPos g2Q (qPow rQ 2)) (qAbs (qSub ⟨chooseFast (n - 1) 2, chooseFast mN 2⟩ (qPow aQ 2))))
      (qMul (qDivPos g3Q (qPow rQ 3)) (qAbs (qSub ⟨chooseFast (n - 1) 3, chooseFast mN 3⟩ (qPow aQ 3)))))
      (qMul (qDivPos g4Q (qPow rQ 4)) (qAbs (qSub ⟨chooseFast (n - 1) 4, chooseFast mN 4⟩ (qPow aQ 4)))))
      (qSub q1_hi.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast (n - 1) 1)) qQ))
        (qMul (qOfNat (chooseFast (n - 1) 2)) (qPow qQ 2)))
        (qMul (qOfNat (chooseFast (n - 1) 3)) (qPow qQ 3)))
        (qMul (qOfNat (chooseFast (n - 1) 4)) (qPow qQ 4)))))
      (qSub q2_lo.toQ (qAdd (qAdd (qAdd (qAdd ⟨1, 1⟩ (qMul (qOfNat (chooseFast mN 1)) aqQ))
        (qMul (qOfNat (chooseFast mN 2)) (qPow aqQ 2)))
        (qMul (qOfNat (chooseFast mN 3)) (qPow aqQ 3)))
        (qMul (qOfNat (chooseFast mN 4)) (qPow aqQ 4)))))) 9
  have hr_pos : 0 < rQ.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hrd hr0b
  have hs_pos : 0 < sQ.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hsd hs0b
  have hH_pos : 0 < HQ.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hHd hH0b
  have hgam_pos : 0 < gamQ.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hgamd hgam0b
  have hgam_lt1 : gamQ.toReal < 1 := by simpa [Q.toReal] using qLt_sound hgamd (by decide) hgam1b
  have ha_pos : 0 < aQ.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hmN_pos ha0b
  have hA_pos : 0 < AQ.toReal := by simpa [Q.toReal] using qLt_sound (by decide) (upDecQ_d _ _) hA0b
  have hAS : AQ.toReal ≤ SQ.toReal := qLe_sound (upDecQ_d _ _) (upDecQ_d _ _) hASb
  have hS_pos : 0 < SQ.toReal := lt_of_lt_of_le hA_pos hAS
  have h1d : 0 < (⟨1, 1⟩ : Q).d := Nat.zero_lt_one
  have hD_nn : 0 ≤ DQ.toReal := by simpa [Q.toReal] using qLe_sound (by decide) (upDecQ_d _ _) hD0b
  have huB_d : 0 < uBQ.d := pow_pos (by decide : 0 < 10) 9
  have huB_nn : 0 ≤ uBQ.toReal := by simpa [Q.toReal] using qLe_sound (by decide) huB_d huB0b
  have hZ_pos : 0 < ZQ.toReal := by simpa [Q.toReal] using qLt_sound (by decide) (dnDecQ_d _ _) hZ0b
  have haAr : aQ.toReal * AQ.toReal < rQ.toReal := by
    have := qLt_sound (qMul_d hmN_pos (upDecQ_d _ _)) hrd haArb
    rwa [qMul_toReal] at this
  have haDr : aQ.toReal * DQ.toReal < rQ.toReal := by
    have := qLt_sound (qMul_d hmN_pos (upDecQ_d _ _)) hrd haDrb
    rwa [qMul_toReal] at this
  have hrn_pos : 0 < rQ.n := qLt_zero_n hr0b
  have hsn_pos : 0 < sQ.n := qLt_zero_n hs0b
  have hHn_pos : 0 < HQ.n := qLt_zero_n hH0b
  have hgamn_pos : 0 < gamQ.n := qLt_zero_n hgam0b
  have huBn_nn : 0 ≤ uBQ.n := qLe_zero_n huB0b
  have hphiLo_d : 0 < phiLo.d := qDivPos_d (by decide) (qOfNat_n (by omega))
  have hphiHi_d : 0 < phiHi.d := qDivPos_d (by decide) (qOfNat_n (by omega))
  have hslo_d : 0 < slo.d := qSub_d hphiLo_d (qDivPos_d (qPow_d hphiLo_d 3) (by decide))
  have hshi_d : 0 < shi.d := qAdd_d (qSub_d hphiHi_d (qDivPos_d (qPow_d hphiHi_d 3) (by decide)))
    (qDivPos_d (qPow_d hphiHi_d 5) (by decide))
  have hclo_d : 0 < clo.d := qSub_d (by decide) (qDivPos_d (qPow_d hphiHi_d 2) (by decide))
  have hslo_n : 0 < slo.n := qLt_zero_n hslob
  have hshi_n : 0 < shi.n := qLt_zero_n hshib
  have hphiLo_R : phiLo.toReal = (3141592653589793 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) := by
    rw [qDivPos_toReal (by decide) (qOfNat_d _) (qOfNat_n (by omega)), piLoQ_toReal, qOfNat_toReal]
    push_cast; rfl
  have hphiHi_R : phiHi.toReal = (3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) := by
    rw [qDivPos_toReal (by decide) (qOfNat_d _) (qOfNat_n (by omega)), piHiQ_toReal, qOfNat_toReal]
    push_cast; rfl
  have hslo_R : slo.toReal = (3141592653589793 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) -
      ((3141592653589793 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 3 / 6 := by
    rw [qSub_toReal hphiLo_d (qDivPos_d (qPow_d hphiLo_d 3) (by decide)),
      qDivPos_toReal (qPow_d hphiLo_d 3) (by decide) (by decide), qPow_toReal, hphiLo_R]
    simp [Q.toReal]
  have hshi_R : shi.toReal = (3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) -
      ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 3 / 8 +
      ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 5 / 384 := by
    rw [qAdd_toReal (qSub_d hphiHi_d (qDivPos_d (qPow_d hphiHi_d 3) (by decide)))
      (qDivPos_d (qPow_d hphiHi_d 5) (by decide)),
      qSub_toReal hphiHi_d (qDivPos_d (qPow_d hphiHi_d 3) (by decide)),
      qDivPos_toReal (qPow_d hphiHi_d 3) (by decide) (by decide),
      qDivPos_toReal (qPow_d hphiHi_d 5) (by decide) (by decide),
      qPow_toReal, qPow_toReal, hphiHi_R]
    simp [Q.toReal]
  have hclo_R : clo.toReal = 1 - ((3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ))) ^ 2 / 2 := by
    rw [qSub_toReal (by decide) (qDivPos_d (qPow_d hphiHi_d 2) (by decide)),
      qDivPos_toReal (qPow_d hphiHi_d 2) (by decide) (by decide), qPow_toReal, hphiHi_R]
    simp [Q.toReal]
  refine ⟨k, rQ.toReal, sQ.toReal, HQ.toReal, gamQ.toReal, aQ.toReal, AQ.toReal, SQ.toReal, DQ.toReal,
    uBQ.toReal, BS.toReal, V0S.toReal, ZQ.toReal,
    fun j => if j = 2 then g2Q.toReal else if j = 3 then g3Q.toReal else g4Q.toReal, ?_⟩
  dsimp only
  have hm_eq : ((n - k : ℕ) : ℝ) = mQ.toReal := by simp [mQ, mN, qOfNat_toReal]
  have hw_d : 0 < wQ.d := qDivPos_d (upDecQ_d _ _) (qOfNat_n (by omega))
  have hw_R : wQ.toReal = SQ.toReal / ((n - k : ℕ) : ℝ) := by
    rw [qDivPos_toReal (upDecQ_d _ _) (qOfNat_d _) (qOfNat_n (by omega)), ← hm_eq]
  have hq_d : 0 < qQ.d := qDivPos_d hw_d hrn_pos
  have hq_R : qQ.toReal = (SQ.toReal / ((n - k : ℕ) : ℝ)) / rQ.toReal := by
    rw [qDivPos_toReal hw_d hrd hrn_pos, hw_R]
  have hx_R : xQ.toReal = HQ.toReal / sQ.toReal := by
    have h1 := qEq_sound (xForN_d n) (qDivPos_d hHd hsn_pos) hxEqb
    rwa [qDivPos_toReal hHd hsd hsn_pos] at h1
  have hu_d : 0 < uQ.d := qAdd_d hrd hHd
  have hu_R : uQ.toReal = rQ.toReal + HQ.toReal := qAdd_toReal hrd hHd
  have hp2_d : 0 < p2Q.d := qAdd_d (qMul_d (upDecQ_d _ _) (upDecQ_d _ _))
    (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (upDecQ_d _ _))
  have hp2_R : p2Q.toReal = AQ.toReal ^ 2 + (SQ.toReal - AQ.toReal) * DQ.toReal := by
    rw [qAdd_toReal (qMul_d (upDecQ_d _ _) (upDecQ_d _ _))
      (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (upDecQ_d _ _)),
      qMul_toReal, qMul_toReal, qSub_toReal (upDecQ_d _ _) (upDecQ_d _ _), sq]
  refine ⟨hk7, hk21, hr_pos, hs_pos, hH_pos, hgam_pos, hgam_lt1, ha_pos, hA_pos, hAS, hD_nn,
    huB_nn, Sci.toReal_nonneg V0S, hZ_pos, haAr, haDr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- a * m <= n - 1
    have hne : ((n - k : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmN_pos).ne'
    have : aQ.toReal * ((n - k : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      simp [aQ, Q.toReal, mN]
      field_simp [hne]
    exact le_of_eq this
  · -- energy_le
    have hphiHi1 : (3141592653589794 / 10 ^ 15 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
      rw [← hphiHi_R]; simpa [Q.toReal] using qLe_sound hphiHi_d (by decide) hphiHib
    have hslo_pos : 0 < slo.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hslo_d hslob
    have hshi_pos : 0 < shi.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hshi_d hshib
    have hclo_pos : 0 < clo.toReal := by simpa [Q.toReal] using qLt_sound (by decide) hclo_d hclob
    have hkslo_n : 0 < (qMul (qOfNat k) slo).n := mul_pos (qOfNat_n (by omega)) hslo_n
    have hkshi_n : 0 < (qMul (qOfNat k) shi).n := mul_pos (qOfNat_n (by omega)) hshi_n
    have hal_ge : 1 / ((k : ℝ) * slo.toReal) - 2 / (3141592653589794 / 10 ^ 15 : ℝ) ≤ alQ.toReal := by
      have h1 := upDecQ_ge (a := qSub (qDivPos ⟨1, 1⟩ (qMul (qOfNat k) slo)) (qDivPos ⟨2, 1⟩ piHiQ))
        (qSub_d (qDivPos_d (by decide) hkslo_n) (qDivPos_d (by decide) (by decide))) 10
      rw [qSub_toReal (qDivPos_d (by decide) hkslo_n) (qDivPos_d (by decide) (by decide)),
        qDivPos_toReal (by decide) (qMul_d (qOfNat_d k) hslo_d) hkslo_n,
        qDivPos_toReal (by decide) (by decide) (by decide),
        qMul_toReal, qOfNat_toReal, piHiQ_toReal] at h1
      simpa [Q.toReal, alQ] using h1
    have hbe_ge : 2 / (3141592653589793 / 10 ^ 15 : ℝ) - clo.toReal / ((k : ℝ) * shi.toReal) ≤ beQ.toReal := by
      have h1 := upDecQ_ge (a := qSub (qDivPos ⟨2, 1⟩ piLoQ) (qDivPos clo (qMul (qOfNat k) shi)))
        (qSub_d (qDivPos_d (by decide) (by decide)) (qDivPos_d hclo_d hkshi_n)) 10
      rw [qSub_toReal (qDivPos_d (by decide) (by decide)) (qDivPos_d hclo_d hkshi_n),
        qDivPos_toReal (by decide) (by decide) (by decide),
        qDivPos_toReal hclo_d (qMul_d (qOfNat_d k) hshi_d) hkshi_n,
        qMul_toReal, qOfNat_toReal, piLoQ_toReal] at h1
      simpa [Q.toReal, beQ] using h1
    have hp95_ge : (95 / 117 : ℝ) ^ n ≤ p95.toReal := by
      have hb := ratToSci_ge 95 117 (by decide)
      exact powSciFuel_ge 9 _ (95 / 117 : ℝ) n (by norm_num) (by simpa using hb) (by omega)
    have hal_nn : 0 ≤ alQ.toReal := by simpa [Q.toReal] using qLe_sound (by decide) (upDecQ_d _ _) halb
    have hbe_nn : 0 ≤ beQ.toReal := by simpa [Q.toReal] using qLe_sound (by decide) (upDecQ_d _ _) hbeb
    have hE_ge : 2 * (3141592653589794 / 10 ^ 15 : ℝ) * ((n - k : ℕ) : ℝ) *
        (alQ.toReal + 4 / (2 * (n : ℝ) - 1) * beQ.toReal * p95.toReal) ≤ EhiQ.toReal := by
      have h1 := upDecQ_ge (a := qMul (qMul (qMul ⟨2, 1⟩ piHiQ) mQ)
        (qAdd alQ (qMul (qMul (qDivPos ⟨4, 1⟩ (qOfNat (2 * n - 1))) beQ) p95.toQ)))
        (qMul_d (qMul_d (qMul_d (by decide) (by decide)) (qOfNat_d mN))
          (qAdd_d (upDecQ_d _ _) (qMul_d (qMul_d (qDivPos_d (by decide) (qOfNat_n (by omega))) (upDecQ_d _ _)) p95.toQ_d))) 10
      rw [qMul_toReal, qMul_toReal, qMul_toReal,
        qAdd_toReal (upDecQ_d _ _) (qMul_d (qMul_d (qDivPos_d (by decide) (qOfNat_n (by omega))) (upDecQ_d _ _)) p95.toQ_d),
        qMul_toReal, qMul_toReal,
        qDivPos_toReal (by decide) (qOfNat_d _) (qOfNat_n (by omega)),
        piHiQ_toReal, ← hm_eq, qOfNat_toReal, Sci.toQ_toReal] at h1
      have h2n1 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [h2n1] at h1
      simpa [Q.toReal, EhiQ] using h1
    have hAE : 4 / 5 + AQ.toReal * EhiQ.toReal ≤ 913 / 500 * AQ.toReal := by
      have h1 := qLe_sound (qAdd_d (by decide) (qMul_d (upDecQ_d _ _) (upDecQ_d _ _)))
        (qMul_d (by decide) (upDecQ_d _ _)) hAEb
      rw [qAdd_toReal (by decide) (qMul_d (upDecQ_d _ _) (upDecQ_d _ _)), qMul_toReal, qMul_toReal] at h1
      simpa [Q.toReal] using h1
    have h2n1_posR : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
      have h28R : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h28
      linarith
    exact energy_le (by omega) (Nat.cast_nonneg _) hA_pos.le hphiHi1
      (by rwa [← hslo_R]) (by rwa [← hshi_R]) (by rwa [← hclo_R])
      (by rwa [← hslo_R]) (by rwa [← hclo_R, ← hshi_R])
      hp95_ge (Sci.toReal_nonneg p95) hbe_nn hal_nn h2n1_posR hE_ge hAE
  · -- 1000 / 433 * A <= S
    have h1 := qLe_sound (qMul_d (by decide) (upDecQ_d _ _)) (upDecQ_d _ _) hAS2b
    rw [qMul_toReal] at h1; simpa [Q.toReal] using h1
  · -- (S + A) / (m - 1) <= D
    have h1 := qLe_sound (qDivPos_d (qAdd_d (upDecQ_d _ _) (upDecQ_d _ _)) (qOfNat_n (by omega))) (upDecQ_d _ _) hDb
    rw [qDivPos_toReal (qAdd_d (upDecQ_d _ _) (upDecQ_d _ _)) (qOfNat_d _) (qOfNat_n (by omega)),
      qAdd_toReal (upDecQ_d _ _) (upDecQ_d _ _), qOfNat_toReal] at h1
    have hm1 : ((mN - 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp [mN]
    rwa [hm1] at h1
  · -- p2 / 2 <= g 2
    have h1 := qLe_sound (qDivPos_d hp2_d (by decide)) (upDecQ_d _ _) hg2b
    rw [qDivPos_toReal hp2_d (by decide) (by decide), hp2_R] at h1
    simpa [Q.toReal] using h1
  · -- (A^3 + (S - A) * D^2) / 3 <= g 3
    have hnum_d : 0 < (qAdd (qPow AQ 3) (qMul (qSub SQ AQ) (qPow DQ 2))).d :=
      qAdd_d (qPow_d (upDecQ_d _ _) 3) (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (qPow_d (upDecQ_d _ _) 2))
    have h1 := qLe_sound (qDivPos_d hnum_d (by decide)) (upDecQ_d _ _) hg3b
    rw [qDivPos_toReal hnum_d (by decide) (by decide),
      qAdd_toReal (qPow_d (upDecQ_d _ _) 3) (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (qPow_d (upDecQ_d _ _) 2)),
      qPow_toReal, qMul_toReal, qSub_toReal (upDecQ_d _ _) (upDecQ_d _ _), qPow_toReal] at h1
    simpa [Q.toReal] using h1
  · -- (p2 * g 2 + A^4 + (S - A) * D^3) / 4 <= g 4
    have hnum_d : 0 < (qAdd (qAdd (qMul p2Q g2Q) (qPow AQ 4)) (qMul (qSub SQ AQ) (qPow DQ 3))).d :=
      qAdd_d (qAdd_d (qMul_d hp2_d (upDecQ_d _ _)) (qPow_d (upDecQ_d _ _) 4))
        (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (qPow_d (upDecQ_d _ _) 3))
    have h1 := qLe_sound (qDivPos_d hnum_d (by decide)) (upDecQ_d _ _) hg4b
    rw [qDivPos_toReal hnum_d (by decide) (by decide),
      qAdd_toReal (qAdd_d (qMul_d hp2_d (upDecQ_d _ _)) (qPow_d (upDecQ_d _ _) 4))
        (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (qPow_d (upDecQ_d _ _) 3)),
      qAdd_toReal (qMul_d hp2_d (upDecQ_d _ _)) (qPow_d (upDecQ_d _ _) 4),
      qMul_toReal, hp2_R, qPow_toReal, qMul_toReal, qSub_toReal (upDecQ_d _ _) (upDecQ_d _ _), qPow_toReal] at h1
    simpa [Q.toReal] using h1
  · -- chi_le
    have hx_pos : 0 < HQ.toReal / sQ.toReal := div_pos hH_pos hs_pos
    have hx16 : HQ.toReal / sQ.toReal ≤ (16 / 15 : ℝ) := by
      rw [← hx_R]
      simpa [Q.toReal] using qLe_sound (xForN_d n) (by decide) hx16b
    have hpiH_n : 0 < (qMul piLoQ HQ).n := mul_pos (by decide) hHn_pos
    have hSrat_ge : (2 * SQ.toReal + 4 / 5) / ((3141592653589793 / 10 ^ 15 : ℝ) * HQ.toReal) ≤ SratQ.toReal := by
      have h1 := upDecQ_ge (a := qDivPos (qAdd (qMul ⟨2, 1⟩ SQ) ⟨4, 5⟩) (qMul piLoQ HQ))
        (qDivPos_d (qAdd_d (qMul_d (by decide) (upDecQ_d _ _)) (by decide)) hpiH_n) 10
      rw [qDivPos_toReal (qAdd_d (qMul_d (by decide) (upDecQ_d _ _)) (by decide))
        (qMul_d (by decide) hHd) hpiH_n,
        qAdd_toReal (qMul_d (by decide) (upDecQ_d _ _)) (by decide),
        qMul_toReal, qMul_toReal, piLoQ_toReal] at h1
      simpa [Q.toReal, SratQ] using h1
    have h1mg_n : 0 < (qSub ⟨1, 1⟩ gamQ).n := by
      have hZ : gamQ.n * (1 : ℤ) < (1 : ℤ) * (gamQ.d : ℤ) := of_decide_eq_true hgam1b
      simp only [qSub]; omega
    have hfin : (((n - k : ℕ) : ℝ) * chiQ.toReal + SratQ.toReal) / (1 - gamQ.toReal) <
        ((n - 2 * k - 1 : ℕ) : ℝ) := by
      have h1 := qLt_sound (qDivPos_d (qAdd_d (qMul_d (qOfNat_d mN) (chiForN_d n)) (upDecQ_d _ _)) h1mg_n)
        (qOfNat_d _) hchib
      rw [qDivPos_toReal (qAdd_d (qMul_d (qOfNat_d mN) (chiForN_d n)) (upDecQ_d _ _))
        (qSub_d (by decide) hgamd) h1mg_n,
        qAdd_toReal (qMul_d (qOfNat_d mN) (chiForN_d n)) (upDecQ_d _ _),
        qMul_toReal, ← hm_eq, qSub_toReal (by decide) hgamd, qOfNat_toReal] at h1
      simpa [Q.toReal] using h1
    exact chi_le hx_pos hH_pos (Nat.cast_nonneg _) (by linarith) (by linarith)
      (by rw [← hx_R]; exact evalR_xForN_nonneg n)
      (two_mul_arctan_sub_log_le_evalR hx_pos.le hx16)
      (by rw [← hx_R]; exact chiForN_ge n)
      hSrat_ge hfin
  · -- s^2 + H^2 + p2 / m <= uB^2
    have h1 := qLe_sound (qAdd_d (qAdd_d (qMul_d hsd hsd) (qMul_d hHd hHd)) (qDivPos_d hp2_d (qOfNat_n (by omega))))
      (qMul_d huB_d huB_d) huB2b
    rw [qAdd_toReal (qAdd_d (qMul_d hsd hsd) (qMul_d hHd hHd)) (qDivPos_d hp2_d (qOfNat_n (by omega))),
      qAdd_toReal (qMul_d hsd hsd) (qMul_d hHd hHd),
      qMul_toReal, qMul_toReal, qMul_toReal,
      qDivPos_toReal hp2_d (qOfNat_d mN) (qOfNat_n (by omega)), hp2_R, ← hm_eq] at h1
    simpa [sq] using h1
  · -- uB ^ (n - k) <= B
    exact powSciQ_ge huB_d huBn_nn (by omega)
  · -- V0 bound
    have hhw_d : 0 < hwQ.d := qAdd_d hHd hw_d
    have hhw_R : hwQ.toReal = HQ.toReal + SQ.toReal / ((n - k : ℕ) : ℝ) := by
      rw [qAdd_toReal hHd hw_d, hw_R]
    have hhw_nn : 0 ≤ hwQ.n := by
      have h0 : 0 ≤ hwQ.toReal := by rw [hhw_R]; positivity
      have h1 : (0 : ℝ) ≤ (hwQ.n : ℝ) := by
        have := mul_nonneg h0 (Nat.cast_pos.mpr hhw_d).le
        rwa [Q.toReal, div_mul_cancel₀ _ (Nat.cast_pos.mpr hhw_d).ne'] at this
      exact_mod_cast h1
    have hhw_mk_ge : (HQ.toReal + SQ.toReal / ((n - k : ℕ) : ℝ)) ^ (n - k) ≤ hw_mk.toReal := by
      rw [← hhw_R]; exact powSciQ_ge hhw_d hhw_nn (by omega)
    have hs_ge : sQ.toReal ≤ sSci.toReal := by
      have h1 := ratToSci_ge sQ.n.toNat sQ.d hsd
      have heq : ((sQ.n.toNat : ℕ) : ℝ) = (sQ.n : ℝ) := by
        have : (sQ.n.toNat : ℤ) = sQ.n := Int.toNat_of_nonneg hsn_pos.le
        exact_mod_cast this
      simpa [Q.toReal, heq] using h1
    have hs2_ge : 2 * sQ.toReal ≤ s2Sci.toReal := by
      have h1 := ratToSci_ge (2 * sQ.n.toNat) sQ.d hsd
      have heq : ((sQ.n.toNat : ℕ) : ℝ) = (sQ.n : ℝ) := by
        have : (sQ.n.toNat : ℤ) = sQ.n := Int.toNat_of_nonneg hsn_pos.le
        exact_mod_cast this
      simpa [Q.toReal, Nat.cast_mul, heq, mul_div_assoc] using h1
    have hH_ge : HQ.toReal ≤ hSci.toReal := by
      have h1 := ratToSci_ge HQ.n.toNat HQ.d hHd
      have heq : ((HQ.n.toNat : ℕ) : ℝ) = (HQ.n : ℝ) := by
        have : (HQ.n.toNat : ℤ) = HQ.n := Int.toNat_of_nonneg hHn_pos.le
        exact_mod_cast this
      simpa [Q.toReal, heq] using h1
    have hu_n : 0 ≤ uQ.n := by
      have h0 : 0 ≤ uQ.toReal := by rw [hu_R]; linarith
      have h1 : (0 : ℝ) ≤ (uQ.n : ℝ) := by
        have := mul_nonneg h0 (Nat.cast_pos.mpr hu_d).le
        rwa [Q.toReal, div_mul_cancel₀ _ (Nat.cast_pos.mpr hu_d).ne'] at this
      exact_mod_cast h1
    have hu_ge : rQ.toReal + HQ.toReal ≤ uSci.toReal := by
      rw [← hu_R]
      have h1 := ratToSci_ge uQ.n.toNat uQ.d hu_d
      have heq : ((uQ.n.toNat : ℕ) : ℝ) = (uQ.n : ℝ) := by
        have : (uQ.n.toNat : ℤ) = uQ.n := Int.toNat_of_nonneg hu_n
        exact_mod_cast this
      simpa [Q.toReal, heq] using h1
    have hhw_ge : HQ.toReal + SQ.toReal / ((n - k : ℕ) : ℝ) ≤ hwSci.toReal := by
      rw [← hhw_R]
      have h1 := ratToSci_ge hwQ.n.toNat hwQ.d hhw_d
      have heq : ((hwQ.n.toNat : ℕ) : ℝ) = (hwQ.n : ℝ) := by
        have : (hwQ.n.toNat : ℤ) = hwQ.n := Int.toNat_of_nonneg hhw_nn
        exact_mod_cast this
      simpa [Q.toReal, heq] using h1
    have hgh_n : 0 < ghQ.n := mul_pos hgamn_pos hHn_pos
    have hinv_ge : 1 / (gamQ.toReal * HQ.toReal) ≤ invGH.toReal := by
      have h1 := ratToSci_ge ghQ.d ghQ.n.toNat (by omega)
      have heq : ((ghQ.n.toNat : ℕ) : ℝ) = (ghQ.n : ℝ) := by
        have : (ghQ.n.toNat : ℤ) = ghQ.n := Int.toNat_of_nonneg hgh_n.le
        exact_mod_cast this
      have hghR : gamQ.toReal * HQ.toReal = (ghQ.n : ℝ) / (ghQ.d : ℝ) := by
        rw [← qMul_toReal]; rfl
      rw [hghR, one_div_div]
      simpa [heq] using h1
    have hsum := v0SumSci_ge n k sQ.toReal HQ.toReal gamQ.toReal (rQ.toReal + HQ.toReal)
      (HQ.toReal + SQ.toReal / ((n - k : ℕ) : ℝ))
      sSci s2Sci hSci uSci hwSci invGH hw_mk BS
      (by omega) hk64 hs_pos.le hs_ge hs2_ge hH_pos.le hH_ge (mul_pos hgam_pos hH_pos) hinv_ge
      (by linarith) hu_ge (by positivity) hhw_ge hhw_mk_ge k le_rfl
    have h2 : (2 : ℝ) * (v0SumSci n k sSci s2Sci hSci uSci hwSci invGH hw_mk BS k).toReal ≤ V0S.toReal := by
      have := sciMul_ge ⟨2, 0, 0⟩ (v0SumSci n k sSci s2Sci hSci uSci hwSci invGH hw_mk BS k)
      simpa [Sci.toReal, V0S] using this
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans h2
  · -- Z bound via z_bound_step
    have har_d : 0 < arQ.d := qDivPos_d hmN_pos hrn_pos
    have har_R : arQ.toReal = aQ.toReal / rQ.toReal := qDivPos_toReal hmN_pos hrd hrn_pos
    have h1ADr_d : 0 < oneSubADrQ.d := qSub_d (by decide) (qMul_d har_d (upDecQ_d _ _))
    have h1ADr_R : oneSubADrQ.toReal = 1 - aQ.toReal * DQ.toReal / rQ.toReal := by
      rw [qSub_toReal (by decide) (qMul_d har_d (upDecQ_d _ _)), qMul_toReal, har_R]
      simp [Q.toReal]; ring
    have h1ADr_pos : 0 < oneSubADrQ.toReal := by
      rw [h1ADr_R]; have : aQ.toReal * DQ.toReal / rQ.toReal < 1 := (div_lt_one hr_pos).2 haDr; linarith
    have h1ADr_n : 0 < oneSubADrQ.n := by
      have : (0 : ℝ) < (oneSubADrQ.n : ℝ) := by
        have := mul_pos h1ADr_pos (Nat.cast_pos.mpr h1ADr_d)
        rwa [Q.toReal, div_mul_cancel₀ _ (Nat.cast_pos.mpr h1ADr_d).ne'] at this
      exact_mod_cast this
    have h2ADr_n : 0 < (qMul ⟨2, 1⟩ oneSubADrQ).n := mul_pos (by decide) h1ADr_n
    have hyExact_d : 0 < yExactQ.d := qSub_d (qMul_d har_d (upDecQ_d _ _))
      (qDivPos_d (qMul_d (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (upDecQ_d _ _)) (qPow_d har_d 2)) h2ADr_n)
    have hyExact_R : yExactQ.toReal = aQ.toReal * AQ.toReal / rQ.toReal -
        (SQ.toReal - AQ.toReal) * DQ.toReal * (aQ.toReal / rQ.toReal) ^ 2 /
          (2 * (1 - aQ.toReal * DQ.toReal / rQ.toReal)) := by
      rw [qSub_toReal (qMul_d har_d (upDecQ_d _ _))
        (qDivPos_d (qMul_d (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (upDecQ_d _ _)) (qPow_d har_d 2)) h2ADr_n),
        qMul_toReal,
        qDivPos_toReal (qMul_d (qMul_d (qSub_d (upDecQ_d _ _) (upDecQ_d _ _)) (upDecQ_d _ _)) (qPow_d har_d 2))
          (qMul_d (by decide) h1ADr_d) h2ADr_n,
        qMul_toReal, qMul_toReal, qSub_toReal (upDecQ_d _ _) (upDecQ_d _ _), qPow_toReal,
        qMul_toReal, har_R, h1ADr_R]
      simp [Q.toReal]; ring
    have hy_nn : 0 ≤ yQ.toReal := by simpa [Q.toReal] using qLe_sound (by decide) (dnDecQ_d _ _) hy0b
    have hy_le : yQ.toReal ≤ aQ.toReal * AQ.toReal / rQ.toReal -
        (SQ.toReal - AQ.toReal) * DQ.toReal * (aQ.toReal / rQ.toReal) ^ 2 /
          (2 * (1 - aQ.toReal * DQ.toReal / rQ.toReal)) := by
      rw [← hyExact_R]; exact dnDecQ_le hyExact_d 10
    have hq1_nn : 0 ≤ (qAdd ⟨1, 1⟩ qQ).n := by
      have h0 : 0 ≤ (qAdd ⟨1, 1⟩ qQ).toReal := by rw [qAdd_toReal h1d hq_d, hq_R]; simp [Q.toReal]; positivity
      have h1 : (0 : ℝ) ≤ ((qAdd ⟨1, 1⟩ qQ).n : ℝ) := by
        have := mul_nonneg h0 (Nat.cast_pos.mpr (qAdd_d h1d hq_d)).le
        rwa [Q.toReal, div_mul_cancel₀ _ (Nat.cast_pos.mpr (qAdd_d h1d hq_d)).ne'] at this
      exact_mod_cast h1
    have hq1_ge : (1 + qQ.toReal) ^ (n - 1) ≤ q1_hi.toReal := by
      have := powSciQ_ge (qAdd_d h1d hq_d) hq1_nn (e := n - 1) (by omega)
      rw [qAdd_toReal h1d hq_d] at this; simpa [Q.toReal] using this
    have haq_d : 0 < aqQ.d := qMul_d hmN_pos hq_d
    have hq2_nn : 0 ≤ (qAdd ⟨1, 1⟩ aqQ).n := by
      have h0 : 0 ≤ (qAdd ⟨1, 1⟩ aqQ).toReal := by
        rw [qAdd_toReal h1d haq_d, qMul_toReal, hq_R]; simp [Q.toReal]; positivity
      have h1 : (0 : ℝ) ≤ ((qAdd ⟨1, 1⟩ aqQ).n : ℝ) := by
        have := mul_nonneg h0 (Nat.cast_pos.mpr (qAdd_d h1d haq_d)).le
        rwa [Q.toReal, div_mul_cancel₀ _ (Nat.cast_pos.mpr (qAdd_d h1d haq_d)).ne'] at this
      exact_mod_cast h1
    have hq2_le : q2_lo.toReal ≤ (1 + aQ.toReal * qQ.toReal) ^ (n - k) := by
      have := powSciQ_le (qAdd_d h1d haq_d) hq2_nn (e := mN) (by omega)
      rw [qAdd_toReal h1d haq_d, qMul_toReal] at this; simpa [Q.toReal, mN] using this
    rw [← hq_R]
    exact z_bound_step h28 h255 hk21 hmN_pos (upDecQ_d _ _) (upDecQ_d _ _) (upDecQ_d _ _)
      hrd hrn_pos hq_d (upDecQ_d _ _) (upDecQ_d _ _) (upDecQ_d _ _) (dnDecQ_d _ _) (dnDecQ_d _ _)
      hr_pos haAr haDr hy_nn hy_le hq1_ge hq2_le hZb
  · -- V0 < n * r^(n-1) * Z
    have h1 := qLt_sound V0S.toQ_d (qMul_d (qMul_d (qOfNat_d n) rn1_lo.toQ_d) (dnDecQ_d _ _)) hVZb
    rw [Sci.toQ_toReal, qMul_toReal, qMul_toReal, qOfNat_toReal, Sci.toQ_toReal] at h1
    have hrn1 : rn1_lo.toReal ≤ rQ.toReal ^ (n - 1) := powSciQ_le hrd hrn_pos.le (by omega)
    have hmul : (n : ℝ) * rn1_lo.toReal * ZQ.toReal ≤ (n : ℝ) * rQ.toReal ^ (n - 1) * ZQ.toReal := by
      have := mul_le_mul_of_nonneg_left hrn1 (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_right this hZ_pos.le
    exact lt_of_lt_of_le h1 hmul
  · -- Y0 < 1 via y0_bound_step
    have hrw_nn : 0 ≤ (qAdd rQ wQ).n := by
      have h0 : 0 ≤ (qAdd rQ wQ).toReal := by rw [qAdd_toReal hrd hw_d, hw_R]; positivity
      have h1 : (0 : ℝ) ≤ ((qAdd rQ wQ).n : ℝ) := by
        have := mul_nonneg h0 (Nat.cast_pos.mpr (qAdd_d hrd hw_d)).le
        rwa [Q.toReal, div_mul_cancel₀ _ (Nat.cast_pos.mpr (qAdd_d hrd hw_d)).ne'] at this
      exact_mod_cast h1
    have hrw_ge : (rQ.toReal + wQ.toReal) ^ (n - 1) ≤ rw_hi.toReal := by
      have := powSciQ_ge (qAdd_d hrd hw_d) hrw_nn (e := n - 1) (by omega)
      rwa [qAdd_toReal hrd hw_d] at this
    have hrn4_le : rn4_lo.toReal ≤ rQ.toReal ^ (n - 4) := powSciQ_le hrd hrn_pos.le (by omega)
    have hw_nn : 0 ≤ wQ.toReal := by rw [hw_R]; positivity
    rw [← hw_R]
    exact y0_bound_step h28 hk21 hrd hw_d (upDecQ_d _ _) (upDecQ_d _ _) (upDecQ_d _ _)
      hr_pos hw_nn hrw_ge hrn4_le hw2b hw3b hw4b hY0b

def allTree : ℕ → (ℕ → Bool) → ℕ → ℕ → Bool
  | 0, f, lo, _ => f lo
  | d + 1, f, lo, hi =>
    if lo ≥ hi then f lo
    else
      let mid := (lo + hi) / 2
      allTree d f lo mid && allTree d f (mid + 1) hi

lemma allTree_sound : ∀ (d : ℕ) (f : ℕ → Bool) (lo hi : ℕ),
    allTree d f lo hi = true → hi - lo < 2 ^ d → ∀ n, lo ≤ n → n ≤ hi → f n = true
  | 0, f, lo, hi, h, hspan, n, hlo, hhi => by
    have heq : n = lo := by omega
    subst heq; simpa [allTree] using h
  | d + 1, f, lo, hi, h, hspan, n, hlo, hhi => by
    unfold allTree at h
    split_ifs at h with hge
    · have heq : n = lo := by omega
      subst heq; exact h
    · simp only [Bool.and_eq_true] at h
      set mid := (lo + hi) / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      by_cases hn : n ≤ mid
      · exact allTree_sound d f lo mid h.1 (by omega) n hlo hn
      · exact allTree_sound d f (mid + 1) hi h.2 (by omega) n (by omega) hhi

set_option maxRecDepth 8000 in set_option maxHeartbeats 800000 in
lemma chk_0 : allTree 5 checkDeg 28 59 = true := by decide
set_option maxRecDepth 8000 in set_option maxHeartbeats 800000 in
lemma chk_1 : allTree 5 checkDeg 60 91 = true := by decide
set_option maxRecDepth 8000 in set_option maxHeartbeats 800000 in
lemma chk_2 : allTree 5 checkDeg 92 123 = true := by decide
set_option maxRecDepth 8000 in set_option maxHeartbeats 800000 in
lemma chk_3 : allTree 5 checkDeg 124 155 = true := by decide
set_option maxRecDepth 8000 in set_option maxHeartbeats 800000 in
lemma chk_4 : allTree 5 checkDeg 156 187 = true := by decide
set_option maxRecDepth 8000 in set_option maxHeartbeats 800000 in
lemma chk_5 : allTree 5 checkDeg 188 219 = true := by decide
set_option maxRecDepth 8000 in set_option maxHeartbeats 800000 in
lemma chk_6 : allTree 6 checkDeg 220 255 = true := by decide

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H4 := by
  intro n h28 h255
  apply checkDeg_sound n h28 h255
  by_cases h0 : n ≤ 59
  · exact allTree_sound 5 checkDeg 28 59 chk_0 (by decide) n h28 h0
  by_cases h1 : n ≤ 91
  · exact allTree_sound 5 checkDeg 60 91 chk_1 (by decide) n (by omega) h1
  by_cases h2 : n ≤ 123
  · exact allTree_sound 5 checkDeg 92 123 chk_2 (by decide) n (by omega) h2
  by_cases h3 : n ≤ 155
  · exact allTree_sound 5 checkDeg 124 155 chk_3 (by decide) n (by omega) h3
  by_cases h4 : n ≤ 187
  · exact allTree_sound 5 checkDeg 156 187 chk_4 (by decide) n (by omega) h4
  by_cases h5 : n ≤ 219
  · exact allTree_sound 5 checkDeg 188 219 chk_5 (by decide) n (by omega) h5
  exact allTree_sound 6 checkDeg 220 255 chk_6 (by decide) n (by omega) h255
