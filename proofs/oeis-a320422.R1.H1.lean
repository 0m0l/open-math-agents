import OMAReductions.R_oeis_a320422_R1

-- Step oeis-a320422.R1.H1: hypothesis H1 of reduction oeis-a320422.R1
-- Credit: @ordinarybob

namespace OMA.P_oeis_a320422_R1_H1

open Finset Set Real Complex
open OMA.S_oeis_a320422 OMA.R_oeis_a320422_R1
open scoped Classical BigOperators

/-! ### Part 1: Elementary 2D geometry on ℂ -/

private def dotC (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
private def crossC (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma dotC_comm (u v : ℂ) : dotC u v = dotC v u := by
  unfold dotC; ring

private lemma dotC_add_left (u v w : ℂ) : dotC (u + v) w = dotC u w + dotC v w := by
  unfold dotC; simp; ring

private lemma dotC_smul_left (t : ℝ) (u v : ℂ) : dotC (t • u) v = t * dotC u v := by
  unfold dotC; simp; ring

private lemma dotC_zero_left (v : ℂ) : dotC 0 v = 0 := by
  unfold dotC; simp

private lemma dotC_self_nonneg (u : ℂ) : 0 ≤ dotC u u := by
  unfold dotC; nlinarith

private lemma dotC_self_eq_zero {u : ℂ} : dotC u u = 0 ↔ u = 0 := by
  unfold dotC
  constructor
  · intro h
    have hre : u.re = 0 := by nlinarith
    have him : u.im = 0 := by nlinarith
    exact Complex.ext hre him
  · rintro rfl; simp

private lemma continuous_dotC_left (v : ℂ) : Continuous (fun u : ℂ => dotC u v) := by
  unfold dotC; fun_prop

private lemma crossC_self (u : ℂ) : crossC u u = 0 := by
  unfold crossC; ring

private lemma crossC_skew (u v : ℂ) : crossC u v = -crossC v u := by
  unfold crossC; ring

private lemma crossC_add_left (u v w : ℂ) : crossC (u + v) w = crossC u w + crossC v w := by
  unfold crossC; simp; ring

private lemma crossC_add_right (u v w : ℂ) : crossC u (v + w) = crossC u v + crossC u w := by
  unfold crossC; simp; ring

private lemma crossC_sub_left (u v w : ℂ) : crossC (u - v) w = crossC u w - crossC v w := by
  unfold crossC; simp; ring

private lemma crossC_sub_right (u v w : ℂ) : crossC u (v - w) = crossC u v - crossC u w := by
  unfold crossC; simp; ring

private lemma crossC_smul_left (t : ℝ) (u v : ℂ) : crossC (t • u) v = t * crossC u v := by
  unfold crossC; simp; ring

private lemma crossC_smul_right (t : ℝ) (u v : ℂ) : crossC u (t • v) = t * crossC u v := by
  unfold crossC; simp; ring

private lemma crossC_div_two_left (u v : ℂ) : crossC (u / 2) v = crossC u v / 2 := by
  unfold crossC; simp; ring

private lemma crossC_div_two_right (u v : ℂ) : crossC u (v / 2) = crossC u v / 2 := by
  unfold crossC; simp; ring

private lemma continuous_crossC_right (u : ℂ) : Continuous (fun v : ℂ => crossC u v) := by
  unfold crossC; fun_prop

private lemma crossC_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ) (w : ℂ) :
    crossC (∑ i ∈ s, f i) w = ∑ i ∈ s, crossC (f i) w := by
  induction s using Finset.induction_on with
  | empty => unfold crossC; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, crossC_add_left, ih]

private lemma cramer_2d {u v z : ℂ} (h : crossC u v ≠ 0) :
    (crossC z v / crossC u v) • u + (crossC u z / crossC u v) • v = z := by
  have h' : u.re * v.im - u.im * v.re ≠ 0 := h
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    unfold crossC
    apply mul_right_cancel₀ h'
    rw [add_mul, mul_right_comm _ _ (u.re * v.im - u.im * v.re), div_mul_cancel₀ _ h',
      mul_right_comm _ _ (u.re * v.im - u.im * v.re), div_mul_cancel₀ _ h']
    ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    unfold crossC
    apply mul_right_cancel₀ h'
    rw [add_mul, mul_right_comm _ _ (u.re * v.im - u.im * v.re), div_mul_cancel₀ _ h',
      mul_right_comm _ _ (u.re * v.im - u.im * v.re), div_mul_cancel₀ _ h']
    ring

private lemma eq_proj_of_crossC_eq_zero {d w : ℂ} (hd : d ≠ 0) (hw : crossC d w = 0) :
    w = (dotC w d / dotC d d) • d := by
  have hd2 : dotC d d ≠ 0 := fun h => hd (dotC_self_eq_zero.mp h)
  have hden : d.re * d.re + d.im * d.im ≠ 0 := hd2
  have hcr : d.re * w.im - d.im * w.re = 0 := hw
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold dotC
    apply mul_right_cancel₀ hden
    rw [mul_right_comm _ _ (d.re * d.re + d.im * d.im), div_mul_cancel₀ _ hden]
    linear_combination -d.im * hcr
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    unfold dotC
    apply mul_right_cancel₀ hden
    rw [mul_right_comm _ _ (d.re * d.re + d.im * d.im), div_mul_cancel₀ _ hden]
    linear_combination d.re * hcr

private lemma dotC_exp (a b : ℝ) :
    dotC (Complex.exp ((a : ℂ) * Complex.I)) (Complex.exp ((b : ℂ) * Complex.I)) =
      Real.cos (a - b) := by
  unfold dotC
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add]
  rw [Real.cos_sub]

private lemma crossC_exp (a b : ℝ) :
    crossC (Complex.exp ((a : ℂ) * Complex.I)) (Complex.exp ((b : ℂ) * Complex.I)) =
      Real.sin (b - a) := by
  unfold crossC
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add]
  rw [Real.sin_sub]
  ring

private lemma crossC_exp_triangle (a b c : ℝ) :
    crossC (Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I))
      (Complex.exp ((c : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)) =
      4 * Real.sin ((b - a) / 2) * Real.sin ((c - b) / 2) * Real.sin ((c - a) / 2) := by
  rw [crossC_sub_left, crossC_sub_right, crossC_sub_right, crossC_self, sub_zero,
    crossC_exp, crossC_exp, crossC_exp]
  set x := (b - a) / 2
  set y := (c - b) / 2
  have hcb : c - b = 2 * y := by dsimp [y]; ring
  have hab : a - b = -(2 * x) := by dsimp [x]; ring
  have hca2 : (c - a) / 2 = x + y := by dsimp [x, y]; ring
  have hca : c - a = 2 * (x + y) := by dsimp [x, y]; ring
  rw [hcb, hab, hca2, hca, Real.sin_neg, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_two_mul, Real.sin_add, Real.cos_add]
  have hcx : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
  have hcy : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
  linear_combination
    (-2 * Real.sin y * Real.cos y) * hcx + (-2 * Real.sin x * Real.cos x) * hcy

/-! ### Part 2: Regular n-gon half-plane characterization -/

private lemma exp_add_int_two_pi_I (z : ℂ) (m : ℤ) :
    Complex.exp (z + (m : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma exp_add_nat_two_pi_I (z : ℂ) (k : ℕ) :
    Complex.exp (z + (k : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma cyc_dist_eq_sub {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
  split_ifs with h
  · have : a + n - b = (a - b) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_one_mod_eq {a n : ℕ} (ha : a < n) :
    (a + 1) % n = if a + 1 < n then a + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : a + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma add_mod_eq {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a + b = (a + b - n) + n := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyc_dist_double {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (2 * a + 2 * n - 2 * b) % (2 * n) = 2 * ((a + n - b) % n) := by
  rw [cyc_dist_eq_sub (a := 2 * a) (b := 2 * b) (n := 2 * n) (by omega) (by omega),
    cyc_dist_eq_sub ha hb]
  split_ifs <;> omega

private lemma cyc_dist_double_succ {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (2 * a + 1 + 2 * n - 2 * b) % (2 * n) = 2 * ((a + n - b) % n) + 1 := by
  rw [cyc_dist_eq_sub (a := 2 * a + 1) (b := 2 * b) (n := 2 * n) (by omega) (by omega),
    cyc_dist_eq_sub ha hb]
  split_ifs <;> omega

private lemma cyc_dist_add_mod {i d n : ℕ} (hi : i < n) (hd : d < n) :
    ((i + d) % n + n - i) % n = d := by
  rw [cyc_dist_eq_sub (Nat.mod_lt _ (by omega)) hi, add_mod_eq hi hd]
  split_ifs <;> omega

private lemma cyc_dist_inj {i a b n : ℕ} (hi : i < n) (ha : a < n) (hb : b < n)
    (h : (a + n - i) % n = (b + n - i) % n) : a = b := by
  rw [cyc_dist_eq_sub ha hi, cyc_dist_eq_sub hb hi] at h
  split_ifs at h <;> omega

private lemma cyc_dist_eq_zero_iff {i a n : ℕ} (hi : i < n) (ha : a < n) :
    (a + n - i) % n = 0 ↔ a = i := by
  rw [cyc_dist_eq_sub ha hi]
  split_ifs <;> omega

private lemma cyc_dist_succ_mod {i a n : ℕ} (hi : i < n) (ha : a < n) :
    ((a + 1) % n + n - i) % n = ((a + n - i) % n + 1) % n := by
  have ha1 : (a + 1) % n < n := Nat.mod_lt _ (by omega)
  have hd : (a + n - i) % n < n := Nat.mod_lt _ (by omega)
  rw [cyc_dist_eq_sub ha1 hi, add_one_mod_eq ha, add_one_mod_eq hd, cyc_dist_eq_sub ha hi]
  split_ifs <;> omega

private lemma nat_sub_mod_eq_add_mul {a b n : ℕ} (ha : a < n) (hb : b < n) :
    ∃ m : ℤ, (a : ℝ) - (b : ℝ) = (((a + n - b) % n : ℕ) : ℝ) + (n : ℝ) * (m : ℝ) := by
  rw [cyc_dist_eq_sub ha hb]
  split_ifs with h
  · refine ⟨0, ?_⟩
    rw [Nat.cast_sub h]
    simp
  · refine ⟨-1, ?_⟩
    rw [Nat.cast_sub (by omega : b ≤ a + n), Nat.cast_add]
    push_cast
    ring

private noncomputable def vAngle (n j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)

private noncomputable def mAngle (n e : ℕ) : ℝ := (2 * (e : ℝ) + 1) * Real.pi / (n : ℝ)

private noncomputable def unitNormal (n e : ℕ) : ℂ :=
  Complex.exp ((mAngle n e : ℂ) * Complex.I)

private lemma vertex_eq_exp (n j : ℕ) :
    vertex n j = Complex.exp ((vAngle n j : ℂ) * Complex.I) := by
  unfold vertex vAngle
  congr 1
  push_cast
  ring

private lemma vertex_mod (n j : ℕ) (hn : 0 < n) : vertex n (j % n) = vertex n j := by
  rw [vertex_eq_exp, vertex_eq_exp]
  set k := j / n
  have hdiv : (j : ℝ) = (j % n : ℕ) + (n : ℝ) * (k : ℕ) := by
    exact_mod_cast (Nat.mod_add_div j n).symm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiff : vAngle n j = vAngle n (j % n) + (k : ℕ) * (2 * Real.pi) := by
    unfold vAngle
    rw [hdiv]
    field_simp [hn']
  rw [hdiff]
  have harg : (((vAngle n (j % n) + (k : ℕ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (vAngle n (j % n) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, exp_add_nat_two_pi_I]

private lemma edgeMidpoint_eq_cos_mul_normal (n e : ℕ) (hn : 0 < n) :
    edgeMidpoint n e = (Real.cos (Real.pi / (n : ℝ))) • unitNormal n e := by
  unfold edgeMidpoint unitNormal
  rw [vertex_mod n (e + 1) hn, vertex_eq_exp, vertex_eq_exp]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : vAngle n e = mAngle n e - Real.pi / (n : ℝ) := by
    unfold vAngle mAngle; field_simp [hn']; ring
  have h2 : vAngle n (e + 1) = mAngle n e + Real.pi / (n : ℝ) := by
    unfold vAngle mAngle; push_cast; field_simp [hn']; ring
  rw [h1, h2]
  apply Complex.ext
  · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re,
      Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, add_zero]
    rw [Real.cos_sub, Real.cos_add]
    ring
  · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im,
      Complex.sin_ofReal_im, Complex.I_re, mul_zero, mul_one, zero_add]
    rw [Real.sin_sub, Real.sin_add]
    ring

private lemma dotC_vertex_normal (n j e : ℕ) :
    dotC (vertex n j) (unitNormal n e) = Real.cos (vAngle n j - mAngle n e) := by
  rw [vertex_eq_exp, unitNormal, dotC_exp]

private lemma cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / (n : ℝ)) := by
  apply Real.cos_pos_of_mem_Ioo
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · have : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos (by linarith)
    linarith [Real.pi_pos]
  · have : Real.pi / (n : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'
    linarith [Real.pi_pos]

private lemma cos_pi_div_lt_one {n : ℕ} (hn : 3 ≤ n) : Real.cos (Real.pi / (n : ℝ)) < 1 := by
  have hpos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos (by positivity)
  have hlt : Real.pi / (n : ℝ) < Real.pi := by
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos (by constructor <;> linarith [Real.pi_pos])
    (by constructor <;> linarith [Real.pi_pos]) hpos

private lemma dotC_vertex_normal_le {n j e : ℕ} (hn : 3 ≤ n) :
    dotC (vertex n j) (unitNormal n e) ≤ Real.cos (Real.pi / (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hmod : vertex n j = vertex n (j % n) := (vertex_mod n j hn0).symm
  have hem : unitNormal n e = unitNormal n (e % n) := by
    unfold unitNormal mAngle
    set k := e / n
    set em := e % n
    have hdiv : (e : ℝ) = (em : ℕ) + (n : ℝ) * (k : ℕ) := by
      exact_mod_cast (Nat.mod_add_div e n).symm
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    have hdiff : (2 * (e : ℝ) + 1) * Real.pi / (n : ℝ) =
        (2 * (em : ℝ) + 1) * Real.pi / (n : ℝ) + (k : ℕ) * (2 * Real.pi) := by
      rw [hdiv]; field_simp [hn']; ring
    rw [hdiff]
    have harg : ((((2 * (em : ℝ) + 1) * Real.pi / (n : ℝ) + (k : ℕ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        (((2 * (em : ℝ) + 1) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, exp_add_nat_two_pi_I]
  rw [hmod, hem, dotC_vertex_normal]
  set jm := j % n
  set em := e % n
  set r := (jm + n - em) % n
  have hrlt : r < n := Nat.mod_lt _ hn0
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hcong : ∃ m : ℤ, vAngle n jm - mAngle n em =
      (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) + m * (2 * Real.pi) := by
    obtain ⟨m, hm⟩ := nat_sub_mod_eq_add_mul (Nat.mod_lt j hn0) (Nat.mod_lt e hn0)
    refine ⟨m, ?_⟩
    unfold vAngle mAngle
    calc
      2 * Real.pi * (jm : ℝ) / (n : ℝ) - (2 * (em : ℝ) + 1) * Real.pi / (n : ℝ)
          = (2 * ((jm : ℝ) - (em : ℝ)) - 1) * Real.pi / (n : ℝ) := by ring
      _ = (2 * ((r : ℝ) + (n : ℝ) * (m : ℝ)) - 1) * Real.pi / (n : ℝ) := by rw [hm]
      _ = (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by field_simp [hn']; ring
  obtain ⟨m, hm⟩ := hcong
  rw [hm, Real.cos_add_int_mul_two_pi]
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · rw [hr0]; simp only [Nat.cast_zero, mul_zero, zero_sub, neg_mul, one_mul, neg_div, Real.cos_neg]
    exact le_rfl
  · by_cases hr1 : r = 1
    · rw [hr1]; simp only [Nat.cast_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
      exact le_rfl
    · have hr2 : 2 ≤ r := by omega
      have hle : Real.pi / (n : ℝ) < (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        nlinarith [Real.pi_pos]
      have hlt2pi : (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) < 2 * Real.pi - Real.pi / (n : ℝ) := by
        have h1 : (r : ℝ) ≤ (n : ℝ) - 1 := by
          have : r + 1 ≤ n := hrlt
          have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have : (2 * (r : ℝ) - 1) * Real.pi ≤ (2 * (n : ℝ) - 3) * Real.pi := by
          nlinarith [Real.pi_pos]
        have hdiv : (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) ≤ (2 * (n : ℝ) - 3) * Real.pi / (n : ℝ) :=
          div_le_div_of_nonneg_right this (by positivity)
        have hgap : (2 * (n : ℝ) - 3) * Real.pi / (n : ℝ) < 2 * Real.pi - Real.pi / (n : ℝ) := by
          rw [show 2 * Real.pi - Real.pi / (n : ℝ) = (2 * (n : ℝ) - 1) * Real.pi / (n : ℝ) by
            field_simp [hn']]
          apply div_lt_div_of_pos_right _ (by positivity)
          linarith [Real.pi_pos]
        exact lt_of_le_of_lt hdiv hgap
      -- cos(theta) < cos(pi/n) for pi/n < theta < 2*pi - pi/n
      by_cases hmid : (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) ≤ Real.pi
      · exact (Real.strictAntiOn_cos
          ⟨div_nonneg Real.pi_pos.le (by positivity), by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            exact div_le_self Real.pi_pos.le this⟩
          ⟨by linarith [div_pos Real.pi_pos (show (0 : ℝ) < n by positivity)], hmid⟩
          hle).le
      · push Not at hmid
        rw [← Real.cos_two_pi_sub]
        have hsub_pos : Real.pi / (n : ℝ) < 2 * Real.pi - (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) := by
          linarith
        have hsub_le : 2 * Real.pi - (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) ≤ Real.pi := by
          linarith
        exact (Real.strictAntiOn_cos
          ⟨div_nonneg Real.pi_pos.le (by positivity), by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            exact div_le_self Real.pi_pos.le this⟩
          ⟨by linarith [div_pos Real.pi_pos (show (0 : ℝ) < n by positivity)], hsub_le⟩
          hsub_pos).le

private lemma dotC_vertex_normal_lt {n j e : ℕ} (hn : 3 ≤ n)
    (hj : j < n) (he : e < n) (h1 : j ≠ e) (h2 : j ≠ (e + 1) % n) :
    dotC (vertex n j) (unitNormal n e) < Real.cos (Real.pi / (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  rw [dotC_vertex_normal]
  set r := (j + n - e) % n
  have hrlt : r < n := Nat.mod_lt _ hn0
  have hr0 : r ≠ 0 := by
    intro h
    exact h1 ((cyc_dist_eq_zero_iff he hj).mp h)
  have hr1 : r ≠ 1 := by
    intro h
    have hr_sub : r = if e ≤ j then j - e else j + n - e := cyc_dist_eq_sub hj he
    rw [add_one_mod_eq he] at h2
    split_ifs at hr_sub h2 <;> omega
  have hr2 : 2 ≤ r := by omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hcong : ∃ m : ℤ, vAngle n j - mAngle n e =
      (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) + m * (2 * Real.pi) := by
    obtain ⟨m, hm⟩ := nat_sub_mod_eq_add_mul hj he
    refine ⟨m, ?_⟩
    unfold vAngle mAngle
    calc
      2 * Real.pi * (j : ℝ) / (n : ℝ) - (2 * (e : ℝ) + 1) * Real.pi / (n : ℝ)
          = (2 * ((j : ℝ) - (e : ℝ)) - 1) * Real.pi / (n : ℝ) := by ring
      _ = (2 * ((r : ℝ) + (n : ℝ) * (m : ℝ)) - 1) * Real.pi / (n : ℝ) := by rw [hm]
      _ = (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by field_simp [hn']; ring
  obtain ⟨m, hm⟩ := hcong
  rw [hm, Real.cos_add_int_mul_two_pi]
  have hle : Real.pi / (n : ℝ) < (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    nlinarith [Real.pi_pos]
  have hlt2pi : (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) < 2 * Real.pi - Real.pi / (n : ℝ) := by
    have h1' : (r : ℝ) ≤ (n : ℝ) - 1 := by
      have : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hrlt
      linarith
    have : (2 * (r : ℝ) - 1) * Real.pi ≤ (2 * (n : ℝ) - 3) * Real.pi := by nlinarith [Real.pi_pos]
    have hdiv : (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) ≤ (2 * (n : ℝ) - 3) * Real.pi / (n : ℝ) :=
      div_le_div_of_nonneg_right this (by positivity)
    have hgap : (2 * (n : ℝ) - 3) * Real.pi / (n : ℝ) < 2 * Real.pi - Real.pi / (n : ℝ) := by
      rw [show 2 * Real.pi - Real.pi / (n : ℝ) = (2 * (n : ℝ) - 1) * Real.pi / (n : ℝ) by
        field_simp [hn']]
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith [Real.pi_pos]
    exact lt_of_le_of_lt hdiv hgap
  by_cases hmid : (2 * (r : ℝ) - 1) * Real.pi / (n : ℝ) ≤ Real.pi
  · exact Real.strictAntiOn_cos
      ⟨div_nonneg Real.pi_pos.le (by positivity),
        div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))⟩
      ⟨by linarith [div_pos Real.pi_pos (show (0 : ℝ) < n by positivity)], hmid⟩ hle
  · push Not at hmid
    rw [← Real.cos_two_pi_sub]
    exact Real.strictAntiOn_cos
      ⟨div_nonneg Real.pi_pos.le (by positivity),
        div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))⟩
      ⟨by linarith [div_pos Real.pi_pos (show (0 : ℝ) < n by positivity)], by linarith⟩
      (by linarith)

private lemma dotC_vertex_normal_eq_left {n e : ℕ} (hn : 0 < n) :
    dotC (vertex n e) (unitNormal n e) = Real.cos (Real.pi / (n : ℝ)) := by
  rw [dotC_vertex_normal]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show vAngle n e - mAngle n e = -(Real.pi / (n : ℝ)) by unfold vAngle mAngle; field_simp [hn']; ring]
  exact Real.cos_neg _

private lemma dotC_vertex_normal_eq_right {n e : ℕ} (hn : 0 < n) :
    dotC (vertex n ((e + 1) % n)) (unitNormal n e) = Real.cos (Real.pi / (n : ℝ)) := by
  rw [vertex_mod n (e + 1) hn, dotC_vertex_normal]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show vAngle n (e + 1) - mAngle n e = Real.pi / (n : ℝ) by
    unfold vAngle mAngle; push_cast; field_simp [hn']; ring]

private lemma dotC_midpoint_normal_eq {n e : ℕ} (hn : 0 < n) :
    dotC (edgeMidpoint n e) (unitNormal n e) = Real.cos (Real.pi / (n : ℝ)) := by
  rw [edgeMidpoint_eq_cos_mul_normal n e hn, dotC_smul_left, unitNormal, dotC_exp, sub_self,
    Real.cos_zero, mul_one]

private lemma dotC_midpoint_normal_lt {n j e : ℕ} (hn : 3 ≤ n) (hj : j < n) (he : e < n)
    (hne : j ≠ e) :
    dotC (edgeMidpoint n j) (unitNormal n e) < Real.cos (Real.pi / (n : ℝ)) := by
  unfold edgeMidpoint
  have hhalf : (vertex n j + vertex n ((j + 1) % n)) / 2 =
      ((1 / 2 : ℝ) • vertex n j) + ((1 / 2 : ℝ) • vertex n ((j + 1) % n)) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [hhalf, dotC_add_left, dotC_smul_left, dotC_smul_left]
  have hle1 := dotC_vertex_normal_le (n := n) (j := j) (e := e) hn
  have hle2 := dotC_vertex_normal_le (n := n) (j := (j + 1) % n) (e := e) hn
  by_cases hj1 : j = (e + 1) % n
  · have hlt2 : dotC (vertex n ((j + 1) % n)) (unitNormal n e) < Real.cos (Real.pi / (n : ℝ)) := by
      apply dotC_vertex_normal_lt hn (Nat.mod_lt _ (by omega)) he
      · intro h
        rw [add_one_mod_eq hj] at h
        rw [add_one_mod_eq he] at hj1
        split_ifs at h hj1 <;> omega
      · intro h
        have hself : (j + 1) % n = j := by rw [h, hj1]
        rw [add_one_mod_eq hj] at hself
        split_ifs at hself <;> omega
    linarith
  · have hlt1 : dotC (vertex n j) (unitNormal n e) < Real.cos (Real.pi / (n : ℝ)) :=
      dotC_vertex_normal_lt hn hj he hne hj1
    linarith

private lemma sum_vertices_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    ∑ j : Fin n, vertex n j.val = 0 := by
  let ζ : ℂ := Complex.exp ((2 * Real.pi / (n : ℝ) : ℂ) * Complex.I)
  have hv : ∀ j : ℕ, vertex n j = ζ ^ j := by
    intro j
    rw [vertex_eq_exp]
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    unfold vAngle
    push_cast
    ring
  have hsum : ∑ j : Fin n, vertex n j.val = ∑ j ∈ Finset.range n, ζ ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    exact Finset.sum_congr rfl fun j _ => hv j.val
  rw [hsum]
  have hζn : ζ ^ n = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (n : ℂ) * ((2 * Real.pi / (n : ℂ)) * Complex.I) = 2 * Real.pi * Complex.I by
      field_simp [hn']]
    exact Complex.exp_two_pi_mul_I
  have hζne : ζ ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    have hζ_eq : ζ = Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [ζ]; push_cast; rfl
    rw [hζ_eq, Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
      Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have hn' : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
        exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
    linarith
  have hgeom := geom_sum_mul ζ n
  rw [hζn, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

private lemma zero_mem_convexHull_vertices {n : ℕ} (hn : 3 ≤ n) :
    (0 : ℂ) ∈ convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have h0 : ∑ j : Fin n, ((1 / (n : ℝ)) • vertex n j.val) = 0 := by
    rw [← Finset.smul_sum, sum_vertices_eq_zero hn, smul_zero]
  rw [← h0]
  exact (convex_convexHull ℝ _).sum_mem
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ hnpos.ne'])
    (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)

private def polyLe (n : ℕ) : Set ℂ :=
  {z | ∀ e : Fin n, dotC z (unitNormal n e.val) ≤ Real.cos (Real.pi / (n : ℝ))}

private def polyLt (n : ℕ) : Set ℂ :=
  {z | ∀ e : Fin n, dotC z (unitNormal n e.val) < Real.cos (Real.pi / (n : ℝ))}

private lemma convexHull_vertices_eq_polyLe {n : ℕ} (hn : 3 ≤ n) :
    convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) = polyLe n := by
  have hn0 : 0 < n := by omega
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro z ⟨j, rfl⟩ e
      exact dotC_vertex_normal_le hn
    · intro x hx y hy a b ha hb hab e
      rw [dotC_add_left, dotC_smul_left, dotC_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (hx e) ha
      have h2 := mul_le_mul_of_nonneg_left (hy e) hb
      calc a * dotC x (unitNormal n e.val) + b * dotC y (unitNormal n e.val)
          ≤ a * Real.cos (Real.pi / (n : ℝ)) + b * Real.cos (Real.pi / (n : ℝ)) := add_le_add h1 h2
      _ = (a + b) * Real.cos (Real.pi / (n : ℝ)) := by ring
      _ = Real.cos (Real.pi / (n : ℝ)) := by rw [hab, one_mul]
  · intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]; exact zero_mem_convexHull_vertices hn
    · -- Find e : Fin n with crossC (vertex n e) z >= 0 and crossC (vertex n ((e+1)%n)) z <= 0
      have hsum : ∑ e : Fin n, crossC (vertex n e.val) z = 0 := by
        rw [← crossC_sum_left, sum_vertices_eq_zero hn]; unfold crossC; simp
      have hnotall0 : ∃ e : Fin n, crossC (vertex n e.val) z ≠ 0 := by
        by_contra h
        push Not at h
        have h0 := h ⟨0, hn0⟩
        have h1 := h ⟨1, by omega⟩
        have hsin : crossC (vertex n 0) (vertex n 1) ≠ 0 := by
          rw [vertex_eq_exp, vertex_eq_exp, crossC_exp]
          have : vAngle n 1 - vAngle n 0 = 2 * Real.pi / (n : ℝ) := by unfold vAngle; simp
          rw [this]
          have hpos : 0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
            apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
            exact (div_lt_iff₀ (by positivity)).mpr (by
              have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
              nlinarith [Real.pi_pos])
          linarith
        have hcr := cramer_2d (z := z) hsin
        rw [crossC_skew z (vertex n 1), h1, neg_zero, zero_div, zero_smul,
          h0, zero_div, zero_smul, add_zero] at hcr
        exact hz0 hcr.symm
      have hexPos : ∃ e : Fin n, 0 < crossC (vertex n e.val) z := by
        by_contra h
        push Not at h
        obtain ⟨e₀, he₀⟩ := hnotall0
        have hneg : crossC (vertex n e₀.val) z < 0 := lt_of_le_of_ne (h e₀) he₀
        have hsum_neg : ∑ e : Fin n, crossC (vertex n e.val) z < 0 := by
          have := Finset.sum_lt_sum (fun e _ => h e) ⟨e₀, Finset.mem_univ e₀, hneg⟩
          simpa using this
        linarith
      have hexNeg : ∃ e : Fin n, crossC (vertex n e.val) z < 0 := by
        by_contra h
        push Not at h
        obtain ⟨e₀, he₀⟩ := hnotall0
        have hpos : 0 < crossC (vertex n e₀.val) z := lt_of_le_of_ne (h e₀) he₀.symm
        have hsum_pos : 0 < ∑ e : Fin n, crossC (vertex n e.val) z := by
          have := Finset.sum_lt_sum (fun e _ => h e) ⟨e₀, Finset.mem_univ e₀, hpos⟩
          simpa using this
        linarith
      -- There exists e with crossC (vertex n e) z >= 0 and crossC (vertex n ((e+1)%n)) z <= 0
      have hexEdge : ∃ e : Fin n, 0 ≤ crossC (vertex n e.val) z ∧
          crossC (vertex n ((e.val + 1) % n)) z ≤ 0 := by
        by_contra h
        push Not at h
        obtain ⟨e₀, he₀⟩ := hexPos
        have hall : ∀ t : ℕ, 0 < crossC (vertex n ((e₀.val + t) % n)) z := by
          intro t
          induction t with
          | zero => simpa [Nat.mod_eq_of_lt e₀.isLt] using he₀
          | succ t ih =>
            have hstep := h ⟨(e₀.val + t) % n, Nat.mod_lt _ hn0⟩ ih.le
            have hmod : ((e₀.val + t) % n + 1) % n = (e₀.val + (t + 1)) % n := by
              rw [← Nat.add_assoc]; exact Nat.mod_add_mod _ _ _
            simpa [hmod] using hstep
        obtain ⟨e₁, he₁⟩ := hexNeg
        have h1 := hall (e₁.val + n - e₀.val)
        have hmod : (e₀.val + (e₁.val + n - e₀.val)) % n = e₁.val := by
          have : e₀.val + (e₁.val + n - e₀.val) = e₁.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt e₁.isLt]
        rw [hmod] at h1
        linarith
      obtain ⟨e, he1, he2⟩ := hexEdge
      have hdet_pos : 0 < crossC (vertex n e.val) (vertex n ((e.val + 1) % n)) := by
        rw [vertex_mod n (e.val + 1) hn0, vertex_eq_exp, vertex_eq_exp, crossC_exp]
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        rw [show vAngle n (e.val + 1) - vAngle n e.val = 2 * Real.pi / (n : ℝ) by
          unfold vAngle; push_cast; field_simp [hn']; ring]
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        exact (div_lt_iff₀ (by positivity)).mpr (by
          have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
          nlinarith [Real.pi_pos])
      set a := crossC z (vertex n ((e.val + 1) % n)) /
        crossC (vertex n e.val) (vertex n ((e.val + 1) % n))
      set b := crossC (vertex n e.val) z /
        crossC (vertex n e.val) (vertex n ((e.val + 1) % n))
      have ha : 0 ≤ a := div_nonneg (by rw [crossC_skew]; linarith) hdet_pos.le
      have hb : 0 ≤ b := div_nonneg he1 hdet_pos.le
      have hcomb : a • vertex n e.val + b • vertex n ((e.val + 1) % n) = z :=
        cramer_2d hdet_pos.ne'
      have hdot := congrArg (fun w => dotC w (unitNormal n e.val)) hcomb
      rw [dotC_add_left, dotC_smul_left, dotC_smul_left,
        dotC_vertex_normal_eq_left hn0, dotC_vertex_normal_eq_right hn0] at hdot
      have hab : a + b ≤ 1 := by
        have hcos := cos_pi_div_pos hn
        have hze := hz e
        nlinarith
      have hv1 : vertex n e.val ∈ convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) :=
        subset_convexHull _ _ ⟨e, rfl⟩
      have hv2 : vertex n ((e.val + 1) % n) ∈
          convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) :=
        subset_convexHull _ _ ⟨⟨(e.val + 1) % n, Nat.mod_lt _ hn0⟩, rfl⟩
      have hv0 : (0 : ℂ) ∈ convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) :=
        zero_mem_convexHull_vertices hn
      have hconv := convex_convexHull ℝ (Set.range fun j : Fin n => vertex n j.val)
      have hz_eq : z = a • vertex n e.val + b • vertex n ((e.val + 1) % n) + (1 - a - b) • (0 : ℂ) := by
        rw [smul_zero, add_zero, hcomb]
      rw [hz_eq]
      by_cases hab0 : a + b = 0
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        simpa [ha0, hb0] using hv0
      · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab0)
        have hmem12 : ((a / (a + b)) • vertex n e.val + (b / (a + b)) • vertex n ((e.val + 1) % n)) ∈
            convexHull ℝ (Set.range fun j : Fin n => vertex n j.val) :=
          hconv hv1 hv2 (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
            (by rw [← add_div, div_self hab0])
        have hmem := hconv hmem12 hv0 hab_pos.le (show 0 ≤ 1 - a - b by linarith) (by ring)
        convert hmem using 1
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab0, mul_div_cancel₀ _ hab0]

private lemma isOpen_polyLt (n : ℕ) : IsOpen (polyLt n) := by
  have heq : polyLt n = ⋂ e : Fin n, {z : ℂ | dotC z (unitNormal n e.val) < Real.cos (Real.pi / (n : ℝ))} := by
    ext z; simp [polyLt]
  rw [heq]
  exact isOpen_iInter_of_finite fun e => isOpen_lt (continuous_dotC_left _) continuous_const

private lemma gonInterior_eq_polyLt {n : ℕ} (hn : 3 ≤ n) :
    gonInterior n = polyLt n := by
  unfold gonInterior
  rw [convexHull_vertices_eq_polyLe hn]
  apply Set.Subset.antisymm
  · intro z hz e
    have hnhds : polyLe n ∈ nhds z := mem_interior_iff_mem_nhds.mp hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hnorm : ‖unitNormal n e.val‖ = 1 := by
      unfold unitNormal; exact Complex.norm_exp_ofReal_mul_I _
    have hpt : z + (ε / 2) • unitNormal n e.val ∈ polyLe n := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith),
        hnorm, mul_one]
      linarith
    have hle := hpt e
    have hself : dotC (unitNormal n e.val) (unitNormal n e.val) = 1 := by
      unfold unitNormal; rw [dotC_exp, sub_self, Real.cos_zero]
    rw [dotC_add_left, dotC_smul_left, hself, mul_one] at hle
    linarith
  · exact interior_maximal (fun z hz e => (hz e).le) (isOpen_polyLt n)

private lemma convex_gonInterior {n : ℕ} (hn : 3 ≤ n) : Convex ℝ (gonInterior n) := by
  rw [gonInterior_eq_polyLt hn]
  intro x hx y hy a b ha hb hab e
  rw [dotC_add_left, dotC_smul_left, dotC_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [zero_mul, zero_add, hb1, one_mul]; exact hy e
  · have h1 := mul_lt_mul_of_pos_left (hx e) ha'
    have h2 := mul_le_mul_of_nonneg_left (hy e).le hb
    calc a * dotC x (unitNormal n e.val) + b * dotC y (unitNormal n e.val)
        < a * Real.cos (Real.pi / (n : ℝ)) + b * Real.cos (Real.pi / (n : ℝ)) :=
          add_lt_add_of_lt_of_le h1 h2
    _ = (a + b) * Real.cos (Real.pi / (n : ℝ)) := by ring
    _ = Real.cos (Real.pi / (n : ℝ)) := by rw [hab, one_mul]

private lemma zero_mem_gonInterior {n : ℕ} (hn : 3 ≤ n) : (0 : ℂ) ∈ gonInterior n := by
  rw [gonInterior_eq_polyLt hn]
  intro e
  rw [dotC_zero_left]
  exact cos_pi_div_pos hn

private lemma isOpen_gonInterior {n : ℕ} (hn : 3 ≤ n) : IsOpen (gonInterior n) := by
  rw [gonInterior_eq_polyLt hn]; exact isOpen_polyLt n

/-! ### Part 3: Legal chords and interior/line geometry -/

private def legalChords (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun ij =>
    ij.1 ≠ ij.2 ∧ ij.1 ≠ (ij.2 + 1) % n

private lemma card_legalChords {n : ℕ} (hn : 3 ≤ n) :
    (legalChords n).card = n * (n - 2) := by
  unfold legalChords
  have heq : (((Finset.range n) ×ˢ (Finset.range n)).filter fun ij =>
      ij.1 ≠ ij.2 ∧ ij.1 ≠ (ij.2 + 1) % n).card =
      ∑ j ∈ Finset.range n, ((Finset.range n).filter fun i => i ≠ j ∧ i ≠ (j + 1) % n).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  rw [heq]
  have hrow : ∀ j ∈ Finset.range n,
      ((Finset.range n).filter fun i => i ≠ j ∧ i ≠ (j + 1) % n).card = n - 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : (j + 1) % n < n := Nat.mod_lt _ (by omega)
    have hne : j ≠ (j + 1) % n := by
      rw [add_one_mod_eq hj]; split_ifs <;> omega
    have hset : (Finset.range n).filter (fun i => i ≠ j ∧ i ≠ (j + 1) % n) =
        ((Finset.range n).erase j).erase ((j + 1) % n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      tauto
    rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hj1⟩),
      Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range]
    omega
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma vertex_ne_edgeMidpoint {n i j : ℕ} (hn : 3 ≤ n) :
    vertex n i ≠ edgeMidpoint n j := by
  intro h
  have h1 : dotC (vertex n i) (vertex n i) = 1 := by
    rw [vertex_eq_exp, dotC_exp, sub_self, Real.cos_zero]
  have h2 : dotC (edgeMidpoint n j) (edgeMidpoint n j) = Real.cos (Real.pi / (n : ℝ)) ^ 2 := by
    rw [edgeMidpoint_eq_cos_mul_normal n j (by omega), dotC_smul_left, dotC_comm,
      dotC_smul_left, unitNormal, dotC_exp, sub_self, Real.cos_zero]
    ring
  rw [h] at h1
  have hlt := cos_pi_div_lt_one hn
  have hpos := cos_pi_div_pos hn
  nlinarith

private lemma vertex_inj_range {n i₁ i₂ : ℕ} (hn : 3 ≤ n) (hi₁ : i₁ < n) (hi₂ : i₂ < n)
    (h : vertex n i₁ = vertex n i₂) : i₁ = i₂ := by
  have hdot := congrArg (fun w => dotC w (vertex n i₁)) h
  rw [vertex_eq_exp, vertex_eq_exp, dotC_exp, dotC_exp, sub_self, Real.cos_zero] at hdot
  by_contra hne
  have hlt : ∃ d : ℕ, 0 < d ∧ d < n ∧ Real.cos (vAngle n i₂ - vAngle n i₁) =
      Real.cos (2 * Real.pi * (d : ℝ) / (n : ℝ)) := by
    by_cases hlt' : i₁ < i₂
    · refine ⟨i₂ - i₁, by omega, by omega, ?_⟩
      congr 1; unfold vAngle
      have : (i₂ : ℝ) - (i₁ : ℝ) = ((i₂ - i₁ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.cast_sub hlt'.le).symm
      rw [← this]; ring
    · refine ⟨i₁ - i₂, by omega, by omega, ?_⟩
      rw [← Real.cos_neg]
      congr 1; unfold vAngle
      have hgt : i₂ < i₁ := by omega
      have : (i₁ : ℝ) - (i₂ : ℝ) = ((i₁ - i₂ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.cast_sub hgt.le).symm
      rw [← this]; ring
  obtain ⟨d, hd0, hdn, hcos⟩ := hlt
  rw [hcos] at hdot
  have hpos : 0 < 2 * Real.pi * (d : ℝ) / (n : ℝ) := by positivity
  have hlt2pi : 2 * Real.pi * (d : ℝ) / (n : ℝ) < 2 * Real.pi := by
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
      nlinarith [Real.pi_pos])
  by_cases hmid : 2 * Real.pi * (d : ℝ) / (n : ℝ) ≤ Real.pi
  · have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hmid⟩ hpos
    rw [Real.cos_zero] at this; linarith
  · push Not at hmid
    rw [← Real.cos_two_pi_sub] at hdot
    have hsub_pos : 0 < 2 * Real.pi - 2 * Real.pi * (d : ℝ) / (n : ℝ) := by linarith
    have hsub_le : 2 * Real.pi - 2 * Real.pi * (d : ℝ) / (n : ℝ) ≤ Real.pi := by linarith
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hsub_pos.le, hsub_le⟩ hsub_pos
    rw [Real.cos_zero] at this; linarith

private lemma edgeMidpoint_inj_range {n j₁ j₂ : ℕ} (hn : 3 ≤ n) (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (h : edgeMidpoint n j₁ = edgeMidpoint n j₂) : j₁ = j₂ := by
  by_contra hne
  have h1 := dotC_midpoint_normal_eq (n := n) (e := j₁) (by omega)
  have h2 := dotC_midpoint_normal_lt hn hj₂ hj₁ (Ne.symm hne)
  rw [h] at h1
  linarith

private lemma openSegment_legal_subset_gonInterior {n : ℕ} (hn : 3 ≤ n)
    {ij : ℕ × ℕ} (hij : ij ∈ legalChords n) :
    openSegment ℝ (vertex n ij.1) (edgeMidpoint n ij.2) ⊆ gonInterior n := by
  simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
  obtain ⟨⟨hi, hj⟩, hne1, hne2⟩ := hij
  rw [gonInterior_eq_polyLt hn]
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ e
  rw [dotC_add_left, dotC_smul_left, dotC_smul_left]
  by_cases hej : ij.2 = e.val
  · have hltV := dotC_vertex_normal_lt hn hi e.isLt (hej ▸ hne1) (hej ▸ hne2)
    have heqM : dotC (edgeMidpoint n ij.2) (unitNormal n e.val) = Real.cos (Real.pi / (n : ℝ)) := by
      rw [hej]; exact dotC_midpoint_normal_eq (by omega)
    have h1 := mul_lt_mul_of_pos_left hltV ha
    rw [heqM]
    calc a * dotC (vertex n ij.1) (unitNormal n e.val) + b * Real.cos (Real.pi / (n : ℝ))
        < a * Real.cos (Real.pi / (n : ℝ)) + b * Real.cos (Real.pi / (n : ℝ)) := by linarith
    _ = (a + b) * Real.cos (Real.pi / (n : ℝ)) := by ring
    _ = Real.cos (Real.pi / (n : ℝ)) := by rw [hab, one_mul]
  · have hleV := dotC_vertex_normal_le (n := n) (j := ij.1) (e := e.val) hn
    have hltM := dotC_midpoint_normal_lt hn hj e.isLt hej
    have h1 := mul_le_mul_of_nonneg_left hleV ha.le
    have h2 := mul_lt_mul_of_pos_left hltM hb
    calc a * dotC (vertex n ij.1) (unitNormal n e.val) +
          b * dotC (edgeMidpoint n ij.2) (unitNormal n e.val)
        < a * Real.cos (Real.pi / (n : ℝ)) + b * Real.cos (Real.pi / (n : ℝ)) :=
          add_lt_add_of_le_of_lt h1 h2
    _ = (a + b) * Real.cos (Real.pi / (n : ℝ)) := by ring
    _ = Real.cos (Real.pi / (n : ℝ)) := by rw [hab, one_mul]

private lemma gonInterior_inter_line_eq_openSegment {n : ℕ} (hn : 3 ≤ n)
    {ij : ℕ × ℕ} (hij : ij ∈ legalChords n) :
    gonInterior n ∩ {z | crossC (edgeMidpoint n ij.2 - vertex n ij.1) (z - vertex n ij.1) = 0} =
      openSegment ℝ (vertex n ij.1) (edgeMidpoint n ij.2) := by
  have hij_mem := hij
  simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
  obtain ⟨⟨hi, hj⟩, hne1, hne2⟩ := hij
  set p := vertex n ij.1
  set q := edgeMidpoint n ij.2
  have hpq : p ≠ q := vertex_ne_edgeMidpoint hn
  apply Set.Subset.antisymm
  · rintro z ⟨hz_int, hz_line⟩
    -- Express z - p = t • (q - p) since crossC (q - p) (z - p) = 0 and q - p ≠ 0
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hz_line' : crossC (q - p) (z - p) = 0 := hz_line
    have hcol : ∃ t : ℝ, z = (1 - t) • p + t • q := by
      set d := q - p
      set t := dotC (z - p) d / dotC d d
      refine ⟨t, ?_⟩
      have hsub : z - p = t • d := eq_proj_of_crossC_eq_zero hne hz_line'
      calc z = p + (z - p) := by abel
      _ = p + t • (q - p) := by rw [hsub]
      _ = (1 - t) • p + t • q := by module
    obtain ⟨t, rfl⟩ := hcol
    rw [gonInterior_eq_polyLt hn] at hz_int
    -- Check t > 0 using normal e = ij.1
    have ht_pos : 0 < t := by
      have hz1 := hz_int ⟨ij.1, hi⟩
      rw [dotC_add_left, dotC_smul_left, dotC_smul_left,
        dotC_vertex_normal_eq_left (by omega)] at hz1
      have hltM := dotC_midpoint_normal_lt hn hj hi hne1.symm
      by_contra hle; push Not at hle
      have : 0 ≤ t * (dotC q (unitNormal n ij.1) - Real.cos (Real.pi / (n : ℝ))) :=
        mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
      linarith
    -- Check t < 1 using normal e = ij.2
    have ht_lt : t < 1 := by
      have hz2 := hz_int ⟨ij.2, hj⟩
      rw [dotC_add_left, dotC_smul_left, dotC_smul_left,
        dotC_midpoint_normal_eq (by omega)] at hz2
      have hltV := dotC_vertex_normal_lt hn hi hj hne1 hne2
      by_contra hge; push Not at hge
      have : 0 ≤ (1 - t) * (dotC p (unitNormal n ij.2) - Real.cos (Real.pi / (n : ℝ))) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    exact ⟨1 - t, t, by linarith, ht_pos, by ring, rfl⟩
  · intro z hz
    refine ⟨openSegment_legal_subset_gonInterior hn hij_mem hz, ?_⟩
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    simp only [Set.mem_ofPred_eq]
    have heq : a • p + b • q - p = b • (q - p) := by
      have ha : a = 1 - b := by linarith
      rw [ha]; module
    rw [heq, crossC_smul_right, crossC_self, mul_zero]

private lemma gonInterior_inter_segment_eq_openSegment {n : ℕ} (hn : 3 ≤ n)
    {ij : ℕ × ℕ} (hij : ij ∈ legalChords n) :
    gonInterior n ∩ segment ℝ (vertex n ij.1) (edgeMidpoint n ij.2) =
      openSegment ℝ (vertex n ij.1) (edgeMidpoint n ij.2) := by
  have hsub := gonInterior_inter_line_eq_openSegment hn hij
  apply Set.Subset.antisymm
  · rintro z ⟨hz1, hz2⟩
    rw [← hsub]
    refine ⟨hz1, ?_⟩
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz2
    simp only [Set.mem_ofPred_eq]
    have heq : a • vertex n ij.1 + b • edgeMidpoint n ij.2 - vertex n ij.1 =
        b • (edgeMidpoint n ij.2 - vertex n ij.1) := by
      have ha : a = 1 - b := by linarith
      rw [ha]; module
    rw [heq, crossC_smul_right, crossC_self, mul_zero]
  · intro z hz
    exact ⟨openSegment_legal_subset_gonInterior hn hij hz, openSegment_subset_segment ℝ _ _ hz⟩

private lemma legal_lines_distinct {n : ℕ} (hn : 3 ≤ n)
    {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∈ legalChords n) (hc₂ : c₂ ∈ legalChords n) (hne : c₁ ≠ c₂) :
    ¬ (crossC (edgeMidpoint n c₁.2 - vertex n c₁.1) (edgeMidpoint n c₂.2 - vertex n c₂.1) = 0 ∧
       crossC (edgeMidpoint n c₁.2 - vertex n c₁.1) (vertex n c₂.1 - vertex n c₁.1) = 0) := by
  rintro ⟨hpar, hcol⟩
  -- Then every point on openSegment c₂ lies on line c₁, hence in openSegment c₁
  have hsub21 : openSegment ℝ (vertex n c₂.1) (edgeMidpoint n c₂.2) ⊆
      openSegment ℝ (vertex n c₁.1) (edgeMidpoint n c₁.2) := by
    intro z hz
    rw [← gonInterior_inter_line_eq_openSegment hn hc₁]
    refine ⟨openSegment_legal_subset_gonInterior hn hc₂ hz, ?_⟩
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    simp only [Set.mem_ofPred_eq]
    have heq : a • vertex n c₂.1 + b • edgeMidpoint n c₂.2 - vertex n c₁.1 =
        (vertex n c₂.1 - vertex n c₁.1) + b • (edgeMidpoint n c₂.2 - vertex n c₂.1) := by
      have ha : a = 1 - b := by linarith
      rw [ha]; module
    rw [heq, crossC_add_right, crossC_smul_right, hcol, hpar, mul_zero, add_zero]
  -- Express p₂ - p₁ = lam • d₁ and q₂ - p₁ = mu • d₁ with d₁ = q₁ - p₁ ≠ 0
  set p₁ := vertex n c₁.1; set q₁ := edgeMidpoint n c₁.2
  set p₂ := vertex n c₂.1; set q₂ := edgeMidpoint n c₂.2
  set d₁ := q₁ - p₁
  have hd₁_ne : d₁ ≠ 0 := sub_ne_zero.mpr (vertex_ne_edgeMidpoint hn).symm
  have hq2_col : crossC d₁ (q₂ - p₁) = 0 := by
    have : q₂ - p₁ = (p₂ - p₁) + (q₂ - p₂) := by abel
    rw [this, crossC_add_right, hcol, hpar, add_zero]
  set lam := dotC (p₂ - p₁) d₁ / dotC d₁ d₁
  set mu := dotC (q₂ - p₁) d₁ / dotC d₁ d₁
  have hp2_eq : p₂ - p₁ = lam • d₁ := eq_proj_of_crossC_eq_zero hd₁_ne hcol
  have hq2_eq : q₂ - p₁ = mu • d₁ := eq_proj_of_crossC_eq_zero hd₁_ne hq2_col
  have hall_t : ∀ t : ℝ, 0 < t → t < 1 → 0 < (1 - t) * lam + t * mu ∧ (1 - t) * lam + t * mu < 1 := by
    intro t ht0 ht1
    have hmem : (1 - t) • p₂ + t • q₂ ∈ openSegment ℝ p₁ q₁ :=
      hsub21 ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hmem
    have h1 : (1 - t) • p₂ + t • q₂ - p₁ = ((1 - t) * lam + t * mu) • d₁ := by
      have hdecomp : (1 - t) • p₂ + t • q₂ - p₁ = (1 - t) • (p₂ - p₁) + t • (q₂ - p₁) := by module
      rw [hdecomp, hp2_eq, hq2_eq, smul_smul, smul_smul, ← add_smul]
    have h2 : a • p₁ + b • q₁ - p₁ = b • d₁ := by
      have ha' : a = 1 - b := by linarith
      rw [ha', sub_smul, one_smul, smul_sub]; abel
    have hsc : ((1 - t) * lam + t * mu - b) • d₁ = 0 := by
      rw [sub_smul, ← h1, ← h2, heq, sub_self]
    have heqb : (1 - t) * lam + t * mu = b := by
      rcases smul_eq_zero.mp hsc with h | h
      · linarith
      · exact absurd h hd₁_ne
    rw [heqb]; exact ⟨hb, by linarith⟩
  have hbounds : ∀ u v : ℝ, (∀ t : ℝ, 0 < t → t < 1 → 0 < (1 - t) * u + t * v ∧ (1 - t) * u + t * v < 1) →
      0 ≤ u ∧ u ≤ 1 := by
    intro u v h
    constructor
    · by_contra hu; push Not at hu
      by_cases hvu : v ≤ u
      · have := (h (1 / 2) (by norm_num) (by norm_num)).1; linarith
      · push Not at hvu
        set t := min (1 / 2 : ℝ) ((-u) / (2 * (v - u)))
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have htle : t ≤ (-u) / (2 * (v - u)) := min_le_right _ _
        have htmul : t * (v - u) ≤ (-u) / 2 := by
          have := mul_le_mul_of_nonneg_right htle (show 0 ≤ v - u by linarith)
          have hsimp : (-u) / (2 * (v - u)) * (v - u) = (-u) / 2 := by
            field_simp [show v - u ≠ 0 by linarith]
          linarith
        have := (h t ht0 ht1).1
        linarith
    · by_contra hu; push Not at hu
      by_cases hvu : u ≤ v
      · have := (h (1 / 2) (by norm_num) (by norm_num)).2; linarith
      · push Not at hvu
        set t := min (1 / 2 : ℝ) ((u - 1) / (2 * (u - v)))
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have htle : t ≤ (u - 1) / (2 * (u - v)) := min_le_right _ _
        have htmul : t * (u - v) ≤ (u - 1) / 2 := by
          have := mul_le_mul_of_nonneg_right htle (show 0 ≤ u - v by linarith)
          have hsimp : (u - 1) / (2 * (u - v)) * (u - v) = (u - 1) / 2 := by
            field_simp [show u - v ≠ 0 by linarith]
          linarith
        have := (h t ht0 ht1).2
        linarith
  have hlam := hbounds lam mu hall_t
  have hmu := hbounds mu lam (fun t ht0 ht1 => by
    have h' := hall_t (1 - t) (by linarith) (by linarith)
    simpa [show 1 - (1 - t) = t by ring, add_comm] using h')
  have hv2_mem : p₂ ∈ segment ℝ p₁ q₁ := by
    refine ⟨1 - lam, lam, by linarith, hlam.1, by ring, ?_⟩
    calc (1 - lam) • p₁ + lam • q₁ = p₁ + lam • d₁ := by dsimp only [d₁]; module
    _ = p₂ := by rw [← hp2_eq]; abel
  have hm2_mem : q₂ ∈ segment ℝ p₁ q₁ := by
    refine ⟨1 - mu, mu, by linarith, hmu.1, by ring, ?_⟩
    calc (1 - mu) • p₁ + mu • q₁ = p₁ + mu • d₁ := by dsimp only [d₁]; module
    _ = q₂ := by rw [← hq2_eq]; abel
  have hseg_cases : ∀ {w : ℂ}, w ∈ segment ℝ p₁ q₁ → w = p₁ ∨ w = q₁ ∨ w ∈ openSegment ℝ p₁ q₁ := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · right; left
      have hb1 : b = 1 := by linarith
      simp [hb1]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · left
        have ha1 : a = 1 := by linarith
        simp [ha1]
      · right; right; exact ⟨a, b, ha', hb', hab, rfl⟩
  have hv2_not_int : p₂ ∉ gonInterior n := by
    rw [gonInterior_eq_polyLt hn]
    intro h
    simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc₂
    have := h ⟨c₂.1, hc₂.1.1⟩
    rw [dotC_vertex_normal_eq_left (by omega)] at this
    linarith
  have hv2_eq : p₂ = p₁ := by
    rcases hseg_cases hv2_mem with h | h | hopen
    · exact h
    · exact (vertex_ne_edgeMidpoint hn h).elim
    · exact (hv2_not_int (openSegment_legal_subset_gonInterior hn hc₁ hopen)).elim
  have hm2_not_int : q₂ ∉ gonInterior n := by
    rw [gonInterior_eq_polyLt hn]
    intro h
    simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc₂
    have := h ⟨c₂.2, hc₂.1.2⟩
    rw [dotC_midpoint_normal_eq (by omega)] at this
    linarith
  have hm2_eq : q₂ = q₁ := by
    rcases hseg_cases hm2_mem with h | h | hopen
    · exact (vertex_ne_edgeMidpoint hn h.symm).elim
    · exact h
    · exact (hm2_not_int (openSegment_legal_subset_gonInterior hn hc₁ hopen)).elim
  simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc₁ hc₂
  have hi := vertex_inj_range hn hc₂.1.1 hc₁.1.1 hv2_eq
  have hj := edgeMidpoint_inj_range hn hc₂.1.2 hc₁.1.2 hm2_eq
  exact hne (Prod.ext hi.symm hj.symm)

private lemma openSegment_inter_subsingleton {n : ℕ} (hn : 3 ≤ n)
    {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∈ legalChords n) (hc₂ : c₂ ∈ legalChords n) (hne : c₁ ≠ c₂) :
    (openSegment ℝ (vertex n c₁.1) (edgeMidpoint n c₁.2) ∩
      openSegment ℝ (vertex n c₂.1) (edgeMidpoint n c₂.2)).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  set p₁ := vertex n c₁.1; set q₁ := edgeMidpoint n c₁.2
  set p₂ := vertex n c₂.1; set q₂ := edgeMidpoint n c₂.2
  have h1 : ∀ z ∈ openSegment ℝ p₁ q₁, crossC (q₁ - p₁) (z - p₁) = 0 := by
    intro z hz
    rw [← gonInterior_inter_line_eq_openSegment hn hc₁] at hz
    exact hz.2
  have h2 : ∀ z ∈ openSegment ℝ p₂ q₂, crossC (q₂ - p₂) (z - p₂) = 0 := by
    intro z hz
    rw [← gonInterior_inter_line_eq_openSegment hn hc₂] at hz
    exact hz.2
  have hpar : crossC (q₁ - p₁) (q₂ - p₂) ≠ 0 := by
    intro hp
    have hc : crossC (q₁ - p₁) (p₂ - p₁) = 0 := by
      obtain ⟨a, b, _, _, hab, hzeq⟩ := hz₁.2
      have h0 := h1 z₁ hz₁.1
      have hdecomp : z₁ - p₁ = (p₂ - p₁) + b • (q₂ - p₂) := by
        have ha : a = 1 - b := by linarith
        rw [← hzeq, ha, sub_smul, one_smul, smul_sub]; abel
      rw [hdecomp, crossC_add_right, crossC_smul_right, hp, mul_zero, add_zero] at h0
      exact h0
    exact legal_lines_distinct hn hc₁ hc₂ hne ⟨hp, hc⟩
  have hdiff1 : crossC (q₁ - p₁) (z₁ - z₂) = 0 := by
    have : z₁ - z₂ = (z₁ - p₁) - (z₂ - p₁) := by abel
    rw [this, crossC_sub_right, h1 z₁ hz₁.1, h1 z₂ hz₂.1, sub_zero]
  have hdiff2 : crossC (q₂ - p₂) (z₁ - z₂) = 0 := by
    have : z₁ - z₂ = (z₁ - p₂) - (z₂ - p₂) := by abel
    rw [this, crossC_sub_right, h2 z₁ hz₁.2, h2 z₂ hz₂.2, sub_zero]
  have hcr := cramer_2d (z := z₁ - z₂) hpar
  rw [crossC_skew (z₁ - z₂) (q₂ - p₂), hdiff2, neg_zero, zero_div, zero_smul,
    hdiff1, zero_div, zero_smul, add_zero] at hcr
  exact sub_eq_zero.mp hcr.symm

/-! ### Part 4: Cyclic order, cross-product signs, and crossing count -/

private noncomputable def bdyPt (n r : ℕ) : ℂ :=
  if r % 2 = 0 then vertex n (r / 2) else edgeMidpoint n (r / 2)

private lemma bdyPt_even (n i : ℕ) : bdyPt n (2 * i) = vertex n i := by
  unfold bdyPt
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * i) / 2 = i := by omega
  rw [if_pos h1, h2]

private lemma bdyPt_odd (n j : ℕ) : bdyPt n (2 * j + 1) = edgeMidpoint n j := by
  unfold bdyPt
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [if_neg h1, h2]

private lemma sin_pos_of_nat_div {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) :
    0 < Real.sin (Real.pi * (d : ℝ) / (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · exact (div_lt_iff₀ (by positivity)).mpr (by
      have : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
      nlinarith [Real.pi_pos])

private lemma crossC_vertex_tri_sign {n a b c : ℕ} (hn : 3 ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n) :
    let db := (b + n - a) % n
    let dc := (c + n - a) % n
    (0 < db ∧ db < dc → 0 < crossC (vertex n b - vertex n a) (vertex n c - vertex n a)) ∧
    (0 < dc ∧ dc < db → crossC (vertex n b - vertex n a) (vertex n c - vertex n a) < 0) := by
  intro db dc
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hshift : ∀ x : ℕ, x < n →
      vertex n x = Complex.exp ((((vAngle n a + 2 * Real.pi * ((x + n - a) % n : ℕ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    intro x hx
    rw [vertex_eq_exp]
    obtain ⟨m, hm⟩ := nat_sub_mod_eq_add_mul hx ha
    set dx := (x + n - a) % n
    have hdiff : vAngle n x = vAngle n a + 2 * Real.pi * (dx : ℝ) / (n : ℝ) +
        (m : ℝ) * (2 * Real.pi) := by
      unfold vAngle
      have hx_eq : (x : ℝ) = (a : ℝ) + (dx : ℝ) + (n : ℝ) * (m : ℝ) := by linarith
      rw [hx_eq]; field_simp [hn']
    rw [hdiff]
    have harg : ((((vAngle n a + 2 * Real.pi * (dx : ℝ) / (n : ℝ) + (m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) =
        (((vAngle n a + 2 * Real.pi * (dx : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, exp_add_int_two_pi_I]
  rw [hshift b hb, hshift c hc, vertex_eq_exp n a, crossC_exp_triangle]
  have h1 : (vAngle n a + 2 * Real.pi * (db : ℝ) / (n : ℝ) - vAngle n a) / 2 =
      Real.pi * (db : ℝ) / (n : ℝ) := by ring
  have h2 : (vAngle n a + 2 * Real.pi * (dc : ℝ) / (n : ℝ) - vAngle n a) / 2 =
      Real.pi * (dc : ℝ) / (n : ℝ) := by ring
  have h3 : (vAngle n a + 2 * Real.pi * (dc : ℝ) / (n : ℝ) -
      (vAngle n a + 2 * Real.pi * (db : ℝ) / (n : ℝ))) / 2 =
      Real.pi * ((dc : ℝ) - (db : ℝ)) / (n : ℝ) := by ring
  rw [h1, h2, h3]
  have hdb_lt : db < n := Nat.mod_lt _ hn0
  have hdc_lt : dc < n := Nat.mod_lt _ hn0
  constructor
  · rintro ⟨hdb0, hlt⟩
    have s1 := sin_pos_of_nat_div hdb0 hdb_lt
    have s2 := sin_pos_of_nat_div (by omega : 0 < dc) hdc_lt
    have hsub : (dc : ℝ) - (db : ℝ) = ((dc - db : ℕ) : ℝ) := by
      exact_mod_cast (Nat.cast_sub hlt.le).symm
    rw [hsub]
    have s3 := sin_pos_of_nat_div (by omega : 0 < dc - db) (by omega : dc - db < n)
    positivity
  · rintro ⟨hdc0, hlt⟩
    have s1 := sin_pos_of_nat_div (by omega : 0 < db) hdb_lt
    have s2 := sin_pos_of_nat_div hdc0 hdc_lt
    have hsub : Real.pi * ((dc : ℝ) - (db : ℝ)) / (n : ℝ) =
        -(Real.pi * ((db - dc : ℕ) : ℝ) / (n : ℝ)) := by
      have : (db : ℝ) - (dc : ℝ) = ((db - dc : ℕ) : ℝ) := by
        exact_mod_cast (Nat.cast_sub hlt.le).symm
      linarith [show Real.pi * ((dc : ℝ) - (db : ℝ)) / (n : ℝ) =
          -(Real.pi * ((db : ℝ) - (dc : ℝ)) / (n : ℝ)) by ring,
        congrArg (fun x => -(Real.pi * x / (n : ℝ))) this]
    rw [hsub, Real.sin_neg]
    have s3 := sin_pos_of_nat_div (by omega : 0 < db - dc) (by omega : db - dc < n)
    have hprod : 0 < 4 * Real.sin (Real.pi * (db : ℝ) / (n : ℝ)) *
        Real.sin (Real.pi * ((db - dc : ℕ) : ℝ) / (n : ℝ)) *
        Real.sin (Real.pi * (dc : ℝ) / (n : ℝ)) := by positivity
    linarith

private lemma crossC_chord_vertex_sign {n i j a : ℕ} (hn : 3 ≤ n)
    (hij : (i, j) ∈ legalChords n) (ha : a < n) :
    let dj := (j + n - i) % n
    let da := (a + n - i) % n
    (0 < da ∧ da ≤ dj → crossC (edgeMidpoint n j - vertex n i) (vertex n a - vertex n i) < 0) ∧
    (dj < da → 0 < crossC (edgeMidpoint n j - vertex n i) (vertex n a - vertex n i)) := by
  intro dj da
  simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
  obtain ⟨⟨hi, hj⟩, hne1, hne2⟩ := hij
  have hdecomp : edgeMidpoint n j - vertex n i =
      ((vertex n j - vertex n i) + (vertex n ((j + 1) % n) - vertex n i)) / 2 := by
    unfold edgeMidpoint; ring
  rw [hdecomp, crossC_div_two_left, crossC_add_left]
  have hn0 : 0 < n := by omega
  have hj1_lt : (j + 1) % n < n := Nat.mod_lt _ hn0
  have hdj_pos : 0 < dj := by
    by_contra h
    have h0 : (j + n - i) % n = 0 := by omega
    exact hne1 ((cyc_dist_eq_zero_iff hi hj).mp h0).symm
  have hdj_lt : dj + 1 < n := by
    have hlt : dj < n := Nat.mod_lt _ hn0
    by_contra h
    have hdj_eq : (j + n - i) % n = n - 1 := by omega
    rw [cyc_dist_eq_sub hj hi] at hdj_eq
    rw [add_one_mod_eq hj] at hne2
    split_ifs at hdj_eq hne2 <;> omega
  have hdj1 : ((j + 1) % n + n - i) % n = dj + 1 := by
    rw [cyc_dist_succ_mod hi hj, Nat.mod_eq_of_lt hdj_lt]
  have ht1 := crossC_vertex_tri_sign hn hi hj ha
  have ht2 := crossC_vertex_tri_sign hn hi hj1_lt ha
  dsimp only at ht1 ht2
  rw [hdj1] at ht2
  constructor
  · rintro ⟨hda0, hdale⟩
    have h2 := ht2.2 ⟨hda0, by omega⟩
    by_cases heq : da = dj
    · have haeq : a = j := cyc_dist_inj hi ha hj heq
      rw [haeq] at h2 ⊢
      rw [crossC_self]; linarith
    · have h1 := ht1.2 ⟨hda0, by omega⟩
      linarith
  · intro hdgt
    have h1 := ht1.1 ⟨hdj_pos, hdgt⟩
    by_cases heq : da = dj + 1
    · have haeq : a = (j + 1) % n := cyc_dist_inj hi ha hj1_lt (by rw [hdj1]; exact heq)
      rw [haeq] at h1 ⊢
      rw [crossC_self]; linarith
    · have h2 := ht2.1 ⟨by omega, by omega⟩
      linarith

private lemma crossC_chord_bdyPt_sign {n i j r : ℕ} (hn : 3 ≤ n)
    (hij : (i, j) ∈ legalChords n) (hr : r < 2 * n) :
    let p := 2 * i
    let q := 2 * j + 1
    let dq := (q + 2 * n - p) % (2 * n)
    let dr := (r + 2 * n - p) % (2 * n)
    (0 < dr ∧ dr < dq → crossC (edgeMidpoint n j - vertex n i) (bdyPt n r - vertex n i) < 0) ∧
    (dq < dr → 0 < crossC (edgeMidpoint n j - vertex n i) (bdyPt n r - vertex n i)) := by
  intro p q dq dr
  have hij_copy := hij
  simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
  obtain ⟨⟨hi, hj⟩, hne1, hne2⟩ := hij
  set dj := (j + n - i) % n
  have hdj_pos : 0 < dj := by
    by_contra h
    exact hne1 ((cyc_dist_eq_zero_iff hi hj).mp (by omega)).symm
  have hdj_lt : dj + 1 < n := by
    have hlt : dj < n := Nat.mod_lt _ (by omega)
    by_contra h
    have h1 : (j + n - i) % n = n - 1 := by omega
    rw [cyc_dist_eq_sub hj hi] at h1
    rw [add_one_mod_eq hj] at hne2
    split_ifs at h1 hne2 <;> omega
  have hdq_eq : dq = 2 * dj + 1 := cyc_dist_double_succ hj hi
  by_cases hpar : r % 2 = 0
  · set a := r / 2
    have hr_eq : r = 2 * a := by omega
    have ha : a < n := by omega
    rw [hr_eq, bdyPt_even]
    set da := (a + n - i) % n
    have hdr_eq : dr = 2 * da := by
      dsimp [dr, p, da]; rw [hr_eq]; exact cyc_dist_double ha hi
    have hv := crossC_chord_vertex_sign hn hij_copy ha
    dsimp only at hv
    rw [hdq_eq, hdr_eq]
    exact ⟨fun ⟨h1, h2⟩ => hv.1 ⟨by omega, by omega⟩, fun h => hv.2 (by omega)⟩
  · set b := r / 2
    have hr_eq : r = 2 * b + 1 := by omega
    have hb : b < n := by omega
    rw [hr_eq, bdyPt_odd]
    set db := (b + n - i) % n
    have hdr_eq : dr = 2 * db + 1 := by
      dsimp [dr, p, db]; rw [hr_eq]; exact cyc_dist_double_succ hb hi
    have hdecomp : edgeMidpoint n b - vertex n i =
        ((vertex n b - vertex n i) + (vertex n ((b + 1) % n) - vertex n i)) / 2 := by
      unfold edgeMidpoint; ring
    rw [hdecomp, crossC_div_two_right, crossC_add_right]
    have hb1_lt : (b + 1) % n < n := Nat.mod_lt _ (by omega)
    have hv1 := crossC_chord_vertex_sign hn hij_copy hb
    have hv2 := crossC_chord_vertex_sign hn hij_copy hb1_lt
    dsimp only at hv1 hv2
    have hdb1 : ((b + 1) % n + n - i) % n = (db + 1) % n := cyc_dist_succ_mod hi hb
    rw [hdb1] at hv2
    rw [hdq_eq, hdr_eq]
    constructor
    · rintro ⟨_, hlt⟩
      have hdb_lt : db < dj := by omega
      have h2 := hv2.1 ⟨by rw [Nat.mod_eq_of_lt (by omega : db + 1 < n)]; omega,
        by rw [Nat.mod_eq_of_lt (by omega : db + 1 < n)]; omega⟩
      by_cases hdb0 : db = 0
      · have hbi : b = i := (cyc_dist_eq_zero_iff hi hb).mp hdb0
        have hzero : crossC (edgeMidpoint n j - vertex n i) (vertex n b - vertex n i) = 0 := by
          rw [hbi, sub_self, crossC_skew, show crossC 0 _ = 0 by unfold crossC; simp, neg_zero]
        linarith
      · have h1 := hv1.1 ⟨by omega, by omega⟩
        linarith
    · intro hgt
      have hdb_gt : dj < db := by omega
      have hdb_lt : db < n := Nat.mod_lt _ (by omega)
      have h1 := hv1.2 hdb_gt
      by_cases hdbn : db + 1 = n
      · have hb1i : (b + 1) % n = i :=
          (cyc_dist_eq_zero_iff hi hb1_lt).mp (by rw [hdb1, hdbn, Nat.mod_self])
        have hzero : crossC (edgeMidpoint n j - vertex n i) (vertex n ((b + 1) % n) - vertex n i) = 0 := by
          rw [hb1i, sub_self, crossC_skew, show crossC 0 _ = 0 by unfold crossC; simp, neg_zero]
        linarith
      · have h2 := hv2.2 (by rw [Nat.mod_eq_of_lt (by omega : db + 1 < n)]; omega)
        linarith

private def cycInterleave (n : ℕ) (c₁ c₂ : ℕ × ℕ) : Prop :=
  let p₁ := 2 * c₁.1; let q₁ := 2 * c₁.2 + 1
  let p₂ := 2 * c₂.1; let q₂ := 2 * c₂.2 + 1
  let dq₁ := (q₁ + 2 * n - p₁) % (2 * n)
  let dp₂ := (p₂ + 2 * n - p₁) % (2 * n)
  let dq₂ := (q₂ + 2 * n - p₁) % (2 * n)
  (0 < dp₂ ∧ dp₂ < dq₁ ∧ dq₁ < dq₂) ∨ (0 < dq₂ ∧ dq₂ < dq₁ ∧ dq₁ < dp₂)

private lemma openSegment_nonempty_iff_cycInterleave {n : ℕ} (hn : 3 ≤ n)
    {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∈ legalChords n) (hc₂ : c₂ ∈ legalChords n) (hne : c₁ ≠ c₂) :
    (openSegment ℝ (vertex n c₁.1) (edgeMidpoint n c₁.2) ∩
      openSegment ℝ (vertex n c₂.1) (edgeMidpoint n c₂.2)).Nonempty ↔
      cycInterleave n c₁ c₂ := by
  set a := vertex n c₁.1; set b := edgeMidpoint n c₁.2
  set c := vertex n c₂.1; set d := edgeMidpoint n c₂.2
  set φ₁ : ℂ → ℝ := fun z => crossC (b - a) (z - a)
  set φ₂ : ℂ → ℝ := fun z => crossC (d - c) (z - c)
  have hc₁_mem := hc₁; have hc₂_mem := hc₂
  simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc₁ hc₂
  -- Helper: check opposite signs under φ₁ and φ₂
  have hsign1 := fun (r : ℕ) (hr : r < 2 * n) => crossC_chord_bdyPt_sign hn hc₁_mem hr
  have hsign2 := fun (r : ℕ) (hr : r < 2 * n) => crossC_chord_bdyPt_sign hn hc₂_mem hr
  have hφ1_inter : φ₁ c * φ₁ d < 0 ↔ cycInterleave n c₁ c₂ := by
    have hsp := hsign1 (2 * c₂.1) (by omega)
    have hsq := hsign1 (2 * c₂.2 + 1) (by omega)
    rw [bdyPt_even] at hsp; rw [bdyPt_odd] at hsq
    dsimp only at hsp hsq
    unfold cycInterleave
    set p₁ := 2 * c₁.1; set q₁ := 2 * c₁.2 + 1
    set p₂ := 2 * c₂.1; set q₂ := 2 * c₂.2 + 1
    set dq₁ := (q₁ + 2 * n - p₁) % (2 * n)
    set dp₂ := (p₂ + 2 * n - p₁) % (2 * n)
    set dq₂ := (q₂ + 2 * n - p₁) % (2 * n)
    have hdp2_eq : dp₂ = 2 * ((c₂.1 + n - c₁.1) % n) := cyc_dist_double hc₂.1.1 hc₁.1.1
    have hdq1_eq : dq₁ = 2 * ((c₁.2 + n - c₁.1) % n) + 1 := cyc_dist_double_succ hc₁.1.2 hc₁.1.1
    have hdq2_eq : dq₂ = 2 * ((c₂.2 + n - c₁.1) % n) + 1 := cyc_dist_double_succ hc₂.1.2 hc₁.1.1
    have hφ1_c_zero : dp₂ = 0 → φ₁ c = 0 := by
      intro h0
      have : c₂.1 = c₁.1 := (cyc_dist_eq_zero_iff hc₁.1.1 hc₂.1.1).mp (by omega)
      dsimp [φ₁, a, c]; rw [this, sub_self, crossC_skew, show crossC 0 _ = 0 by unfold crossC; simp, neg_zero]
    have hφ1_d_zero : dq₂ = dq₁ → φ₁ d = 0 := by
      intro h0
      have : c₂.2 = c₁.2 := cyc_dist_inj hc₁.1.1 hc₂.1.2 hc₁.1.2 (by omega)
      dsimp [φ₁, b, d]; rw [this, crossC_self]
    have hne_p_q : dp₂ ≠ dq₁ := by omega
    have hne_q_0 : dq₂ ≠ 0 := by omega
    constructor
    · intro hneg
      have hdp2_pos : 0 < dp₂ := by
        by_contra h0; have hc0 := hφ1_c_zero (by omega); rw [hc0, zero_mul] at hneg; linarith
      have hdq2_ne : dq₂ ≠ dq₁ := by
        intro h0; have hd0 := hφ1_d_zero h0; rw [hd0, mul_zero] at hneg; linarith
      rcases lt_or_gt_of_ne hne_p_q with h1 | h1 <;> rcases lt_or_gt_of_ne hdq2_ne with h2 | h2
      · have := hsp.1 ⟨hdp2_pos, h1⟩; have := hsq.1 ⟨by omega, h2⟩; nlinarith
      · exact Or.inl ⟨hdp2_pos, h1, h2⟩
      · exact Or.inr ⟨by omega, h2, h1⟩
      · have := hsp.2 h1; have := hsq.2 h2; nlinarith
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · have := hsp.1 ⟨h1, h2⟩; have := hsq.2 h3; nlinarith
      · have := hsp.2 h3; have := hsq.1 ⟨h1, h2⟩; nlinarith
  have hsymm : cycInterleave n c₁ c₂ ↔ cycInterleave n c₂ c₁ := by
    clear hsign1 hsign2 hφ1_inter
    unfold cycInterleave
    dsimp only
    rw [cyc_dist_eq_sub (a := 2 * c₁.2 + 1) (b := 2 * c₁.1) (n := 2 * n) (by omega) (by omega),
      cyc_dist_eq_sub (a := 2 * c₂.1) (b := 2 * c₁.1) (n := 2 * n) (by omega) (by omega),
      cyc_dist_eq_sub (a := 2 * c₂.2 + 1) (b := 2 * c₁.1) (n := 2 * n) (by omega) (by omega),
      cyc_dist_eq_sub (a := 2 * c₂.2 + 1) (b := 2 * c₂.1) (n := 2 * n) (by omega) (by omega),
      cyc_dist_eq_sub (a := 2 * c₁.1) (b := 2 * c₂.1) (n := 2 * n) (by omega) (by omega),
      cyc_dist_eq_sub (a := 2 * c₁.2 + 1) (b := 2 * c₂.1) (n := 2 * n) (by omega) (by omega)]
    split_ifs <;> omega
  have hφ2_inter : φ₂ a * φ₂ b < 0 ↔ cycInterleave n c₁ c₂ := by
    rw [hsymm]
    have hsp := hsign2 (2 * c₁.1) (by omega)
    have hsq := hsign2 (2 * c₁.2 + 1) (by omega)
    rw [bdyPt_even] at hsp; rw [bdyPt_odd] at hsq
    dsimp only at hsp hsq
    unfold cycInterleave
    set p₂ := 2 * c₂.1; set q₂ := 2 * c₂.2 + 1
    set p₁ := 2 * c₁.1; set q₁ := 2 * c₁.2 + 1
    set dq₂ := (q₂ + 2 * n - p₂) % (2 * n)
    set dp₁ := (p₁ + 2 * n - p₂) % (2 * n)
    set dq₁ := (q₁ + 2 * n - p₂) % (2 * n)
    have hdp1_eq : dp₁ = 2 * ((c₁.1 + n - c₂.1) % n) := cyc_dist_double hc₁.1.1 hc₂.1.1
    have hdq2_eq : dq₂ = 2 * ((c₂.2 + n - c₂.1) % n) + 1 := cyc_dist_double_succ hc₂.1.2 hc₂.1.1
    have hdq1_eq : dq₁ = 2 * ((c₁.2 + n - c₂.1) % n) + 1 := cyc_dist_double_succ hc₁.1.2 hc₂.1.1
    have hφ2_a_zero : dp₁ = 0 → φ₂ a = 0 := by
      intro h0
      have : c₁.1 = c₂.1 := (cyc_dist_eq_zero_iff hc₂.1.1 hc₁.1.1).mp (by omega)
      dsimp [φ₂, a, c]; rw [this, sub_self, crossC_skew, show crossC 0 _ = 0 by unfold crossC; simp, neg_zero]
    have hφ2_b_zero : dq₁ = dq₂ → φ₂ b = 0 := by
      intro h0
      have : c₁.2 = c₂.2 := cyc_dist_inj hc₂.1.1 hc₁.1.2 hc₂.1.2 (by omega)
      dsimp [φ₂, b, d]; rw [this, crossC_self]
    have hne_p_q : dp₁ ≠ dq₂ := by omega
    have hne_q_0 : dq₁ ≠ 0 := by omega
    constructor
    · intro hneg
      have hdp1_pos : 0 < dp₁ := by
        by_contra h0; have ha0 := hφ2_a_zero (by omega); rw [ha0, zero_mul] at hneg; linarith
      have hdq1_ne : dq₁ ≠ dq₂ := by
        intro h0; have hb0 := hφ2_b_zero h0; rw [hb0, mul_zero] at hneg; linarith
      rcases lt_or_gt_of_ne hne_p_q with h1 | h1 <;> rcases lt_or_gt_of_ne hdq1_ne with h2 | h2
      · have := hsp.1 ⟨hdp1_pos, h1⟩; have := hsq.1 ⟨by omega, h2⟩; nlinarith
      · exact Or.inl ⟨hdp1_pos, h1, h2⟩
      · exact Or.inr ⟨by omega, h2, h1⟩
      · have := hsp.2 h1; have := hsq.2 h2; nlinarith
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · have := hsp.1 ⟨h1, h2⟩; have := hsq.2 h3; nlinarith
      · have := hsp.2 h3; have := hsq.1 ⟨h1, h2⟩; nlinarith
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have hpar : crossC (b - a) (d - c) ≠ 0 := by
      intro hp
      have h0 : φ₁ z = 0 := (gonInterior_inter_line_eq_openSegment hn hc₁_mem ▸ hz1).2
      obtain ⟨s, t, _, _, hst, hzeq⟩ := hz2
      have hdecomp : z - a = (c - a) + t • (d - c) := by
        have hs : s = 1 - t := by linarith
        rw [← hzeq, hs, sub_smul, one_smul, smul_sub]; abel
      have hcol : crossC (b - a) (c - a) = 0 := by
        dsimp [φ₁] at h0; rw [hdecomp, crossC_add_right, crossC_smul_right, hp, mul_zero, add_zero] at h0
        exact h0
      exact legal_lines_distinct hn hc₁_mem hc₂_mem hne ⟨hp, hcol⟩
    obtain ⟨s, t, hs, ht, hst, hzeq⟩ := hz2
    have h0 : φ₁ z = 0 := (gonInterior_inter_line_eq_openSegment hn hc₁_mem ▸ hz1).2
    have hlin : φ₁ z = s * φ₁ c + t * φ₁ d := by
      dsimp [φ₁]
      have : z - a = s • (c - a) + t • (d - a) := by
        rw [← hzeq, smul_sub, smul_sub]
        have : s • a + t • a = a := by rw [← add_smul, hst, one_smul]
        calc s • c + t • d - a = s • c + t • d - (s • a + t • a) := by rw [this]
        _ = s • c - s • a + (t • d - t • a) := by abel
      rw [this, crossC_add_right, crossC_smul_right, crossC_smul_right]
    have hdiff : φ₁ d - φ₁ c = crossC (b - a) (d - c) := by
      dsimp [φ₁]; rw [← crossC_sub_right]; congr 1; abel
    have hφ1_neg : φ₁ c * φ₁ d < 0 := by
      have heq0 : s * φ₁ c + t * φ₁ d = 0 := by linarith
      have hc0 : φ₁ c ≠ 0 := by
        intro hc0; rw [hc0, mul_zero, zero_add] at heq0
        have hd0 : φ₁ d = 0 := (mul_eq_zero.mp heq0).resolve_left ht.ne'
        exact hpar (by linarith)
      have hmul : t * (φ₁ c * φ₁ d) = -(s * (φ₁ c) ^ 2) := by linear_combination φ₁ c * heq0
      have hneg : t * (φ₁ c * φ₁ d) < 0 := by
        rw [hmul]; have hsq := sq_pos_of_ne_zero hc0; nlinarith
      by_contra hge; push Not at hge; nlinarith
    exact hφ1_inter.mp hφ1_neg
  · intro hinter
    have h1 := hφ1_inter.mpr hinter
    have h2 := hφ2_inter.mpr hinter
    have hden1 : φ₁ c - φ₁ d ≠ 0 := by
      intro h
      rw [show φ₁ c = φ₁ d by linarith] at h1
      nlinarith [sq_nonneg (φ₁ d)]
    have hden2 : φ₂ a - φ₂ b ≠ 0 := by
      intro h
      rw [show φ₂ a = φ₂ b by linarith] at h2
      nlinarith [sq_nonneg (φ₂ b)]
    set t := φ₁ c / (φ₁ c - φ₁ d)
    set s := φ₂ a / (φ₂ a - φ₂ b)
    have ht0 : 0 < t := by
      dsimp [t]; rcases lt_or_gt_of_ne (show φ₁ c ≠ 0 by intro h; rw [h, zero_mul] at h1; linarith) with hc | hc
      · exact div_pos_of_neg_of_neg hc (by nlinarith)
      · exact div_pos hc (by nlinarith)
    have ht1 : t < 1 := by
      have : 0 < 1 - φ₁ c / (φ₁ c - φ₁ d) := by
        rw [one_sub_div hden1, show φ₁ c - φ₁ d - φ₁ c = -φ₁ d by ring]
        rcases lt_or_gt_of_ne (show φ₁ c ≠ 0 by intro h; rw [h, zero_mul] at h1; linarith) with hc | hc
        · exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
        · exact div_pos (by nlinarith) (by nlinarith)
      dsimp [t]; linarith
    have hs0 : 0 < s := by
      dsimp [s]; rcases lt_or_gt_of_ne (show φ₂ a ≠ 0 by intro h; rw [h, zero_mul] at h2; linarith) with ha | ha
      · exact div_pos_of_neg_of_neg ha (by nlinarith)
      · exact div_pos ha (by nlinarith)
    have hs1 : s < 1 := by
      have : 0 < 1 - φ₂ a / (φ₂ a - φ₂ b) := by
        rw [one_sub_div hden2, show φ₂ a - φ₂ b - φ₂ a = -φ₂ b by ring]
        rcases lt_or_gt_of_ne (show φ₂ a ≠ 0 by intro h; rw [h, zero_mul] at h2; linarith) with ha | ha
        · exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
        · exact div_pos (by nlinarith) (by nlinarith)
      dsimp [s]; linarith
    set z := (1 - t) • c + t • d
    have hz2 : z ∈ openSegment ℝ c d := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hz1 : z ∈ openSegment ℝ a b := by
      rw [← gonInterior_inter_line_eq_openSegment hn hc₁_mem]
      refine ⟨openSegment_legal_subset_gonInterior hn hc₂_mem hz2, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have hdecomp : z - a = (1 - t) • (c - a) + t • (d - a) := by dsimp only [z]; module
      rw [hdecomp, crossC_add_right, crossC_smul_right, crossC_smul_right]
      change (1 - t) * φ₁ c + t * φ₁ d = 0
      dsimp [t]
      apply mul_right_cancel₀ hden1
      rw [add_mul, mul_right_comm (1 - _), sub_mul, one_mul, div_mul_cancel₀ _ hden1,
        mul_right_comm (_ / _), div_mul_cancel₀ _ hden1]
      ring
    exact ⟨z, hz1, hz2⟩

/-! ### Part 5: Exact crossing count 3 * |orderedCrossings n| = n^2 * (n - 1) * (n - 2) -/

private noncomputable def orderedCrossings (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((legalChords n) ×ˢ (legalChords n)).filter fun p => cycInterleave n p.1 p.2

private lemma cycInterleave_ne {n : ℕ} {c₁ c₂ : ℕ × ℕ} (h : cycInterleave n c₁ c₂) :
    c₁ ≠ c₂ := by
  intro heq; subst heq
  unfold cycInterleave at h
  dsimp only at h
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
  · have : (2 * c₁.1 + 2 * n - 2 * c₁.1) % (2 * n) = 0 := by
      rw [show 2 * c₁.1 + 2 * n - 2 * c₁.1 = 2 * n by omega, Nat.mod_self]
    omega
  · omega

private lemma sum_mul_pred (n : ℕ) :
    3 * ∑ a ∈ Finset.range n, a * (a - 1) = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
        show k + 1 + 1 + 1 - 1 = k + 2 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega]
      ring

private lemma card_lt_pairs (m : ℕ) :
    2 * (((Finset.range m) ×ˢ (Finset.range m)).filter fun p => p.1 < p.2).card =
      m * (m - 1) := by
  have hsum : (((Finset.range m) ×ˢ (Finset.range m)).filter fun p => p.1 < p.2).card =
      ∑ j ∈ Finset.range m, j := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : ((Finset.range m).filter fun i => i < j) = Finset.range j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.card_filter, this, Finset.card_range]
  rw [hsum]
  clear hsum
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases k with _ | k'
    · simp
    · rw [show k' + 1 - 1 = k' by omega, show k' + 1 + 1 - 1 = k' + 1 by omega]; ring

private lemma card_orderedCrossings {n : ℕ} (hn : 3 ≤ n) :
    3 * (orderedCrossings n).card = n ^ 2 * (n - 1) * (n - 2) := by
  -- Biject orderedCrossings n with {(i₁, a, b₁, b₂) | i₁ < n, 1 ≤ a < n, b₁ < n, b₂ < n,
  --   (a ≤ b₁ ∧ b₁ < b₂) ∨ (b₂ < b₁ ∧ b₁ < a)}
  let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (((Finset.range n) ×ˢ (Finset.Ico 1 n)) ×ˢ
      ((Finset.range n) ×ˢ (Finset.range n))).filter fun x =>
        (x.1.2 ≤ x.2.1 ∧ x.2.1 < x.2.2) ∨ (x.2.2 < x.2.1 ∧ x.2.1 < x.1.2)
  have hbij : (orderedCrossings n).card = T.card := by
    refine Finset.card_bij
      (fun p _ => ((p.1.1, (p.2.1 + n - p.1.1) % n),
        ((p.1.2 + n - p.1.1) % n, (p.2.2 + n - p.1.1) % n)))
      ?_ ?_ ?_
    · intro p hp
      simp only [orderedCrossings, legalChords, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp
      obtain ⟨⟨⟨⟨hi₁, hj₁⟩, hne₁₁, hne₁₂⟩, ⟨⟨hi₂, hj₂⟩, hne₂₁, hne₂₂⟩⟩, hinter⟩ := hp
      unfold cycInterleave at hinter
      dsimp only at hinter
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      set a := (p.2.1 + n - p.1.1) % n
      set b₁ := (p.1.2 + n - p.1.1) % n
      set b₂ := (p.2.2 + n - p.1.1) % n
      have hdp2 : (2 * p.2.1 + 2 * n - 2 * p.1.1) % (2 * n) = 2 * a := cyc_dist_double hi₂ hi₁
      have hdq1 : (2 * p.1.2 + 1 + 2 * n - 2 * p.1.1) % (2 * n) = 2 * b₁ + 1 := cyc_dist_double_succ hj₁ hi₁
      have hdq2 : (2 * p.2.2 + 1 + 2 * n - 2 * p.1.1) % (2 * n) = 2 * b₂ + 1 := cyc_dist_double_succ hj₂ hi₁
      rw [hdp2, hdq1, hdq2] at hinter
      have ha_lt : a < n := Nat.mod_lt _ (by omega)
      have hb₁_lt : b₁ < n := Nat.mod_lt _ (by omega)
      have hb₂_lt : b₂ < n := Nat.mod_lt _ (by omega)
      refine ⟨⟨⟨hi₁, ⟨by omega, ha_lt⟩⟩, ⟨hb₁_lt, hb₂_lt⟩⟩, ?_⟩
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [orderedCrossings, legalChords, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp₁ hp₂
      have h1 := congrArg (fun x => x.1.1) heq
      have h2 := congrArg (fun x => x.1.2) heq
      have h3 := congrArg (fun x => x.2.1) heq
      have h4 := congrArg (fun x => x.2.2) heq
      dsimp only at h1 h2 h3 h4
      have hi₁ : p₁.1.1 = p₂.1.1 := h1
      have hi₂ : p₁.2.1 = p₂.2.1 := cyc_dist_inj hp₂.1.1.1.1 hp₁.1.2.1.1 hp₂.1.2.1.1 (hi₁ ▸ h2)
      have hj₁ : p₁.1.2 = p₂.1.2 := cyc_dist_inj hp₂.1.1.1.1 hp₁.1.1.1.2 hp₂.1.1.1.2 (hi₁ ▸ h3)
      have hj₂ : p₁.2.2 = p₂.2.2 := cyc_dist_inj hp₂.1.1.1.1 hp₁.1.2.1.2 hp₂.1.2.1.2 (hi₁ ▸ h4)
      exact Prod.ext (Prod.ext hi₁ hj₁) (Prod.ext hi₂ hj₂)
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hx
      obtain ⟨⟨⟨hi₁, ⟨ha1, han⟩⟩, ⟨hb₁n, hb₂n⟩⟩, hcond⟩ := hx
      set i₁ := x.1.1; set a := x.1.2; set b₁ := x.2.1; set b₂ := x.2.2
      set i₂ := (i₁ + a) % n
      set j₁ := (i₁ + b₁) % n
      set j₂ := (i₁ + b₂) % n
      refine ⟨((i₁, j₁), (i₂, j₂)), ?_, ?_⟩
      · simp only [orderedCrossings, legalChords, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range]
        have hi₂_lt : i₂ < n := Nat.mod_lt _ (by omega)
        have hj₁_lt : j₁ < n := Nat.mod_lt _ (by omega)
        have hj₂_lt : j₂ < n := Nat.mod_lt _ (by omega)
        have ha_eq : (i₂ + n - i₁) % n = a := cyc_dist_add_mod hi₁ han
        have hb₁_eq : (j₁ + n - i₁) % n = b₁ := cyc_dist_add_mod hi₁ hb₁n
        have hb₂_eq : (j₂ + n - i₁) % n = b₂ := cyc_dist_add_mod hi₁ hb₂n
        have hdp2 : (2 * i₂ + 2 * n - 2 * i₁) % (2 * n) = 2 * a := by
          rw [cyc_dist_double hi₂_lt hi₁, ha_eq]
        have hdq1 : (2 * j₁ + 1 + 2 * n - 2 * i₁) % (2 * n) = 2 * b₁ + 1 := by
          rw [cyc_dist_double_succ hj₁_lt hi₁, hb₁_eq]
        have hdq2 : (2 * j₂ + 1 + 2 * n - 2 * i₁) % (2 * n) = 2 * b₂ + 1 := by
          rw [cyc_dist_double_succ hj₂_lt hi₁, hb₂_eq]
        refine ⟨⟨⟨⟨hi₁, hj₁_lt⟩, ?_, ?_⟩,
          ⟨⟨hi₂_lt, hj₂_lt⟩, ?_, ?_⟩⟩, ?_⟩
        · intro h
          have hb0 : b₁ = 0 := by
            rw [← hb₁_eq, ← h, (cyc_dist_eq_zero_iff hi₁ hi₁).mpr rfl]
          omega
        · intro h
          have h0 : (b₁ + 1) % n = 0 := by
            rw [← hb₁_eq, ← cyc_dist_succ_mod hi₁ hj₁_lt, ← h, (cyc_dist_eq_zero_iff hi₁ hi₁).mpr rfl]
          rw [Nat.mod_eq_of_lt (by omega : b₁ + 1 < n)] at h0
          omega
        · intro h
          have hab : a = b₂ := by rw [← ha_eq, ← hb₂_eq, h]
          omega
        · intro h
          have h0 : a = (b₂ + 1) % n := by
            rw [← ha_eq, h, cyc_dist_succ_mod hi₁ hj₂_lt, hb₂_eq]
          rw [add_one_mod_eq hb₂n] at h0
          clear ha_eq hb₁_eq hb₂_eq hdp2 hdq1 hdq2
          split_ifs at h0 <;> omega
        · unfold cycInterleave; dsimp only; rw [hdp2, hdq1, hdq2]; omega
      · dsimp only
        have ha_eq : (i₂ + n - i₁) % n = a := cyc_dist_add_mod hi₁ han
        have hb₁_eq : (j₁ + n - i₁) % n = b₁ := cyc_dist_add_mod hi₁ hb₁n
        have hb₂_eq : (j₂ + n - i₁) % n = b₂ := cyc_dist_add_mod hi₁ hb₂n
        exact Prod.ext (Prod.ext rfl ha_eq) (Prod.ext hb₁_eq hb₂_eq)
  rw [hbij]
  have hTcard : 2 * T.card = n * (2 * ∑ a ∈ Finset.range n, a * (a - 1)) := by
    have h1 : T.card = ∑ ia ∈ (Finset.range n) ×ˢ (Finset.Ico 1 n),
        (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb =>
          (ia.2 ≤ bb.1 ∧ bb.1 < bb.2) ∨ (bb.2 < bb.1 ∧ bb.1 < ia.2)).card := by
      dsimp [T]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun ia _ => ?_
      rw [Finset.card_filter]
    have hfiber : ∀ a : ℕ, 1 ≤ a → a < n →
        2 * (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb =>
          (a ≤ bb.1 ∧ bb.1 < bb.2) ∨ (bb.2 < bb.1 ∧ bb.1 < a)).card =
          (n - a) * (n - a - 1) + a * (a - 1) := by
      intro a ha1 han
      have hdisj : Disjoint
          (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb => a ≤ bb.1 ∧ bb.1 < bb.2)
          (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb => bb.2 < bb.1 ∧ bb.1 < a) := by
        rw [Finset.disjoint_left]
        intro bb h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      have hunion : (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb =>
            (a ≤ bb.1 ∧ bb.1 < bb.2) ∨ (bb.2 < bb.1 ∧ bb.1 < a)) =
          (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb => a ≤ bb.1 ∧ bb.1 < bb.2) ∪
          (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb => bb.2 < bb.1 ∧ bb.1 < a) := by
        ext bb; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hunion, Finset.card_union_of_disjoint hdisj, mul_add]
      have hc1 : (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb =>
            a ≤ bb.1 ∧ bb.1 < bb.2).card =
          (((Finset.range (n - a)) ×ˢ (Finset.range (n - a))).filter fun p => p.1 < p.2).card := by
        refine Finset.card_bij (fun bb _ => (bb.1 - a, bb.2 - a)) ?_ ?_ ?_
        · intro bb hbb
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hbb ⊢
          omega
        · intro b₁ hb₁ b₂ hb₂ heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb₁ hb₂
          have e1 := congrArg Prod.fst heq
          have e2 := congrArg Prod.snd heq
          dsimp only at e1 e2
          exact Prod.ext (by omega) (by omega)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨(p.1 + a, p.2 + a), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · exact Prod.ext (by omega) (by omega)
      have hc2 : (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb =>
            bb.2 < bb.1 ∧ bb.1 < a).card =
          (((Finset.range a) ×ˢ (Finset.range a)).filter fun p => p.1 < p.2).card := by
        refine Finset.card_bij (fun bb _ => (bb.2, bb.1)) ?_ ?_ ?_
        · intro bb hbb
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hbb ⊢
          omega
        · intro b₁ _ b₂ _ heq
          exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      rw [hc1, hc2, card_lt_pairs (n - a), card_lt_pairs a]
    rw [h1, Finset.mul_sum, Finset.sum_product]
    have hinner : ∀ i₁ ∈ Finset.range n,
        ∑ a ∈ Finset.Ico 1 n,
          2 * (((Finset.range n) ×ˢ (Finset.range n)).filter fun bb =>
            (a ≤ bb.1 ∧ bb.1 < bb.2) ∨ (bb.2 < bb.1 ∧ bb.1 < a)).card =
          2 * ∑ a ∈ Finset.range n, a * (a - 1) := by
      intro _ _
      rw [Finset.sum_congr rfl fun a ha => hfiber a (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2,
        Finset.sum_add_distrib]
      have hrev : ∑ a ∈ Finset.Ico 1 n, (n - a) * (n - a - 1) =
          ∑ a ∈ Finset.Ico 1 n, a * (a - 1) := by
        refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Ico] at ha₁ ha₂; omega
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨n - b, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro a _; rfl
      have hzero : ∑ a ∈ Finset.range n, a * (a - 1) = ∑ a ∈ Finset.Ico 1 n, a * (a - 1) := by
        have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp
      rw [hrev, ← two_mul, hzero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum := sum_mul_pred n
  have hsq : n ^ 2 = n * n := sq n
  nlinarith

/-! ### Part 6: Convex open-tile partition induction -/

private structure ConvexPart (S : Set ℂ) where
  parts : Finset (Set ℂ)
  nonempty : ∀ C ∈ parts, C.Nonempty
  isOpen : ∀ C ∈ parts, IsOpen C
  convex : ∀ C ∈ parts, Convex ℝ C
  disjoint : (parts : Set (Set ℂ)).PairwiseDisjoint id
  union_eq : (⋃ C ∈ parts, C) = S

private lemma convexPart_connectedComponentIn {S : Set ℂ} (P : ConvexPart S)
    {C : Set ℂ} (hC : C ∈ P.parts) {x : ℂ} (hx : x ∈ C) :
    connectedComponentIn S x = C := by
  have hCsub : C ⊆ S := by
    intro y hy; rw [← P.union_eq]; exact Set.mem_biUnion hC hy
  apply Set.Subset.antisymm
  · let rest : Set ℂ := ⋃ D ∈ P.parts.erase C, D
    have hrest_open : IsOpen rest :=
      isOpen_biUnion fun D hD => P.isOpen D (Finset.mem_of_mem_erase hD)
    have hcover : connectedComponentIn S x ⊆ C ∪ rest := by
      intro y hy
      have hyS : y ∈ S := connectedComponentIn_subset S x hy
      rw [← P.union_eq] at hyS
      simp only [Set.mem_iUnion, exists_prop] at hyS
      obtain ⟨D, hD, hyD⟩ := hyS
      by_cases hDC : D = C
      · exact Or.inl (hDC ▸ hyD)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hDC, hD⟩) hyD)
    have hdisj : Disjoint C rest := by
      rw [Set.disjoint_left]
      intro y hyC hyR
      simp only [rest, Set.mem_iUnion, exists_prop] at hyR
      obtain ⟨D, hD, hyD⟩ := hyR
      have hDC : D ≠ C := (Finset.mem_erase.mp hD).1
      exact Set.disjoint_left.mp (P.disjoint hC (Finset.mem_of_mem_erase hD) hDC.symm) hyC hyD
    have hpre : IsPreconnected (connectedComponentIn S x) := isPreconnected_connectedComponentIn
    have hmeet : (connectedComponentIn S x ∩ C).Nonempty :=
      ⟨x, mem_connectedComponentIn (hCsub hx), hx⟩
    by_contra hnot
    have hmeet_rest : (connectedComponentIn S x ∩ rest).Nonempty := by
      obtain ⟨y, hy1, hy2⟩ := Set.not_subset.mp hnot
      exact ⟨y, hy1, (hcover hy1).resolve_left hy2⟩
    obtain ⟨y, hy1, hyC, hyR⟩ := hpre C rest (P.isOpen C hC) hrest_open hcover hmeet hmeet_rest
    exact Set.disjoint_left.mp hdisj hyC hyR
  · exact (P.convex C hC).isPreconnected.subset_connectedComponentIn hx hCsub

private lemma convexPart_components_eq {S : Set ℂ} (P : ConvexPart S) :
    connectedComponentIn S '' S = (P.parts : Set (Set ℂ)) := by
  ext U
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← P.union_eq] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨C, hC, hxC⟩ := hx
    rw [convexPart_connectedComponentIn P hC hxC]
    exact hC
  · intro hU
    obtain ⟨x, hx⟩ := P.nonempty U hU
    have hxS : x ∈ S := by rw [← P.union_eq]; exact Set.mem_biUnion hU hx
    exact ⟨x, hxS, convexPart_connectedComponentIn P hU hx⟩

private lemma convexPart_ncard {S : Set ℂ} (P : ConvexPart S) :
    (connectedComponentIn S '' S).ncard = P.parts.card := by
  rw [convexPart_components_eq P, Set.ncard_coe_finset]

private def cutSet (n : ℕ) (T : Finset (ℕ × ℕ)) : Set ℂ :=
  gonInterior n \ ⋃ c ∈ T, openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2)

private lemma cutSet_legalChords_eq {n : ℕ} (hn : 3 ≤ n) :
    cutSet n (legalChords n) = gonInterior n \ diagonalSet n := by
  ext z
  simp only [cutSet, diagonalSet, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hz, hno⟩
    refine ⟨hz, ?_⟩
    rintro ⟨i, hi, j, hj, ⟨h1, h2⟩, hseg⟩
    have hc : (i, j) ∈ legalChords n := by
      simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩, h1, h2⟩
    have hopen : z ∈ openSegment ℝ (vertex n i) (edgeMidpoint n j) := by
      rw [← gonInterior_inter_segment_eq_openSegment hn hc]
      exact ⟨hz, hseg⟩
    exact hno ⟨(i, j), hc, hopen⟩
  · rintro ⟨hz, hno⟩
    refine ⟨hz, ?_⟩
    rintro ⟨c, hc, hopen⟩
    have hc' := hc
    simp only [legalChords, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc'
    exact hno ⟨c.1, Finset.mem_range.mpr hc'.1.1, c.2, Finset.mem_range.mpr hc'.1.2,
      ⟨hc'.2.1, hc'.2.2⟩, openSegment_subset_segment ℝ _ _ hopen⟩

private lemma cutSet_insert (n : ℕ) (T : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    cutSet n (insert c T) =
      cutSet n T \ openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2) := by
  ext z
  simp only [cutSet, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_insert, exists_prop,
    or_and_right, exists_or, exists_eq_left]
  constructor
  · rintro ⟨hz, hno⟩
    exact ⟨⟨hz, fun h => hno (Or.inr h)⟩, fun h => hno (Or.inl h)⟩
  · rintro ⟨⟨hz, hT⟩, hc⟩
    refine ⟨hz, ?_⟩
    rintro (h | h)
    · exact hc h
    · exact hT h

private lemma convexPart_empty {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : ConvexPart (cutSet n ∅), P.parts.card = 1 := by
  have heq : cutSet n ∅ = gonInterior n := by
    ext z; simp [cutSet]
  rw [heq]
  refine ⟨{
    parts := {gonInterior n}
    nonempty := fun C hC => by
      rw [Finset.mem_singleton.mp hC]; exact ⟨0, zero_mem_gonInterior hn⟩
    isOpen := fun C hC => by
      rw [Finset.mem_singleton.mp hC]; exact isOpen_gonInterior hn
    convex := fun C hC => by
      rw [Finset.mem_singleton.mp hC]; exact convex_gonInterior hn
    disjoint := by simp
    union_eq := by simp
  }, by simp⟩

private def chordCrossPts (n : ℕ) (T : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Set ℂ :=
  openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2) ∩
    ⋃ c' ∈ T, openSegment ℝ (vertex n c'.1) (edgeMidpoint n c'.2)

private lemma chordCrossPts_finite {n : ℕ} (hn : 3 ≤ n) {T : Finset (ℕ × ℕ)}
    (hT : T ⊆ legalChords n) {c : ℕ × ℕ} (hc : c ∈ legalChords n) (hcT : c ∉ T) :
    (chordCrossPts n T c).Finite := by
  have heq : chordCrossPts n T c =
      ⋃ c' ∈ T, (openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2) ∩
        openSegment ℝ (vertex n c'.1) (edgeMidpoint n c'.2)) := by
    ext z; simp [chordCrossPts]
  rw [heq]
  refine T.finite_toSet.biUnion fun c' hc' => ?_
  have hne : c ≠ c' := fun h => hcT (h ▸ hc')
  exact (openSegment_inter_subsingleton hn hc (hT hc') hne).finite

private lemma convexPart_step {n : ℕ} (hn : 3 ≤ n) {T : Finset (ℕ × ℕ)}
    (hT : T ⊆ legalChords n) {c : ℕ × ℕ} (hc : c ∈ legalChords n) (hcT : c ∉ T)
    (P : ConvexPart (cutSet n T)) :
    ∃ P' : ConvexPart (cutSet n (insert c T)),
      P'.parts.card = P.parts.card + 1 + (chordCrossPts n T c).ncard := by
  set p := vertex n c.1
  set q := edgeMidpoint n c.2
  set seg := openSegment ℝ p q
  set φ : ℂ → ℝ := fun z => crossC (q - p) (z - p)
  have hφ_cont : Continuous φ := by
    dsimp [φ]; exact (continuous_crossC_right _).comp (continuous_id.sub continuous_const)
  have hline : gonInterior n ∩ {z | φ z = 0} = seg :=
    gonInterior_inter_line_eq_openSegment hn hc
  have hseg_φ : ∀ z ∈ seg, φ z = 0 := by
    intro z hz
    rw [← hline] at hz
    exact hz.2
  have hφ_aff : ∀ (x y : ℂ) (a b : ℝ), a + b = 1 → φ (a • x + b • y) = a * φ x + b * φ y := by
    intro x y a b hab
    change crossC (q - p) (a • x + b • y - p) = a * crossC (q - p) (x - p) + b * crossC (q - p) (y - p)
    have hsub : a • x + b • y - p = a • (x - p) + b • (y - p) := by
      have hp : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
      calc a • x + b • y - p = a • x + b • y - (a • p + b • p) := by rw [hp]
      _ = a • (x - p) + b • (y - p) := by simp only [smul_sub]; abel
    rw [hsub, crossC_add_right, crossC_smul_right, crossC_smul_right]
  have hC_sub_int : ∀ C ∈ P.parts, C ⊆ gonInterior n := by
    intro C hC z hz
    have hzS : z ∈ cutSet n T := by rw [← P.union_eq]; exact Set.mem_biUnion hC hz
    exact hzS.1
  have hC_seg_eq : ∀ C ∈ P.parts, C ∩ seg = C ∩ {z | φ z = 0} := by
    intro C hC
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzC, hzS⟩
      exact ⟨hzC, hseg_φ z hzS⟩
    · rintro ⟨hzC, hzφ⟩
      refine ⟨hzC, ?_⟩
      rw [← hline]
      exact ⟨hC_sub_int C hC hzC, hzφ⟩
  -- Split P.parts into hit and miss
  let hit := P.parts.filter fun C => (C ∩ seg).Nonempty
  let miss := P.parts.filter fun C => ¬ (C ∩ seg).Nonempty
  let negPart (C : Set ℂ) : Set ℂ := C ∩ {z | φ z < 0}
  let posPart (C : Set ℂ) : Set ℂ := C ∩ {z | 0 < φ z}
  have hne_pq : p ≠ q := vertex_ne_edgeMidpoint hn
  have hneg_pos_nonempty : ∀ C ∈ hit, (negPart C).Nonempty ∧ (posPart C).Nonempty := by
    intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨hCP, ⟨z₀, hz₀C, hz₀seg⟩⟩ := hC
    have hz₀φ : crossC (q - p) (z₀ - p) = 0 := hseg_φ z₀ hz₀seg
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (P.isOpen C hCP) z₀ hz₀C
    set d := q - p
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne_pq.symm
    set w := Complex.I * d
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (mul_ne_zero Complex.I_ne_zero hd_ne)
    have hcross_w : crossC (q - p) w = dotC d d := by
      change crossC d (Complex.I * d) = dotC d d
      unfold crossC dotC
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have hdot_pos : 0 < dotC d d :=
      lt_of_le_of_ne (dotC_self_nonneg d) (fun h => hd_ne (dotC_self_eq_zero.mp h.symm))
    set t := ε / (2 * ‖w‖)
    have ht_pos : 0 < t := by positivity
    have htw_lt : ‖t • w‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      have : ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp [hw_norm_pos.ne']
      linarith
    have hpt_pos : z₀ + t • w ∈ C := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact htw_lt
    have hpt_neg : z₀ + (-t) • w ∈ C := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
      exact htw_lt
    have hφ_pos : 0 < φ (z₀ + t • w) := by
      change 0 < crossC (q - p) (z₀ + t • w - p)
      rw [show z₀ + t • w - p = (z₀ - p) + t • w by abel, crossC_add_right,
        crossC_smul_right, hz₀φ, zero_add, hcross_w]
      exact mul_pos ht_pos hdot_pos
    have hφ_neg : φ (z₀ + (-t) • w) < 0 := by
      change crossC (q - p) (z₀ + (-t) • w - p) < 0
      rw [show z₀ + (-t) • w - p = (z₀ - p) + (-t) • w by abel, crossC_add_right,
        crossC_smul_right, hz₀φ, zero_add, hcross_w]
      nlinarith
    exact ⟨⟨z₀ + (-t) • w, hpt_neg, hφ_neg⟩, ⟨z₀ + t • w, hpt_pos, hφ_pos⟩⟩
  have hneg_open : ∀ C ∈ hit, IsOpen (negPart C) := fun C hC =>
    (P.isOpen C (Finset.mem_filter.mp hC).1).inter (isOpen_lt hφ_cont continuous_const)
  have hpos_open : ∀ C ∈ hit, IsOpen (posPart C) := fun C hC =>
    (P.isOpen C (Finset.mem_filter.mp hC).1).inter (isOpen_lt continuous_const hφ_cont)
  have hneg_conv : ∀ C ∈ hit, Convex ℝ (negPart C) := by
    intro C hC
    refine (P.convex C (Finset.mem_filter.mp hC).1).inter ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hφ_aff x y a b hab]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [zero_mul, zero_add, hb1, one_mul]; exact hy
    · have h1 := mul_neg_of_pos_of_neg ha' hx
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb hy.le
      linarith
  have hpos_conv : ∀ C ∈ hit, Convex ℝ (posPart C) := by
    intro C hC
    refine (P.convex C (Finset.mem_filter.mp hC).1).inter ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hφ_aff x y a b hab]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [zero_mul, zero_add, hb1, one_mul]; exact hy
    · have h1 := mul_pos ha' hx
      have h2 := mul_nonneg hb hy.le
      linarith
  let parts' : Finset (Set ℂ) := miss ∪ hit.image negPart ∪ hit.image posPart
  -- Pairwise disjointness of elements of parts'
  have hsub_parent : ∀ D ∈ parts', ∃ C ∈ P.parts, D ⊆ C := by
    intro D hD
    simp only [parts', Finset.mem_union, Finset.mem_image] at hD
    rcases hD with (hD | ⟨C, hC, rfl⟩) | ⟨C, hC, rfl⟩
    · exact ⟨D, (Finset.mem_filter.mp hD).1, Set.Subset.rfl⟩
    · exact ⟨C, (Finset.mem_filter.mp hC).1, Set.inter_subset_left⟩
    · exact ⟨C, (Finset.mem_filter.mp hC).1, Set.inter_subset_left⟩
  have hparts'_nonempty : ∀ D ∈ parts', D.Nonempty := by
    intro D hD
    simp only [parts', Finset.mem_union, Finset.mem_image] at hD
    rcases hD with (hD | ⟨C, hC, rfl⟩) | ⟨C, hC, rfl⟩
    · exact P.nonempty D (Finset.mem_filter.mp hD).1
    · exact (hneg_pos_nonempty C hC).1
    · exact (hneg_pos_nonempty C hC).2
  have hparts'_open : ∀ D ∈ parts', IsOpen D := by
    intro D hD
    simp only [parts', Finset.mem_union, Finset.mem_image] at hD
    rcases hD with (hD | ⟨C, hC, rfl⟩) | ⟨C, hC, rfl⟩
    · exact P.isOpen D (Finset.mem_filter.mp hD).1
    · exact hneg_open C hC
    · exact hpos_open C hC
  have hparts'_conv : ∀ D ∈ parts', Convex ℝ D := by
    intro D hD
    simp only [parts', Finset.mem_union, Finset.mem_image] at hD
    rcases hD with (hD | ⟨C, hC, rfl⟩) | ⟨C, hC, rfl⟩
    · exact P.convex D (Finset.mem_filter.mp hD).1
    · exact hneg_conv C hC
    · exact hpos_conv C hC
  have hparts'_disj : (parts' : Set (Set ℂ)).PairwiseDisjoint id := by
    intro D₁ hD₁ D₂ hD₂ hne
    rw [Finset.mem_coe] at hD₁ hD₂
    simp only [id_eq, Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨C₁, hC₁, hs₁⟩ := hsub_parent D₁ hD₁
    obtain ⟨C₂, hC₂, hs₂⟩ := hsub_parent D₂ hD₂
    have hCeq : C₁ = C₂ := by
      by_contra hneC
      exact Set.disjoint_left.mp (P.disjoint hC₁ hC₂ hneC) (hs₁ hz₁) (hs₂ hz₂)
    subst hCeq
    simp only [parts', Finset.mem_union, Finset.mem_image] at hD₁ hD₂
    -- Both D₁ and D₂ must come from the same parent C₁, so one is negPart and one is posPart
    have hnot_both_miss : ∀ A ∈ miss, ∀ B ∈ hit, A ≠ B := fun A hA B hB h =>
      (Finset.mem_filter.mp hA).2 (h ▸ (Finset.mem_filter.mp hB).2)
    have hsame : ∀ A ∈ P.parts, ∀ B ∈ P.parts, z ∈ A → z ∈ B → A = B := by
      intro A hA B hB hzA hzB
      by_contra hAB; exact Set.disjoint_left.mp (P.disjoint hA hB hAB) hzA hzB
    rcases hD₁ with (h1 | ⟨A₁, hA₁, rfl⟩) | ⟨A₁, hA₁, rfl⟩ <;>
    rcases hD₂ with (h2 | ⟨A₂, hA₂, rfl⟩) | ⟨A₂, hA₂, rfl⟩
    · exact hne (hsame _ (Finset.mem_filter.mp h1).1 _ (Finset.mem_filter.mp h2).1 hz₁ hz₂)
    · exact hnot_both_miss _ h1 _ hA₂ (hsame _ (Finset.mem_filter.mp h1).1 _ (Finset.mem_filter.mp hA₂).1 hz₁ hz₂.1)
    · exact hnot_both_miss _ h1 _ hA₂ (hsame _ (Finset.mem_filter.mp h1).1 _ (Finset.mem_filter.mp hA₂).1 hz₁ hz₂.1)
    · exact hnot_both_miss _ h2 _ hA₁ (hsame _ (Finset.mem_filter.mp h2).1 _ (Finset.mem_filter.mp hA₁).1 hz₂ hz₁.1)
    · exact hne (congrArg negPart (hsame _ (Finset.mem_filter.mp hA₁).1 _ (Finset.mem_filter.mp hA₂).1 hz₁.1 hz₂.1))
    · have h1' : φ z < 0 := hz₁.2; have h2' : 0 < φ z := hz₂.2; linarith
    · exact hnot_both_miss _ h2 _ hA₁ (hsame _ (Finset.mem_filter.mp h2).1 _ (Finset.mem_filter.mp hA₁).1 hz₂ hz₁.1)
    · have h1' : 0 < φ z := hz₁.2; have h2' : φ z < 0 := hz₂.2; linarith
    · exact hne (congrArg posPart (hsame _ (Finset.mem_filter.mp hA₁).1 _ (Finset.mem_filter.mp hA₂).1 hz₁.1 hz₂.1))
  have hparts'_union : (⋃ D ∈ parts', D) = cutSet n (insert c T) := by
    rw [cutSet_insert]
    ext z
    simp only [Set.mem_iUnion, exists_prop, Set.mem_sdiff]
    constructor
    · rintro ⟨D, hD, hzD⟩
      obtain ⟨C, hC, hDC⟩ := hsub_parent D hD
      have hzT : z ∈ cutSet n T := by rw [← P.union_eq]; exact Set.mem_biUnion hC (hDC hzD)
      refine ⟨hzT, ?_⟩
      simp only [parts', Finset.mem_union, Finset.mem_image] at hD
      rcases hD with (hD | ⟨A, hA, rfl⟩) | ⟨A, hA, rfl⟩
      · intro hzseg
        exact (Finset.mem_filter.mp hD).2 ⟨z, hzD, hzseg⟩
      · intro hzseg
        have h0 := hseg_φ z hzseg; have hlt : φ z < 0 := hzD.2; linarith
      · intro hzseg
        have h0 := hseg_φ z hzseg; have hgt : 0 < φ z := hzD.2; linarith
    · rintro ⟨hzT, hznot⟩
      rw [← P.union_eq] at hzT
      simp only [Set.mem_iUnion, exists_prop] at hzT
      obtain ⟨C, hC, hzC⟩ := hzT
      by_cases hhit : (C ∩ seg).Nonempty
      · have hChit : C ∈ hit := Finset.mem_filter.mpr ⟨hC, hhit⟩
        have hφne : φ z ≠ 0 := by
          intro h0
          apply hznot
          change z ∈ seg
          rw [← hline]
          exact ⟨hC_sub_int C hC hzC, h0⟩
        rcases lt_or_gt_of_ne hφne with hlt | hgt
        · exact ⟨negPart C, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hChit)), hzC, hlt⟩
        · exact ⟨posPart C, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hChit), hzC, hgt⟩
      · exact ⟨C, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hC, hhit⟩)), hzC⟩
  -- Compute parts'.card = P.parts.card + hit.card
  have hcard_parts' : parts'.card = P.parts.card + hit.card := by
    have hd1 : Disjoint miss (hit.image negPart) := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      rw [Finset.mem_image] at h2
      obtain ⟨C, hC, rfl⟩ := h2
      obtain ⟨z, hz⟩ := (hneg_pos_nonempty C hC).1
      have hCe : negPart C = C := by
        by_contra hne
        exact Set.disjoint_left.mp (P.disjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp hC).1 hne) hz hz.1
      exact (Finset.mem_filter.mp h1).2 (hCe.symm ▸ (Finset.mem_filter.mp hC).2)
    have hd2 : Disjoint (miss ∪ hit.image negPart) (hit.image posPart) := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      rw [Finset.mem_image] at h2
      obtain ⟨C, hC, rfl⟩ := h2
      obtain ⟨z, hz⟩ := (hneg_pos_nonempty C hC).2
      rw [Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · have hCe : posPart C = C := by
          by_contra hne
          exact Set.disjoint_left.mp (P.disjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp hC).1 hne) hz hz.1
        exact (Finset.mem_filter.mp h1).2 (hCe.symm ▸ (Finset.mem_filter.mp hC).2)
      · rw [Finset.mem_image] at h1
        obtain ⟨A, hA, hEq⟩ := h1
        have hzA : z ∈ negPart A := hEq.symm ▸ hz
        have h1' : 0 < φ z := hz.2; have h2' : φ z < 0 := hzA.2; linarith
    have hinj_neg : Set.InjOn negPart (hit : Set (Set ℂ)) := by
      intro C₁ hC₁ C₂ hC₂ hEq
      obtain ⟨z, hz⟩ := (hneg_pos_nonempty C₁ hC₁).1
      have hz₂ : z ∈ negPart C₂ := hEq ▸ hz
      by_contra hne
      exact Set.disjoint_left.mp (P.disjoint (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hne) hz.1 hz₂.1
    have hinj_pos : Set.InjOn posPart (hit : Set (Set ℂ)) := by
      intro C₁ hC₁ C₂ hC₂ hEq
      obtain ⟨z, hz⟩ := (hneg_pos_nonempty C₁ hC₁).2
      have hz₂ : z ∈ posPart C₂ := hEq ▸ hz
      by_contra hne
      exact Set.disjoint_left.mp (P.disjoint (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hne) hz.1 hz₂.1
    have hsplit : miss.card + hit.card = P.parts.card := by
      have hd : Disjoint miss hit := by
        rw [Finset.disjoint_left]; intro C h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu : miss ∪ hit = P.parts := by
        ext C; simp only [miss, hit, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    dsimp [parts']
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injOn hinj_neg, Finset.card_image_of_injOn hinj_pos]
    omega
  -- Now prove hit.card = 1 + (chordCrossPts n T c).ncard via parameterizing seg by γ : (0, 1) → seg!
  let γ : ℝ → ℂ := fun t => (1 - t) • p + t • q
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hγ_inj : Function.Injective γ := by
    intro t₁ t₂ h
    dsimp [γ] at h
    have hsub : (t₁ - t₂) • (q - p) = 0 := by
      rw [sub_smul, smul_sub, smul_sub]
      have : (1 - t₁) • p + t₁ • q - ((1 - t₂) • p + t₂ • q) = 0 := sub_eq_zero.mpr h
      rw [sub_smul, sub_smul, one_smul] at this
      calc t₁ • q - t₁ • p - (t₂ • q - t₂ • p)
          = p - t₁ • p + t₁ • q - (p - t₂ • p + t₂ • q) := by abel
      _ = 0 := this
    rcases smul_eq_zero.mp hsub with ht | hpq
    · linarith
    · exact absurd (sub_eq_zero.mp hpq) hne_pq.symm
  have hγ_mem_seg : ∀ t : ℝ, γ t ∈ seg ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t
    constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hγb : γ b = γ t := by
        dsimp [γ]; rw [show 1 - b = a by linarith]; exact heq
      have hbt : b = t := hγ_inj hγb
      rw [← hbt]; exact ⟨hb, by linarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨1 - t, t, by linarith, h0, by ring, rfl⟩
  have hγ_image : γ '' Set.Ioo (0 : ℝ) 1 = seg := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (hγ_mem_seg t).mpr ht
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
      dsimp [γ]; rw [show 1 - b = a by linarith]
  -- Pull chordCrossPts back to K ⊆ Ioo 0 1
  let Kset : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∈ chordCrossPts n T c}
  have hKfin : Kset.Finite :=
    (chordCrossPts_finite hn hT hc hcT).preimage hγ_inj.injOn |> fun hf =>
      hf.subset (fun t ht => ht.2)
  have hK_ncard : Kset.ncard = (chordCrossPts n T c).ncard := by
    have himg : γ '' Kset = chordCrossPts n T c := by
      ext z
      constructor
      · rintro ⟨t, ⟨_, ht2⟩, rfl⟩; exact ht2
      · intro hz
        have hzseg : z ∈ seg := hz.1
        rw [← hγ_image] at hzseg
        obtain ⟨t, ht, rfl⟩ := hzseg
        exact ⟨t, ⟨ht, hz⟩, rfl⟩
    rw [← himg, Set.ncard_image_of_injective Kset hγ_inj]
  let K : Finset ℝ := hKfin.toFinset
  have hK_card : K.card = (chordCrossPts n T c).ncard := by
    rw [← hK_ncard, ← Set.ncard_coe_finset K]
    congr 1; exact hKfin.coe_toFinset
  let xs : List ℝ := K.sort (· ≤ ·)
  have hxs_len : xs.length = K.card := Finset.length_sort _
  have hxs_sorted : xs.Pairwise (· < ·) := by
    have hle := K.pairwise_sort (· ≤ ·)
    have hnd := K.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun {a b} h => lt_of_le_of_ne h.1 h.2
  have hxs_mem : ∀ t, t ∈ xs ↔ t ∈ K := fun t => Finset.mem_sort _
  set r := K.card
  let pts : Fin (r + 2) → ℝ := fun i =>
    if h0 : i.val = 0 then 0
    else if h1 : i.val ≤ r then xs[i.val - 1]'(by omega)
    else 1
  have hpts_mono : StrictMono pts := by
    intro i j hij
    have hi_lt : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · simp only [pts, dif_pos hi0]
      have hj0 : j.val ≠ 0 := by omega
      simp only [dif_neg hj0]
      split_ifs with hjr
      · have hm : xs[j.val - 1]'(by omega) ∈ K := (hxs_mem _).mp (List.getElem_mem _)
        exact ((hKfin.mem_toFinset.mp hm).1).1
      · norm_num
    · simp only [pts, dif_neg hi0]
      have hj0 : j.val ≠ 0 := by omega
      simp only [dif_neg hj0]
      split_ifs with hir hjr
      · exact List.pairwise_iff_getElem.mp hxs_sorted (i.val - 1) (j.val - 1)
          (by omega) (by omega) (by omega)
      · have hm : xs[i.val - 1]'(by omega) ∈ K := (hxs_mem _).mp (List.getElem_mem _)
        exact ((hKfin.mem_toFinset.mp hm).1).2
      · omega
      · omega
  have hpts_zero : pts 0 = 0 := by simp [pts]
  have hpts_last : pts (Fin.last (r + 1)) = 1 := by simp [pts]
  have hpts_mid_mem_K : ∀ j : Fin (r + 1), j.val < r → pts j.succ ∈ K := by
    intro j hj
    have h1 : j.succ.val ≠ 0 := by simp
    have h2 : j.succ.val ≤ r := by simp; omega
    simp only [pts, dif_neg h1, dif_pos h2]
    exact (hxs_mem _).mp (List.getElem_mem _)
  have hIoo_disj_K : ∀ j : Fin (r + 1), ∀ t ∈ Set.Ioo (pts j.castSucc) (pts j.succ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∉ K := by
    intro j t ⟨ht1, ht2⟩
    have h0le : 0 ≤ pts j.castSucc := by
      rw [← hpts_zero]; exact hpts_mono.monotone (Fin.zero_le _)
    have hle1 : pts j.succ ≤ 1 := by
      rw [← hpts_last]; exact hpts_mono.monotone (Fin.le_last _)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro htK
    have ht_xs : t ∈ xs := (hxs_mem t).mpr htK
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht_xs
    have hidx_r : idx < r := by omega
    have hpt_eq : pts ⟨idx + 1, by omega⟩ = xs[idx] := by
      simp only [pts, dif_neg (show idx + 1 ≠ 0 by omega), dif_pos (show idx + 1 ≤ r by omega)]
      congr 1
    rw [← hpt_eq] at ht1 ht2
    have hlt1 : j.castSucc < ⟨idx + 1, by omega⟩ := hpts_mono.lt_iff_lt.mp ht1
    have hlt2 : ⟨idx + 1, by omega⟩ < j.succ := hpts_mono.lt_iff_lt.mp ht2
    have : j.val < idx + 1 := hlt1
    have : idx + 1 < j.val + 1 := hlt2
    omega
  have hIoo_sub_cut : ∀ j : Fin (r + 1), γ '' Set.Ioo (pts j.castSucc) (pts j.succ) ⊆ cutSet n T := by
    rintro j _ ⟨t, ht, rfl⟩
    obtain ⟨ht01, htnotK⟩ := hIoo_disj_K j t ht
    have hzseg : γ t ∈ seg := (hγ_mem_seg t).mpr ht01
    refine ⟨openSegment_legal_subset_gonInterior hn hc hzseg, ?_⟩
    intro hmem
    exact htnotK (hKfin.mem_toFinset.mpr ⟨ht01, hzseg, hmem⟩)
  let mid : Fin (r + 1) → ℝ := fun j => (pts j.castSucc + pts j.succ) / 2
  have hmid_mem : ∀ j : Fin (r + 1), mid j ∈ Set.Ioo (pts j.castSucc) (pts j.succ) := by
    intro j
    have hlt := hpts_mono j.castSucc_lt_succ
    dsimp [mid]; constructor <;> linarith
  have hmid_cut : ∀ j : Fin (r + 1), γ (mid j) ∈ cutSet n T := fun j =>
    hIoo_sub_cut j ⟨mid j, hmid_mem j, rfl⟩
  have hmid_seg : ∀ j : Fin (r + 1), γ (mid j) ∈ seg := fun j =>
    (hγ_mem_seg _).mpr (hIoo_disj_K j _ (hmid_mem j)).1
  -- Map j : Fin (r + 1) to connectedComponentIn (cutSet n T) (γ (mid j)) ∈ hit
  let fHit : Fin (r + 1) → Set ℂ := fun j => connectedComponentIn (cutSet n T) (γ (mid j))
  have hfHit_mem : ∀ j : Fin (r + 1), fHit j ∈ hit := by
    intro j
    have hzT := hmid_cut j
    rw [← P.union_eq] at hzT
    simp only [Set.mem_iUnion, exists_prop] at hzT
    obtain ⟨C, hC, hzC⟩ := hzT
    have heq : fHit j = C := convexPart_connectedComponentIn P hC hzC
    rw [heq]
    exact Finset.mem_filter.mpr ⟨hC, ⟨γ (mid j), hzC, hmid_seg j⟩⟩
  have hfHit_inj : Function.Injective fHit := by
    have hne_of_lt : ∀ j₁ j₂ : Fin (r + 1), j₁ < j₂ → fHit j₁ ≠ fHit j₂ := by
      intro j₁ j₂ hlt heq
      have hCmem : fHit j₁ ∈ P.parts := (Finset.mem_filter.mp (hfHit_mem j₁)).1
      have h1 : γ (mid j₁) ∈ fHit j₁ := mem_connectedComponentIn (hmid_cut j₁)
      have h2 : γ (mid j₂) ∈ fHit j₁ := by rw [heq]; exact mem_connectedComponentIn (hmid_cut j₂)
      have hlt_val : j₁.val < r := by
        have : j₁.val < j₂.val := hlt
        have : j₂.val < r + 1 := j₂.isLt
        omega
      have hm1 : mid j₁ < pts j₁.succ := (hmid_mem j₁).2
      have hle : pts j₁.succ ≤ pts j₂.castSucc :=
        hpts_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt))
      have hm2 : pts j₂.castSucc < mid j₂ := (hmid_mem j₂).1
      have ht_between : mid j₁ < pts j₁.succ ∧ pts j₁.succ < mid j₂ := ⟨hm1, lt_of_le_of_lt hle hm2⟩
      -- By convexity of fHit j₁, γ (pts j₁.succ) ∈ fHit j₁ ⊆ cutSet n T
      set α := (mid j₂ - pts j₁.succ) / (mid j₂ - mid j₁)
      set β := (pts j₁.succ - mid j₁) / (mid j₂ - mid j₁)
      have hden : 0 < mid j₂ - mid j₁ := by linarith
      have hα : 0 ≤ α := div_nonneg (by linarith) hden.le
      have hβ : 0 ≤ β := div_nonneg (by linarith) hden.le
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        rw [← add_div, show mid j₂ - pts j₁.succ + (pts j₁.succ - mid j₁) = mid j₂ - mid j₁ by ring,
          div_self hden.ne']
      have hpt_comb : α • γ (mid j₁) + β • γ (mid j₂) = γ (pts j₁.succ) := by
        dsimp [γ]
        have h1' : α * (1 - mid j₁) + β * (1 - mid j₂) = 1 - pts j₁.succ := by
          dsimp [α, β]
          apply mul_right_cancel₀ hden.ne'
          rw [add_mul, mul_right_comm _ _ (mid j₂ - mid j₁), div_mul_cancel₀ _ hden.ne',
            mul_right_comm _ _ (mid j₂ - mid j₁), div_mul_cancel₀ _ hden.ne']
          ring
        have h2' : α * mid j₁ + β * mid j₂ = pts j₁.succ := by
          dsimp [α, β]
          apply mul_right_cancel₀ hden.ne'
          rw [add_mul, mul_right_comm _ _ (mid j₂ - mid j₁), div_mul_cancel₀ _ hden.ne',
            mul_right_comm _ _ (mid j₂ - mid j₁), div_mul_cancel₀ _ hden.ne']
          ring
        calc α • ((1 - mid j₁) • p + mid j₁ • q) + β • ((1 - mid j₂) • p + mid j₂ • q)
            = (α * (1 - mid j₁) + β * (1 - mid j₂)) • p + (α * mid j₁ + β * mid j₂) • q := by
                rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul, add_smul]
                abel
        _ = (1 - pts j₁.succ) • p + pts j₁.succ • q := by rw [h1', h2']
      have hmem_C : γ (pts j₁.succ) ∈ fHit j₁ := by
        rw [← hpt_comb]; exact P.convex (fHit j₁) hCmem h1 h2 hα hβ hαβ
      have hmem_cut : γ (pts j₁.succ) ∈ cutSet n T := by
        rw [← P.union_eq]; exact Set.mem_biUnion hCmem hmem_C
      have hmem_K : pts j₁.succ ∈ K := hpts_mid_mem_K j₁ hlt_val
      have hcross := (hKfin.mem_toFinset.mp hmem_K).2.2
      exact hmem_cut.2 hcross
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hne_of_lt j₁ j₂ hlt heq
    · exact hne_of_lt j₂ j₁ hlt heq.symm
  have hfHit_surj : ∀ C ∈ hit, ∃ j : Fin (r + 1), fHit j = C := by
    intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨hCP, ⟨z, hzC, hzseg⟩⟩ := hC
    have hzT : z ∈ cutSet n T := by rw [← P.union_eq]; exact Set.mem_biUnion hCP hzC
    rw [← hγ_image] at hzseg
    obtain ⟨t, ht01, rfl⟩ := hzseg
    have htnotK : t ∉ K := fun h => hzT.2 (hKfin.mem_toFinset.mp h).2.2
    -- Find largest j : Fin (r + 1) with pts j.castSucc < t
    have hex : ∃ j : Fin (r + 1), pts j.castSucc < t ∧ t < pts j.succ := by
      -- Induct / take max of {j : Fin (r+1) | pts j.castSucc < t}
      let S_lt := Finset.univ.filter fun j : Fin (r + 1) => pts j.castSucc < t
      have hneS : S_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [hpts_zero] using ht01.1⟩⟩
      let j := S_lt.max' hneS
      have hj_lt : pts j.castSucc < t := (Finset.mem_filter.mp (Finset.max'_mem S_lt hneS)).2
      refine ⟨j, hj_lt, ?_⟩
      by_cases hlast : j.val = r
      · have hjeq : j.succ = Fin.last (r + 1) := Fin.ext (by simp [hlast])
        rw [hjeq, hpts_last]; exact ht01.2
      · have hj' : j.val + 1 < r + 1 := by omega
        let j' : Fin (r + 1) := ⟨j.val + 1, hj'⟩
        have hnot : j' ∉ S_lt := fun hm =>
          not_lt.mpr (Finset.le_max' S_lt j' hm) (Fin.lt_def.mpr (Nat.lt_succ_self _))
        have hle : t ≤ pts j'.castSucc := by
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact hnot
        have hpt_eq : pts j'.castSucc = pts j.succ := congrArg pts (Fin.ext rfl)
        rw [hpt_eq] at hle
        have hne_t : t ≠ pts j.succ := fun h => htnotK (h ▸ hpts_mid_mem_K j (by omega))
        exact lt_of_le_of_ne hle hne_t
    obtain ⟨j, ht1, ht2⟩ := hex
    refine ⟨j, ?_⟩
    have hconn : IsPreconnected (γ '' Set.Ioo (pts j.castSucc) (pts j.succ)) :=
      (convex_Ioo _ _).isPreconnected.image γ hγ_cont.continuousOn
    have hsub : γ '' Set.Ioo (pts j.castSucc) (pts j.succ) ⊆ connectedComponentIn (cutSet n T) (γ t) :=
      hconn.subset_connectedComponentIn ⟨t, ⟨ht1, ht2⟩, rfl⟩ (hIoo_sub_cut j)
    have hmid_in : γ (mid j) ∈ C := by
      rw [← convexPart_connectedComponentIn P hCP hzC]
      exact hsub ⟨mid j, hmid_mem j, rfl⟩
    exact convexPart_connectedComponentIn P hCP hmid_in
  have hhit_card : hit.card = 1 + (chordCrossPts n T c).ncard := by
    have hbij : hit.card = (Finset.univ : Finset (Fin (r + 1))).card := by
      symm
      refine Finset.card_bij (fun j _ => fHit j) (fun j _ => hfHit_mem j)
        (fun j₁ _ j₂ _ h => hfHit_inj h) (fun C hC => by
          obtain ⟨j, hj⟩ := hfHit_surj C hC; exact ⟨j, Finset.mem_univ j, hj⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨{
    parts := parts'
    nonempty := hparts'_nonempty
    isOpen := hparts'_open
    convex := hparts'_conv
    disjoint := hparts'_disj
    union_eq := hparts'_union
  }, ?_⟩
  dsimp only
  rw [hcard_parts', hhit_card]
  omega

/-! ### Part 7: Double counting and final assembly -/

private def allInterPts (n : ℕ) : Set ℂ :=
  ⋃ c₁ ∈ legalChords n, ⋃ c₂ ∈ (legalChords n).erase c₁,
    (openSegment ℝ (vertex n c₁.1) (edgeMidpoint n c₁.2) ∩
      openSegment ℝ (vertex n c₂.1) (edgeMidpoint n c₂.2))

private lemma allInterPts_finite {n : ℕ} (hn : 3 ≤ n) : (allInterPts n).Finite := by
  unfold allInterPts
  refine (legalChords n).finite_toSet.biUnion fun c₁ hc₁ => ?_
  refine ((legalChords n).erase c₁).finite_toSet.biUnion fun c₂ hc₂ => ?_
  have hne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
  exact (openSegment_inter_subsingleton hn hc₁ (Finset.mem_of_mem_erase hc₂) hne).finite

private noncomputable def chordDeg (n : ℕ) (T : Finset (ℕ × ℕ)) (z : ℂ) : ℕ :=
  (T.filter fun c => z ∈ openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2)).card

private lemma mem_allInterPts_iff {n : ℕ} (hn : 3 ≤ n) (z : ℂ) :
    z ∈ allInterPts n ↔ z ∈ gonInterior n ∧ 2 ≤ chordDeg n (legalChords n) z := by
  constructor
  · intro hz
    simp only [allInterPts, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨c₁, hc₁, c₂, hc₂, hz1, hz2⟩ := hz
    have hne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
    have hc₂L : c₂ ∈ legalChords n := Finset.mem_of_mem_erase hc₂
    refine ⟨openSegment_legal_subset_gonInterior hn hc₁ hz1, ?_⟩
    have hsub : ({c₁, c₂} : Finset (ℕ × ℕ)) ⊆
        (legalChords n).filter fun c => z ∈ openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hc₁, hz1⟩
      · exact Finset.mem_filter.mpr ⟨hc₂L, hz2⟩
    calc 2 = ({c₁, c₂} : Finset (ℕ × ℕ)).card := (Finset.card_pair hne).symm
    _ ≤ chordDeg n (legalChords n) z := Finset.card_le_card hsub
  · rintro ⟨_, hdeg⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < chordDeg n (legalChords n) z)
    rw [Finset.mem_filter] at hc₁ hc₂
    simp only [allInterPts, Set.mem_iUnion, exists_prop]
    exact ⟨c₁, hc₁.1, c₂, Finset.mem_erase.mpr ⟨hne.symm, hc₂.1⟩, hc₁.2, hc₂.2⟩

private lemma convexPart_induction {n : ℕ} (hn : 3 ≤ n) :
    let I : Finset ℂ := (allInterPts_finite hn).toFinset
    ∀ T : Finset (ℕ × ℕ), T ⊆ legalChords n →
      ∃ P : ConvexPart (cutSet n T),
        P.parts.card = 1 + T.card + ∑ z ∈ I, (chordDeg n T z - 1) := by
  intro I T hT
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨P, hP⟩ := convexPart_empty hn
    refine ⟨P, ?_⟩
    have hsum0 : ∑ z ∈ I, (chordDeg n ∅ z - 1) = 0 := by
      apply Finset.sum_eq_zero; intro z _; simp [chordDeg]
    rw [hP, Finset.card_empty, hsum0]
  | insert c T hcT ih =>
    have hc : c ∈ legalChords n := hT (Finset.mem_insert_self c T)
    have hTsub : T ⊆ legalChords n := fun x hx => hT (Finset.mem_insert_of_mem hx)
    obtain ⟨P, hP⟩ := ih hTsub
    obtain ⟨P', hP'⟩ := convexPart_step hn hTsub hc hcT P
    refine ⟨P', ?_⟩
    -- Show ∑ z ∈ I, (chordDeg n (insert c T) z - 1) = (∑ z ∈ I, (chordDeg n T z - 1)) + (chordCrossPts n T c).ncard
    let Q := I.filter fun z => z ∈ chordCrossPts n T c
    have hQ_card : Q.card = (chordCrossPts n T c).ncard := by
      have hQ_eq : (Q : Set ℂ) = chordCrossPts n T c := by
        ext z
        simp only [Q, I, Finset.mem_coe, Finset.mem_filter,
          (allInterPts_finite hn).mem_toFinset]
        constructor
        · exact And.right
        · intro hz
          refine ⟨?_, hz⟩
          obtain ⟨hz_c, hz_T⟩ := hz
          simp only [Set.mem_iUnion, exists_prop] at hz_T
          obtain ⟨c', hc', hz_c'⟩ := hz_T
          have hne : c ≠ c' := fun h => hcT (h ▸ hc')
          unfold allInterPts
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨c, hc, c', Finset.mem_erase.mpr ⟨hne.symm, hTsub hc'⟩, hz_c, hz_c'⟩
      rw [← hQ_eq, Set.ncard_coe_finset]
    have hdiff_sum : ∑ z ∈ I, (chordDeg n (insert c T) z - 1) =
        (∑ z ∈ I, (chordDeg n T z - 1)) + Q.card := by
      have hterm : ∀ z ∈ I, chordDeg n (insert c T) z - 1 =
          (chordDeg n T z - 1) + if z ∈ chordCrossPts n T c then 1 else 0 := by
        intro z _
        by_cases hzc : z ∈ openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2)
        · have hdeg_inc : chordDeg n (insert c T) z = chordDeg n T z + 1 := by
            unfold chordDeg
            rw [Finset.filter_insert, if_pos hzc, Finset.card_insert_of_notMem]
            intro hm; exact hcT (Finset.mem_filter.mp hm).1
          rw [hdeg_inc]
          by_cases hzT : ∃ c' ∈ T, z ∈ openSegment ℝ (vertex n c'.1) (edgeMidpoint n c'.2)
          · have hmem : z ∈ chordCrossPts n T c := by
              refine ⟨hzc, ?_⟩; simp only [Set.mem_iUnion, exists_prop]; exact hzT
            rw [if_pos hmem]
            obtain ⟨c', hc', hzc'⟩ := hzT
            have hpos : 1 ≤ chordDeg n T z := Finset.card_pos.mpr ⟨c', Finset.mem_filter.mpr ⟨hc', hzc'⟩⟩
            omega
          · have hnot : z ∉ chordCrossPts n T c := by
              rintro ⟨_, hU⟩; simp only [Set.mem_iUnion, exists_prop] at hU; exact hzT hU
            rw [if_neg hnot]
            have hdeg0 : chordDeg n T z = 0 := by
              unfold chordDeg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro c' hc' hzc'; exact hzT ⟨c', hc', hzc'⟩
            omega
        · have hdeg_eq : chordDeg n (insert c T) z = chordDeg n T z := by
            unfold chordDeg; rw [Finset.filter_insert, if_neg hzc]
          have hnot : z ∉ chordCrossPts n T c := fun h => hzc h.1
          rw [hdeg_eq, if_neg hnot, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hP', hP, Finset.card_insert_of_notMem hcT, hdiff_sum, hQ_card]
    omega

private lemma sum_deg_mul_pred_eq_orderedCrossings {n : ℕ} (hn : 3 ≤ n) :
    let I : Finset ℂ := (allInterPts_finite hn).toFinset
    ∑ z ∈ I, chordDeg n (legalChords n) z * (chordDeg n (legalChords n) z - 1) =
      (orderedCrossings n).card := by
  intro I
  -- Fiber map: orderedCrossings n → I sending (c₁, c₂) to their unique intersection point
  have hfiber_exists : ∀ p ∈ orderedCrossings n,
      ∃ z ∈ I, z ∈ openSegment ℝ (vertex n p.1.1) (edgeMidpoint n p.1.2) ∧
        z ∈ openSegment ℝ (vertex n p.2.1) (edgeMidpoint n p.2.2) := by
    intro p hp
    simp only [orderedCrossings, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hc₁, hc₂⟩, hinter⟩ := hp
    have hne : p.1 ≠ p.2 := cycInterleave_ne hinter
    obtain ⟨z, hz1, hz2⟩ := (openSegment_nonempty_iff_cycInterleave hn hc₁ hc₂ hne).mpr hinter
    have hzI : z ∈ I := by
      rw [(allInterPts_finite hn).mem_toFinset]
      simp only [allInterPts, Set.mem_iUnion, exists_prop]
      exact ⟨p.1, hc₁, p.2, Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩, hz1, hz2⟩
    exact ⟨z, hzI, hz1, hz2⟩
  let hitPt : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun p =>
    if h : p ∈ orderedCrossings n then Classical.choose (hfiber_exists p h) else 0
  have hmaps : ∀ p ∈ orderedCrossings n, hitPt p ∈ I := by
    intro p hp; simp only [hitPt, dif_pos hp]; exact (Classical.choose_spec (hfiber_exists p hp)).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun z hz => ?_
  let S_z := (legalChords n).filter fun c => z ∈ openSegment ℝ (vertex n c.1) (edgeMidpoint n c.2)
  have hfib_eq : (orderedCrossings n).filter (fun p => hitPt p = z) = S_z.offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, S_z]
    constructor
    · rintro ⟨hp, hpt⟩
      have hspec := Classical.choose_spec (hfiber_exists p hp)
      have heq : Classical.choose (hfiber_exists p hp) = z := by
        simpa [hitPt, dif_pos hp] using hpt
      rw [heq] at hspec
      simp only [orderedCrossings, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨⟨hp.1.1, hspec.2.1⟩, ⟨hp.1.2, hspec.2.2⟩, cycInterleave_ne hp.2⟩
    · rintro ⟨⟨hc₁, hz1⟩, ⟨hc₂, hz2⟩, hne⟩
      have hinter : cycInterleave n p.1 p.2 :=
        (openSegment_nonempty_iff_cycInterleave hn hc₁ hc₂ hne).mp ⟨z, hz1, hz2⟩
      have hp : p ∈ orderedCrossings n :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₁, hc₂⟩, hinter⟩
      refine ⟨hp, ?_⟩
      simp only [hitPt, dif_pos hp]
      have hspec := Classical.choose_spec (hfiber_exists p hp)
      exact openSegment_inter_subsingleton hn hc₁ hc₂ hne ⟨hspec.2.1, hspec.2.2⟩ ⟨hz1, hz2⟩
  rw [hfib_eq, Finset.offDiag_card]
  have : S_z.card * S_z.card - S_z.card = S_z.card * (S_z.card - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  exact this.symm

end OMA.P_oeis_a320422_R1_H1

theorem OMA.solution : OMA.R_oeis_a320422_R1.H1 := by
  classical
  intro k hk n f hf
  have hn : 3 ≤ n := by dsimp [n]; omega
  let I : Finset ℂ := (OMA.P_oeis_a320422_R1_H1.allInterPts_finite hn).toFinset
  let L := OMA.P_oeis_a320422_R1_H1.legalChords n
  let deg := OMA.P_oeis_a320422_R1_H1.chordDeg n L
  -- Step 1: a n = 1 + L.card + ∑ z ∈ I, (deg z - 1)
  obtain ⟨P, hP⟩ := OMA.P_oeis_a320422_R1_H1.convexPart_induction hn L (Finset.Subset.refl L)
  have ha_eq : OMA.S_oeis_a320422.a n = P.parts.card := by
    unfold OMA.S_oeis_a320422.a OMA.S_oeis_a320422.tiles
    rw [← OMA.P_oeis_a320422_R1_H1.cutSet_legalChords_eq hn]
    exact OMA.P_oeis_a320422_R1_H1.convexPart_ncard P
  have hLcard : L.card = n * (n - 2) := OMA.P_oeis_a320422_R1_H1.card_legalChords hn
  -- Step 2: Every z ∈ I has 2 ≤ deg z ≤ n^2 + 3
  have hdeg_bounds : ∀ z ∈ I, 2 ≤ deg z ∧ deg z ≤ n ^ 2 + 3 := by
    intro z hz
    have hmem := (OMA.P_oeis_a320422_R1_H1.mem_allInterPts_iff hn z).mp
      ((OMA.P_oeis_a320422_R1_H1.allInterPts_finite hn).mem_toFinset.mp hz)
    refine ⟨hmem.2, ?_⟩
    have hle : deg z ≤ L.card := Finset.card_filter_le _ _
    rw [hLcard] at hle
    have : n * (n - 2) ≤ n ^ 2 :=
      le_trans (Nat.mul_le_mul_left n (Nat.sub_le n 2)) (by rw [sq])
    omega
  -- Step 3: For every d ≥ 3, (I.filter (fun z => deg z = d)).card = f d
  have hdeg_eq_H1 : ∀ z ∈ OMA.S_oeis_a320422.gonInterior n,
      deg z = (((Finset.range n).product (Finset.range n)).filter fun ij =>
        ij.1 ≠ ij.2 ∧ ij.1 ≠ (ij.2 + 1) % n ∧
          z ∈ segment ℝ (OMA.S_oeis_a320422.vertex n ij.1) (OMA.S_oeis_a320422.edgeMidpoint n ij.2)).card := by
    intro z hzint
    dsimp [deg, L, OMA.P_oeis_a320422_R1_H1.chordDeg, OMA.P_oeis_a320422_R1_H1.legalChords]
    congr 1
    ext ij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hi, hj⟩, h1, h2⟩, hopen⟩
      exact ⟨⟨hi, hj⟩, h1, h2, openSegment_subset_segment ℝ _ _ hopen⟩
    · rintro ⟨⟨hi, hj⟩, h1, h2, hseg⟩
      have hc : ij ∈ OMA.P_oeis_a320422_R1_H1.legalChords n := by
        simp only [OMA.P_oeis_a320422_R1_H1.legalChords, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hi, hj⟩, h1, h2⟩
      have hopen : z ∈ openSegment ℝ (OMA.S_oeis_a320422.vertex n ij.1)
          (OMA.S_oeis_a320422.edgeMidpoint n ij.2) := by
        rw [← OMA.P_oeis_a320422_R1_H1.gonInterior_inter_segment_eq_openSegment hn hc]
        exact ⟨hzint, hseg⟩
      exact ⟨⟨⟨hi, hj⟩, h1, h2⟩, hopen⟩
  have hfd : ∀ d : ℕ, 3 ≤ d → ((I.filter fun z => deg z = d).card : ℤ) = f d := by
    intro d hd
    rw [← hf d hd]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp only [I, Finset.mem_coe, Finset.mem_filter, Set.mem_sep_iff,
      (OMA.P_oeis_a320422_R1_H1.allInterPts_finite hn).mem_toFinset,
      OMA.P_oeis_a320422_R1_H1.mem_allInterPts_iff hn]
    constructor
    · rintro ⟨⟨hzint, _⟩, hdeq⟩
      exact ⟨hzint, (hdeg_eq_H1 z hzint).symm.trans hdeq⟩
    · rintro ⟨hzint, hdeq⟩
      have hcard_eq : deg z = d := (hdeg_eq_H1 z hzint).trans hdeq
      exact ⟨⟨hzint, show 2 ≤ deg z by omega⟩, hcard_eq⟩
  -- Step 4: Group ∑ z ∈ I, ((deg z : ℤ) - 1) * ((deg z : ℤ) - 2) by d ∈ Icc 2 (n^2 + 3)
  have hsum_f : ∑ d ∈ Finset.Icc (3 : ℕ) (n ^ 2 + 3), ((d : ℤ) - 1) * ((d : ℤ) - 2) * f d =
      ∑ z ∈ I, ((deg z : ℤ) - 1) * ((deg z : ℤ) - 2) := by
    have hadd2 : ∑ d ∈ Finset.Icc (3 : ℕ) (n ^ 2 + 3),
        ((d : ℤ) - 1) * ((d : ℤ) - 2) * f d =
        ∑ d ∈ Finset.Icc (2 : ℕ) (n ^ 2 + 3),
          ((d : ℤ) - 1) * ((d : ℤ) - 2) * ((I.filter fun z => deg z = d).card : ℤ) := by
      have hIcc : Finset.Icc (2 : ℕ) (n ^ 2 + 3) = insert 2 (Finset.Icc (3 : ℕ) (n ^ 2 + 3)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [show ((2 : ℕ) : ℤ) - 2 = 0 by norm_num, mul_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hfd d (Finset.mem_Icc.mp hd).1]
    rw [hadd2]
    have hmaps : ∀ z ∈ I, deg z ∈ Finset.Icc (2 : ℕ) (n ^ 2 + 3) := fun z hz =>
      Finset.mem_Icc.mpr (hdeg_bounds z hz)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hconst : ∑ z ∈ I.filter (fun z => deg z = d), ((deg z : ℤ) - 1) * ((deg z : ℤ) - 2) =
        ∑ _z ∈ I.filter (fun z => deg z = d), ((d : ℤ) - 1) * ((d : ℤ) - 2) :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 5: Combine everything in ℤ!
  have hcross_nat := OMA.P_oeis_a320422_R1_H1.sum_deg_mul_pred_eq_orderedCrossings hn
  have hord_nat := OMA.P_oeis_a320422_R1_H1.card_orderedCrossings hn
  have hcomb_z : 6 * (∑ z ∈ I, ((deg z - 1 : ℕ) : ℤ)) +
      3 * (∑ z ∈ I, ((deg z : ℤ) - 1) * ((deg z : ℤ) - 2)) =
      3 * (∑ z ∈ I, ((deg z * (deg z - 1) : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hge2 := (hdeg_bounds z hz).1
    have hsub : ((deg z - 1 : ℕ) : ℤ) = (deg z : ℤ) - 1 := by omega
    rw [Nat.cast_mul, hsub]
    ring
  have ha_z : (OMA.S_oeis_a320422.a n : ℤ) =
      1 + (n : ℤ) * ((n : ℤ) - 2) + ∑ z ∈ I, ((deg z - 1 : ℕ) : ℤ) := by
    rw [ha_eq, hP, hLcard]
    push_cast
    have hsub2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [hsub2]
  have hord_z : 3 * (∑ z ∈ I, ((deg z * (deg z - 1) : ℕ) : ℤ)) =
      (n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have hnat : 3 * ∑ z ∈ I, deg z * (deg z - 1) = n ^ 2 * (n - 1) * (n - 2) := by
      rw [hcross_nat, hord_nat]
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hz
    have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hsub2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [hsub1, hsub2] at hz
    exact hz
  rw [hsum_f, ha_z]
  linarith [hcomb_z, hord_z]

