import OMAReductions.R_mo_382345_R2
import Mathlib

-- Step mo-382345.R2.H1: hypothesis H1 of reduction mo-382345.R2
-- Credit: @chenyangsu

open scoped Real ENNReal Topology
open MeasureTheory Set

namespace MO382345H1Work

/-! ### Section 1: 2D Complex Determinant and Angle Identities -/

def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma det2_self (u : ℂ) : det2 u u = 0 := by
  simp [det2]; ring

lemma det2_skew (u v : ℂ) : det2 u v = -det2 v u := by
  simp [det2]; ring

lemma det2_add_left (u₁ u₂ v : ℂ) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp [det2]; ring

lemma det2_add_right (u v₁ v₂ : ℂ) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring

lemma det2_sub_left (u₁ u₂ v : ℂ) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp [det2]; ring

lemma det2_sub_right (u v₁ v₂ : ℂ) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp [det2]; ring

lemma det2_smul_left (c : ℝ) (u v : ℂ) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

lemma det2_smul_right (c : ℝ) (u v : ℂ) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

lemma det2_neg_left (u v : ℂ) : det2 (-u) v = -det2 u v := by
  simp [det2]; ring

lemma det2_neg_right (u v : ℂ) : det2 u (-v) = -det2 u v := by
  simp [det2]; ring

lemma det2_zero_left (v : ℂ) : det2 0 v = 0 := by
  simp [det2]

lemma det2_zero_right (u : ℂ) : det2 u 0 = 0 := by
  simp [det2]

lemma det2_sum_right {ι : Type*} (s : Finset ι) (u : ℂ) (f : ι → ℂ) :
    det2 u (∑ i ∈ s, f i) = ∑ i ∈ s, det2 u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det2_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, det2_add_right, ih]

lemma det2_div_im (u v : ℂ) : (v / u).im = det2 u v / Complex.normSq u := by
  rw [Complex.div_im]
  simp only [det2]
  ring

lemma det2_cramer (a b x : ℂ) (hab : det2 a b ≠ 0) :
    x = (det2 x b / det2 a b) • a + (det2 a x / det2 a b) • b := by
  have h1 : (det2 a b : ℝ) * x.re =
      (det2 a b : ℝ) * ((det2 x b / det2 a b) • a + (det2 a x / det2 a b) • b).re := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hab, ← mul_assoc, mul_div_cancel₀ _ hab]
    simp only [det2]; ring
  have h2 : (det2 a b : ℝ) * x.im =
      (det2 a b : ℝ) * ((det2 x b / det2 a b) • a + (det2 a x / det2 a b) • b).im := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hab, ← mul_assoc, mul_div_cancel₀ _ hab]
    simp only [det2]; ring
  exact Complex.ext (mul_left_cancel₀ hab h1) (mul_left_cancel₀ hab h2)

lemma det2_edge_cramer (a b x : ℂ) :
    det2 (b - a) (x - a) = det2 a b - det2 x b - det2 a x := by
  simp [det2]; ring

lemma det2_mul_left_unit (w u v : ℂ) (hw : ‖w‖ = 1) :
    det2 (w * u) (w * v) = det2 u v := by
  have hsq : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    simpa [Complex.normSq_apply] using hsq
  simp only [det2, Complex.mul_re, Complex.mul_im]
  calc
    (w.re * u.re - w.im * u.im) * (w.re * v.im + w.im * v.re) -
        (w.re * u.im + w.im * u.re) * (w.re * v.re - w.im * v.im)
      = (w.re * w.re + w.im * w.im) * (u.re * v.im - u.im * v.re) := by ring
    _ = u.re * v.im - u.im * v.re := by rw [hw2, one_mul]

lemma complex_re_eq_norm_mul_cos (u : ℂ) : u.re = ‖u‖ * Real.cos u.arg := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Complex.cos_arg hu, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

lemma complex_im_eq_norm_mul_sin (u : ℂ) : u.im = ‖u‖ * Real.sin u.arg := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

lemma det2_eq_norm_mul_sin (u v : ℂ) :
    det2 u v = ‖u‖ * ‖v‖ * Real.sin (v.arg - u.arg) := by
  simp only [det2, complex_re_eq_norm_mul_cos u, complex_im_eq_norm_mul_sin u,
    complex_re_eq_norm_mul_cos v, complex_im_eq_norm_mul_sin v, Real.sin_sub]
  ring

lemma sin_nonpos_of_pi_le_of_le_two_pi {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  have hsub : Real.sin (x - Real.pi) = -Real.sin x := Real.sin_sub_pi x
  have hnn : 0 ≤ Real.sin (x - Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith

lemma ne_zero_of_det2_pos {u v : ℂ} (h : 0 < det2 u v) : u ≠ 0 ∧ v ≠ 0 := by
  constructor <;> intro h0 <;> simp [h0, det2] at h

lemma div_im_pos_of_det2_pos {u v : ℂ} (h : 0 < det2 u v) : 0 < (v / u).im := by
  have hu : u ≠ 0 := (ne_zero_of_det2_pos h).1
  rw [det2_div_im]
  exact div_pos h (Complex.normSq_pos.mpr hu)

lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hz0)
  have hpos : 0 < z.arg := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ -z.arg := by linarith
    have h2 : -z.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg z]
    have hnn : 0 ≤ Real.sin (-z.arg) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    rw [Real.sin_neg] at hnn
    linarith
  have hlt : z.arg < Real.pi := by
    by_contra hge
    push Not at hge
    have heq : z.arg = Real.pi := le_antisymm (Complex.arg_le_pi z) hge
    rw [heq, Real.sin_pi] at hsin
    linarith
  exact ⟨hpos, hlt⟩

lemma arg_div_bounds_of_det2_pos {u v : ℂ} (h : 0 < det2 u v) :
    0 < (v / u).arg ∧ (v / u).arg < Real.pi :=
  arg_pos_and_lt_pi_of_im_pos (div_im_pos_of_det2_pos h)

lemma complex_eq_norm_mul_exp_arg (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  exact (Complex.norm_mul_cos_add_sin_mul_I z).symm

lemma arg_exp_mul_I_eq {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
  rw [Complex.exp_mul_I]
  simpa using Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

lemma arg_div_add {u m v : ℂ}
    (h1 : 0 < det2 u m) (h2 : 0 < det2 m v) (h3 : 0 < det2 u v) :
    (m / u).arg + (v / m).arg = (v / u).arg := by
  have hu : u ≠ 0 := (ne_zero_of_det2_pos h1).1
  have hm : m ≠ 0 := (ne_zero_of_det2_pos h1).2
  set a : ℂ := m / u
  set b : ℂ := v / m
  have hab : a * b = v / u := by
    simp only [a, b]
    field_simp [hu, hm]
  have ha := arg_div_bounds_of_det2_pos h1
  have hb := arg_div_bounds_of_det2_pos h2
  have him : 0 < (a * b).im := by
    rw [hab]
    exact div_im_pos_of_det2_pos h3
  have ha0 : a ≠ 0 := div_ne_zero hm hu
  have hb0 : b ≠ 0 := div_ne_zero (ne_zero_of_det2_pos h2).2 hm
  have hprod_im : (a * b).im = ‖a‖ * ‖b‖ * Real.sin (a.arg + b.arg) := by
    have hmul : a * b =
        ((‖a‖ * ‖b‖ : ℝ) : ℂ) * Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [complex_eq_norm_mul_exp_arg a, complex_eq_norm_mul_exp_arg b]
      rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [hmul, Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsin : 0 < Real.sin (a.arg + b.arg) := by
    have hnorm : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hb0)
    nlinarith
  have hlt_pi : a.arg + b.arg < Real.pi := by
    by_contra hge
    push Not at hge
    have hle2 : a.arg + b.arg ≤ 2 * Real.pi := by linarith [ha.2, hb.2]
    have hns : Real.sin (a.arg + b.arg) ≤ 0 := sin_nonpos_of_pi_le_of_le_two_pi hge hle2
    linarith
  have harg : (a * b).arg = a.arg + b.arg := by
    apply Complex.arg_mul ha0 hb0
    exact ⟨by linarith [ha.1, hb.1, Real.pi_pos], hlt_pi.le⟩
  rw [← hab, harg]

lemma triangle_arg_sum {a b c : ℂ} (h : 0 < det2 (b - a) (c - a)) :
    ((c - a) / (b - a)).arg + ((a - b) / (c - b)).arg + ((b - c) / (a - c)).arg = Real.pi := by
  have h2 : 0 < det2 (c - b) (a - b) := by
    have : det2 (c - b) (a - b) = det2 (b - a) (c - a) := by simp [det2]; ring
    linarith
  have h3 : 0 < det2 (a - c) (b - c) := by
    have : det2 (a - c) (b - c) = det2 (b - a) (c - a) := by simp [det2]; ring
    linarith
  set z₁ := (c - a) / (b - a)
  set z₂ := (a - b) / (c - b)
  set z₃ := (b - c) / (a - c)
  have hba : b - a ≠ 0 := (ne_zero_of_det2_pos h).1
  have hcb : c - b ≠ 0 := (ne_zero_of_det2_pos h2).1
  have hac : a - c ≠ 0 := (ne_zero_of_det2_pos h3).1
  have h1b := arg_div_bounds_of_det2_pos h
  have h2b := arg_div_bounds_of_det2_pos h2
  have h3b := arg_div_bounds_of_det2_pos h3
  have hprod : z₁ * z₂ * z₃ = -1 := by
    simp only [z₁, z₂, z₃]
    field_simp [hba, hcb, hac]
    ring
  have hnorm : ‖z₁‖ * ‖z₂‖ * ‖z₃‖ = 1 := by
    have := congrArg norm hprod
    simpa [norm_mul] using this
  have hexp : Complex.exp (((z₁.arg + z₂.arg + z₃.arg : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    have hmul : z₁ * z₂ * z₃ =
        ((‖z₁‖ * ‖z₂‖ * ‖z₃‖ : ℝ) : ℂ) *
          Complex.exp (((z₁.arg + z₂.arg + z₃.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs =>
        rw [complex_eq_norm_mul_exp_arg z₁, complex_eq_norm_mul_exp_arg z₂,
          complex_eq_norm_mul_exp_arg z₃]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [hprod, hnorm, Complex.ofReal_one, one_mul] at hmul
    exact hmul.symm
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : z₁.arg + z₂.arg + z₃.arg = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    have hk' : ((z₁.arg + z₂.arg + z₃.arg : ℝ) : ℂ) * Complex.I =
        ((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]
      push_cast
      ring
    have := mul_right_cancel₀ Complex.I_ne_zero hk'
    exact Complex.ofReal_injective this
  have hk0 : k = 0 := by
    have hpi := Real.pi_pos
    have hlow : -1 < (k : ℝ) := by nlinarith [h1b.1, h2b.1, h3b.1]
    have hhigh : (k : ℝ) < 1 := by nlinarith [h1b.2, h2b.2, h3b.2]
    have hlow' : (-1 : ℤ) < k := by exact_mod_cast hlow
    have hhigh' : k < (1 : ℤ) := by exact_mod_cast hhigh
    omega
  rw [hk_real, hk0]
  simp

lemma arg_div_eq_sub_of_lt {u v : ℂ} (h : 0 < det2 u v) (hlt : u.arg < v.arg) :
    (v / u).arg = v.arg - u.arg := by
  have hu : u ≠ 0 := (ne_zero_of_det2_pos h).1
  have hv : v ≠ 0 := (ne_zero_of_det2_pos h).2
  have hsin : 0 < Real.sin (v.arg - u.arg) := by
    have hdet := det2_eq_norm_mul_sin u v
    have hn : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    nlinarith
  have hsub_lt_pi : v.arg - u.arg < Real.pi := by
    by_contra hge
    push Not at hge
    have hle2 : v.arg - u.arg ≤ 2 * Real.pi := by
      linarith [Complex.neg_pi_lt_arg u, Complex.arg_le_pi v]
    have := sin_nonpos_of_pi_le_of_le_two_pi hge hle2
    linarith
  have hv_eq : v / u = ((‖v‖ / ‖u‖ : ℝ) : ℂ) *
      Complex.exp (((v.arg - u.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [complex_eq_norm_mul_exp_arg v, complex_eq_norm_mul_exp_arg u]
    rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    have hu0 : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    have hexp0 : Complex.exp ((u.arg : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hu0, hexp0]
  rw [hv_eq, Complex.arg_real_mul _ (div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu))]
  exact arg_exp_mul_I_eq (by linarith [Real.pi_pos]) hsub_lt_pi.le

lemma arg_div_eq_sub_add_two_pi_of_ge {u v : ℂ} (h : 0 < det2 u v) (hge : v.arg ≤ u.arg) :
    (v / u).arg = v.arg - u.arg + 2 * Real.pi := by
  have hu : u ≠ 0 := (ne_zero_of_det2_pos h).1
  have hv : v ≠ 0 := (ne_zero_of_det2_pos h).2
  have hsin : 0 < Real.sin (v.arg - u.arg + 2 * Real.pi) := by
    rw [Real.sin_add_two_pi]
    have hdet := det2_eq_norm_mul_sin u v
    have hn : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    nlinarith
  have hpos : 0 < v.arg - u.arg + 2 * Real.pi := by
    linarith [Complex.neg_pi_lt_arg v, Complex.arg_le_pi u]
  have hlt_pi : v.arg - u.arg + 2 * Real.pi < Real.pi := by
    by_contra hge2
    push Not at hge2
    have hle2 : v.arg - u.arg + 2 * Real.pi ≤ 2 * Real.pi := by linarith
    have := sin_nonpos_of_pi_le_of_le_two_pi hge2 hle2
    linarith
  have hv_eq : v / u = ((‖v‖ / ‖u‖ : ℝ) : ℂ) *
      Complex.exp (((v.arg - u.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [complex_eq_norm_mul_exp_arg v, complex_eq_norm_mul_exp_arg u]
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
      Complex.exp_add, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
    have hu0 : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    have hexp0 : Complex.exp ((u.arg : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hu0, hexp0]
  rw [hv_eq, Complex.arg_real_mul _ (div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu))]
  exact arg_exp_mul_I_eq (by linarith [Real.pi_pos]) hlt_pi.le

/-! ### Section 2: Cyclic Indexing & Convex Polygons in `ℂ` -/

def finNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

def finPrev {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

lemma finNext_val_of_lt {n : ℕ} (hn : 0 < n) (i : Fin n) (h : i.val + 1 < n) :
    (finNext hn i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h

lemma finNext_val_of_eq {n : ℕ} (hn : 0 < n) (i : Fin n) (h : i.val + 1 = n) :
    finNext hn i = ⟨0, hn⟩ := by
  ext; simp [finNext, h]

lemma finPrev_finNext {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finPrev hn (finNext hn i) = i := by
  ext
  by_cases h : i.val + 1 < n
  · simp only [finPrev, finNext, Nat.mod_eq_of_lt h]
    have : i.val + 1 + n - 1 = i.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = n := by omega
    simp only [finPrev, finNext, heq, Nat.mod_self, zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma finNext_finPrev {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finNext hn (finPrev hn i) = i := by
  ext
  dsimp only [finNext, finPrev]
  by_cases h : i.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, Nat.mod_self]
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

def finNextEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun := finNext hn
  invFun := finPrev hn
  left_inv := finPrev_finNext hn
  right_inv := finNext_finPrev hn

lemma finNext_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finNext (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hlt : i.val + 1 < n
  · rw [finNext_val_of_lt _ _ hlt] at hv; omega
  · have heq : i.val + 1 = n := by omega
    rw [finNext_val_of_eq _ _ heq] at h
    have := congrArg Fin.val h
    dsimp at this; omega

lemma finPrev_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finPrev (by omega) i ≠ i := by
  intro h
  have := congrArg (finNext (by omega)) h
  rw [finNext_finPrev] at this
  exact finNext_ne hn i this.symm

lemma finPrev_ne_finNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finPrev (by omega) i ≠ finNext (by omega) i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finPrev, finNext] at hv
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)] at hv
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self] at hv; omega

def IsConvexPolygonC (n : ℕ) (P : Set ℂ) : Prop :=
  3 ≤ n ∧ ∃ v : Fin n → ℂ, Function.Injective v ∧
    (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧ P = convexHull ℝ (Set.range v)

lemma mem_interior_of_convex_combo {P : Set ℂ} (hconv : Convex ℝ P)
    {p c : ℂ} (hp : p ∈ P) (hc : c ∈ interior P) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • p + t • c ∈ interior P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hc ⊢
  obtain ⟨r, hr, hball⟩ := hc
  refine ⟨t * r, mul_pos ht0 hr, fun y hy => ?_⟩
  set z : ℂ := c + t⁻¹ • (y - ((1 - t) • p + t • c))
  have hz_ball : z ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hsub : z - c = t⁻¹ • (y - ((1 - t) • p + t • c)) := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    exact (inv_mul_lt_iff₀ ht0).mpr hy
  have hzP : z ∈ P := hball hz_ball
  have hy_eq : y = (1 - t) • p + t • z := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hy_eq]
  exact hconv hp hzP (by linarith) ht0.le (by ring)

lemma vertex_not_mem_interior {n : ℕ} {v : Fin n → ℂ} (hn : 3 ≤ n)
    (hext : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) (i : Fin n) :
    v i ∉ interior (convexHull ℝ (Set.range v)) := by
  intro hint
  set C : Set ℂ := convexHull ℝ (v '' {j | j ≠ i})
  have hC_compact : IsCompact C := (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hC_closed : IsClosed C := hC_compact.isClosed
  have hC_conv : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨L, u, hLu, hLvi⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed (hext i)
  have hle : ∀ x ∈ convexHull ℝ (Set.range v), L x ≤ L (v i) := by
    have hconv_half : Convex ℝ {x : ℂ | L x ≤ L (v i)} := by
      intro x hx y hy a b ha hb hab
      change L (a • x + b • y) ≤ L (v i)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc
        a * L x + b * L y ≤ a * L (v i) + b * L (v i) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * L (v i) := by ring
        _ = L (v i) := by rw [hab, one_mul]
    refine convexHull_min ?_ hconv_half
    rintro _ ⟨k, rfl⟩
    change L (v k) ≤ L (v i)
    by_cases hki : k = i
    · subst hki; exact le_rfl
    · have hkC : v k ∈ C := subset_convexHull ℝ (v '' {j | j ≠ i}) ⟨k, hki, rfl⟩
      exact (hLu (v k) hkC).le.trans hLvi.le
  obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have h10 : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := h.trans h0.symm
      have hv := congrArg Fin.val h10
      dsimp at hv; omega
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hne : L (v i - v j) > 0 := by
    rw [map_sub]
    have hjC : v j ∈ C := subset_convexHull ℝ (v '' {l | l ≠ i}) ⟨j, hji, rfl⟩
    linarith [hLu (v j) hjC]
  set d : ℂ := v i - v j
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨r, hr, hball⟩ := hint
  set t : ℝ := r / (2 * (‖d‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hmem : v i + t • d ∈ convexHull ℝ (Set.range v) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    have hdn : ‖d‖ < ‖d‖ + 1 := lt_add_one _
    have h1 : t * ‖d‖ < t * (‖d‖ + 1) := mul_lt_mul_of_pos_left hdn ht
    have h2 : t * (‖d‖ + 1) = r / 2 := by
      simp only [t]
      have hpos : (‖d‖ + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    linarith
  have hLmem := hle _ hmem
  rw [map_add, map_smul, smul_eq_mul] at hLmem
  nlinarith

lemma no_three_collinear {n : ℕ} {v : Fin n → ℂ} (hvinj : Function.Injective v)
    (hext : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i}))
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    det2 (v j - v i) (v k - v i) ≠ 0 := by
  intro hdet
  set a : ℂ := v j - v i
  set b : ℂ := v k - v i
  have ha0 : a ≠ 0 := sub_ne_zero.mpr (fun h => hij (hvinj h.symm))
  have hb0 : b ≠ 0 := sub_ne_zero.mpr (fun h => hik (hvinj h.symm))
  have hba0 : b - a ≠ 0 := by
    have : b - a = v k - v j := by simp [a, b]
    rw [this]
    exact sub_ne_zero.mpr (fun h => hjk (hvinj h.symm))
  have hcol : ∃ t : ℝ, b = t • a := by
    refine ⟨(b / a).re, ?_⟩
    have him : (b / a).im = 0 := by
      rw [det2_div_im, hdet, zero_div]
    have hba_eq : b / a = ((b / a).re : ℂ) := Complex.ext rfl (by simpa using him)
    calc
      b = (b / a) * a := by field_simp [ha0]
      _ = ((b / a).re : ℂ) * a := congrArg (· * a) hba_eq
      _ = (b / a).re • a := by rw [Complex.real_smul]
  obtain ⟨t, ht⟩ := hcol
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp at ht; exact hb0 ht
  have ht1 : t ≠ 1 := by
    intro h1; subst h1; simp at ht; exact hba0 (sub_eq_zero.mpr ht)
  have ht_mul : v k - v i = (t : ℂ) * (v j - v i) := by
    simpa [a, b, Complex.real_smul] using ht
  rcases lt_or_gt_of_ne ht0 with htneg | htpos
  · have hdenom : 0 < 1 - t := by linarith
    have hvi : v i = (1 / (1 - t)) • v k + (-t / (1 - t)) • v j := by
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_sub, Complex.ofReal_neg]
      have hne : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast hdenom.ne'
      field_simp [hne]
      linear_combination -ht_mul
    apply hext i
    rw [hvi]
    exact convex_convexHull ℝ _
      (subset_convexHull ℝ (v '' {l | l ≠ i}) ⟨k, hik.symm, rfl⟩)
      (subset_convexHull ℝ (v '' {l | l ≠ i}) ⟨j, hij.symm, rfl⟩)
      (div_nonneg zero_le_one hdenom.le)
      (div_nonneg (by linarith) hdenom.le)
      (by field_simp [hdenom.ne']; ring)
  · rcases lt_or_gt_of_ne ht1 with htlt1 | htgt1
    · have hvk : v k = (1 - t) • v i + t • v j := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination ht_mul
      apply hext k
      rw [hvk]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ (v '' {l | l ≠ k}) ⟨i, hik, rfl⟩)
        (subset_convexHull ℝ (v '' {l | l ≠ k}) ⟨j, hjk, rfl⟩)
        (by linarith) htpos.le (by ring)
    · have hvj : v j = ((t - 1) / t) • v i + (1 / t) • v k := by
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
        have hne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
        field_simp [hne]
        linear_combination -ht_mul
      apply hext j
      rw [hvj]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ (v '' {l | l ≠ j}) ⟨i, hij, rfl⟩)
        (subset_convexHull ℝ (v '' {l | l ≠ j}) ⟨k, hjk.symm, rfl⟩)
        (div_nonneg (by linarith) htpos.le)
        (div_nonneg zero_le_one htpos.le)
        (by field_simp [htpos.ne']; ring)

lemma exists_interior_point {n : ℕ} {P : Set ℂ} (hP : IsConvexPolygonC n P) :
    ∃ c₀ : ℂ, c₀ ∈ interior P := by
  obtain ⟨hn, v, hvinj, hext, rfl⟩ := hP
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  set a : ℂ := v i1 - v i0
  set b : ℂ := v i2 - v i0
  have hab : det2 a b ≠ 0 := no_three_collinear hvinj hext h01 h12 h02
  set s : ℂ → ℝ := fun y => det2 (y - v i0) b / det2 a b
  set t : ℂ → ℝ := fun y => det2 a (y - v i0) / det2 a b
  have hs_cont : Continuous s := by simp only [s, det2]; fun_prop
  have ht_cont : Continuous t := by simp only [t, det2]; fun_prop
  set T : Set ℂ := {y | 0 < s y ∧ 0 < t y ∧ s y + t y < 1}
  have hT_open : IsOpen T :=
    (isOpen_lt continuous_const hs_cont).inter
      ((isOpen_lt continuous_const ht_cont).inter
        (isOpen_lt (hs_cont.add ht_cont) continuous_const))
  have hT_sub : T ⊆ convexHull ℝ (Set.range v) := by
    intro y ⟨hs, ht, hst⟩
    have hy : y = (1 - s y - t y) • v i0 + s y • v i1 + t y • v i2 := by
      have hc := det2_cramer a b (y - v i0) hab
      have hc' : y - v i0 = s y • (v i1 - v i0) + t y • (v i2 - v i0) := hc
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at hc' ⊢
      linear_combination hc'
    have hv0 : v i0 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨i0, rfl⟩
    have hv1 : v i1 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨i1, rfl⟩
    have hv2 : v i2 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨i2, rfl⟩
    have hconv := convex_convexHull ℝ (Set.range v)
    have hst_pos : 0 < s y + t y := by linarith
    have hm12 : (s y / (s y + t y)) • v i1 + (t y / (s y + t y)) • v i2 ∈
        convexHull ℝ (Set.range v) :=
      hconv hv1 hv2 (div_nonneg hs.le hst_pos.le) (div_nonneg ht.le hst_pos.le)
        (by field_simp [hst_pos.ne'])
    have hy' : y = (1 - (s y + t y)) • v i0 +
        (s y + t y) • ((s y / (s y + t y)) • v i1 + (t y / (s y + t y)) • v i2) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst_pos.ne',
        mul_div_cancel₀ _ hst_pos.ne']
      conv_lhs => rw [hy]
      simp only [sub_sub]
      abel
    rw [hy']
    exact hconv hv0 hm12 (by linarith) hst_pos.le (by ring)
  set c₀ : ℂ := (1 / 3 : ℝ) • v i0 + (1 / 3 : ℝ) • v i1 + (1 / 3 : ℝ) • v i2
  refine ⟨c₀, mem_interior.mpr ⟨T, hT_sub, hT_open, ?_⟩⟩
  have hcsub : c₀ - v i0 = (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b := by
    simp only [c₀, a, b, Complex.real_smul]
    push_cast; ring
  have hs0 : s c₀ = 1 / 3 := by
    simp only [s, hcsub, det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero]
    field_simp [hab]
  have ht0 : t c₀ = 1 / 3 := by
    simp only [t, hcsub, det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add]
    field_simp [hab]
  exact ⟨by linarith, by linarith, by linarith⟩

structure ConvexPolyData (n : ℕ) (P : Set ℂ) where
  hn : 3 ≤ n
  w : Fin n → ℂ
  hw_inj : Function.Injective w
  hw_ext : ∀ i, w i ∉ convexHull ℝ (w '' {j | j ≠ i})
  hP_hull : P = convexHull ℝ (Set.range w)
  c₀ : ℂ
  hc₀_int : c₀ ∈ interior P
  harg_mono : StrictMono (fun i : Fin n => (w i - c₀).arg)
  hdet_center : ∀ i : Fin n, 0 < det2 (w i - c₀) (w (finNext (by omega) i) - c₀)
  hL_vert_pos : ∀ i k : Fin n, k ≠ i → k ≠ finNext (by omega) i →
    0 < det2 (w (finNext (by omega) i) - w i) (w k - w i)
  hL_c₀_pos : ∀ i : Fin n, 0 < det2 (w (finNext (by omega) i) - w i) (c₀ - w i)

lemma ConvexPolyData.hn0 {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) : 0 < n := by
  have := D.hn; omega

def ConvexPolyData.L {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) (i : Fin n) (y : ℂ) : ℝ :=
  det2 (D.w (finNext D.hn0 i) - D.w i) (y - D.w i)

noncomputable def ConvexPolyData.angle {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P)
    (j : Fin n) : ℝ :=
  ((D.w (finPrev D.hn0 j) - D.w j) / (D.w (finNext D.hn0 j) - D.w j)).arg

lemma buildConvexPolyData {n : ℕ} {P : Set ℂ} (hP : IsConvexPolygonC n P) :
    Nonempty (ConvexPolyData n P) := by
  have hn : 3 ≤ n := hP.1
  have hn0 : 0 < n := by omega
  obtain ⟨c₀, hc₀_int⟩ := exists_interior_point hP
  obtain ⟨_, v, hvinj, hvext, hPhull⟩ := hP
  have hP_conv : Convex ℝ P := by rw [hPhull]; exact convex_convexHull ℝ _
  have hv_not_int : ∀ i, v i ∉ interior P := fun i => by
    rw [hPhull]; exact vertex_not_mem_interior hn hvext i
  have hv_ne_c₀ : ∀ i, v i - c₀ ≠ 0 := fun i h =>
    hv_not_int i (by rw [sub_eq_zero.mp h]; exact hc₀_int)
  have harg_inj : Function.Injective (fun i : Fin n => (v i - c₀).arg) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hi0 : v i - c₀ ≠ 0 := hv_ne_c₀ i
    have hj0 : v j - c₀ ≠ 0 := hv_ne_c₀ j
    have hvi_eq : v i - c₀ = ((‖v i - c₀‖ / ‖v j - c₀‖ : ℝ) : ℂ) * (v j - c₀) := by
      have h1 := complex_eq_norm_mul_exp_arg (v i - c₀)
      have h2 := complex_eq_norm_mul_exp_arg (v j - c₀)
      have hnj : (‖v j - c₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj0)
      rw [Complex.ofReal_div]
      calc
        v i - c₀ = (‖v i - c₀‖ : ℂ) * Complex.exp (((v i - c₀).arg : ℂ) * Complex.I) := h1
        _ = (‖v i - c₀‖ : ℂ) * Complex.exp (((v j - c₀).arg : ℂ) * Complex.I) := by rw [hij]
        _ = ((‖v i - c₀‖ : ℂ) / (‖v j - c₀‖ : ℂ)) *
              ((‖v j - c₀‖ : ℂ) * Complex.exp (((v j - c₀).arg : ℂ) * Complex.I)) := by
            field_simp [hnj]
        _ = ((‖v i - c₀‖ : ℂ) / (‖v j - c₀‖ : ℂ)) * (v j - c₀) := by rw [← h2]
    set r : ℝ := ‖v i - c₀‖ / ‖v j - c₀‖
    have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr hi0) (norm_pos_iff.mpr hj0)
    rcases lt_trichotomy r 1 with hrlt | hreq | hrgt
    · have hvi_combo : v i = (1 - (1 - r)) • v j + (1 - r) • c₀ := by
        simp only [sub_sub_cancel, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination hvi_eq
      have hvjP : v j ∈ P := by rw [hPhull]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
      have hvi_int : v i ∈ interior P := by
        rw [hvi_combo]
        exact mem_interior_of_convex_combo hP_conv hvjP hc₀_int (by linarith) (by linarith)
      exact hv_not_int i hvi_int
    · have : v i = v j := by
        rw [show r = 1 from hreq] at hvi_eq
        simp at hvi_eq
        exact sub_eq_zero.mp (by linear_combination hvi_eq)
      exact hne (hvinj this)
    · have hvj_combo : v j = (1 - (1 - r⁻¹)) • v i + (1 - r⁻¹) • c₀ := by
        simp only [sub_sub_cancel, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_inv]
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        field_simp [hr0]
        linear_combination -hvi_eq
      have hviP : v i ∈ P := by rw [hPhull]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
      have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrgt
      have hvj_int : v j ∈ interior P := by
        rw [hvj_combo]
        exact mem_interior_of_convex_combo hP_conv hviP hc₀_int
          (by linarith) (by linarith [inv_pos.mpr hr_pos])
      exact hv_not_int j hvj_int
  set σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => (v i - c₀).arg)
  set w : Fin n → ℂ := v ∘ σ
  have hw_inj : Function.Injective w := hvinj.comp σ.injective
  have hw_range : Set.range w = Set.range v := by
    ext x; simp only [w, Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  have hP_hull' : P = convexHull ℝ (Set.range w) := by rw [hPhull, hw_range]
  have hw_ext : ∀ i, w i ∉ convexHull ℝ (w '' {j | j ≠ i}) := by
    intro i
    have himg : w '' {j | j ≠ i} = v '' {j | j ≠ σ i} := by
      ext x; simp only [w, Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
      constructor
      · rintro ⟨j, hji, rfl⟩; exact ⟨σ j, fun h => hji (σ.injective h), rfl⟩
      · rintro ⟨k, hki, rfl⟩
        exact ⟨σ.symm k, fun h => hki (by rw [← h, σ.apply_symm_apply]), by simp⟩
    rw [himg]
    exact hvext (σ i)
  have hw_not_int : ∀ i, w i ∉ interior P := fun i => hv_not_int (σ i)
  have hw_ne_c₀ : ∀ i, w i - c₀ ≠ 0 := fun i => hv_ne_c₀ (σ i)
  have harg_mono : StrictMono (fun i : Fin n => (w i - c₀).arg) :=
    (Tuple.monotone_sort (fun i : Fin n => (v i - c₀).arg)).strictMono_of_injective
      (harg_inj.comp σ.injective)
  have hdet_center : ∀ i : Fin n, 0 < det2 (w i - c₀) (w (finNext hn0 i) - c₀) := by
    intro i
    set a := w i - c₀
    set b := w (finNext hn0 i) - c₀
    have ha0 : a ≠ 0 := hw_ne_c₀ i
    have hb0 : b ≠ 0 := hw_ne_c₀ (finNext hn0 i)
    set Δ : ℝ := if i.val + 1 < n then b.arg - a.arg else b.arg - a.arg + 2 * Real.pi
    have hΔ_pos : 0 < Δ := by
      by_cases hlt : i.val + 1 < n
      · simp only [Δ, hlt, ↓reduceIte]
        have hlt_fin : i < finNext hn0 i := by
          change i.val < (finNext hn0 i).val
          rw [finNext_val_of_lt hn0 i hlt]; omega
        linarith [harg_mono hlt_fin]
      · simp only [Δ, hlt, ↓reduceIte]
        linarith [Complex.neg_pi_lt_arg b, Complex.arg_le_pi a]
    have hΔ_lt_pi : Δ < Real.pi := by
      by_contra hge
      push Not at hge
      have hall : ∀ k : Fin n, 0 ≤ det2 b (w k - c₀) := by
        intro k
        rw [det2_eq_norm_mul_sin]
        apply mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        by_cases hlt : i.val + 1 < n
        · simp only [Δ, hlt, ↓reduceIte] at hge
          have hnext_val : (finNext hn0 i).val = i.val + 1 := finNext_val_of_lt hn0 i hlt
          by_cases hki : k ≤ i
          · have hφk : (w k - c₀).arg ≤ a.arg := harg_mono.monotone hki
            rw [← Real.sin_add_two_pi]
            exact Real.sin_nonneg_of_nonneg_of_le_pi
              (by linarith [Complex.neg_pi_lt_arg (w k - c₀), Complex.arg_le_pi b])
              (by linarith)
          · have hnext_le : finNext hn0 i ≤ k := by
              change (finNext hn0 i).val ≤ k.val
              have : ¬ (k.val ≤ i.val) := hki
              omega
            have hφk : b.arg ≤ (w k - c₀).arg := harg_mono.monotone hnext_le
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [Complex.neg_pi_lt_arg a, Complex.arg_le_pi (w k - c₀)])
        · simp only [Δ, hlt, ↓reduceIte] at hge
          have heq : i.val + 1 = n := by omega
          have hnext0 : finNext hn0 i = ⟨0, hn0⟩ := finNext_val_of_eq hn0 i heq
          have h0k : finNext hn0 i ≤ k := by
            rw [hnext0]; exact Nat.zero_le k.val
          have hki : k ≤ i := by change k.val ≤ i.val; omega
          have hlo : b.arg ≤ (w k - c₀).arg := harg_mono.monotone h0k
          have hhi : (w k - c₀).arg ≤ a.arg := harg_mono.monotone hki
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hall_P : ∀ y ∈ P, 0 ≤ det2 b (y - c₀) := by
        rw [hP_hull']
        refine convexHull_min ?_ ?_
        · rintro _ ⟨k, rfl⟩; exact hall k
        · intro x hx y hy s t hs ht hst
          change 0 ≤ det2 b (s • x + t • y - c₀)
          have hsub : s • x + t • y - c₀ = s • (x - c₀) + t • (y - c₀) := by
            simp only [Complex.real_smul]
            have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
            linear_combination c₀ * hstC
          rw [hsub, det2_add_right, det2_smul_right, det2_smul_right]
          exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hc₀_int
      obtain ⟨r, hr, hball⟩ := hc₀_int
      set d : ℂ := -Complex.I * b
      have hdet_d : det2 b d = -Complex.normSq b := by
        simp [d, det2, Complex.normSq_apply]; ring
      set t : ℝ := r / (2 * (‖d‖ + 1))
      have ht : 0 < t := div_pos hr (by positivity)
      have hyP : c₀ + t • d ∈ P := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht]
        have hdn : ‖d‖ < ‖d‖ + 1 := lt_add_one _
        have h1 : t * ‖d‖ < t * (‖d‖ + 1) := mul_lt_mul_of_pos_left hdn ht
        have h2 : t * (‖d‖ + 1) = r / 2 := by
          have hpos : (‖d‖ + 1 : ℝ) ≠ 0 := by positivity
          simp only [t]
          field_simp [hpos]
        linarith
      have hnn := hall_P _ hyP
      rw [add_sub_cancel_left, det2_smul_right, hdet_d] at hnn
      have hnsq : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb0
      nlinarith
    rw [det2_eq_norm_mul_sin]
    have hsin_eq : Real.sin (b.arg - a.arg) = Real.sin Δ := by
      by_cases hlt : i.val + 1 < n
      · simp [Δ, hlt]
      · simp [Δ, hlt, Real.sin_add_two_pi]
    rw [hsin_eq]
    exact mul_pos (mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hb0))
      (Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_lt_pi)
  have hL_vert_pos : ∀ i k : Fin n, k ≠ i → k ≠ finNext hn0 i →
      0 < det2 (w (finNext hn0 i) - w i) (w k - w i) := by
    intro i k hki hkn
    set a := w i - c₀
    set b := w (finNext hn0 i) - c₀
    set x := w k - c₀
    have hab : 0 < det2 a b := hdet_center i
    have hL_eq : det2 (w (finNext hn0 i) - w i) (w k - w i) = det2 (b - a) (x - a) := by
      congr 1 <;> simp [a, b, x]
    rw [hL_eq]
    by_contra hle
    push Not at hle
    set s : ℝ := det2 x b / det2 a b
    set t : ℝ := det2 a x / det2 a b
    have hx_eq : x = s • a + t • b := det2_cramer a b x hab.ne'
    have hst_ge : 1 ≤ s + t := by
      have hcr := det2_edge_cramer a b x
      have hsum : s + t = (det2 x b + det2 a x) / det2 a b := by ring
      rw [hsum, one_le_div hab]
      linarith
    have hnot_nn : ¬ (0 ≤ s ∧ 0 ≤ t) := by
      rintro ⟨hs, ht⟩
      have hs0 : s ≠ 0 := by
        intro h0
        have htpos : 0 < t := by linarith
        have hx_tb : x = t • b := by rw [hx_eq, h0, zero_smul, zero_add]
        have harg_eq : x.arg = b.arg := by
          rw [hx_tb, Complex.real_smul, Complex.arg_real_mul _ htpos]
        exact hkn (harg_mono.injective harg_eq)
      have ht0 : t ≠ 0 := by
        intro h0
        have hspos : 0 < s := by linarith
        have hx_sa : x = s • a := by rw [hx_eq, h0, zero_smul, add_zero]
        have harg_eq : x.arg = a.arg := by
          rw [hx_sa, Complex.real_smul, Complex.arg_real_mul _ hspos]
        exact hki (harg_mono.injective harg_eq)
      have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hax : 0 < det2 a x := (div_pos_iff_of_pos_right hab).mp ht_pos
      have hxb : 0 < det2 x b := (div_pos_iff_of_pos_right hab).mp hs_pos
      have hxa_sin : 0 < Real.sin (x.arg - a.arg) := by
        have h1 := det2_eq_norm_mul_sin a x
        have hn1 : 0 < ‖a‖ * ‖x‖ :=
          mul_pos (norm_pos_iff.mpr (hw_ne_c₀ i)) (norm_pos_iff.mpr (hw_ne_c₀ k))
        nlinarith
      have hbx_sin : 0 < Real.sin (b.arg - x.arg) := by
        have h1 := det2_eq_norm_mul_sin x b
        have hn1 : 0 < ‖x‖ * ‖b‖ :=
          mul_pos (norm_pos_iff.mpr (hw_ne_c₀ k)) (norm_pos_iff.mpr (hw_ne_c₀ (finNext hn0 i)))
        nlinarith
      by_cases hlt : i.val + 1 < n
      · have hnext_val : (finNext hn0 i).val = i.val + 1 := finNext_val_of_lt hn0 i hlt
        have hab_lt : a.arg < b.arg := harg_mono (by change i.val < (finNext hn0 i).val; omega)
        have hba_lt_pi : b.arg - a.arg < Real.pi := by
          have := arg_div_eq_sub_of_lt hab hab_lt
          linarith [(arg_div_bounds_of_det2_pos hab).2]
        by_cases hki_le : k < i
        · have hx_lt_a : x.arg < a.arg := harg_mono hki_le
          have hxa_lt_neg_pi : x.arg - a.arg < -Real.pi := by
            by_contra hge2
            push Not at hge2
            have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(x.arg - a.arg))
              (by linarith) (by linarith)
            rw [Real.sin_neg] at hnn; linarith
          have hbx_ge_pi : Real.pi ≤ b.arg - x.arg := by linarith
          have hbx_le_2pi : b.arg - x.arg ≤ 2 * Real.pi := by
            linarith [Complex.neg_pi_lt_arg x, Complex.arg_le_pi b]
          linarith [sin_nonpos_of_pi_le_of_le_two_pi hbx_ge_pi hbx_le_2pi]
        · have hnext_lt_k : finNext hn0 i < k := by
            change (finNext hn0 i).val < k.val
            have h1 : ¬ (k.val < i.val) := hki_le
            have h2 : k.val ≠ i.val := fun h => hki (Fin.ext h)
            have h3 : k.val ≠ i.val + 1 := fun h => hkn (Fin.ext (by omega))
            omega
          have hb_lt_x : b.arg < x.arg := harg_mono hnext_lt_k
          have hbx_lt_neg_pi : b.arg - x.arg < -Real.pi := by
            by_contra hge2
            push Not at hge2
            have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(b.arg - x.arg))
              (by linarith) (by linarith)
            rw [Real.sin_neg] at hnn; linarith
          have hxa_ge_pi : Real.pi ≤ x.arg - a.arg := by linarith
          have hxa_le_2pi : x.arg - a.arg ≤ 2 * Real.pi := by
            linarith [Complex.neg_pi_lt_arg a, Complex.arg_le_pi x]
          linarith [sin_nonpos_of_pi_le_of_le_two_pi hxa_ge_pi hxa_le_2pi]
      · have heq : i.val + 1 = n := by omega
        have hnext0 : finNext hn0 i = ⟨0, hn0⟩ := finNext_val_of_eq hn0 i heq
        have h0_lt_k : finNext hn0 i < k := by
          rw [hnext0]; change 0 < k.val
          have : k.val ≠ 0 := fun h => hkn (by rw [hnext0]; exact Fin.ext h)
          omega
        have hk_lt_i : k < i := by
          change k.val < i.val
          have : k.val ≠ i.val := fun h => hki (Fin.ext h)
          omega
        have hb_lt_x : b.arg < x.arg := harg_mono h0_lt_k
        have hx_lt_a : x.arg < a.arg := harg_mono hk_lt_i
        have hxa_lt_neg_pi : x.arg - a.arg < -Real.pi := by
          by_contra hge2; push Not at hge2
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(x.arg - a.arg))
            (by linarith) (by linarith)
          rw [Real.sin_neg] at hnn; linarith
        have hbx_lt_neg_pi : b.arg - x.arg < -Real.pi := by
          by_contra hge2; push Not at hge2
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(b.arg - x.arg))
            (by linarith) (by linarith)
          rw [Real.sin_neg] at hnn; linarith
        linarith [Complex.neg_pi_lt_arg b, Complex.arg_le_pi a]
    have hlt_or : s < 0 ∨ t < 0 := by
      by_contra h
      push Not at h
      exact hnot_nn h
    rcases hlt_or with hs_neg | ht_neg
    · have ht_pos : 0 < t := by linarith
      have hst_nn : 0 ≤ s + t - 1 := by linarith
      set p_edge : ℂ := (1 / (1 - s)) • w k + (-s / (1 - s)) • w i
      have h1ms : 0 < 1 - s := by linarith
      have hp_mem : p_edge ∈ convexHull ℝ (w '' {l | l ≠ finNext hn0 i}) :=
        convex_convexHull ℝ _
          (subset_convexHull ℝ (w '' {l | l ≠ finNext hn0 i}) ⟨k, hkn, rfl⟩)
          (subset_convexHull ℝ (w '' {l | l ≠ finNext hn0 i}) ⟨i, (finNext_ne hn i).symm, rfl⟩)
          (div_nonneg zero_le_one h1ms.le) (div_nonneg (by linarith) h1ms.le)
          (by field_simp [h1ms.ne']; ring)
      have hwn_eq : w (finNext hn0 i) =
          ((1 - s) / t) • p_edge + ((s + t - 1) / t) • c₀ := by
        have hx_mul : w k - c₀ = (s : ℂ) * (w i - c₀) + (t : ℂ) * (w (finNext hn0 i) - c₀) := by
          simpa [a, b, x, Complex.real_smul] using hx_eq
        simp only [p_edge, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg]
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
        have h1msC : (1 - (s : ℂ)) ≠ 0 := by exact_mod_cast h1ms.ne'
        field_simp [htC, h1msC]
        linear_combination -hx_mul
      rcases eq_or_lt_of_le hst_nn with hst0 | hst_pos
      · have h1ms_eq_t : (1 - s) / t = 1 := by
          rw [div_eq_one_iff_eq ht_pos.ne']; linarith
        rw [← hst0, zero_div, zero_smul, add_zero, h1ms_eq_t, one_smul] at hwn_eq
        exact hw_ext (finNext hn0 i) (hwn_eq.symm ▸ hp_mem)
      · have hp_P : p_edge ∈ P := by
          rw [hP_hull']
          exact convexHull_mono (Set.image_subset_range w _) hp_mem
        have hlam_pos : 0 < (s + t - 1) / t := div_pos hst_pos ht_pos
        have hlam_le : (s + t - 1) / t ≤ 1 := by
          rw [div_le_one ht_pos]; linarith
        have h1mlam : 1 - (s + t - 1) / t = (1 - s) / t := by
          field_simp [ht_pos.ne']; ring
        have hint : w (finNext hn0 i) ∈ interior P := by
          rw [hwn_eq, ← h1mlam]
          exact mem_interior_of_convex_combo hP_conv hp_P hc₀_int hlam_pos hlam_le
        exact hw_not_int (finNext hn0 i) hint
    · have hs_pos : 0 < s := by linarith
      have hst_nn : 0 ≤ s + t - 1 := by linarith
      set p_edge : ℂ := (1 / (1 - t)) • w k + (-t / (1 - t)) • w (finNext hn0 i)
      have h1mt : 0 < 1 - t := by linarith
      have hp_mem : p_edge ∈ convexHull ℝ (w '' {l | l ≠ i}) :=
        convex_convexHull ℝ _
          (subset_convexHull ℝ (w '' {l | l ≠ i}) ⟨k, hki, rfl⟩)
          (subset_convexHull ℝ (w '' {l | l ≠ i}) ⟨finNext hn0 i, finNext_ne hn i, rfl⟩)
          (div_nonneg zero_le_one h1mt.le) (div_nonneg (by linarith) h1mt.le)
          (by field_simp [h1mt.ne']; ring)
      have hwi_eq : w i = ((1 - t) / s) • p_edge + ((s + t - 1) / s) • c₀ := by
        have hx_mul : w k - c₀ = (s : ℂ) * (w i - c₀) + (t : ℂ) * (w (finNext hn0 i) - c₀) := by
          simpa [a, b, x, Complex.real_smul] using hx_eq
        simp only [p_edge, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg]
        have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        have h1mtC : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast h1mt.ne'
        field_simp [hsC, h1mtC]
        linear_combination -hx_mul
      rcases eq_or_lt_of_le hst_nn with hst0 | hst_pos
      · have h1mt_eq_s : (1 - t) / s = 1 := by
          rw [div_eq_one_iff_eq hs_pos.ne']; linarith
        rw [← hst0, zero_div, zero_smul, add_zero, h1mt_eq_s, one_smul] at hwi_eq
        exact hw_ext i (hwi_eq.symm ▸ hp_mem)
      · have hp_P : p_edge ∈ P := by
          rw [hP_hull']
          exact convexHull_mono (Set.image_subset_range w _) hp_mem
        have hlam_pos : 0 < (s + t - 1) / s := div_pos hst_pos hs_pos
        have hlam_le : (s + t - 1) / s ≤ 1 := by
          rw [div_le_one hs_pos]; linarith
        have h1mlam : 1 - (s + t - 1) / s = (1 - t) / s := by
          field_simp [hs_pos.ne']; ring
        have hint : w i ∈ interior P := by
          rw [hwi_eq, ← h1mlam]
          exact mem_interior_of_convex_combo hP_conv hp_P hc₀_int hlam_pos hlam_le
        exact hw_not_int i hint
  have hL_c₀_pos : ∀ i : Fin n, 0 < det2 (w (finNext hn0 i) - w i) (c₀ - w i) := by
    intro i
    have : det2 (w (finNext hn0 i) - w i) (c₀ - w i) = det2 (w i - c₀) (w (finNext hn0 i) - c₀) := by
      simp [det2]; ring
    rw [this]
    exact hdet_center i
  exact ⟨⟨hn, w, hw_inj, hw_ext, hP_hull', c₀, hc₀_int, harg_mono, hdet_center, hL_vert_pos, hL_c₀_pos⟩⟩

/-! ### Section 2b: H-Representation, Interior, Angle Sum, and Local Neighborhoods -/

namespace ConvexPolyData

variable {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P)

lemma convex_P {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) : Convex ℝ P :=
  D.hP_hull.symm ▸ convex_convexHull ℝ _

lemma compact_P {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) : IsCompact P :=
  D.hP_hull.symm ▸ (Set.finite_range D.w).isCompact_convexHull (𝕜 := ℝ)

lemma closed_P {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) : IsClosed P :=
  D.compact_P.isClosed

lemma bounded_P {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) : Bornology.IsBounded P :=
  D.compact_P.isBounded

lemma w_mem_P (i : Fin n) : D.w i ∈ P :=
  (Set.ext_iff.mp D.hP_hull (D.w i)).mpr (subset_convexHull ℝ _ ⟨i, rfl⟩)

lemma w_not_mem_interior (i : Fin n) : D.w i ∉ interior P := by
  intro hint
  have h : D.w i ∈ interior (convexHull ℝ (Set.range D.w)) :=
    (Set.ext_iff.mp (congrArg interior D.hP_hull) (D.w i)).mp hint
  exact vertex_not_mem_interior D.hn D.hw_ext i h

lemma w_sub_c₀_ne_zero (i : Fin n) : D.w i - D.c₀ ≠ 0 := fun h =>
  D.w_not_mem_interior i (by rw [sub_eq_zero.mp h]; exact D.hc₀_int)

lemma L_self (i : Fin n) : D.L i (D.w i) = 0 := by
  unfold L; rw [sub_self]; exact det2_zero_right _

lemma L_next (i : Fin n) : D.L i (D.w (finNext D.hn0 i)) = 0 := by
  unfold L; exact det2_self _

lemma L_nonneg_vert (i k : Fin n) : 0 ≤ D.L i (D.w k) := by
  by_cases h1 : k = i
  · subst h1; rw [D.L_self]
  · by_cases h2 : k = finNext D.hn0 i
    · subst h2; rw [D.L_next]
    · exact (D.hL_vert_pos i k h1 h2).le

lemma L_continuous (i : Fin n) : Continuous (D.L i) := by
  unfold L det2; fun_prop

lemma edge_ne_zero (i : Fin n) : D.w (finNext D.hn0 i) - D.w i ≠ 0 :=
  sub_ne_zero.mpr (fun h => finNext_ne D.hn i (D.hw_inj h))

lemma P_eq_halfspaces : P = {y : ℂ | ∀ i : Fin n, 0 ≤ D.L i y} := by
  ext y
  constructor
  · intro hy i
    have hsub : convexHull ℝ (Set.range D.w) ⊆ {x : ℂ | 0 ≤ D.L i x} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨k, rfl⟩; exact D.L_nonneg_vert i k
      · intro x hx z hz a b ha hb hab
        change 0 ≤ D.L i (a • x + b • z)
        have hcomb : a • x + b • z - D.w i = a • (x - D.w i) + b • (z - D.w i) := by
          simp only [Complex.real_smul]
          have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination D.w i * habC
        simp only [L, hcomb, det2_add_right, det2_smul_right]
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hz)
    exact hsub (D.hP_hull ▸ hy)
  · intro hy
    by_cases hyc : y = D.c₀
    · rw [hyc]; exact interior_subset D.hc₀_int
    · -- Find sector i such that y - c₀ = s • (w i - c₀) + t • (w (next i) - c₀) with s ≥ 0, t ≥ 0
      set x : ℂ := y - D.c₀
      have hx0 : x ≠ 0 := sub_ne_zero.mpr hyc
      have hsector : ∃ i : Fin n, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
          x = s • (D.w i - D.c₀) + t • (D.w (finNext D.hn0 i) - D.c₀) := by
        by_cases hray : ∃ i : Fin n, x.arg = (D.w i - D.c₀).arg
        · obtain ⟨i, hi⟩ := hray
          have hwi0 : D.w i - D.c₀ ≠ 0 := D.w_sub_c₀_ne_zero i
          refine ⟨i, ‖x‖ / ‖D.w i - D.c₀‖, 0,
            div_nonneg (norm_nonneg _) (norm_nonneg _), le_rfl, ?_⟩
          rw [zero_smul, add_zero, Complex.real_smul, Complex.ofReal_div]
          have h1 := complex_eq_norm_mul_exp_arg x
          have h2 := complex_eq_norm_mul_exp_arg (D.w i - D.c₀)
          have hnw : (‖D.w i - D.c₀‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwi0)
          calc
            x = (‖x‖ : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I) := h1
            _ = (‖x‖ : ℂ) * Complex.exp (((D.w i - D.c₀).arg : ℂ) * Complex.I) := by rw [hi]
            _ = ((‖x‖ : ℂ) / (‖D.w i - D.c₀‖ : ℂ)) *
                  ((‖D.w i - D.c₀‖ : ℂ) * Complex.exp (((D.w i - D.c₀).arg : ℂ) * Complex.I)) := by
                field_simp [hnw]
            _ = ((‖x‖ : ℂ) / (‖D.w i - D.c₀‖ : ℂ)) * (D.w i - D.c₀) := by rw [← h2]
        · push Not at hray
          set i0 : Fin n := ⟨0, D.hn0⟩
          set ilast : Fin n := ⟨n - 1, by have := D.hn; omega⟩
          by_cases hbetween : (D.w i0 - D.c₀).arg < x.arg ∧ x.arg < (D.w ilast - D.c₀).arg
          · classical
            set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (D.w i - D.c₀).arg < x.arg)
            have hS : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbetween.1⟩⟩
            set i : Fin n := S.max' hS
            have hi_mem : i ∈ S := Finset.max'_mem S hS
            have hi_lt_x : (D.w i - D.c₀).arg < x.arg := (Finset.mem_filter.mp hi_mem).2
            have hi_lt_last : i.val + 1 < n := by
              by_contra hge
              have heq : i = ilast := Fin.ext (by dsimp [ilast]; omega)
              rw [heq] at hi_lt_x
              linarith [hbetween.2]
            have hnext_val : (finNext D.hn0 i).val = i.val + 1 := finNext_val_of_lt D.hn0 i hi_lt_last
            have hx_lt_next : x.arg < (D.w (finNext D.hn0 i) - D.c₀).arg := by
              have hnot : finNext D.hn0 i ∉ S := fun hm => by
                have hle := Finset.le_max' S _ hm
                have : (finNext D.hn0 i).val ≤ i.val := hle
                omega
              have hge : x.arg ≤ (D.w (finNext D.hn0 i) - D.c₀).arg := by
                by_contra hlt
                push Not at hlt
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              exact lt_of_le_of_ne hge (hray (finNext D.hn0 i))
            have hab : 0 < det2 (D.w i - D.c₀) (D.w (finNext D.hn0 i) - D.c₀) := D.hdet_center i
            have hab_lt : (D.w i - D.c₀).arg < (D.w (finNext D.hn0 i) - D.c₀).arg :=
              lt_trans hi_lt_x hx_lt_next
            have hgap_lt_pi : (D.w (finNext D.hn0 i) - D.c₀).arg - (D.w i - D.c₀).arg < Real.pi := by
              have := arg_div_eq_sub_of_lt hab hab_lt
              linarith [(arg_div_bounds_of_det2_pos hab).2]
            have hax : 0 < det2 (D.w i - D.c₀) x := by
              rw [det2_eq_norm_mul_sin]
              exact mul_pos (mul_pos (norm_pos_iff.mpr (D.w_sub_c₀_ne_zero i))
                (norm_pos_iff.mpr hx0))
                (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
            have hxb : 0 < det2 x (D.w (finNext D.hn0 i) - D.c₀) := by
              rw [det2_eq_norm_mul_sin]
              exact mul_pos (mul_pos (norm_pos_iff.mpr hx0)
                (norm_pos_iff.mpr (D.w_sub_c₀_ne_zero (finNext D.hn0 i))))
                (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
            exact ⟨i, det2 x (D.w (finNext D.hn0 i) - D.c₀) /
                det2 (D.w i - D.c₀) (D.w (finNext D.hn0 i) - D.c₀),
              det2 (D.w i - D.c₀) x / det2 (D.w i - D.c₀) (D.w (finNext D.hn0 i) - D.c₀),
              (div_pos hxb hab).le, (div_pos hax hab).le, det2_cramer _ _ x hab.ne'⟩
          · -- Wrap-around sector from ilast to i0
            have hnext_last : finNext D.hn0 ilast = i0 :=
              finNext_val_of_eq D.hn0 ilast (by dsimp [ilast]; have := D.hn; omega)
            have hab : 0 < det2 (D.w ilast - D.c₀) (D.w i0 - D.c₀) := by
              simpa [hnext_last] using D.hdet_center ilast
            have hi0_lt_last : (D.w i0 - D.c₀).arg < (D.w ilast - D.c₀).arg :=
              D.harg_mono (by change 0 < n - 1; have := D.hn; omega)
            have hgap_lt_pi : (D.w i0 - D.c₀).arg - (D.w ilast - D.c₀).arg + 2 * Real.pi < Real.pi := by
              have := arg_div_eq_sub_add_two_pi_of_ge hab hi0_lt_last.le
              linarith [(arg_div_bounds_of_det2_pos hab).2]
            have hout : x.arg < (D.w i0 - D.c₀).arg ∨ (D.w ilast - D.c₀).arg < x.arg := by
              by_cases h1 : x.arg < (D.w i0 - D.c₀).arg
              · exact Or.inl h1
              · right
                push Not at h1
                have hgt0 : (D.w i0 - D.c₀).arg < x.arg :=
                  lt_of_le_of_ne h1 (Ne.symm (hray i0))
                have hge_last : (D.w ilast - D.c₀).arg ≤ x.arg := by
                  by_contra hlt; push Not at hlt; exact hbetween ⟨hgt0, hlt⟩
                exact lt_of_le_of_ne hge_last (Ne.symm (hray ilast))
            have hax : 0 < det2 (D.w ilast - D.c₀) x := by
              rw [det2_eq_norm_mul_sin]
              apply mul_pos (mul_pos (norm_pos_iff.mpr (D.w_sub_c₀_ne_zero ilast))
                (norm_pos_iff.mpr hx0))
              rcases hout with hlt0 | hgtlast
              · rw [← Real.sin_add_two_pi]
                exact Real.sin_pos_of_pos_of_lt_pi
                  (by linarith [Complex.neg_pi_lt_arg x, Complex.arg_le_pi (D.w ilast - D.c₀)])
                  (by linarith)
              · exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
                  (by linarith [Complex.neg_pi_lt_arg (D.w i0 - D.c₀), Complex.arg_le_pi x])
            have hxb : 0 < det2 x (D.w i0 - D.c₀) := by
              rw [det2_eq_norm_mul_sin]
              apply mul_pos (mul_pos (norm_pos_iff.mpr hx0)
                (norm_pos_iff.mpr (D.w_sub_c₀_ne_zero i0)))
              rcases hout with hlt0 | hgtlast
              · exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
                  (by linarith [Complex.neg_pi_lt_arg x, Complex.arg_le_pi (D.w ilast - D.c₀)])
              · rw [← Real.sin_add_two_pi]
                exact Real.sin_pos_of_pos_of_lt_pi
                  (by linarith [Complex.neg_pi_lt_arg (D.w i0 - D.c₀), Complex.arg_le_pi x])
                  (by linarith)
            refine ⟨ilast, det2 x (D.w (finNext D.hn0 ilast) - D.c₀) /
                det2 (D.w ilast - D.c₀) (D.w (finNext D.hn0 ilast) - D.c₀),
              det2 (D.w ilast - D.c₀) x /
                det2 (D.w ilast - D.c₀) (D.w (finNext D.hn0 ilast) - D.c₀), ?_, ?_,
              det2_cramer _ _ x (by simpa [hnext_last] using hab.ne')⟩
            · rw [hnext_last]; exact (div_pos hxb hab).le
            · rw [hnext_last]; exact (div_pos hax hab).le
      obtain ⟨i, s, t, hs, ht, hx_eq⟩ := hsector
      set a := D.w i - D.c₀
      set b := D.w (finNext D.hn0 i) - D.c₀
      have hab : 0 < det2 a b := D.hdet_center i
      have hLi : D.L i y = det2 a b * (1 - s - t) := by
        have h1 : D.L i y = det2 (b - a) (x - a) := by
          simp only [L, a, b, x]
          congr 1 <;> abel
        rw [h1, det2_edge_cramer, hx_eq, det2_add_left, det2_smul_left, det2_smul_left,
          det2_self, mul_zero, add_zero, det2_add_right, det2_smul_right, det2_smul_right,
          det2_self, mul_zero, zero_add]
        ring
      have hst_le : s + t ≤ 1 := by
        have hnn : 0 ≤ D.L i y := hy i
        rw [hLi] at hnn
        nlinarith
      have hy_combo : y = (1 - s - t) • D.c₀ + s • D.w i + t • D.w (finNext D.hn0 i) := by
        have hx_mul : y - D.c₀ = (s : ℂ) * (D.w i - D.c₀) +
            (t : ℂ) * (D.w (finNext D.hn0 i) - D.c₀) := by
          simpa [x, Complex.real_smul] using hx_eq
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination hx_mul
      have hc₀P : D.c₀ ∈ P := interior_subset D.hc₀_int
      have hwiP : D.w i ∈ P := D.w_mem_P i
      have hwnP : D.w (finNext D.hn0 i) ∈ P := D.w_mem_P (finNext D.hn0 i)
      by_cases hst0 : s + t = 0
      · have hs0 : s = 0 := by linarith
        have ht0 : t = 0 := by linarith
        rw [hy_combo, hs0, ht0]; simpa using hc₀P
      · have hst_pos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm hst0)
        have hmid : (s / (s + t)) • D.w i + (t / (s + t)) • D.w (finNext D.hn0 i) ∈ P :=
          D.convex_P hwiP hwnP (div_nonneg hs hst_pos.le) (div_nonneg ht hst_pos.le)
            (by field_simp [hst_pos.ne'])
        have hy' : y = (1 - (s + t)) • D.c₀ +
            (s + t) • ((s / (s + t)) • D.w i + (t / (s + t)) • D.w (finNext D.hn0 i)) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst_pos.ne',
            mul_div_cancel₀ _ hst_pos.ne']
          conv_lhs => rw [hy_combo]
          simp only [sub_sub]
          abel
        rw [hy']
        exact D.convex_P hc₀P hmid (by linarith) hst_pos.le (by ring)

lemma interior_eq_strict_halfspaces : interior P = {y : ℂ | ∀ i : Fin n, 0 < D.L i y} := by
  ext y
  constructor
  · intro hy i
    have hnn : 0 ≤ D.L i y := by
      have := interior_subset hy
      rw [D.P_eq_halfspaces] at this
      exact this i
    by_contra hle
    push Not at hle
    have h0 : D.L i y = 0 := le_antisymm hle hnn
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨r, hr, hball⟩ := hy
    set e : ℂ := D.w (finNext D.hn0 i) - D.w i
    have he0 : e ≠ 0 := D.edge_ne_zero i
    set d : ℂ := -Complex.I * e
    have hdet_d : det2 e d = -Complex.normSq e := by
      simp [d, det2, Complex.normSq_apply]; ring
    set t : ℝ := r / (2 * (‖d‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hmem : y + t • d ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      have hdn : ‖d‖ < ‖d‖ + 1 := lt_add_one _
      have h1 : t * ‖d‖ < t * (‖d‖ + 1) := mul_lt_mul_of_pos_left hdn ht
      have h2 : t * (‖d‖ + 1) = r / 2 := by
        have hpos : (‖d‖ + 1 : ℝ) ≠ 0 := by positivity
        simp only [t]
        field_simp [hpos]
      linarith
    have hmem' : ∀ k : Fin n, 0 ≤ D.L k (y + t • d) :=
      (Set.ext_iff.mp D.P_eq_halfspaces (y + t • d)).mp hmem
    have hnn2 : 0 ≤ D.L i (y + t • d) := hmem' i
    have hL_shift : D.L i (y + t • d) = D.L i y + t * det2 e d := by
      simp only [L, e]
      rw [show y + t • d - D.w i = (y - D.w i) + t • d by abel, det2_add_right, det2_smul_right]
    rw [hL_shift, h0, zero_add, hdet_d] at hnn2
    have hnsq : 0 < Complex.normSq e := Complex.normSq_pos.mpr he0
    nlinarith
  · intro hy
    have hopen : IsOpen {z : ℂ | ∀ i : Fin n, 0 < D.L i z} := by
      rw [show {z : ℂ | ∀ i : Fin n, 0 < D.L i z} = ⋂ i : Fin n, {z : ℂ | 0 < D.L i z} by
        ext z; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (D.L_continuous i)
    have hsub : {z : ℂ | ∀ i : Fin n, 0 < D.L i z} ⊆ P :=
      fun z hz => D.P_eq_halfspaces.symm ▸ fun i => (hz i).le
    exact mem_interior.mpr ⟨_, hsub, hopen, hy⟩

lemma closure_interior_eq {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) :
    closure (interior P) = P := by
  apply Subset.antisymm
  · exact D.closed_P.closure_subset_iff.mpr interior_subset
  · intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / (2 * (‖D.c₀ - y‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_le : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    refine ⟨(1 - t) • y + t • D.c₀,
      mem_interior_of_convex_combo D.convex_P hy D.hc₀_int ht_pos ht_le, ?_⟩
    rw [dist_eq_norm]
    have hsub : y - ((1 - t) • y + t • D.c₀) = -t • (D.c₀ - y) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
      ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    have ht2 : t ≤ ε / (2 * (‖D.c₀ - y‖ + 1)) := min_le_right _ _
    have hdn : ‖D.c₀ - y‖ < ‖D.c₀ - y‖ + 1 := lt_add_one _
    have h1 : t * ‖D.c₀ - y‖ < t * (‖D.c₀ - y‖ + 1) := mul_lt_mul_of_pos_left hdn ht_pos
    have h2 : t * (‖D.c₀ - y‖ + 1) ≤ ε / 2 := by
      have hpos : (‖D.c₀ - y‖ + 1 : ℝ) ≠ 0 := by positivity
      calc
        t * (‖D.c₀ - y‖ + 1) ≤ (ε / (2 * (‖D.c₀ - y‖ + 1))) * (‖D.c₀ - y‖ + 1) :=
          mul_le_mul_of_nonneg_right ht2 (by positivity)
        _ = ε / 2 := by field_simp [hpos]
    linarith

lemma angle_bounds (j : Fin n) : 0 < D.angle j ∧ D.angle j < Real.pi := by
  apply arg_div_bounds_of_det2_pos
  exact D.hL_vert_pos j (finPrev D.hn0 j) (finPrev_ne D.hn j) (finPrev_ne_finNext D.hn j)

lemma angle_sum : ∑ j : Fin n, D.angle j = ((n : ℝ) - 2) * Real.pi := by
  -- Central angles sum to 2 * π
  have hcentral : ∑ i : Fin n,
      ((D.w (finNext D.hn0 i) - D.c₀) / (D.w i - D.c₀)).arg = 2 * Real.pi := by
    have hterm : ∀ i : Fin n,
        ((D.w (finNext D.hn0 i) - D.c₀) / (D.w i - D.c₀)).arg =
          ((D.w (finNext D.hn0 i) - D.c₀).arg - (D.w i - D.c₀).arg) +
            if i.val + 1 = n then 2 * Real.pi else 0 := by
      intro i
      by_cases heq : i.val + 1 = n
      · simp only [heq, ↓reduceIte]
        have hnext0 : finNext D.hn0 i = ⟨0, D.hn0⟩ := finNext_val_of_eq D.hn0 i heq
        have hlt : finNext D.hn0 i < i := by
          rw [hnext0]; change 0 < i.val; have := D.hn; omega
        exact arg_div_eq_sub_add_two_pi_of_ge (D.hdet_center i) (D.harg_mono hlt).le
      · simp only [heq, ↓reduceIte, add_zero]
        have hlt_val : i.val + 1 < n := by omega
        have hlt : i < finNext D.hn0 i := by
          change i.val < (finNext D.hn0 i).val
          rw [finNext_val_of_lt D.hn0 i hlt_val]; omega
        exact arg_div_eq_sub_of_lt (D.hdet_center i) (D.harg_mono hlt)
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin n, (D.w (finNext D.hn0 i) - D.c₀).arg =
        ∑ i : Fin n, (D.w i - D.c₀).arg :=
      Fintype.sum_equiv (finNextEquiv D.hn0) _ _ (fun _ => rfl)
    rw [hshift, sub_self, zero_add]
    set ilast : Fin n := ⟨n - 1, by have := D.hn; omega⟩
    have honly : ∀ i : Fin n, (if i.val + 1 = n then 2 * Real.pi else 0) =
        if i = ilast then 2 * Real.pi else 0 := by
      intro i
      by_cases h : i = ilast
      · subst h; simp [ilast, show n - 1 + 1 = n by have := D.hn; omega]
      · have hne : i.val + 1 ≠ n := fun heq => h (Fin.ext (by dsimp [ilast]; omega))
        simp [h, hne]
    simp_rw [honly]
    simp
  -- Triangle angle sum over all i : Fin n
  have htri : ∑ i : Fin n,
      (((D.w (finNext D.hn0 i) - D.c₀) / (D.w i - D.c₀)).arg +
       ((D.c₀ - D.w i) / (D.w (finNext D.hn0 i) - D.w i)).arg +
       ((D.w i - D.w (finNext D.hn0 i)) / (D.c₀ - D.w (finNext D.hn0 i))).arg) =
      (n : ℝ) * Real.pi := by
    have h1 : ∀ i : Fin n,
        ((D.w (finNext D.hn0 i) - D.c₀) / (D.w i - D.c₀)).arg +
        ((D.c₀ - D.w i) / (D.w (finNext D.hn0 i) - D.w i)).arg +
        ((D.w i - D.w (finNext D.hn0 i)) / (D.c₀ - D.w (finNext D.hn0 i))).arg = Real.pi :=
      fun i => triangle_arg_sum (D.hdet_center i)
    simp_rw [h1]
    simp
  -- Reindex the third sum by i ↦ finNext i
  have hreindex : ∑ i : Fin n,
      ((D.w i - D.w (finNext D.hn0 i)) / (D.c₀ - D.w (finNext D.hn0 i))).arg =
      ∑ j : Fin n, ((D.w (finPrev D.hn0 j) - D.w j) / (D.c₀ - D.w j)).arg := by
    refine Fintype.sum_equiv (finNextEquiv D.hn0) _ _ (fun i => ?_)
    dsimp [finNextEquiv]
    rw [finPrev_finNext]
  -- At each vertex j, the two sub-angles sum to D.angle j
  have hsplit : ∀ j : Fin n,
      ((D.c₀ - D.w j) / (D.w (finNext D.hn0 j) - D.w j)).arg +
      ((D.w (finPrev D.hn0 j) - D.w j) / (D.c₀ - D.w j)).arg = D.angle j := by
    intro j
    apply arg_div_add
    · exact D.hL_c₀_pos j
    · have hprev := D.hL_c₀_pos (finPrev D.hn0 j)
      rw [finNext_finPrev] at hprev
      have : det2 (D.c₀ - D.w j) (D.w (finPrev D.hn0 j) - D.w j) =
          det2 (D.w j - D.w (finPrev D.hn0 j)) (D.c₀ - D.w (finPrev D.hn0 j)) := by
        simp [det2]; ring
      rw [this]; exact hprev
    · exact D.hL_vert_pos j (finPrev D.hn0 j) (finPrev_ne D.hn j) (finPrev_ne_finNext D.hn j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcentral, hreindex, add_assoc,
    ← Finset.sum_add_distrib] at htri
  simp_rw [hsplit] at htri
  linarith

lemma local_interior_vertex (j : Fin n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball (0 : ℂ) ε,
      D.w j + z ∈ interior P ↔
        0 < det2 (D.w (finNext D.hn0 j) - D.w j) z ∧
        0 < det2 z (D.w (finPrev D.hn0 j) - D.w j) := by
  classical
  have hpos_other : ∀ i : Fin n, i ≠ j → i ≠ finPrev D.hn0 j → 0 < D.L i (D.w j) := by
    intro i hij hip
    apply D.hL_vert_pos i j hij.symm
    intro heq
    apply hip
    rw [heq, finPrev_finNext]
  have hex : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧
      (i ≠ j → i ≠ finPrev D.hn0 j → ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < D.L i (D.w j + z)) := by
    intro i
    by_cases h : i ≠ j ∧ i ≠ finPrev D.hn0 j
    · have hopen : IsOpen {z : ℂ | 0 < D.L i (D.w j + z)} :=
        isOpen_lt continuous_const ((D.L_continuous i).comp (continuous_const.add continuous_id))
      have h0 : (0 : ℂ) ∈ {z : ℂ | 0 < D.L i (D.w j + z)} := by
        simpa using hpos_other i h.1 h.2
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
      exact ⟨r, hr, fun _ _ z hz => hball hz⟩
    · exact ⟨1, one_pos, fun h1 h2 => False.elim (h ⟨h1, h2⟩)⟩
  choose r hr_pos hr_spec using hex
  set S : Finset ℝ := insert 1 (Finset.univ.image r)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set ε : ℝ := S.min' hS
  have hε_pos : 0 < ε := by
    rcases Finset.mem_insert.mp (Finset.min'_mem S hS) with h1 | h2
    · change 0 < S.min' hS; rw [h1]; exact one_pos
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      change 0 < S.min' hS; rw [← hi]; exact hr_pos i
  have hε_le : ∀ i : Fin n, ε ≤ r i := fun i =>
    Finset.min'_le S (r i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  refine ⟨ε, hε_pos, fun z hz => ?_⟩
  rw [D.interior_eq_strict_halfspaces]
  have hLj : D.L j (D.w j + z) = det2 (D.w (finNext D.hn0 j) - D.w j) z := by
    simp [L]
  have hLp : D.L (finPrev D.hn0 j) (D.w j + z) = det2 z (D.w (finPrev D.hn0 j) - D.w j) := by
    simp only [L, finNext_finPrev]
    have : D.w j + z - D.w (finPrev D.hn0 j) = (D.w j - D.w (finPrev D.hn0 j)) + z := by abel
    rw [this, det2_add_right, det2_self, zero_add]
    simp [det2]; ring
  constructor
  · intro hall
    exact ⟨hLj ▸ hall j, hLp ▸ hall (finPrev D.hn0 j)⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hij : i = j
    · subst hij; rwa [hLj]
    · by_cases hip : i = finPrev D.hn0 j
      · subst hip; rwa [hLp]
      · exact hr_spec i hij hip z (Metric.ball_subset_ball (hε_le i) hz)

lemma local_interior_edge {p : ℂ} (hpP : p ∈ P) (hp_not_int : p ∉ interior P)
    (hp_not_vert : p ∉ Set.range D.w) :
    ∃ (e : Fin n) (ε : ℝ), 0 < ε ∧ D.L e p = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε,
        p + z ∈ interior P ↔ 0 < det2 (D.w (finNext D.hn0 e) - D.w e) z := by
  classical
  have hp_ge : ∀ i : Fin n, 0 ≤ D.L i p := by
    rw [D.P_eq_halfspaces] at hpP; exact hpP
  have hex_e : ∃ e : Fin n, D.L e p = 0 := by
    by_contra hno
    push Not at hno
    apply hp_not_int
    rw [D.interior_eq_strict_halfspaces]
    exact fun i => lt_of_le_of_ne (hp_ge i) (Ne.symm (hno i))
  obtain ⟨e, he0⟩ := hex_e
  -- Show D.L i p > 0 for all i ≠ e
  have hpos_other : ∀ i : Fin n, i ≠ e → 0 < D.L i p := by
    intro i hie
    by_contra hle
    push Not at hle
    have hi0 : D.L i p = 0 := le_antisymm hle (hp_ge i)
    -- Write p as a convex combination of D.w
    rw [D.hP_hull, convexHull_range_eq_exists_affineCombination] at hpP
    obtain ⟨t, c, hc_nn, hc_sum, hcomb⟩ := hpP
    have hL_comb : ∀ e' : Fin n, D.L e' p = ∑ k ∈ t, c k * D.L e' (D.w k) := by
      intro e'
      have hp_eq : p = ∑ k ∈ t, c k • D.w k := by
        rw [← hcomb, Finset.affineCombination_eq_linear_combination t D.w c hc_sum]
      have hsub : p - D.w e' = ∑ k ∈ t, c k • (D.w k - D.w e') := by
        rw [hp_eq]
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, one_smul]
      simp only [L, hsub, det2_sum_right, det2_smul_right]
    have hzero_on : ∀ e' : Fin n, D.L e' p = 0 → ∀ k ∈ t, 0 < c k →
        k = e' ∨ k = finNext D.hn0 e' := by
      intro e' he' k hkt hck
      have hsum0 : ∑ l ∈ t, c l * D.L e' (D.w l) = 0 := by rw [← hL_comb e', he']
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l hl =>
        mul_nonneg (hc_nn l hl) (D.L_nonneg_vert e' l))).mp hsum0 k hkt
      have hLk0 : D.L e' (D.w k) = 0 := (mul_eq_zero.mp hall0).resolve_left hck.ne'
      unfold L at hLk0
      by_contra hneither
      push Not at hneither
      linarith [D.hL_vert_pos e' k hneither.1 hneither.2]
    -- All k ∈ t with c k > 0 lie in {e, next e} ∩ {i, next i}, which has ≤ 1 element
    have hpair_eq : ∀ k₁ ∈ t, ∀ k₂ ∈ t, 0 < c k₁ → 0 < c k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ hc₁ hc₂
      have h1e := hzero_on e he0 k₁ hk₁ hc₁
      have h1i := hzero_on i hi0 k₁ hk₁ hc₁
      have h2e := hzero_on e he0 k₂ hk₂ hc₂
      have h2i := hzero_on i hi0 k₂ hk₂ hc₂
      rcases h1e with rfl | rfl <;> rcases h2e with rfl | rfl
      · rfl
      · rcases h1i with rfl | h1i'
        · exact False.elim (hie rfl)
        · rcases h2i with h2i' | h2i'
          · have hfn2 : finNext D.hn0 (finNext D.hn0 i) = i := by rw [← h1i', h2i']
            have : finNext D.hn0 i = finPrev D.hn0 i := by
              have := congrArg (finPrev D.hn0) hfn2
              rwa [finPrev_finNext] at this
            exact False.elim (finPrev_ne_finNext D.hn i this.symm)
          · exact False.elim (hie (by
              have := congrArg (finPrev D.hn0) h2i'
              rw [finPrev_finNext, finPrev_finNext] at this; exact this.symm))
      · rcases h2i with rfl | h2i'
        · exact False.elim (hie rfl)
        · rcases h1i with h1i' | h1i'
          · have hfn2 : finNext D.hn0 (finNext D.hn0 i) = i := by rw [← h2i', h1i']
            have : finNext D.hn0 i = finPrev D.hn0 i := by
              have := congrArg (finPrev D.hn0) hfn2
              rwa [finPrev_finNext] at this
            exact False.elim (finPrev_ne_finNext D.hn i this.symm)
          · exact False.elim (hie (by
              have := congrArg (finPrev D.hn0) h1i'
              rw [finPrev_finNext, finPrev_finNext] at this; exact this.symm))
      · rfl
    obtain ⟨k₀, hk₀t, hck₀⟩ : ∃ k₀ ∈ t, 0 < c k₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∑ k ∈ t, c k = 0 :=
        Finset.sum_eq_zero fun k hk => le_antisymm (hno k hk) (hc_nn k hk)
      linarith
    have hck₀_one : c k₀ = 1 := by
      rw [← hc_sum]
      symm
      apply Finset.sum_eq_single k₀
      · intro k hkt hkne
        by_contra hcne
        have hpos : 0 < c k := lt_of_le_of_ne (hc_nn k hkt) (Ne.symm hcne)
        exact hkne (hpair_eq k hkt k₀ hk₀t hpos hck₀)
      · intro hnot; exact False.elim (hnot hk₀t)
    have hp_eq : p = D.w k₀ := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination t D.w c hc_sum]
      rw [Finset.sum_eq_single k₀]
      · rw [hck₀_one, one_smul]
      · intro k hkt hkne
        have hck0 : c k = 0 := by
          by_contra hcne
          have hpos : 0 < c k := lt_of_le_of_ne (hc_nn k hkt) (Ne.symm hcne)
          exact hkne (hpair_eq k hkt k₀ hk₀t hpos hck₀)
        rw [hck0, zero_smul]
      · intro hnot; exact False.elim (hnot hk₀t)
    exact hp_not_vert ⟨k₀, hp_eq.symm⟩
  -- Shrink ε > 0 so all i ≠ e stay strictly positive on ball 0 ε
  have hex : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧
      (i ≠ e → ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < D.L i (p + z)) := by
    intro i
    by_cases hie : i ≠ e
    · have hopen : IsOpen {z : ℂ | 0 < D.L i (p + z)} :=
        isOpen_lt continuous_const ((D.L_continuous i).comp (continuous_const.add continuous_id))
      have h0 : (0 : ℂ) ∈ {z : ℂ | 0 < D.L i (p + z)} := by
        simpa using hpos_other i hie
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
      exact ⟨r, hr, fun _ z hz => hball hz⟩
    · exact ⟨1, one_pos, fun h => False.elim (hie h)⟩
  choose r hr_pos hr_spec using hex
  set S : Finset ℝ := insert 1 (Finset.univ.image r)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set ε : ℝ := S.min' hS
  have hε_pos : 0 < ε := by
    rcases Finset.mem_insert.mp (Finset.min'_mem S hS) with h1 | h2
    · change 0 < S.min' hS; rw [h1]; exact one_pos
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      change 0 < S.min' hS; rw [← hi]; exact hr_pos i
  have hε_le : ∀ i : Fin n, ε ≤ r i := fun i =>
    Finset.min'_le S (r i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  refine ⟨e, ε, hε_pos, he0, fun z hz => ?_⟩
  rw [D.interior_eq_strict_halfspaces]
  have hLe : D.L e (p + z) = det2 (D.w (finNext D.hn0 e) - D.w e) z := by
    simp only [L]
    rw [show p + z - D.w e = (p - D.w e) + z by abel, det2_add_right]
    have : det2 (D.w (finNext D.hn0 e) - D.w e) (p - D.w e) = 0 := he0
    rw [this, zero_add]
  constructor
  · intro hall; exact hLe ▸ hall e
  · intro hzpos i
    by_cases hie : i = e
    · subst hie; rwa [hLe]
    · exact hr_spec i hie z (Metric.ball_subset_ball (hε_le i) hz)

end ConvexPolyData

/-! ### Section 3: Polar Coordinate Volumes, Measure Invariance, and Annulus Bounds -/

noncomputable def I_rad (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal r

lemma I_rad_pos {ε : ℝ} (hε : 0 < ε) : 0 < I_rad ε := by
  have hsub : Set.Ioo (ε / 2) ε ⊆ Set.Ioo (0 : ℝ) ε :=
    fun r hr => ⟨by linarith [hr.1], hr.2⟩
  have hle : ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) ≤ I_rad ε := by
    calc
      ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2)
        = ENNReal.ofReal (ε / 2) * volume (Set.Ioo (ε / 2) ε) := by
            rw [Real.volume_Ioo]; congr 2; ring
      _ = ∫⁻ _ in Set.Ioo (ε / 2) ε, ENNReal.ofReal (ε / 2) :=
            (setLIntegral_const (Set.Ioo (ε / 2) ε) (ENNReal.ofReal (ε / 2))).symm
      _ ≤ ∫⁻ r in Set.Ioo (ε / 2) ε, ENNReal.ofReal r := by
            apply setLIntegral_mono_ae (by fun_prop)
            exact ae_of_all _ fun r hr => ENNReal.ofReal_le_ofReal hr.1.le
      _ ≤ I_rad ε := lintegral_mono_set hsub
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact lt_of_lt_of_le hpos hle

lemma I_rad_ne_top {ε : ℝ} (_hε : 0 < ε) : I_rad ε ≠ ⊤ := by
  have hle : I_rad ε ≤ ENNReal.ofReal ε * ENNReal.ofReal ε := by
    calc
      I_rad ε ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal ε := by
            apply setLIntegral_mono_ae (by fun_prop)
            exact ae_of_all _ fun r hr => ENNReal.ofReal_le_ofReal hr.2.le
      _ = ENNReal.ofReal ε * volume (Set.Ioo (0 : ℝ) ε) :=
            setLIntegral_const (Set.Ioo (0 : ℝ) ε) (ENNReal.ofReal ε)
      _ = ENNReal.ofReal ε * ENNReal.ofReal ε := by rw [Real.volume_Ioo, sub_zero]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle

lemma volume_of_polar_box {ε a b : ℝ} (_hε : 0 < ε) (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    {S : Set ℂ} (hS_meas : MeasurableSet S)
    (hmatch : ∀ p ∈ Complex.polarCoord.target,
      Complex.polarCoord.symm p ∈ S ↔ p ∈ Set.Ioo (0 : ℝ) ε ×ˢ Set.Ioo a b) :
    volume S = I_rad ε * ENNReal.ofReal (b - a) := by
  have hvol : volume S = ∫⁻ z : ℂ, S.indicator 1 z := by
    rw [lintegral_indicator_one hS_meas]
  rw [hvol, ← Complex.lintegral_comp_polarCoord_symm]
  have hbox_sub : Set.Ioo (0 : ℝ) ε ×ˢ Set.Ioo a b ⊆ Complex.polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, lt_of_le_of_lt ha hp.2.1, lt_of_lt_of_le hp.2.2 hb⟩
  have hcongr : ∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p) =
      ∫⁻ p in Set.Ioo (0 : ℝ) ε ×ˢ Set.Ioo a b, ENNReal.ofReal p.1 := by
    rw [← lintegral_indicator Complex.polarCoord.open_target.measurableSet,
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1
    ext p
    by_cases hp : p ∈ Complex.polarCoord.target
    · rw [Set.indicator_of_mem hp]
      by_cases hbox : p ∈ Set.Ioo (0 : ℝ) ε ×ˢ Set.Ioo a b
      · rw [Set.indicator_of_mem hbox, Set.indicator_of_mem ((hmatch p hp).mpr hbox)]
        simp
      · rw [Set.indicator_of_notMem hbox,
          Set.indicator_of_notMem (fun h => hbox ((hmatch p hp).mp h))]
        simp
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp (hbox_sub h))]
  change ∫⁻ p in Complex.polarCoord.target,
    ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p) =
      I_rad ε * ENNReal.ofReal (b - a)
  rw [hcongr]
  have hprod : ∫⁻ p in Set.Ioo (0 : ℝ) ε ×ˢ Set.Ioo a b, ENNReal.ofReal p.1 =
      (∫⁻ r in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal r) * volume (Set.Ioo a b) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod _ (by fun_prop)]
    simp_rw [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (by fun_prop)]
  rw [hprod, Real.volume_Ioo]
  rfl

lemma volume_ball_polar {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.ball (0 : ℂ) ε) = I_rad ε * ENNReal.ofReal (2 * Real.pi) := by
  have h := volume_of_polar_box (ε := ε) (a := -Real.pi) (b := Real.pi)
    hε le_rfl le_rfl Metric.isOpen_ball.measurableSet (fun p hp => by
      have hr : 0 < p.1 := hp.1
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr]
      simp only [Set.mem_prod, Set.mem_Ioo]
      exact ⟨fun hlt => ⟨⟨hr, hlt⟩, hp.2⟩, fun h => h.1.2⟩)
  simpa [sub_neg_eq_add, two_mul] using h

lemma volume_ball_shift_polar (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.ball x ε) = I_rad ε * ENNReal.ofReal (2 * Real.pi) := by
  have hpre : Metric.ball x ε = (· - x) ⁻¹' Metric.ball (0 : ℂ) ε := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  rw [hpre, (measurePreserving_sub_right volume x).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact volume_ball_polar hε

lemma volume_std_halfdisk {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < z.im}) = I_rad ε * ENNReal.ofReal Real.pi := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < z.im}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have h := volume_of_polar_box (ε := ε) (a := 0) (b := Real.pi)
    hε (by linarith [Real.pi_pos]) le_rfl hopen.measurableSet (fun p hp => by
      have hr : 0 < p.1 := hp.1
      have hφ1 : -Real.pi < p.2 := hp.2.1
      have hφ2 : p.2 < Real.pi := hp.2.2
      have him : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := by
        simp only [Complex.polarCoord_symm_apply, Complex.mul_im, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
        Complex.norm_polarCoord_symm, abs_of_pos hr, Set.mem_ofPred_eq, him,
        Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨hlt, hsin⟩
        have hsin' : 0 < Real.sin p.2 := (mul_pos_iff_of_pos_left hr).mp hsin
        have hφ_pos : 0 < p.2 := by
          by_contra hle; push Not at hle
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -p.2) (by linarith) (by linarith)
          rw [Real.sin_neg] at hnn; linarith
        exact ⟨⟨hr, hlt⟩, hφ_pos, hφ2⟩
      · rintro ⟨⟨_, hlt⟩, hφ_pos, _⟩
        exact ⟨hlt, mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ2)⟩)
  simpa [sub_zero] using h

lemma volume_std_wedge {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    volume (Metric.ball (0 : ℂ) ε ∩
      {z : ℂ | 0 < z.im ∧ 0 < det2 z (Complex.exp ((θ : ℂ) * Complex.I))}) =
      I_rad ε * ENNReal.ofReal θ := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) ε ∩
      {z : ℂ | 0 < z.im ∧ 0 < det2 z (Complex.exp ((θ : ℂ) * Complex.I))}) := by
    apply Metric.isOpen_ball.inter
    refine (isOpen_lt continuous_const Complex.continuous_im).inter ?_
    have hcont : Continuous (fun z : ℂ => det2 z (Complex.exp ((θ : ℂ) * Complex.I))) := by
      simp only [det2]; fun_prop
    exact isOpen_lt continuous_const hcont
  have h := volume_of_polar_box (ε := ε) (a := 0) (b := θ)
    hε (by linarith [Real.pi_pos]) hθpi.le hopen.measurableSet (fun p hp => by
      have hr : 0 < p.1 := hp.1
      have hφ1 : -Real.pi < p.2 := hp.2.1
      have hφ2 : p.2 < Real.pi := hp.2.2
      have him : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := by
        simp only [Complex.polarCoord_symm_apply, Complex.mul_im, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hdet : det2 (Complex.polarCoord.symm p) (Complex.exp ((θ : ℂ) * Complex.I)) =
          p.1 * Real.sin (θ - p.2) := by
        simp only [Complex.polarCoord_symm_apply, Complex.exp_mul_I, det2, Complex.mul_re,
          Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.sin_sub]
        ring
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
        Complex.norm_polarCoord_symm, abs_of_pos hr, Set.mem_ofPred_eq, him, hdet,
        Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨hlt, hsin1, hsin2⟩
        have hs1 : 0 < Real.sin p.2 := (mul_pos_iff_of_pos_left hr).mp hsin1
        have hs2 : 0 < Real.sin (θ - p.2) := (mul_pos_iff_of_pos_left hr).mp hsin2
        have hφ_pos : 0 < p.2 := by
          by_contra hle; push Not at hle
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -p.2) (by linarith) (by linarith)
          rw [Real.sin_neg] at hnn; linarith
        have hφ_lt : p.2 < θ := by
          by_contra hge; push Not at hge
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := p.2 - θ)
            (by linarith) (by linarith)
          have hneg : Real.sin (p.2 - θ) = -Real.sin (θ - p.2) := by
            rw [← Real.sin_neg]; ring_nf
          linarith
        exact ⟨⟨hr, hlt⟩, hφ_pos, hφ_lt⟩
      · rintro ⟨⟨_, hlt⟩, hφ_pos, hφ_lt⟩
        exact ⟨hlt,
          mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hφ_pos (lt_trans hφ_lt hθpi)),
          mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩)
  simpa [sub_zero] using h

noncomputable def rotMul (w : ℂ) (hw : ‖w‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := fun z => w * z
  invFun := fun z => w⁻¹ * z
  left_inv := fun z => by
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    field_simp [hw0]
  right_inv := fun z => by
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    field_simp [hw0]
  map_add' := fun x y => mul_add w x y
  map_smul' := fun r x => by simp [Complex.real_smul]; ring
  norm_map' := fun z => by
    change ‖w * z‖ = ‖z‖
    rw [norm_mul, hw, one_mul]

lemma volume_halfdisk {ε : ℝ} (hε : 0 < ε) {u : ℂ} (hu : u ≠ 0) :
    volume (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < det2 u z}) =
      I_rad ε * ENNReal.ofReal Real.pi := by
  set w : ℂ := u / (‖u‖ : ℂ)
  have hw : ‖w‖ = 1 := by
    simp [w, Complex.norm_real, norm_ne_zero_iff.mpr hu]
  set R := rotMul w hw
  have hpre : R ⁻¹' (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < det2 u z}) =
      Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < z.im} := by
    ext z
    have hnorm : ‖R z‖ = ‖z‖ := R.norm_map z
    have hu_eq : u = (‖u‖ : ℂ) * w := by
      simp only [w]
      have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
      field_simp [hnu]
    have hdet_eq : det2 u (R z) = ‖u‖ * z.im := by
      change det2 u (w * z) = ‖u‖ * z.im
      conv_lhs => rw [hu_eq]
      rw [← Complex.real_smul, det2_smul_left]
      have h1 : det2 w (w * z) = det2 (w * 1) (w * z) := by rw [mul_one]
      rw [h1, det2_mul_left_unit w 1 z hw]
      simp [det2]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, hnorm,
      Set.mem_ofPred_eq, hdet_eq, mul_pos_iff_of_pos_left (norm_pos_iff.mpr hu)]
  have hopen : IsOpen (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < det2 u z}) := by
    apply Metric.isOpen_ball.inter
    have hcont : Continuous (fun z : ℂ => det2 u z) := by simp only [det2]; fun_prop
    exact isOpen_lt continuous_const hcont
  rw [← R.measurePreserving.measure_preimage hopen.measurableSet.nullMeasurableSet, hpre]
  exact volume_std_halfdisk hε

lemma volume_wedge {ε : ℝ} (hε : 0 < ε) {u v : ℂ} (huv : 0 < det2 u v) :
    volume (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < det2 u z ∧ 0 < det2 z v}) =
      I_rad ε * ENNReal.ofReal ((v / u).arg) := by
  have hu : u ≠ 0 := (ne_zero_of_det2_pos huv).1
  have hv : v ≠ 0 := (ne_zero_of_det2_pos huv).2
  set w : ℂ := u / (‖u‖ : ℂ)
  have hw : ‖w‖ = 1 := by
    simp [w, Complex.norm_real, norm_ne_zero_iff.mpr hu]
  set R := rotMul w hw
  set θ : ℝ := (v / u).arg
  have hθ := arg_div_bounds_of_det2_pos huv
  have hpre : R ⁻¹' (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < det2 u z ∧ 0 < det2 z v}) =
      Metric.ball (0 : ℂ) ε ∩
        {z : ℂ | 0 < z.im ∧ 0 < det2 z (Complex.exp ((θ : ℂ) * Complex.I))} := by
    ext z
    have hnorm : ‖R z‖ = ‖z‖ := R.norm_map z
    have hu_eq : u = (‖u‖ : ℂ) * w := by
      simp only [w]
      have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
      field_simp [hnu]
    have hdet1 : det2 u (R z) = ‖u‖ * z.im := by
      change det2 u (w * z) = ‖u‖ * z.im
      conv_lhs => rw [hu_eq]
      rw [← Complex.real_smul, det2_smul_left]
      have h1 : det2 w (w * z) = det2 (w * 1) (w * z) := by rw [mul_one]
      rw [h1, det2_mul_left_unit w 1 z hw]
      simp [det2]
    have hv_eq : v = w * ((‖v‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      have hvu := complex_eq_norm_mul_exp_arg (v / u)
      have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
      have hnorm_div : (‖v / u‖ : ℂ) = (‖v‖ : ℂ) / (‖u‖ : ℂ) := by
        rw [norm_div, Complex.ofReal_div]
      calc
        v = u * (v / u) := by field_simp [hu]
        _ = u * ((‖v / u‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
              congrArg (u * ·) hvu
        _ = u * (((‖v‖ : ℂ) / (‖u‖ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              rw [hnorm_div]
        _ = ((‖u‖ : ℂ) * w) * (((‖v‖ : ℂ) / (‖u‖ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) :=
              congrArg (· * (((‖v‖ : ℂ) / (‖u‖ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) hu_eq
        _ = w * ((‖v‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              field_simp [hnu]
    have hdet2 : det2 (R z) v = ‖v‖ * det2 z (Complex.exp ((θ : ℂ) * Complex.I)) := by
      change det2 (w * z) v = _
      conv_lhs => rw [hv_eq]
      rw [det2_mul_left_unit w z _ hw, ← Complex.real_smul, det2_smul_right]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, hnorm,
      Set.mem_ofPred_eq, hdet1, hdet2, mul_pos_iff_of_pos_left (norm_pos_iff.mpr hu),
      mul_pos_iff_of_pos_left (norm_pos_iff.mpr hv)]
  have hopen : IsOpen (Metric.ball (0 : ℂ) ε ∩ {z : ℂ | 0 < det2 u z ∧ 0 < det2 z v}) := by
    apply Metric.isOpen_ball.inter
    have h1 : Continuous (fun z : ℂ => det2 u z) := by simp only [det2]; fun_prop
    have h2 : Continuous (fun z : ℂ => det2 z v) := by simp only [det2]; fun_prop
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  rw [← R.measurePreserving.measure_preimage hopen.measurableSet.nullMeasurableSet, hpre]
  exact volume_std_wedge hε hθ.1 hθ.2

lemma isometryEquiv_measurePreserving (f : ℂ ≃ᵢ ℂ) :
    MeasurePreserving f volume volume := by
  have h1 : MeasurePreserving f.toRealLinearIsometryEquiv volume volume :=
    f.toRealLinearIsometryEquiv.measurePreserving
  have h2 : MeasurePreserving (· + f 0) volume volume :=
    measurePreserving_add_right volume (f 0)
  have heq : (f : ℂ → ℂ) = (· + f 0) ∘ (f.toRealLinearIsometryEquiv : ℂ → ℂ) := by
    funext x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [heq]
  exact h2.comp h1

lemma isometryEquiv_volume_image (f : ℂ ≃ᵢ ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    volume (f '' s) = volume s := by
  have himg : f '' s = f.symm ⁻¹' s := f.toEquiv.image_eq_preimage_symm s
  rw [himg]
  exact (isometryEquiv_measurePreserving f.symm).measure_preimage hs.nullMeasurableSet

lemma volume_det2_line_zero {u p : ℂ} (hu : u ≠ 0) :
    volume {y : ℂ | det2 u (y - p) = 0} = 0 := by
  let lm : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z => det2 u z
      map_add' := fun x y => det2_add_right u x y
      map_smul' := fun r x => by simpa using det2_smul_right r u x }
  have hker_ne_top : LinearMap.ker lm ≠ ⊤ := by
    intro htop
    have hmem : Complex.I * u ∈ LinearMap.ker lm := by rw [htop]; trivial
    have h0 : det2 u (Complex.I * u) = 0 := hmem
    have hpos : det2 u (Complex.I * u) = Complex.normSq u := by
      simp [det2, Complex.normSq_apply]
    linarith [Complex.normSq_pos.mpr hu]
  have hker0 : volume (LinearMap.ker lm : Set ℂ) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker lm) hker_ne_top
  have hpre : {y : ℂ | det2 u (y - p) = 0} = (· - p) ⁻¹' (LinearMap.ker lm : Set ℂ) := rfl
  rw [hpre, (measurePreserving_sub_right volume p).measure_preimage
    (NullMeasurableSet.of_null hker0)]
  exact hker0

lemma ConvexPolyData.volume_frontier_zero {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) :
    volume (frontier P) = 0 := by
  have hsub : frontier P ⊆ ⋃ i : Fin n, {y : ℂ | D.L i y = 0} := by
    intro y hy
    have hyP : y ∈ P := D.closed_P.closure_eq ▸ hy.1
    have hynot : y ∉ interior P := hy.2
    have hge : ∀ i : Fin n, 0 ≤ D.L i y := (Set.ext_iff.mp D.P_eq_halfspaces y).mp hyP
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hno
    apply hynot
    have hint : ∀ i : Fin n, 0 < D.L i y :=
      fun i => lt_of_le_of_ne (hge i) (Ne.symm (hno i))
    exact (Set.ext_iff.mp D.interior_eq_strict_halfspaces y).mpr hint
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  exact volume_det2_line_zero (D.edge_ne_zero i)

lemma ConvexPolyData.volume_interior_pos {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) :
    0 < volume (interior P) :=
  isOpen_interior.measure_pos volume ⟨D.c₀, D.hc₀_int⟩

lemma ConvexPolyData.volume_interior_ne_top {n : ℕ} {P : Set ℂ} (D : ConvexPolyData n P) :
    volume (interior P) ≠ ⊤ :=
  ne_top_of_le_ne_top D.compact_P.measure_lt_top.ne (measure_mono interior_subset)

lemma volume_closedBall_complex (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : ℂ) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  have h := InnerProductSpace.volume_closedBall_of_dim_even (E := ℂ) (k := 1)
    (by simp [Complex.finrank_real_complex]) (0 : ℂ) r
  rw [h, Complex.finrank_real_complex]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]

lemma volume_annulus_le (R : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    volume (Metric.closedBall (0 : ℂ) ((R : ℝ) + 2 * D) \ Metric.closedBall (0 : ℂ) (R : ℝ)) ≤
      ENNReal.ofReal (4 * Real.pi * (D + D ^ 2) * ((R : ℝ) + 1)) := by
  have hsub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ Metric.closedBall (0 : ℂ) ((R : ℝ) + 2 * D) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hfin : volume (Metric.closedBall (0 : ℂ) (R : ℝ)) ≠ ⊤ := by
    rw [volume_closedBall_complex (R : ℝ) (Nat.cast_nonneg R)]
    exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet hfin,
    volume_closedBall_complex ((R : ℝ) + 2 * D) (by positivity),
    volume_closedBall_complex (R : ℝ) (Nat.cast_nonneg R),
    ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hlin : ((R : ℝ) + 2 * D) ^ 2 - (R : ℝ) ^ 2 ≤ 4 * (D + D ^ 2) * ((R : ℝ) + 1) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hlin Real.pi_pos.le
  linarith

/-! ### Section 4: Tiling Finiteness & Packing Bounds in `ℂ` -/

def IsTilingC (P Q : Set ℂ) (b : ℕ → Bool) (f : ℕ → ℂ ≃ᵢ ℂ) : Prop :=
  (⋃ i, f i '' cond (b i) P Q) = Set.univ ∧
  (∀ i j, i ≠ j →
    Disjoint (interior (f i '' cond (b i) P Q)) (interior (f j '' cond (b j) P Q))) ∧
  {i | b i = true}.Infinite ∧ {i | b i = false}.Infinite

def tileC (P Q : Set ℂ) (b : ℕ → Bool) (f : ℕ → ℂ ≃ᵢ ℂ) (i : ℕ) : Set ℂ :=
  f i '' cond (b i) P Q

lemma interior_tileC (P Q : Set ℂ) (b : ℕ → Bool) (f : ℕ → ℂ ≃ᵢ ℂ) (i : ℕ) :
    interior (tileC P Q b f i) = f i '' interior (cond (b i) P Q) :=
  ((f i).toHomeomorph.image_interior _).symm

lemma frontier_tileC (P Q : Set ℂ) (b : ℕ → Bool) (f : ℕ → ℂ ≃ᵢ ℂ) (i : ℕ) :
    frontier (tileC P Q b f i) = f i '' frontier (cond (b i) P Q) :=
  ((f i).toHomeomorph.image_frontier _).symm

lemma volume_interior_tileC (P Q : Set ℂ) (b : ℕ → Bool) (f : ℕ → ℂ ≃ᵢ ℂ) (i : ℕ) :
    volume (interior (tileC P Q b f i)) = volume (interior (cond (b i) P Q)) := by
  rw [interior_tileC]
  exact isometryEquiv_volume_image (f i) isOpen_interior.measurableSet

lemma packing_bound {P Q : Set ℂ} {b : ℕ → Bool} {f : ℕ → ℂ ≃ᵢ ℂ}
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (tileC P Q b f i)) (interior (tileC P Q b f j)))
    {E : Set ℂ} (hE_fin : volume E ≠ ⊤)
    {S : Set ℕ} {v : ℝ≥0∞} (hv0 : v ≠ 0) (hvtop : v ≠ ⊤)
    (hsub : ∀ i ∈ S, interior (tileC P Q b f i) ⊆ E)
    (hvol : ∀ i ∈ S, v ≤ volume (interior (tileC P Q b f i))) :
    S.Finite ∧ (S.ncard : ℝ) * v.toReal ≤ (volume E).toReal := by
  have hfinset_bound : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ S → (F.card : ℝ≥0∞) * v ≤ volume E := by
    intro F hF
    calc
      (F.card : ℝ≥0∞) * v = ∑ _i ∈ F, v := by simp
      _ ≤ ∑ i ∈ F, volume (interior (tileC P Q b f i)) :=
          Finset.sum_le_sum fun i hi => hvol i (hF hi)
      _ = volume (⋃ i ∈ F, interior (tileC P Q b f i)) :=
          (measure_biUnion_finset (fun i _ j _ hij => hdisj i j hij)
            (fun _ _ => isOpen_interior.measurableSet)).symm
      _ ≤ volume E := measure_mono (Set.iUnion₂_subset fun i hi => hsub i (hF hi))
  have hv_pos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvtop
  have hfin : S.Finite := by
    by_contra hinf
    have hinf' : S.Infinite := hinf
    set N : ℕ := ⌊(volume E).toReal / v.toReal⌋₊ + 1
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq N
    have hle := hfinset_bound F hFS
    rw [hFcard] at hle
    have hreal : ((N : ℝ) * v.toReal) ≤ (volume E).toReal := by
      have := ENNReal.toReal_mono hE_fin hle
      simpa [ENNReal.toReal_mul] using this
    have hdiv : (N : ℝ) ≤ (volume E).toReal / v.toReal := (le_div_iff₀ hv_pos).mpr hreal
    have hlt : (volume E).toReal / v.toReal < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one ((volume E).toReal / v.toReal)
    linarith
  refine ⟨hfin, ?_⟩
  have hle := hfinset_bound hfin.toFinset (by simp)
  have hreal : ((hfin.toFinset.card : ℝ) * v.toReal) ≤ (volume E).toReal := by
    have := ENNReal.toReal_mono hE_fin hle
    simpa [ENNReal.toReal_mul] using this
  rwa [Set.ncard_eq_toFinset_card S hfin]

/-! ### Section 5: Local Angular Sum Around Any Vertex -/

section TilingGeometry

variable {n m : ℕ} {P Q : Set ℂ} {b : ℕ → Bool} {f : ℕ → ℂ ≃ᵢ ℂ}

lemma closed_tileC (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q) (i : ℕ) :
    IsClosed (tileC P Q b f i) := by
  have hcl : IsClosed (cond (b i) P Q) := by
    cases b i <;> [exact DQ.closed_P; exact DP.closed_P]
  exact ((f i).toHomeomorph.isClosed_image).mpr hcl

lemma closure_interior_tileC (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q) (i : ℕ) :
    closure (interior (tileC P Q b f i)) = tileC P Q b f i := by
  rw [interior_tileC]
  change closure ((f i).toHomeomorph '' interior (cond (b i) P Q)) = _
  rw [← (f i).toHomeomorph.image_closure]
  change (f i) '' closure (interior (cond (b i) P Q)) = tileC P Q b f i
  unfold tileC
  congr 1
  cases b i
  · exact DQ.closure_interior_eq
  · exact DP.closure_interior_eq

lemma volume_frontier_tileC_zero (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q) (i : ℕ) :
    volume (frontier (tileC P Q b f i)) = 0 := by
  rw [frontier_tileC, isometryEquiv_volume_image (f i) isClosed_frontier.measurableSet]
  cases b i
  · exact DQ.volume_frontier_zero
  · exact DP.volume_frontier_zero

lemma tileC_subset_closedBall_of_inter (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    {r : ℝ} {i : ℕ} (hinter : (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) r).Nonempty) :
    tileC P Q b f i ⊆ Metric.closedBall (0 : ℂ) (r + (max (Metric.diam P) (Metric.diam Q) + 1)) := by
  obtain ⟨y, hy_tile, hy_ball⟩ := hinter
  obtain ⟨p, hpT, rfl⟩ := hy_tile
  rintro _ ⟨q, hqT, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy_ball ⊢
  have hdist : dist (f i q) (f i p) ≤ max (Metric.diam P) (Metric.diam Q) := by
    rw [(f i).dist_eq]
    cases hb : b i
    · simp only [hb, Bool.cond_false] at hpT hqT
      exact (Metric.dist_le_diam_of_mem DQ.bounded_P hqT hpT).trans (le_max_right _ _)
    · simp only [hb, Bool.cond_true] at hpT hqT
      exact (Metric.dist_le_diam_of_mem DP.bounded_P hqT hpT).trans (le_max_left _ _)
  have htri : dist (f i q) 0 ≤ dist (f i q) (f i p) + dist (f i p) 0 := dist_triangle _ _ _
  simp only [dist_zero_right] at htri
  linarith

lemma finite_tiles_hit_closedBall (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    (hT : IsTilingC P Q b f) {r : ℝ} (hr : 0 ≤ r) :
    {i : ℕ | (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) r).Nonempty}.Finite := by
  set D_diam : ℝ := max (Metric.diam P) (Metric.diam Q) + 1
  have hD_pos : 0 ≤ D_diam := by
    have : 0 ≤ max (Metric.diam P) (Metric.diam Q) := le_trans Metric.diam_nonneg (le_max_left _ _)
    linarith
  set v : ℝ≥0∞ := min (volume (interior P)) (volume (interior Q))
  have hv0 : v ≠ 0 := by
    intro h
    rcases min_cases (volume (interior P)) (volume (interior Q)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact DP.volume_interior_pos.ne' (heq ▸ h)
    · exact DQ.volume_interior_pos.ne' (heq ▸ h)
  have hvtop : v ≠ ⊤ := ne_top_of_le_ne_top DP.volume_interior_ne_top (min_le_left _ _)
  have hEfin : volume (Metric.closedBall (0 : ℂ) (r + D_diam)) ≠ ⊤ := by
    rw [volume_closedBall_complex (r + D_diam) (by linarith)]
    exact ENNReal.ofReal_ne_top
  refine (packing_bound (P := P) (Q := Q) (b := b) (f := f) hT.2.1 hEfin hv0 hvtop
    (fun i hi => interior_subset.trans (tileC_subset_closedBall_of_inter DP DQ hi))
    (fun i _ => ?_)).1
  rw [volume_interior_tileC]
  cases b i
  · exact min_le_right _ _
  · exact min_le_left _ _

lemma finite_tiles_hit_unit_ball (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    (hT : IsTilingC P Q b f) (x : ℂ) :
    {i : ℕ | (tileC P Q b f i ∩ Metric.closedBall x 1).Nonempty}.Finite := by
  refine (finite_tiles_hit_closedBall DP DQ hT (r := ‖x‖ + 1) (by positivity)).subset ?_
  rintro i ⟨y, hyt, hyb⟩
  refine ⟨y, hyt, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_closedBall] at hyb
  have htri : dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
  rw [dist_zero_right, dist_zero_right] at htri
  linarith

lemma finite_tiles_containing (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    (hT : IsTilingC P Q b f) (x : ℂ) :
    {i : ℕ | x ∈ tileC P Q b f i}.Finite := by
  refine (finite_tiles_hit_unit_ball DP DQ hT x).subset ?_
  intro i hi
  exact ⟨x, hi, Metric.mem_closedBall_self zero_le_one⟩

def IsVertexOf (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    (b : ℕ → Bool) (f : ℕ → ℂ ≃ᵢ ℂ) (i : ℕ) (x : ℂ) : Prop :=
  (b i = true ∧ ∃ l : Fin n, f i (DP.w l) = x) ∨
  (b i = false ∧ ∃ j : Fin m, f i (DQ.w j) = x)

lemma mem_tile_of_isVertexOf (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    {i : ℕ} {x : ℂ} (hv : IsVertexOf DP DQ b f i x) :
    x ∈ tileC P Q b f i := by
  rcases hv with ⟨hb, l, rfl⟩ | ⟨hb, j, rfl⟩
  · exact ⟨DP.w l, by simpa [hb] using DP.w_mem_P l, rfl⟩
  · exact ⟨DQ.w j, by simpa [hb] using DQ.w_mem_P j, rfl⟩

lemma vertex_not_mem_interior_tile (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    (hT : IsTilingC P Q b f) {x : ℂ} (hvert : ∃ i₀, IsVertexOf DP DQ b f i₀ x) (i : ℕ) :
    x ∉ interior (tileC P Q b f i) := by
  intro hx_int
  obtain ⟨i₀, hi₀⟩ := hvert
  have hx_cl : x ∈ closure (interior (tileC P Q b f i₀)) := by
    rw [closure_interior_tileC DP DQ i₀]
    exact mem_tile_of_isVertexOf DP DQ hi₀
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hx_cl (interior (tileC P Q b f i)) isOpen_interior hx_int
  have hieq : i = i₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (hT.2.1 i i₀ hne) hy1 hy2
  subst hieq
  rw [interior_tileC] at hx_int
  obtain ⟨p, hp_int, hfp⟩ := hx_int
  rcases hi₀ with ⟨hb, l, hfl⟩ | ⟨hb, j, hfj⟩
  · have hpl : p = DP.w l := (f i).injective (hfp.trans hfl.symm)
    rw [hpl, hb] at hp_int
    exact DP.w_not_mem_interior l hp_int
  · have hpj : p = DQ.w j := (f i).injective (hfp.trans hfj.symm)
    rw [hpj, hb] at hp_int
    exact DQ.w_not_mem_interior j hp_int

noncomputable def localAngle (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    (b : ℕ → Bool) (f : ℕ → ℂ ≃ᵢ ℂ) (i : ℕ) (x : ℂ) : ℝ := by
  classical
  exact
    if hP : b i = true ∧ ∃ l : Fin n, f i (DP.w l) = x then DP.angle hP.2.choose
    else if hQ : b i = false ∧ ∃ j : Fin m, f i (DQ.w j) = x then DQ.angle hQ.2.choose
    else Real.pi

lemma localAngle_of_P_vertex (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    {i : ℕ} {x : ℂ} {l : Fin n} (hb : b i = true) (hl : f i (DP.w l) = x) :
    localAngle DP DQ b f i x = DP.angle l := by
  classical
  unfold localAngle
  have hP : b i = true ∧ ∃ l' : Fin n, f i (DP.w l') = x := ⟨hb, l, hl⟩
  rw [dif_pos hP]
  congr 1
  exact DP.hw_inj ((f i).injective (hP.2.choose_spec.trans hl.symm))

lemma localAngle_of_Q_vertex (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    {i : ℕ} {x : ℂ} {j : Fin m} (hb : b i = false) (hj : f i (DQ.w j) = x) :
    localAngle DP DQ b f i x = DQ.angle j := by
  classical
  unfold localAngle
  have hnotP : ¬ (b i = true ∧ ∃ l : Fin n, f i (DP.w l) = x) := fun h => by rw [hb] at h; cases h.1
  have hQ : b i = false ∧ ∃ j' : Fin m, f i (DQ.w j') = x := ⟨hb, j, hj⟩
  rw [dif_neg hnotP, dif_pos hQ]
  congr 1
  exact DQ.hw_inj ((f i).injective (hQ.2.choose_spec.trans hj.symm))

lemma localAngle_of_not_vertex (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    {i : ℕ} {x : ℂ} (hnv : ¬ IsVertexOf DP DQ b f i x) :
    localAngle DP DQ b f i x = Real.pi := by
  classical
  unfold localAngle
  have hnotP : ¬ (b i = true ∧ ∃ l : Fin n, f i (DP.w l) = x) := fun h => hnv (Or.inl h)
  have hnotQ : ¬ (b i = false ∧ ∃ j : Fin m, f i (DQ.w j) = x) := fun h => hnv (Or.inr h)
  rw [dif_neg hnotP, dif_neg hnotQ]

lemma localAngle_nonneg (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q) (i : ℕ) (x : ℂ) :
    0 ≤ localAngle DP DQ b f i x := by
  classical
  unfold localAngle
  split_ifs with hP hQ
  · exact (DP.angle_bounds _).1.le
  · exact (DQ.angle_bounds _).1.le
  · exact Real.pi_pos.le

lemma local_tile_volume_single (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    {i : ℕ} {x : ℂ} (hx_mem : x ∈ tileC P Q b f i) (hx_not_int : x ∉ interior (tileC P Q b f i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      volume (Metric.ball x δ ∩ interior (tileC P Q b f i)) =
        I_rad δ * ENNReal.ofReal (localAngle DP DQ b f i x) := by
  set p : ℂ := (f i).symm x
  have hfp : f i p = x := (f i).apply_symm_apply x
  have hp_mem : p ∈ cond (b i) P Q := by
    obtain ⟨q, hq, hfq⟩ := hx_mem
    rwa [show p = q from (f i).injective (hfp.trans hfq.symm)]
  have hp_not_int : p ∉ interior (cond (b i) P Q) := by
    intro hpi
    apply hx_not_int
    rw [interior_tileC]
    exact ⟨p, hpi, hfp⟩
  have hvol_reduce : ∀ δ : ℝ,
      volume (Metric.ball x δ ∩ interior (tileC P Q b f i)) =
        volume (Metric.ball (0 : ℂ) δ ∩ {z : ℂ | p + z ∈ interior (cond (b i) P Q)}) := by
    intro δ
    have h1 : Metric.ball x δ ∩ interior (tileC P Q b f i) =
        f i '' (Metric.ball p δ ∩ interior (cond (b i) P Q)) := by
      ext y
      simp only [Set.mem_inter_iff, Metric.mem_ball, interior_tileC, Set.mem_image]
      constructor
      · rintro ⟨hyd, q, hq, rfl⟩
        refine ⟨q, ⟨?_, hq⟩, rfl⟩
        rwa [← hfp, (f i).dist_eq] at hyd
      · rintro ⟨q, ⟨hqd, hq⟩, rfl⟩
        exact ⟨by rwa [← hfp, (f i).dist_eq], q, hq, rfl⟩
    rw [h1, isometryEquiv_volume_image (f i) (Metric.isOpen_ball.inter isOpen_interior).measurableSet]
    have h2 : Metric.ball p δ ∩ interior (cond (b i) P Q) =
        (· - p) ⁻¹' (Metric.ball (0 : ℂ) δ ∩ {z : ℂ | p + z ∈ interior (cond (b i) P Q)}) := by
      ext y
      simp [Metric.mem_ball, dist_eq_norm, add_sub_cancel]
    have hopen2 : IsOpen (Metric.ball (0 : ℂ) δ ∩ {z : ℂ | p + z ∈ interior (cond (b i) P Q)}) :=
      Metric.isOpen_ball.inter (isOpen_interior.preimage (continuous_const.add continuous_id))
    rw [h2, (measurePreserving_sub_right volume p).measure_preimage
      hopen2.measurableSet.nullMeasurableSet]
  cases hb : b i
  · -- Q-tile
    simp only [hb, Bool.cond_false] at hp_mem hp_not_int hvol_reduce
    by_cases hv : p ∈ Set.range DQ.w
    · obtain ⟨j, hj⟩ := hv
      obtain ⟨ε, hε, hloc⟩ := DQ.local_interior_vertex j
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [hvol_reduce δ, localAngle_of_Q_vertex DP DQ hb (hj.symm ▸ hfp)]
      have hset : Metric.ball (0 : ℂ) δ ∩ {z : ℂ | p + z ∈ interior Q} =
          Metric.ball (0 : ℂ) δ ∩
            {z : ℂ | 0 < det2 (DQ.w (finNext DQ.hn0 j) - DQ.w j) z ∧
              0 < det2 z (DQ.w (finPrev DQ.hn0 j) - DQ.w j)} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hz, hzint⟩
          exact ⟨hz, (hloc z (Metric.ball_subset_ball hδε hz)).mp (hj ▸ hzint)⟩
        · rintro ⟨hz, hzw⟩
          exact ⟨hz, hj ▸ (hloc z (Metric.ball_subset_ball hδε hz)).mpr hzw⟩
      rw [hset]
      have huv : 0 < det2 (DQ.w (finNext DQ.hn0 j) - DQ.w j) (DQ.w (finPrev DQ.hn0 j) - DQ.w j) :=
        DQ.hL_vert_pos j (finPrev DQ.hn0 j) (finPrev_ne DQ.hn j) (finPrev_ne_finNext DQ.hn j)
      exact volume_wedge hδ huv
    · obtain ⟨e, ε, hε, _, hloc⟩ := DQ.local_interior_edge hp_mem hp_not_int hv
      have hnv : ¬ IsVertexOf DP DQ b f i x := by
        rintro (⟨hbt, _⟩ | ⟨_, j, hj⟩)
        · rw [hb] at hbt; cases hbt
        · exact hv ⟨j, (f i).injective (hj.trans hfp.symm)⟩
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [hvol_reduce δ, localAngle_of_not_vertex DP DQ hnv]
      have hset : Metric.ball (0 : ℂ) δ ∩ {z : ℂ | p + z ∈ interior Q} =
          Metric.ball (0 : ℂ) δ ∩ {z : ℂ | 0 < det2 (DQ.w (finNext DQ.hn0 e) - DQ.w e) z} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hz, hzint⟩
          exact ⟨hz, (hloc z (Metric.ball_subset_ball hδε hz)).mp hzint⟩
        · rintro ⟨hz, hzh⟩
          exact ⟨hz, (hloc z (Metric.ball_subset_ball hδε hz)).mpr hzh⟩
      rw [hset]
      exact volume_halfdisk hδ (DQ.edge_ne_zero e)
  · -- P-tile
    simp only [hb, Bool.cond_true] at hp_mem hp_not_int hvol_reduce
    by_cases hv : p ∈ Set.range DP.w
    · obtain ⟨l, hl⟩ := hv
      obtain ⟨ε, hε, hloc⟩ := DP.local_interior_vertex l
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [hvol_reduce δ, localAngle_of_P_vertex DP DQ hb (hl.symm ▸ hfp)]
      have hset : Metric.ball (0 : ℂ) δ ∩ {z : ℂ | p + z ∈ interior P} =
          Metric.ball (0 : ℂ) δ ∩
            {z : ℂ | 0 < det2 (DP.w (finNext DP.hn0 l) - DP.w l) z ∧
              0 < det2 z (DP.w (finPrev DP.hn0 l) - DP.w l)} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hz, hzint⟩
          exact ⟨hz, (hloc z (Metric.ball_subset_ball hδε hz)).mp (hl ▸ hzint)⟩
        · rintro ⟨hz, hzw⟩
          exact ⟨hz, hl ▸ (hloc z (Metric.ball_subset_ball hδε hz)).mpr hzw⟩
      rw [hset]
      have huv : 0 < det2 (DP.w (finNext DP.hn0 l) - DP.w l) (DP.w (finPrev DP.hn0 l) - DP.w l) :=
        DP.hL_vert_pos l (finPrev DP.hn0 l) (finPrev_ne DP.hn l) (finPrev_ne_finNext DP.hn l)
      exact volume_wedge hδ huv
    · obtain ⟨e, ε, hε, _, hloc⟩ := DP.local_interior_edge hp_mem hp_not_int hv
      have hnv : ¬ IsVertexOf DP DQ b f i x := by
        rintro (⟨_, l, hl⟩ | ⟨hbf, _⟩)
        · exact hv ⟨l, (f i).injective (hl.trans hfp.symm)⟩
        · rw [hb] at hbf; cases hbf
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [hvol_reduce δ, localAngle_of_not_vertex DP DQ hnv]
      have hset : Metric.ball (0 : ℂ) δ ∩ {z : ℂ | p + z ∈ interior P} =
          Metric.ball (0 : ℂ) δ ∩ {z : ℂ | 0 < det2 (DP.w (finNext DP.hn0 e) - DP.w e) z} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hz, hzint⟩
          exact ⟨hz, (hloc z (Metric.ball_subset_ball hδε hz)).mp hzint⟩
        · rintro ⟨hz, hzh⟩
          exact ⟨hz, (hloc z (Metric.ball_subset_ball hδε hz)).mpr hzh⟩
      rw [hset]
      exact volume_halfdisk hδ (DP.edge_ne_zero e)

lemma local_angle_sum_eq_two_pi (DP : ConvexPolyData n P) (DQ : ConvexPolyData m Q)
    (hT : IsTilingC P Q b f) {x : ℂ} (hvert : ∃ i₀, IsVertexOf DP DQ b f i₀ x) :
    ∑ i ∈ (finite_tiles_containing DP DQ hT x).toFinset, localAngle DP DQ b f i x =
      2 * Real.pi := by
  classical
  set Sx : Finset ℕ := (finite_tiles_containing DP DQ hT x).toFinset
  set Mx : Finset ℕ := (finite_tiles_hit_unit_ball DP DQ hT x).toFinset
  -- Step 1: ball x r₀ is covered by tiles in Sx
  have hex_r_out : ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧
      (i ∈ Mx \ Sx → Disjoint (Metric.ball x r) (tileC P Q b f i)) := by
    intro i
    by_cases hi : i ∈ Mx \ Sx
    · have hnot : x ∉ tileC P Q b f i := by
        intro hx
        exact (Finset.mem_sdiff.mp hi).2 ((Set.Finite.mem_toFinset _).mpr hx)
      have hopen : IsOpen (tileC P Q b f i)ᶜ := (closed_tileC DP DQ i).isOpen_compl
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hnot
      exact ⟨r, hr, fun _ => Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ => hball hy1 hy2⟩
    · exact ⟨1, one_pos, fun h => False.elim (hi h)⟩
  choose r_out hr_out_pos hr_out_disj using hex_r_out
  -- Step 2: local volume radius for each i ∈ Sx
  have hex_r_in : ∀ i : ℕ, ∃ ε : ℝ, 0 < ε ∧
      (i ∈ Sx → ∀ δ : ℝ, 0 < δ → δ ≤ ε →
        volume (Metric.ball x δ ∩ interior (tileC P Q b f i)) =
          I_rad δ * ENNReal.ofReal (localAngle DP DQ b f i x)) := by
    intro i
    by_cases hi : i ∈ Sx
    · have hmem : x ∈ tileC P Q b f i :=
        (finite_tiles_containing DP DQ hT x).mem_toFinset.mp hi
      have hnot_int : x ∉ interior (tileC P Q b f i) :=
        vertex_not_mem_interior_tile DP DQ hT hvert i
      obtain ⟨ε, hε, hspec⟩ := local_tile_volume_single DP DQ hmem hnot_int
      exact ⟨ε, hε, fun _ => hspec⟩
    · exact ⟨1, one_pos, fun h => False.elim (hi h)⟩
  choose r_in hr_in_pos hr_in_spec using hex_r_in
  -- Take δ = min of 1, all r_out on Mx \ Sx, and all r_in on Sx
  set rads : Finset ℝ := insert 1 ((Mx \ Sx).image r_out ∪ Sx.image r_in)
  have hrads : rads.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set δ : ℝ := rads.min' hrads
  have hδ_pos : 0 < δ := by
    rcases Finset.mem_insert.mp (Finset.min'_mem rads hrads) with h1 | h2
    · change 0 < rads.min' hrads; rw [h1]; exact one_pos
    · rcases Finset.mem_union.mp h2 with h2a | h2b
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2a
        change 0 < rads.min' hrads; rw [← hi]; exact hr_out_pos i
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2b
        change 0 < rads.min' hrads; rw [← hi]; exact hr_in_pos i
  have hδ_le_one : δ ≤ 1 := Finset.min'_le rads 1 (Finset.mem_insert_self _ _)
  have hδ_le_out : ∀ i ∈ Mx \ Sx, δ ≤ r_out i := fun i hi =>
    Finset.min'_le rads (r_out i)
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
  have hδ_le_in : ∀ i ∈ Sx, δ ≤ r_in i := fun i hi =>
    Finset.min'_le rads (r_in i)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  -- Step 3: ball x δ ⊆ ⋃ i ∈ Sx, tile i
  have hball_cover : Metric.ball x δ ⊆ ⋃ i ∈ Sx, tileC P Q b f i := by
    intro y hy
    have hy_univ : y ∈ ⋃ i : ℕ, tileC P Q b f i := by
      have := hT.1
      exact Set.mem_of_eq_of_mem (id rfl) (by rw [show (⋃ i, tileC P Q b f i) = Set.univ from hT.1]; trivial)
    obtain ⟨i, hi_y⟩ := Set.mem_iUnion.mp hy_univ
    have hi_M : i ∈ Mx := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨y, hi_y, Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ_le_one hy)⟩
    have hi_S : i ∈ Sx := by
      by_contra hnotS
      have hdisj := hr_out_disj i (Finset.mem_sdiff.mpr ⟨hi_M, hnotS⟩)
      exact Set.disjoint_left.mp hdisj
        (Metric.ball_subset_ball (hδ_le_out i (Finset.mem_sdiff.mpr ⟨hi_M, hnotS⟩)) hy) hi_y
    exact Set.mem_biUnion hi_S hi_y
  -- Step 4: volume (ball x δ) = ∑ i ∈ Sx, volume (ball x δ ∩ interior (tile i))
  have hvol_eq : volume (Metric.ball x δ) =
      ∑ i ∈ Sx, volume (Metric.ball x δ ∩ interior (tileC P Q b f i)) := by
    have hdisj_int : (Sx : Set ℕ).PairwiseDisjoint
        (fun i => Metric.ball x δ ∩ interior (tileC P Q b f i)) := by
      intro i _ j _ hij
      exact (hT.2.1 i j hij).mono Set.inter_subset_right Set.inter_subset_right
    have hsum_eq : ∑ i ∈ Sx, volume (Metric.ball x δ ∩ interior (tileC P Q b f i)) =
        volume (⋃ i ∈ Sx, Metric.ball x δ ∩ interior (tileC P Q b f i)) :=
      (measure_biUnion_finset hdisj_int
        (fun _ _ => (Metric.isOpen_ball.inter isOpen_interior).measurableSet)).symm
    rw [hsum_eq]
    apply le_antisymm
    · have hsub : Metric.ball x δ ⊆
          (⋃ i ∈ Sx, Metric.ball x δ ∩ interior (tileC P Q b f i)) ∪
          (⋃ i ∈ Sx, frontier (tileC P Q b f i)) := by
        intro y hy
        obtain ⟨i, hiS, hyi⟩ := Set.mem_iUnion₂.mp (hball_cover hy)
        by_cases hyint : y ∈ interior (tileC P Q b f i)
        · exact Or.inl (Set.mem_biUnion hiS ⟨hy, hyint⟩)
        · refine Or.inr (Set.mem_biUnion hiS ⟨subset_closure hyi, hyint⟩)
      have hfront0 : volume (⋃ i ∈ Sx, frontier (tileC P Q b f i)) = 0 := by
        apply measure_biUnion_null_iff Sx.countable_toSet |>.mpr
        intro i _
        exact volume_frontier_tileC_zero DP DQ i
      calc
        volume (Metric.ball x δ)
          ≤ volume ((⋃ i ∈ Sx, Metric.ball x δ ∩ interior (tileC P Q b f i)) ∪
              (⋃ i ∈ Sx, frontier (tileC P Q b f i))) := measure_mono hsub
        _ ≤ volume (⋃ i ∈ Sx, Metric.ball x δ ∩ interior (tileC P Q b f i)) +
              volume (⋃ i ∈ Sx, frontier (tileC P Q b f i)) := measure_union_le _ _
        _ = volume (⋃ i ∈ Sx, Metric.ball x δ ∩ interior (tileC P Q b f i)) := by
              rw [hfront0, add_zero]
    · exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  -- Step 5: substitute polar formulas and cancel I_rad δ
  have hsum_polar : I_rad δ * ENNReal.ofReal (2 * Real.pi) =
      I_rad δ * ENNReal.ofReal (∑ i ∈ Sx, localAngle DP DQ b f i x) := by
    rw [← volume_ball_shift_polar x hδ_pos, hvol_eq]
    have hcongr : ∑ i ∈ Sx, volume (Metric.ball x δ ∩ interior (tileC P Q b f i)) =
        ∑ i ∈ Sx, I_rad δ * ENNReal.ofReal (localAngle DP DQ b f i x) :=
      Finset.sum_congr rfl fun i hi => hr_in_spec i hi δ hδ_pos (hδ_le_in i hi)
    rw [hcongr, ← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => localAngle_nonneg DP DQ i x)]
  have hofReal : ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (∑ i ∈ Sx, localAngle DP DQ b f i x) :=
    (ENNReal.mul_right_inj (I_rad_pos hδ_pos).ne' (I_rad_ne_top hδ_pos)).mp hsum_polar
  have hsum_nn : 0 ≤ ∑ i ∈ Sx, localAngle DP DQ b f i x :=
    Finset.sum_nonneg fun i _ => localAngle_nonneg DP DQ i x
  exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) hsum_nn).mp hofReal).symm

end TilingGeometry

/-! ### Section 6: Global DiskCensus Assembly and Transport to `EuclideanSpace ℝ (Fin 2)` -/

lemma diskCensus_complex {n m : ℕ} {P Q : Set ℂ} {b : ℕ → Bool} {f : ℕ → ℂ ≃ᵢ ℂ}
    (hP : IsConvexPolygonC n P) (hQ : IsConvexPolygonC m Q) (hT : IsTilingC P Q b f) :
    let Tile (m : ℕ) := {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m : ℝ) - 2}
    let mass {m : ℕ} (u : Tile m) (c : Fin m → ℕ) : ℝ := ∑ j, (c j : ℝ) * u.1 j
    let Site (m : ℕ) := ℕ × ℕ × (Fin m → ℕ)
    let fit {m : ℕ} (u : Tile m) (z : Site m) : Prop :=
      z.2.1 ≤ 1 ∧ 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j ∧
      (z.1 = 0 → (z.2.1 : ℝ) + mass u z.2.2 = 2) ∧
      (0 < z.1 → 2 < (z.1 : ℝ) + z.2.1 + mass u z.2.2)
    let weight {m : ℕ} (v : Tile m) (z : Site m) : ℝ :=
      (z.1 : ℝ) - 2 + z.2.1 + mass v z.2.2
    let hitsC (R : ℕ) : ℕ :=
      { i : ℕ | b i = true ∧ ((f i '' P) ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty }.ncard
    ∃ (u : Tile m) (C : ℝ), 0 ≤ C ∧ ∀ R : ℕ, ∃ (k B : ℕ) (z : Fin k → Site m),
      (∀ i, fit u (z i)) ∧
      (n : ℝ) * (hitsC R) ≤ (∑ i, ((z i).1 : ℝ)) + C * (R + 1) ∧
      (∑ i, weight u (z i)) ≤ 2 * (hitsC R) + C * (R + 1) ∧
      ∀ j, |(∑ i, ((z i).2.2 j : ℝ)) - B| ≤ C * (R + 1) := by
  classical
  obtain ⟨DP⟩ := buildConvexPolyData hP
  obtain ⟨DQ⟩ := buildConvexPolyData hQ
  set D_diam : ℝ := max (Metric.diam P) (Metric.diam Q) + 1
  have hD_nn : 0 ≤ D_diam := by
    have : 0 ≤ max (Metric.diam P) (Metric.diam Q) := le_trans Metric.diam_nonneg (le_max_left _ _)
    linarith
  set uQ : {u : Fin m → ℝ // (∀ j, 0 < u j) ∧ ∑ j, u j = (m : ℝ) - 2} :=
    ⟨fun j => DQ.angle j / Real.pi,
      fun j => div_pos (DQ.angle_bounds j).1 Real.pi_pos,
      by rw [← Finset.sum_div, DQ.angle_sum, mul_div_cancel_right₀ _ Real.pi_pos.ne']⟩
  have huQ_lt_one : ∀ j : Fin m, uQ.1 j < 1 := fun j =>
    (div_lt_one Real.pi_pos).mpr (DQ.angle_bounds j).2
  have hvP_pos : 0 < (volume (interior P)).toReal :=
    ENNReal.toReal_pos DP.volume_interior_pos.ne' DP.volume_interior_ne_top
  have hvQ_pos : 0 < (volume (interior Q)).toReal :=
    ENNReal.toReal_pos DQ.volume_interior_pos.ne' DQ.volume_interior_ne_top
  set C_P : ℝ := 4 * Real.pi * (D_diam + D_diam ^ 2) / (volume (interior P)).toReal
  set C_Q : ℝ := 4 * Real.pi * (D_diam + D_diam ^ 2) / (volume (interior Q)).toReal
  have hCP_nn : 0 ≤ C_P := div_nonneg (by positivity) hvP_pos.le
  have hCQ_nn : 0 ≤ C_Q := div_nonneg (by positivity) hvQ_pos.le
  set C : ℝ := max (2 * C_P) C_Q
  have hC_nn : 0 ≤ C := le_trans hCQ_nn (le_max_right _ _)
  refine ⟨uQ, C, hC_nn, fun R => ?_⟩
  set rK : ℝ := (R : ℝ) + D_diam
  have hrK_nn : 0 ≤ rK := by positivity
  set T_R : Finset ℕ := (finite_tiles_hit_closedBall DP DQ hT (r := (R : ℝ)) (Nat.cast_nonneg R)).toFinset
  set T_KR : Finset ℕ := (finite_tiles_hit_closedBall DP DQ hT (r := rK) hrK_nn).toFinset
  have hTR_sub : T_R ⊆ T_KR := by
    intro i hi
    rw [Set.Finite.mem_toFinset] at hi ⊢
    exact hi.mono (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by linarith)))
  set P_R : Finset ℕ := T_R.filter (fun i => b i = true)
  set P_KR : Finset ℕ := T_KR.filter (fun i => b i = true)
  set Q_R : Finset ℕ := T_R.filter (fun i => b i = false)
  set Q_KR : Finset ℕ := T_KR.filter (fun i => b i = false)
  have hPR_sub : P_R ⊆ P_KR := Finset.filter_subset_filter _ hTR_sub
  have hQR_sub : Q_R ⊆ Q_KR := Finset.filter_subset_filter _ hTR_sub
  -- hitsC R = P_R.card
  have hhits_eq : { i : ℕ | b i = true ∧
      ((f i '' P) ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty }.ncard = P_R.card := by
    have hset_eq : { i : ℕ | b i = true ∧
        ((f i '' P) ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty } = (P_R : Set ℕ) := by
      ext i
      simp only [P_R, T_R, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, tileC]
      constructor
      · rintro ⟨hb, hne⟩; exact ⟨by simpa [hb] using hne, hb⟩
      · rintro ⟨hne, hb⟩; exact ⟨hb, by simpa [hb] using hne⟩
    rw [hset_eq, Set.ncard_coe_finset]
  -- Annulus bounds on P_KR \ P_R and Q_KR \ Q_R
  have hP_annulus : ((P_KR \ P_R).card : ℝ) ≤ C_P * ((R : ℝ) + 1) := by
    set E : Set ℂ := Metric.closedBall (0 : ℂ) ((R : ℝ) + 2 * D_diam) \ Metric.closedBall (0 : ℂ) (R : ℝ)
    have hE_le := volume_annulus_le R hD_nn
    have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE_le
    have hpack := packing_bound (P := P) (Q := Q) (b := b) (f := f) hT.2.1 hE_fin
      DP.volume_interior_pos.ne' DP.volume_interior_ne_top
      (S := (↑(P_KR \ P_R) : Set ℕ))
      (fun i hi => by
        rw [Finset.mem_coe, Finset.mem_sdiff] at hi
        have hiKR : (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) rK).Nonempty :=
          (finite_tiles_hit_closedBall DP DQ hT (r := rK) hrK_nn).mem_toFinset.mp
            (Finset.mem_filter.mp hi.1).1
        have hbi : b i = true := (Finset.mem_filter.mp hi.1).2
        have hnotR : ¬ (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty := by
          intro hR
          exact hi.2 (Finset.mem_filter.mpr
            ⟨(finite_tiles_hit_closedBall DP DQ hT (r := (R : ℝ)) (Nat.cast_nonneg R)).mem_toFinset.mpr hR,
              hbi⟩)
        intro y hy
        refine ⟨?_, ?_⟩
        · have hsub := tileC_subset_closedBall_of_inter DP DQ hiKR
          have h2 : rK + (max (Metric.diam P) (Metric.diam Q) + 1) = (R : ℝ) + 2 * D_diam := by
            simp only [rK, D_diam]; ring
          rw [h2] at hsub
          exact hsub (interior_subset hy)
        · intro hyR
          exact hnotR ⟨y, interior_subset hy, hyR⟩)
      (fun i hi => by
        rw [Finset.mem_coe, Finset.mem_sdiff] at hi
        have hbi : b i = true := (Finset.mem_filter.mp hi.1).2
        rw [volume_interior_tileC, hbi]; exact le_rfl)
    have hbound := hpack.2
    rw [Set.ncard_coe_finset] at hbound
    have hvolE : (volume E).toReal ≤ 4 * Real.pi * (D_diam + D_diam ^ 2) * ((R : ℝ) + 1) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    rw [show C_P * ((R : ℝ) + 1) =
        (4 * Real.pi * (D_diam + D_diam ^ 2) * ((R : ℝ) + 1)) / (volume (interior P)).toReal by
      simp only [C_P]; ring]
    exact (le_div_iff₀ hvP_pos).mpr (hbound.trans hvolE)
  have hQ_annulus : ((Q_KR \ Q_R).card : ℝ) ≤ C_Q * ((R : ℝ) + 1) := by
    set E : Set ℂ := Metric.closedBall (0 : ℂ) ((R : ℝ) + 2 * D_diam) \ Metric.closedBall (0 : ℂ) (R : ℝ)
    have hE_le := volume_annulus_le R hD_nn
    have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE_le
    have hpack := packing_bound (P := P) (Q := Q) (b := b) (f := f) hT.2.1 hE_fin
      DQ.volume_interior_pos.ne' DQ.volume_interior_ne_top
      (S := (↑(Q_KR \ Q_R) : Set ℕ))
      (fun i hi => by
        rw [Finset.mem_coe, Finset.mem_sdiff] at hi
        have hiKR : (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) rK).Nonempty :=
          (finite_tiles_hit_closedBall DP DQ hT (r := rK) hrK_nn).mem_toFinset.mp
            (Finset.mem_filter.mp hi.1).1
        have hbi : b i = false := (Finset.mem_filter.mp hi.1).2
        have hnotR : ¬ (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty := by
          intro hR
          exact hi.2 (Finset.mem_filter.mpr
            ⟨(finite_tiles_hit_closedBall DP DQ hT (r := (R : ℝ)) (Nat.cast_nonneg R)).mem_toFinset.mpr hR,
              hbi⟩)
        intro y hy
        refine ⟨?_, ?_⟩
        · have hsub := tileC_subset_closedBall_of_inter DP DQ hiKR
          have h2 : rK + (max (Metric.diam P) (Metric.diam Q) + 1) = (R : ℝ) + 2 * D_diam := by
            simp only [rK, D_diam]; ring
          rw [h2] at hsub
          exact hsub (interior_subset hy)
        · intro hyR
          exact hnotR ⟨y, interior_subset hy, hyR⟩)
      (fun i hi => by
        rw [Finset.mem_coe, Finset.mem_sdiff] at hi
        have hbi : b i = false := (Finset.mem_filter.mp hi.1).2
        rw [volume_interior_tileC, hbi]; exact le_rfl)
    have hbound := hpack.2
    rw [Set.ncard_coe_finset] at hbound
    have hvolE : (volume E).toReal ≤ 4 * Real.pi * (D_diam + D_diam ^ 2) * ((R : ℝ) + 1) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    rw [show C_Q * ((R : ℝ) + 1) =
        (4 * Real.pi * (D_diam + D_diam ^ 2) * ((R : ℝ) + 1)) / (volume (interior Q)).toReal by
      simp only [C_Q]; ring]
    exact (le_div_iff₀ hvQ_pos).mpr (hbound.trans hvolE)
  -- Define the finite set of sites V_R = all tiling vertices in closedBall 0 rK
  set V_R : Finset ℂ :=
    (T_KR.biUnion fun i =>
      if b i = true then Finset.univ.image (fun l : Fin n => f i (DP.w l))
      else Finset.univ.image (fun j : Fin m => f i (DQ.w j))).filter
      (fun x => x ∈ Metric.closedBall (0 : ℂ) rK)
  have hmem_VR : ∀ x : ℂ, x ∈ V_R ↔
      x ∈ Metric.closedBall (0 : ℂ) rK ∧ ∃ i : ℕ, IsVertexOf DP DQ b f i x := by
    intro x
    simp only [V_R, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨i, _, hi⟩, hxK⟩
      refine ⟨hxK, i, ?_⟩
      by_cases hbi : b i = true
      · rw [if_pos hbi, Finset.mem_image] at hi
        obtain ⟨l, _, hl⟩ := hi
        exact Or.inl ⟨hbi, l, hl⟩
      · rw [if_neg hbi, Finset.mem_image] at hi
        obtain ⟨j, _, hj⟩ := hi
        exact Or.inr ⟨Bool.eq_false_iff.mpr hbi, j, hj⟩
    · rintro ⟨hxK, i, hi⟩
      refine ⟨⟨i, ?_, ?_⟩, hxK⟩
      · exact (finite_tiles_hit_closedBall DP DQ hT (r := rK) hrK_nn).mem_toFinset.mpr
          ⟨x, mem_tile_of_isVertexOf DP DQ hi, hxK⟩
      · rcases hi with ⟨hbi, l, hl⟩ | ⟨hbi, j, hj⟩
        · rw [if_pos hbi, Finset.mem_image]; exact ⟨l, Finset.mem_univ l, hl⟩
        · rw [if_neg (by rw [hbi]; decide), Finset.mem_image]; exact ⟨j, Finset.mem_univ j, hj⟩
  -- Define Site m at each point x
  let SP (x : ℂ) : Finset ℕ := P_KR.filter (fun i => ∃ l : Fin n, f i (DP.w l) = x)
  let Sflat (x : ℂ) : Finset ℕ := T_KR.filter (fun i => x ∈ tileC P Q b f i ∧ ¬ IsVertexOf DP DQ b f i x)
  let SQj (x : ℂ) (j : Fin m) : Finset ℕ := Q_KR.filter (fun i => f i (DQ.w j) = x)
  let z_pt (x : ℂ) : ℕ × ℕ × (Fin m → ℕ) :=
    ((SP x).card, (Sflat x).card, fun j => (SQj x j).card)
  -- Local identity at every site x ∈ V_R
  have hsite_props : ∀ x ∈ V_R,
      let z := z_pt x
      z.2.1 ≤ 1 ∧ 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j ∧
      (z.1 = 0 → (z.2.1 : ℝ) + (∑ j, (z.2.2 j : ℝ) * uQ.1 j) = 2) ∧
      (0 < z.1 → 2 < (z.1 : ℝ) + z.2.1 + (∑ j, (z.2.2 j : ℝ) * uQ.1 j)) ∧
      ((z.1 : ℝ) - 2 + z.2.1 + (∑ j, (z.2.2 j : ℝ) * uQ.1 j)) =
        ∑ i ∈ SP x, (1 - localAngle DP DQ b f i x / Real.pi) := by
    intro x hxVR
    obtain ⟨hxK, hvert⟩ := (hmem_VR x).mp hxVR
    set Sx : Finset ℕ := (finite_tiles_containing DP DQ hT x).toFinset
    have hSx_eq : Sx = T_KR.filter (fun i => x ∈ tileC P Q b f i) := by
      ext i
      simp only [Sx, T_KR, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun hx => ⟨⟨x, hx, hxK⟩, hx⟩, fun h => h.2⟩
    set SQ : Finset ℕ := Q_KR.filter (fun i => ∃ j : Fin m, f i (DQ.w j) = x)
    -- Partition Sx into SP x, SQ, Sflat x
    have hSx_part : Sx = (SP x ∪ SQ) ∪ Sflat x := by
      ext i
      rw [hSx_eq]
      simp only [Finset.mem_union]
      have hmem_SP : i ∈ SP x ↔ (i ∈ T_KR ∧ b i = true) ∧ ∃ l : Fin n, f i (DP.w l) = x := by
        simp [SP, P_KR]
      have hmem_SQ : i ∈ SQ ↔ (i ∈ T_KR ∧ b i = false) ∧ ∃ j : Fin m, f i (DQ.w j) = x := by
        simp [SQ, Q_KR]
      have hmem_Sf : i ∈ Sflat x ↔ i ∈ T_KR ∧ x ∈ tileC P Q b f i ∧ ¬ IsVertexOf DP DQ b f i x := by
        simp [Sflat]
      rw [Finset.mem_filter, hmem_SP, hmem_SQ, hmem_Sf]
      constructor
      · rintro ⟨hiT, hxi⟩
        by_cases hv : IsVertexOf DP DQ b f i x
        · rcases hv with ⟨hbt, hl⟩ | ⟨hbf, hj⟩
          · exact Or.inl (Or.inl ⟨⟨hiT, hbt⟩, hl⟩)
          · exact Or.inl (Or.inr ⟨⟨hiT, hbf⟩, hj⟩)
        · exact Or.inr ⟨hiT, hxi, hv⟩
      · rintro ((⟨⟨hiT, hbt⟩, hl⟩ | ⟨⟨hiT, hbf⟩, hj⟩) | ⟨hiT, hxi, _⟩)
        · exact ⟨hiT, mem_tile_of_isVertexOf DP DQ (Or.inl ⟨hbt, hl⟩)⟩
        · exact ⟨hiT, mem_tile_of_isVertexOf DP DQ (Or.inr ⟨hbf, hj⟩)⟩
        · exact ⟨hiT, hxi⟩
    have hdisj_PQ : Disjoint (SP x) SQ := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hbt : b i = true := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hbf : b i = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      rw [hbt] at hbf; cases hbf
    have hdisj_PQ_flat : Disjoint (SP x ∪ SQ) (Sflat x) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hnv : ¬ IsVertexOf DP DQ b f i x := (Finset.mem_filter.mp h2).2.2
      rcases Finset.mem_union.mp h1 with hP1 | hQ1
      · exact hnv (Or.inl ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hP1).1).2,
          (Finset.mem_filter.mp hP1).2⟩)
      · exact hnv (Or.inr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hQ1).1).2,
          (Finset.mem_filter.mp hQ1).2⟩)
    -- Partition SQ into pairwise disjoint SQj x j
    have hSQ_eq : SQ = Finset.univ.biUnion (fun j : Fin m => SQj x j) := by
      ext i
      simp only [SQ, SQj, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hQ, j, hj⟩ => ⟨j, hQ, hj⟩, fun ⟨j, hQ, hj⟩ => ⟨hQ, j, hj⟩⟩
    have hSQj_disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun j => SQj x j) := by
      intro j₁ _ j₂ _ hne
      change Disjoint (SQj x j₁) (SQj x j₂)
      rw [Finset.disjoint_left]
      intro i h1 h2
      have eq1 : f i (DQ.w j₁) = x := (Finset.mem_filter.mp h1).2
      have eq2 : f i (DQ.w j₂) = x := (Finset.mem_filter.mp h2).2
      exact hne (DQ.hw_inj ((f i).injective (eq1.trans eq2.symm)))
    -- Compute sums of localAngle on each part
    have hsum_flat : ∑ i ∈ Sflat x, localAngle DP DQ b f i x =
        ((Sflat x).card : ℝ) * Real.pi := by
      have : ∀ i ∈ Sflat x, localAngle DP DQ b f i x = Real.pi :=
        fun i hi => localAngle_of_not_vertex DP DQ (Finset.mem_filter.mp hi).2.2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hsum_Q : ∑ i ∈ SQ, localAngle DP DQ b f i x =
        (∑ j : Fin m, ((SQj x j).card : ℝ) * uQ.1 j) * Real.pi := by
      rw [hSQ_eq, Finset.sum_biUnion (fun j₁ hj₁ j₂ hj₂ hne => hSQj_disj hj₁ hj₂ hne)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∀ i ∈ SQj x j, localAngle DP DQ b f i x = DQ.angle j := fun i hi =>
        localAngle_of_Q_vertex DP DQ
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      simp only [uQ]
      rw [mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne']
    -- Total angle sum = 2 * π
    have htot : ∑ i ∈ Sx, localAngle DP DQ b f i x = 2 * Real.pi :=
      local_angle_sum_eq_two_pi DP DQ hT hvert
    rw [hSx_part, Finset.sum_union hdisj_PQ_flat, Finset.sum_union hdisj_PQ,
      hsum_Q, hsum_flat] at htot
    set P_mass : ℝ := (∑ i ∈ SP x, localAngle DP DQ b f i x) / Real.pi
    set Q_mass : ℝ := ∑ j : Fin m, ((SQj x j).card : ℝ) * uQ.1 j
    have hkey : P_mass + ((Sflat x).card : ℝ) + Q_mass = 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hmul : (P_mass + ((Sflat x).card : ℝ) + Q_mass) * Real.pi = 2 * Real.pi := by
        simp only [P_mass, Q_mass]
        rw [add_mul, add_mul, div_mul_cancel₀ _ hpi]
        linarith
      exact mul_right_cancel₀ hpi hmul
    -- Bounds on P_mass and Q_mass
    have hP_lt : ∀ i ∈ SP x, 0 < localAngle DP DQ b f i x / Real.pi ∧
        localAngle DP DQ b f i x / Real.pi < 1 := by
      intro i hi
      have hbt : b i = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
      rw [localAngle_of_P_vertex DP DQ hbt hl]
      exact ⟨div_pos (DP.angle_bounds l).1 Real.pi_pos,
        (div_lt_one Real.pi_pos).mpr (DP.angle_bounds l).2⟩
    have hP_nn : 0 ≤ P_mass := by
      rw [show P_mass = ∑ i ∈ SP x, (localAngle DP DQ b f i x / Real.pi) by
        simp [P_mass, Finset.sum_div]]
      exact Finset.sum_nonneg fun i hi => (hP_lt i hi).1.le
    have hP_le : P_mass ≤ ((SP x).card : ℝ) := by
      rw [show P_mass = ∑ i ∈ SP x, (localAngle DP DQ b f i x / Real.pi) by
        simp [P_mass, Finset.sum_div]]
      calc
        ∑ i ∈ SP x, (localAngle DP DQ b f i x / Real.pi) ≤ ∑ _i ∈ SP x, (1 : ℝ) :=
          Finset.sum_le_sum fun i hi => (hP_lt i hi).2.le
        _ = ((SP x).card : ℝ) := by simp
    have hP_strict : 0 < (SP x).card → 0 < P_mass ∧ P_mass < ((SP x).card : ℝ) := by
      intro hpos
      have hne : (SP x).Nonempty := Finset.card_pos.mp hpos
      rw [show P_mass = ∑ i ∈ SP x, (localAngle DP DQ b f i x / Real.pi) by
        simp [P_mass, Finset.sum_div]]
      refine ⟨Finset.sum_pos (fun i hi => (hP_lt i hi).1) hne, ?_⟩
      calc
        ∑ i ∈ SP x, (localAngle DP DQ b f i x / Real.pi) < ∑ _i ∈ SP x, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne (fun i hi => (hP_lt i hi).2)
        _ = ((SP x).card : ℝ) := by simp
    have hQ_nn : 0 ≤ Q_mass :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (uQ.2.1 j).le
    have hQ_le : Q_mass ≤ ∑ j : Fin m, ((SQj x j).card : ℝ) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (Nat.cast_nonneg _) (huQ_lt_one j).le
    have hQ_strict : 0 < ∑ j : Fin m, (SQj x j).card →
        0 < Q_mass ∧ Q_mass < ∑ j : Fin m, ((SQj x j).card : ℝ) := by
      intro hpos
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hj₀_pos : 0 < ((SQj x j₀).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀)
      constructor
      · refine Finset.sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (uQ.2.1 j).le) ?_
        exact ⟨j₀, Finset.mem_univ _, mul_pos hj₀_pos (uQ.2.1 j₀)⟩
      · refine Finset.sum_lt_sum (fun j _ =>
          mul_le_of_le_one_right (Nat.cast_nonneg _) (huQ_lt_one j).le) ?_
        exact ⟨j₀, Finset.mem_univ _, mul_lt_of_lt_one_right hj₀_pos (huQ_lt_one j₀)⟩
    -- Since x is a vertex of some tile i₀, either (SP x).card > 0 or ∑ (SQj x j).card > 0
    have hhas_corner : 0 < (SP x).card ∨ 0 < ∑ j : Fin m, (SQj x j).card := by
      obtain ⟨i₀, hi₀⟩ := hvert
      have hi₀_T : i₀ ∈ T_KR :=
        (Set.Finite.mem_toFinset _).mpr ⟨x, mem_tile_of_isVertexOf DP DQ hi₀, hxK⟩
      rcases hi₀ with ⟨hbt, l, hl⟩ | ⟨hbf, j, hj⟩
      · left
        exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hi₀_T, hbt⟩, l, hl⟩⟩
      · right
        have hj_pos : 0 < (SQj x j).card :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hi₀_T, hbf⟩, hj⟩⟩
        exact lt_of_lt_of_le hj_pos
          (Finset.single_le_sum (f := fun j => (SQj x j).card) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j))
    have hPQ_pos : 0 < P_mass + Q_mass := by
      rcases hhas_corner with h1 | h2
      · linarith [(hP_strict h1).1]
      · linarith [(hQ_strict h2).1]
    have hPQ_strict : P_mass + Q_mass < ((SP x).card : ℝ) + ∑ j : Fin m, ((SQj x j).card : ℝ) := by
      rcases hhas_corner with h1 | h2
      · linarith [(hP_strict h1).2]
      · linarith [(hQ_strict h2).2]
    dsimp only [z_pt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- z.2.1 ≤ 1
      have hlt2 : ((Sflat x).card : ℝ) < 2 := by linarith
      have hlt2' : (Sflat x).card < 2 := by exact_mod_cast hlt2
      omega
    · -- 3 ≤ z.1 + z.2.1 + ∑ j, z.2.2 j
      have hgt2 : (2 : ℝ) < ((SP x).card : ℝ) + ((Sflat x).card : ℝ) +
          ∑ j : Fin m, ((SQj x j).card : ℝ) := by linarith
      have hcast : ((SP x).card + (Sflat x).card + ∑ j : Fin m, (SQj x j).card : ℝ) =
          ((SP x).card : ℝ) + ((Sflat x).card : ℝ) + ∑ j : Fin m, ((SQj x j).card : ℝ) := by
        push_cast; rfl
      have hgt2' : 2 < (SP x).card + (Sflat x).card + ∑ j : Fin m, (SQj x j).card := by
        exact_mod_cast (hcast.symm ▸ hgt2)
      omega
    · -- z.1 = 0 → z.2.1 + Q_mass = 2
      intro h0
      have hSPe : SP x = ∅ := Finset.card_eq_zero.mp h0
      have hPm0 : P_mass = 0 := by simp [P_mass, hSPe]
      linarith
    · -- 0 < z.1 → 2 < z.1 + z.2.1 + Q_mass
      intro hpos
      linarith [(hP_strict hpos).2]
    · -- weight = ∑ i ∈ SP x, (1 - localAngle / π)
      have hPm_eq : P_mass = ∑ i ∈ SP x, (localAngle DP DQ b f i x / Real.pi) := by
        simp [P_mass, Finset.sum_div]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hPm_eq]
      linarith
  -- Package z : Fin k → Site m via V_R.equivFin.symm
  set e : Fin V_R.card ≃ {x // x ∈ V_R} := V_R.equivFin.symm
  refine ⟨V_R.card, Q_R.card, fun idx => z_pt (e idx).1, ?_, ?_, ?_, ?_⟩
  · -- (1) fit uQ (z idx)
    intro idx
    have hp := hsite_props (e idx).1 (e idx).2
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · -- (2) n * hitsC R ≤ (∑ idx, (z idx).1) + C * (R + 1)
    dsimp only
    rw [hhits_eq]
    have hsum_reindex : ∑ idx : Fin V_R.card, ((z_pt (e idx).1).1 : ℝ) =
        ∑ x ∈ V_R, ((SP x).card : ℝ) := by
      calc
        ∑ idx : Fin V_R.card, ((z_pt (e idx).1).1 : ℝ)
          = ∑ x : {x // x ∈ V_R}, ((SP x.1).card : ℝ) :=
              Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ x ∈ V_R, ((SP x).card : ℝ) := Finset.sum_coe_sort V_R (fun x => ((SP x).card : ℝ))
    rw [hsum_reindex]
    -- Double count (x, i) with x ∈ V_R, i ∈ P_KR, ∃ l, f i (DP.w l) = x
    have hdouble : ∑ x ∈ V_R, (SP x).card =
        ∑ i ∈ P_KR, (Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R)).card := by
      calc
        ∑ x ∈ V_R, (SP x).card
          = ∑ x ∈ V_R, ∑ i ∈ P_KR, if (∃ l : Fin n, f i (DP.w l) = x) then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [SP]
              rw [Finset.card_filter]
        _ = ∑ i ∈ P_KR, ∑ x ∈ V_R, if (∃ l : Fin n, f i (DP.w l) = x) then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ i ∈ P_KR, (Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R)).card := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.card_filter]
              have himg : V_R.filter (fun x => ∃ l : Fin n, f i (DP.w l) = x) =
                  (Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R)).image
                    (fun l : Fin n => f i (DP.w l)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hxV, l, rfl⟩; exact ⟨l, hxV, rfl⟩
                · rintro ⟨l, hlV, rfl⟩; exact ⟨hlV, l, rfl⟩
              rw [himg]
              exact Finset.card_image_of_injective _ (fun l₁ l₂ h => DP.hw_inj ((f i).injective h))
    have hge_nat : n * P_R.card ≤ ∑ x ∈ V_R, (SP x).card := by
      rw [hdouble]
      calc
        n * P_R.card = ∑ _i ∈ P_R, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ i ∈ P_R, (Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R)).card := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_hit : (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty :=
                (finite_tiles_hit_closedBall DP DQ hT (r := (R : ℝ)) (Nat.cast_nonneg R)).mem_toFinset.mp
                  (Finset.mem_filter.mp hi).1
              have hbi : b i = true := (Finset.mem_filter.mp hi).2
              have hall_in : ∀ l : Fin n, f i (DP.w l) ∈ V_R := fun l => by
                rw [hmem_VR]
                refine ⟨?_, i, Or.inl ⟨hbi, l, rfl⟩⟩
                have hsub := tileC_subset_closedBall_of_inter DP DQ hi_hit
                exact hsub (mem_tile_of_isVertexOf DP DQ (Or.inl ⟨hbi, l, rfl⟩))
              simp [hall_in]
        _ ≤ ∑ i ∈ P_KR, (Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R)).card :=
              Finset.sum_le_sum_of_subset hPR_sub
    have hge_real : (n : ℝ) * (P_R.card : ℝ) ≤ ∑ x ∈ V_R, ((SP x).card : ℝ) := by
      exact_mod_cast hge_nat
    have hC_term : 0 ≤ C * ((R : ℝ) + 1) := mul_nonneg hC_nn (by positivity)
    linarith
  · -- (3) ∑ idx, weight uQ (z idx) ≤ 2 * hitsC R + C * (R + 1)
    dsimp only
    rw [hhits_eq]
    have hsum_reindex : ∑ idx : Fin V_R.card,
        (((z_pt (e idx).1).1 : ℝ) - 2 + ((z_pt (e idx).1).2.1 : ℝ) +
          ∑ j : Fin m, ((z_pt (e idx).1).2.2 j : ℝ) * uQ.1 j) =
        ∑ x ∈ V_R, ∑ i ∈ SP x, (1 - localAngle DP DQ b f i x / Real.pi) := by
      calc
        _ = ∑ x : {x // x ∈ V_R},
            (((z_pt x.1).1 : ℝ) - 2 + ((z_pt x.1).2.1 : ℝ) +
              ∑ j : Fin m, ((z_pt x.1).2.2 j : ℝ) * uQ.1 j) :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ x ∈ V_R,
            (((z_pt x).1 : ℝ) - 2 + ((z_pt x).2.1 : ℝ) +
              ∑ j : Fin m, ((z_pt x).2.2 j : ℝ) * uQ.1 j) :=
            Finset.sum_coe_sort V_R (fun x => (((z_pt x).1 : ℝ) - 2 + ((z_pt x).2.1 : ℝ) +
              ∑ j : Fin m, ((z_pt x).2.2 j : ℝ) * uQ.1 j))
        _ = ∑ x ∈ V_R, ∑ i ∈ SP x, (1 - localAngle DP DQ b f i x / Real.pi) :=
            Finset.sum_congr rfl fun x hx => (hsite_props x hx).2.2.2.2
    rw [hsum_reindex]
    have hdouble_w : ∑ x ∈ V_R, ∑ i ∈ SP x, (1 - localAngle DP DQ b f i x / Real.pi) =
        ∑ i ∈ P_KR, ∑ l ∈ Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R),
          (1 - DP.angle l / Real.pi) := by
      calc
        ∑ x ∈ V_R, ∑ i ∈ SP x, (1 - localAngle DP DQ b f i x / Real.pi)
          = ∑ x ∈ V_R, ∑ i ∈ P_KR,
              if (∃ l : Fin n, f i (DP.w l) = x) then (1 - localAngle DP DQ b f i x / Real.pi) else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [SP]
              rw [Finset.sum_filter]
        _ = ∑ i ∈ P_KR, ∑ x ∈ V_R,
              if (∃ l : Fin n, f i (DP.w l) = x) then (1 - localAngle DP DQ b f i x / Real.pi) else 0 :=
              Finset.sum_comm
        _ = ∑ i ∈ P_KR, ∑ l ∈ Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R),
              (1 - DP.angle l / Real.pi) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hbi : b i = true := (Finset.mem_filter.mp hi).2
              rw [← Finset.sum_filter]
              have himg : V_R.filter (fun x => ∃ l : Fin n, f i (DP.w l) = x) =
                  (Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R)).image
                    (fun l : Fin n => f i (DP.w l)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hxV, l, rfl⟩; exact ⟨l, hxV, rfl⟩
                · rintro ⟨l, hlV, rfl⟩; exact ⟨hlV, l, rfl⟩
              rw [himg, Finset.sum_image (fun l₁ _ l₂ _ h => DP.hw_inj ((f i).injective h))]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [localAngle_of_P_vertex DP DQ hbi rfl]
    rw [hdouble_w]
    have hper_tile : ∀ i ∈ P_KR,
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R),
          (1 - DP.angle l / Real.pi) ≤ 2 := by
      intro i _
      calc
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R),
            (1 - DP.angle l / Real.pi)
          ≤ ∑ l : Fin n, (1 - DP.angle l / Real.pi) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro l _ _
              have hlt : DP.angle l / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (DP.angle_bounds l).2
              linarith
        _ = (n : ℝ) - (∑ l : Fin n, DP.angle l) / Real.pi := by
              rw [Finset.sum_sub_distrib, Finset.sum_div]; simp
        _ = 2 := by
              rw [DP.angle_sum, mul_div_cancel_right₀ _ Real.pi_pos.ne']; ring
    have hsum_le : ∑ i ∈ P_KR, ∑ l ∈ Finset.univ.filter (fun l : Fin n => f i (DP.w l) ∈ V_R),
        (1 - DP.angle l / Real.pi) ≤ 2 * (P_KR.card : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ P_KR, (2 : ℝ) := Finset.sum_le_sum hper_tile
        _ = 2 * (P_KR.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_split : (P_KR.card : ℝ) = (P_R.card : ℝ) + ((P_KR \ P_R).card : ℝ) := by
      have hnat : P_KR.card = P_R.card + (P_KR \ P_R).card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hPR_sub]
      exact_mod_cast hnat
    have h2CP_le : 2 * C_P ≤ C := le_max_left _ _
    have hR1_nn : (0 : ℝ) ≤ (R : ℝ) + 1 := by positivity
    nlinarith [hP_annulus, mul_le_mul_of_nonneg_right h2CP_le hR1_nn]
  · -- (4) ∀ j, |(∑ idx, (z idx).2.2 j) - Q_R.card| ≤ C * (R + 1)
    intro j
    dsimp only
    have hsum_reindex : ∑ idx : Fin V_R.card, ((z_pt (e idx).1).2.2 j : ℝ) =
        ∑ x ∈ V_R, ((SQj x j).card : ℝ) := by
      calc
        ∑ idx : Fin V_R.card, ((z_pt (e idx).1).2.2 j : ℝ)
          = ∑ x : {x // x ∈ V_R}, ((SQj x.1 j).card : ℝ) :=
              Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ x ∈ V_R, ((SQj x j).card : ℝ) :=
            Finset.sum_coe_sort V_R (fun x => ((SQj x j).card : ℝ))
    rw [hsum_reindex]
    have hdouble_Q : ∑ x ∈ V_R, (SQj x j).card =
        (Q_KR.filter (fun i => f i (DQ.w j) ∈ V_R)).card := by
      calc
        ∑ x ∈ V_R, (SQj x j).card
          = ∑ x ∈ V_R, ∑ i ∈ Q_KR, if f i (DQ.w j) = x then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [SQj]
              rw [Finset.card_filter]
        _ = ∑ i ∈ Q_KR, ∑ x ∈ V_R, if f i (DQ.w j) = x then 1 else 0 := Finset.sum_comm
        _ = ∑ i ∈ Q_KR, if f i (DQ.w j) ∈ V_R then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp
        _ = (Q_KR.filter (fun i => f i (DQ.w j) ∈ V_R)).card := by
              rw [Finset.card_filter]
    have hsub1 : Q_R ⊆ Q_KR.filter (fun i => f i (DQ.w j) ∈ V_R) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨hQR_sub hi, ?_⟩
      have hi_hit : (tileC P Q b f i ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty :=
        (finite_tiles_hit_closedBall DP DQ hT (r := (R : ℝ)) (Nat.cast_nonneg R)).mem_toFinset.mp
          (Finset.mem_filter.mp hi).1
      have hbi : b i = false := (Finset.mem_filter.mp hi).2
      rw [hmem_VR]
      exact ⟨tileC_subset_closedBall_of_inter DP DQ hi_hit
        (mem_tile_of_isVertexOf DP DQ (Or.inr ⟨hbi, j, rfl⟩)), i, Or.inr ⟨hbi, j, rfl⟩⟩
    have hsub2 : Q_KR.filter (fun i => f i (DQ.w j) ∈ V_R) ⊆ Q_KR := Finset.filter_subset _ _
    have hlo : (Q_R.card : ℝ) ≤ ∑ x ∈ V_R, ((SQj x j).card : ℝ) := by
      have hnat : Q_R.card ≤ ∑ x ∈ V_R, (SQj x j).card := by
        rw [hdouble_Q]; exact Finset.card_le_card hsub1
      exact_mod_cast hnat
    have hhi : ∑ x ∈ V_R, ((SQj x j).card : ℝ) ≤ (Q_KR.card : ℝ) := by
      have hnat : ∑ x ∈ V_R, (SQj x j).card ≤ Q_KR.card := by
        rw [hdouble_Q]; exact Finset.card_le_card hsub2
      exact_mod_cast hnat
    have hcard_split : (Q_KR.card : ℝ) = (Q_R.card : ℝ) + ((Q_KR \ Q_R).card : ℝ) := by
      have hnat : Q_KR.card = Q_R.card + (Q_KR \ Q_R).card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hQR_sub]
      exact_mod_cast hnat
    have hCQ_le : C_Q ≤ C := le_max_right _ _
    have hR1_nn : (0 : ℝ) ≤ (R : ℝ) + 1 := by positivity
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hQ_annulus, mul_le_mul_of_nonneg_right hCQ_le hR1_nn]

/-! ### Transport from `EuclideanSpace ℝ (Fin 2)` to `ℂ` -/

lemma isConvexPolygon_toC {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hn : 3 ≤ n) (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (hvinj : Function.Injective v)
    (hext : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i}))
    (hPhull : P = convexHull ℝ (Set.range v)) :
    IsConvexPolygonC n (Complex.orthonormalBasisOneI.repr.symm '' P) := by
  set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hlin : ∀ s : Set (EuclideanSpace ℝ (Fin 2)),
      e '' convexHull ℝ s = convexHull ℝ (e '' s) :=
    fun s => LinearMap.image_convexHull e.toLinearMap s
  refine ⟨hn, e ∘ v, e.injective.comp hvinj, fun i hi => ?_, ?_⟩
  · have himg : (e ∘ v) '' {j | j ≠ i} = e '' (v '' {j | j ≠ i}) := Set.image_comp e v _
    rw [himg, ← hlin] at hi
    obtain ⟨y, hy, hey⟩ := hi
    exact hext i (e.injective hey ▸ hy)
  · rw [hPhull, Set.range_comp, ← hlin]

end MO382345H1Work

theorem OMA.solution : OMA.R_mo_382345_R2.H1 := by
  unfold OMA.R_mo_382345_R2.H1
  dsimp only
  intro n m P Q b f hP hQ hT
  set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  set P' : Set ℂ := e '' P
  set Q' : Set ℂ := e '' Q
  set f' : ℕ → ℂ ≃ᵢ ℂ := fun i => e.symm.toIsometryEquiv.trans ((f i).trans e.toIsometryEquiv)
  have hP' : MO382345H1Work.IsConvexPolygonC n P' := by
    obtain ⟨hn, v, hvinj, hext, hPhull⟩ := hP
    exact MO382345H1Work.isConvexPolygon_toC hn v hvinj hext hPhull
  have hQ' : MO382345H1Work.IsConvexPolygonC m Q' := by
    obtain ⟨hm, v, hvinj, hext, hQhull⟩ := hQ
    exact MO382345H1Work.isConvexPolygon_toC hm v hvinj hext hQhull
  have htile_eq : ∀ i : ℕ, f' i '' cond (b i) P' Q' = e '' (f i '' cond (b i) P Q) := by
    intro i
    ext z
    simp only [f', P', Q', Set.mem_image, IsometryEquiv.trans_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      cases hb : b i <;> simp only [hb, Bool.cond_false, Bool.cond_true] at hw ⊢
      · obtain ⟨q, hq, rfl⟩ := hw
        exact ⟨f i q, ⟨q, hq, rfl⟩, by simp⟩
      · obtain ⟨p, hp, rfl⟩ := hw
        exact ⟨f i p, ⟨p, hp, rfl⟩, by simp⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨e p, ?_, by simp⟩
      cases hb : b i <;> simp only [hb, Bool.cond_false, Bool.cond_true] at hp ⊢
      · exact ⟨p, hp, rfl⟩
      · exact ⟨p, hp, rfl⟩
  have hT' : MO382345H1Work.IsTilingC P' Q' b f' := by
    refine ⟨?_, ?_, hT.2.2.1, hT.2.2.2⟩
    · simp_rw [htile_eq]
      rw [← Set.image_iUnion, hT.1, Set.image_univ, e.surjective.range_eq]
    · intro i j hij
      simp_rw [htile_eq]
      change Disjoint (interior (e.toHomeomorph '' (f i '' cond (b i) P Q)))
        (interior (e.toHomeomorph '' (f j '' cond (b j) P Q)))
      rw [← e.toHomeomorph.image_interior, ← e.toHomeomorph.image_interior]
      exact Set.disjoint_image_of_injective e.injective (hT.2.1 i j hij)
  have hhits_eq : ∀ R : ℕ,
      { i : ℕ | b i = true ∧ ((f' i '' P') ∩ Metric.closedBall (0 : ℂ) (R : ℝ)).Nonempty }.ncard =
      { i : ℕ | b i = true ∧
        ((f i '' P) ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R : ℝ)).Nonempty }.ncard := by
    intro R
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hbi => ?_
    have hPimg : f' i '' P' = e '' (f i '' P) := by
      have := htile_eq i; simpa [hbi] using this
    rw [hPimg]
    constructor
    · rintro ⟨z, ⟨y, hy, rfl⟩, hzball⟩
      refine ⟨y, hy, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hzball ⊢
      rwa [e.norm_map] at hzball
    · rintro ⟨y, hy, hyball⟩
      refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hyball ⊢
      rwa [e.norm_map]
  obtain ⟨u, C, hC, hR⟩ := MO382345H1Work.diskCensus_complex hP' hQ' hT'
  refine ⟨u, C, hC, fun R => ?_⟩
  simpa only [hhits_eq R] using hR R
