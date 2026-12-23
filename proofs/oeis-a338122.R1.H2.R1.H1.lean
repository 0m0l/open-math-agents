import OMAReductions.R_oeis_a338122_R1_H2_R1

open OMA.S_oeis_a338122 Real Set Finset
open scoped ComplexConjugate Classical

namespace H1Proof

noncomputable def vert (i : Fin 3) : ℂ := rootPoint 3 i.val
noncomputable def dir (n : ℕ) (i : Fin 3) (j : ℕ) : ℂ := vert i * rootPoint n j

def openRay (n : ℕ) (i : Fin 3) (j : Fin n) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, 0 < t ∧ z = vert i + (t : ℂ) * dir n i j.val}

def openSector (n : ℕ) (i : Fin 3) (j : Fin n) : Set ℂ :=
  {z : ℂ | let y := (z - vert i) / vert i
    0 < (y / rootPoint n j.val).im ∧ (y / rootPoint n (j.val + 1)).im < 0}

def closedFan (n : ℕ) (i : Fin 3) : Set ℂ :=
  {vert i} ∪ ⋃ j : Fin n, openRay n i j

lemma rootPoint_norm (m i : ℕ) : ‖rootPoint m i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma rootPoint_ne_zero (m i : ℕ) : rootPoint m i ≠ 0 :=
  Complex.exp_ne_zero _

lemma rootPoint_zero (m : ℕ) : rootPoint m 0 = 1 := by
  simp [rootPoint]

lemma rootPoint_add (m a b : ℕ) :
    rootPoint m (a + b) = rootPoint m a * rootPoint m b := by
  unfold rootPoint
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rootPoint_self {m : ℕ} (hm : 0 < m) : rootPoint m m = 1 := by
  unfold rootPoint
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show ((2 * Real.pi * (m : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
    push_cast; field_simp [hmC]]
  exact Complex.exp_two_pi_mul_I

lemma rootPoint_mod {m : ℕ} (hm : 0 < m) (k : ℕ) :
    rootPoint m (k % m) = rootPoint m k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [rootPoint_add]
  suffices h : rootPoint m (m * (k / m)) = 1 by rw [h, one_mul]
  induction k / m with
  | zero => simp [rootPoint_zero]
  | succ q ih => rw [Nat.mul_succ, rootPoint_add, ih, rootPoint_self hm, one_mul]

lemma vert_norm (i : Fin 3) : ‖vert i‖ = 1 := rootPoint_norm 3 i.val
lemma vert_ne_zero (i : Fin 3) : vert i ≠ 0 := rootPoint_ne_zero 3 i.val
lemma dir_norm (n : ℕ) (i : Fin 3) (j : ℕ) : ‖dir n i j‖ = 1 := by
  simp [dir, vert_norm, rootPoint_norm]
lemma dir_ne_zero (n : ℕ) (i : Fin 3) (j : ℕ) : dir n i j ≠ 0 := by
  simp [dir, vert_ne_zero, rootPoint_ne_zero]

lemma im_div_unit_eq {z u : ℂ} (hu : ‖u‖ = 1) :
    (z / u).im = z.im * u.re - z.re * u.im := by
  rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hu]
  simp [Complex.mul_im]
  ring

/-- Positive cone characterization of `openSector`. -/
lemma mem_openSector_iff_cone {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j : Fin n) (z : ℂ) :
    z ∈ openSector n i j ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        z - vert i = (a : ℂ) * dir n i j.val + (b : ℂ) * dir n i (j.val + 1) := by
  have hθ0 : 0 < 2 * Real.pi / n := by positivity
  have hθ1 : 2 * Real.pi / n < Real.pi := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hsin : 0 < Real.sin (2 * Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hstep : rootPoint n (j.val + 1) = rootPoint n j.val * rootPoint n 1 :=
    rootPoint_add n j.val 1
  have hr1 : rootPoint n 1 = Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) := by
    unfold rootPoint; congr 1; push_cast; ring
  have hr1_im : (rootPoint n 1).im = Real.sin (2 * Real.pi / n) := by
    rw [hr1, Complex.exp_ofReal_mul_I_im]
  have hr1_inv_im : ((rootPoint n 1)⁻¹).im = -Real.sin (2 * Real.pi / n) := by
    rw [hr1, ← Complex.exp_neg, show -((2 * Real.pi / n : ℝ) * Complex.I) =
      ((-(2 * Real.pi / n) : ℝ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  constructor
  · rintro ⟨h1, h2⟩
    set w := ((z - vert i) / vert i) / rootPoint n j.val
    have hw1 : 0 < w.im := h1
    have hw2 : (w / rootPoint n 1).im < 0 := by
      have : ((z - vert i) / vert i) / rootPoint n (j.val + 1) = w / rootPoint n 1 := by
        rw [hstep, ← div_div]
      rwa [← this]
    let b : ℝ := w.im / Real.sin (2 * Real.pi / n)
    let a : ℝ := -(w / rootPoint n 1).im / Real.sin (2 * Real.pi / n)
    have hb : 0 < b := div_pos hw1 hsin
    have ha : 0 < a := div_pos (neg_pos.mpr hw2) hsin
    refine ⟨a, b, ha, hb, ?_⟩
    have hw_eq : w = (a : ℂ) + (b : ℂ) * rootPoint n 1 := by
      have hre_r1 : (rootPoint n 1).re = Real.cos (2 * Real.pi / n) := by
        rw [hr1, Complex.exp_ofReal_mul_I_re]
      have him_div : (w / rootPoint n 1).im =
          w.im * Real.cos (2 * Real.pi / n) - w.re * Real.sin (2 * Real.pi / n) := by
        rw [im_div_unit_eq (rootPoint_norm n 1), hre_r1, hr1_im]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero, hre_r1, a, b, him_div]
        field_simp [hsin.ne']
        ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_add, zero_mul, add_zero, hr1_im, b]
        field_simp [hsin.ne']
    have hz : z - vert i = w * dir n i j.val := by
      simp only [w, dir]
      have h1' : vert i ≠ 0 := vert_ne_zero i
      have h2' : rootPoint n j.val ≠ 0 := rootPoint_ne_zero n j.val
      field_simp [h1', h2']
    rw [hz, hw_eq, add_mul, dir, dir, hstep]
    ring
  · rintro ⟨a, b, ha, hb, hz⟩
    have hv : vert i ≠ 0 := vert_ne_zero i
    have hrj : rootPoint n j.val ≠ 0 := rootPoint_ne_zero n j.val
    have hr1ne : rootPoint n 1 ≠ 0 := rootPoint_ne_zero n 1
    have hdiv1 : ((z - vert i) / vert i) / rootPoint n j.val =
        (a : ℂ) + (b : ℂ) * rootPoint n 1 := by
      rw [hz, dir, dir, hstep]
      field_simp [hv, hrj]
    have hdiv2 : ((z - vert i) / vert i) / rootPoint n (j.val + 1) =
        (a : ℂ) * (rootPoint n 1)⁻¹ + (b : ℂ) := by
      rw [hstep, ← div_div, hdiv1]
      field_simp [hr1ne]
    constructor
    · rw [hdiv1]
      simp [hr1_im]
      exact mul_pos hb hsin
    · rw [hdiv2]
      simp [hr1_inv_im]
      exact mul_pos ha hsin

lemma openSector_isOpen (n : ℕ) (i : Fin 3) (j : Fin n) : IsOpen (openSector n i j) := by
  have hc1 : Continuous (fun z : ℂ => (((z - vert i) / vert i) / rootPoint n j.val).im) := by
    fun_prop
  have hc2 : Continuous (fun z : ℂ => (((z - vert i) / vert i) / rootPoint n (j.val + 1)).im) := by
    fun_prop
  exact (isOpen_lt continuous_const hc1).inter (isOpen_lt hc2 continuous_const)

lemma openSector_convex {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j : Fin n) :
    Convex ℝ (openSector n i j) := by
  intro x hx y hy s t hs ht hst
  rw [mem_openSector_iff_cone hn] at hx hy ⊢
  obtain ⟨a1, b1, ha1, hb1, hx'⟩ := hx
  obtain ⟨a2, b2, ha2, hb2, hy'⟩ := hy
  refine ⟨s * a1 + t * a2, s * b1 + t * b2, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs'
    · simp at hst; rw [hst]; nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le hs with rfl | hs'
    · simp at hst; rw [hst]; nlinarith
    · nlinarith
  · have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    have : s • x + t • y - vert i = (s : ℂ) * (x - vert i) + (t : ℂ) * (y - vert i) := by
      simp only [Complex.real_smul]
      linear_combination vert i * hstC
    rw [this, hx', hy']
    push_cast
    ring

lemma openSector_nonempty {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j : Fin n) :
    (openSector n i j).Nonempty := by
  refine ⟨vert i + dir n i j.val + dir n i (j.val + 1), ?_⟩
  rw [mem_openSector_iff_cone hn]
  exact ⟨1, 1, one_pos, one_pos, by push_cast; ring⟩

/-- Angle in `[0, 2π)` of a nonzero complex number. -/
noncomputable def posArg (y : ℂ) : ℝ :=
  if 0 ≤ y.arg then y.arg else y.arg + 2 * Real.pi

lemma posArg_nonneg (y : ℂ) : 0 ≤ posArg y := by
  unfold posArg
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg y]

lemma posArg_lt_two_pi (y : ℂ) : posArg y < 2 * Real.pi := by
  unfold posArg
  split_ifs with h
  · linarith [Complex.arg_le_pi y, Real.pi_pos]
  · linarith [Complex.arg_le_pi y, Real.pi_pos]

lemma eq_norm_mul_exp_posArg (y : ℂ) :
    y = (‖y‖ : ℂ) * Complex.exp ((posArg y : ℝ) * Complex.I) := by
  unfold posArg
  split_ifs
  · exact (Complex.norm_mul_exp_arg_mul_I y).symm
  · rw [show ((y.arg + 2 * Real.pi : ℝ) * Complex.I) =
      (y.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (Complex.norm_mul_exp_arg_mul_I y).symm

lemma mem_openSector_iff_posArg {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j : Fin n) (z : ℂ) :
    z ∈ openSector n i j ↔
      z ≠ vert i ∧
        2 * Real.pi * j.val / n < posArg ((z - vert i) / vert i) ∧
        posArg ((z - vert i) / vert i) < 2 * Real.pi * (j.val + 1 : ℕ) / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj_lt : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hj1_le : ((j.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast j.isLt
  set y := (z - vert i) / vert i
  have hy_ne : y ≠ 0 ↔ z ≠ vert i := by
    simp [y, div_eq_zero_iff, sub_eq_zero, vert_ne_zero]
  constructor
  · intro hz
    have hzn : z ≠ vert i := by
      rintro rfl
      simp [openSector] at hz
    have hy0 : y ≠ 0 := hy_ne.mpr hzn
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set θ := posArg y
    have hθ0 : 0 ≤ θ := posArg_nonneg y
    have hθ2 : θ < 2 * Real.pi := posArg_lt_two_pi y
    have him (k : ℕ) : (y / rootPoint n k).im =
        ‖y‖ * Real.sin (θ - 2 * Real.pi * k / n) := by
      conv_lhs => rw [eq_norm_mul_exp_posArg y]
      unfold rootPoint
      rw [mul_div_assoc, ← Complex.exp_sub,
        show (θ : ℂ) * Complex.I - (2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) * Complex.I =
          ((θ - 2 * Real.pi * k / n : ℝ) * Complex.I) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    obtain ⟨h1, h2⟩ := hz
    change 0 < (y / rootPoint n j.val).im at h1
    change (y / rootPoint n (j.val + 1)).im < 0 at h2
    rw [him j.val] at h1
    rw [him (j.val + 1)] at h2
    have hs1 : 0 < Real.sin (θ - 2 * Real.pi * j.val / n) :=
      pos_of_mul_pos_right h1 hyn.le
    have hs2 : Real.sin (θ - 2 * Real.pi * (j.val + 1 : ℕ) / n) < 0 :=
      neg_of_mul_neg_right h2 hyn.le
    set α := θ - 2 * Real.pi * j.val / n
    set β := θ - 2 * Real.pi * (j.val + 1 : ℕ) / n
    have hαβ : β = α - 2 * Real.pi / n := by
      simp only [α, β]; push_cast; ring
    have hstep_pos : 0 < 2 * Real.pi / n := by positivity
    have hstep_lt : 2 * Real.pi / n < Real.pi := by
      rw [div_lt_iff₀ hn0]; nlinarith
    have hα_gt : -2 * Real.pi < α := by
      have : 2 * Real.pi * j.val / n < 2 * Real.pi := by
        rw [div_lt_iff₀ hn0]; nlinarith
      linarith
    have hα_lt : α < 2 * Real.pi := by
      have : 0 ≤ 2 * Real.pi * j.val / n := by positivity
      linarith
    have hβ_ge : -2 * Real.pi ≤ β := by
      have : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / n ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hn0]; nlinarith
      linarith
    have hα_pos : 0 < α := by
      by_contra hle
      push Not at hle
      by_cases hnegpi : α < -Real.pi
      · have hβ_le : β < -Real.pi := by linarith
        have hβ_gt : -2 * Real.pi < β := by
          rcases eq_or_lt_of_le hβ_ge with heq | hlt
          · rw [← heq] at hs2
            rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.sin_neg,
              Real.sin_two_pi] at hs2
            linarith
          · exact hlt
        have hpos : 0 < Real.sin β := by
          rw [← Real.sin_add_two_pi β]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
      · push Not at hnegpi
        have hnonpos : Real.sin α ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hnegpi
        linarith
    have hα_lt_pi : α < Real.pi := by
      by_contra hge
      push Not at hge
      have hnonpos : Real.sin α ≤ 0 := by
        rw [← Real.sin_sub_two_pi α]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      linarith
    have hβ_neg : β < 0 := by
      by_contra hge
      push Not at hge
      have hnonneg : 0 ≤ Real.sin β :=
        Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith)
      linarith
    exact ⟨hzn, by linarith, by linarith⟩
  · rintro ⟨hzn, hlo, hhi⟩
    have hy0 : y ≠ 0 := hy_ne.mpr hzn
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set θ := posArg y
    have him (k : ℕ) : (y / rootPoint n k).im =
        ‖y‖ * Real.sin (θ - 2 * Real.pi * k / n) := by
      conv_lhs => rw [eq_norm_mul_exp_posArg y]
      unfold rootPoint
      rw [mul_div_assoc, ← Complex.exp_sub,
        show (θ : ℂ) * Complex.I - (2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) * Complex.I =
          ((θ - 2 * Real.pi * k / n : ℝ) * Complex.I) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hstep_lt : 2 * Real.pi / n < Real.pi := by
      rw [div_lt_iff₀ hn0]; nlinarith
    have hdiff : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / n - 2 * Real.pi * j.val / n =
        2 * Real.pi / n := by push_cast; ring
    constructor
    · change 0 < (y / rootPoint n j.val).im
      rw [him j.val]
      exact mul_pos hyn (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · change (y / rootPoint n (j.val + 1)).im < 0
      rw [him (j.val + 1)]
      have hneg : Real.sin (θ - 2 * Real.pi * (j.val + 1 : ℕ) / n) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact mul_neg_of_pos_of_neg hyn hneg

lemma openSector_disjoint {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (openSector n i j₁) (openSector n i j₂) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  rw [mem_openSector_iff_posArg hn] at h1 h2
  have hn0 : (0 : ℝ) < n := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt : j₁.val < j₂.val ∨ j₂.val < j₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases hlt with h | h
  · have hle : ((j₁.val + 1 : ℕ) : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast h
    have : 2 * Real.pi * ((j₁.val + 1 : ℕ) : ℝ) / n ≤ 2 * Real.pi * j₂.val / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hn0.le
    linarith
  · have hle : ((j₂.val + 1 : ℕ) : ℝ) ≤ (j₁.val : ℝ) := by exact_mod_cast h
    have : 2 * Real.pi * ((j₂.val + 1 : ℕ) : ℝ) / n ≤ 2 * Real.pi * j₁.val / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hn0.le
    linarith

lemma mem_openRay_iff_posArg {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j : Fin n) (z : ℂ) :
    z ∈ openRay n i j ↔
      z ≠ vert i ∧ posArg ((z - vert i) / vert i) = 2 * Real.pi * j.val / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj_lt : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  set y := (z - vert i) / vert i
  constructor
  · rintro ⟨t, ht, hz⟩
    have hzn : z ≠ vert i := by
      intro h; rw [h] at hz
      have : (t : ℂ) * dir n i j.val = 0 := by linear_combination -hz
      rcases mul_eq_zero.mp this with h1 | h2
      · exact ht.ne' (Complex.ofReal_eq_zero.mp h1)
      · exact dir_ne_zero n i j.val h2
    refine ⟨hzn, ?_⟩
    have hy : y = (t : ℂ) * rootPoint n j.val := by
      simp only [y, hz, dir]
      have hv := vert_ne_zero i
      field_simp [hv]
      ring
    have hyn : ‖y‖ = t := by
      rw [hy, norm_mul, Complex.norm_of_nonneg ht.le, rootPoint_norm, mul_one]
    have hexp : Complex.exp ((posArg y : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * j.val / n : ℝ) * Complex.I) := by
      have h1 := eq_norm_mul_exp_posArg y
      rw [hyn] at h1
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      apply mul_left_cancel₀ htC
      rw [← h1, hy]
      rfl
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hreal : posArg y = 2 * Real.pi * j.val / n + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        mul_one, mul_zero, zero_mul, add_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat,
        Complex.mul_re] at this
      linarith
    have h0 : 0 ≤ posArg y := posArg_nonneg y
    have h2 : posArg y < 2 * Real.pi := posArg_lt_two_pi y
    have hlo : 0 ≤ 2 * Real.pi * j.val / n := by positivity
    have hhi : 2 * Real.pi * j.val / n < 2 * Real.pi := by
      rw [div_lt_iff₀ hn0]; nlinarith
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hk0] at hreal; simp at hreal; exact hreal
  · rintro ⟨hzn, harg⟩
    have hy0 : y ≠ 0 := by
      simp [y, div_eq_zero_iff, sub_eq_zero, vert_ne_zero, hzn]
    refine ⟨‖y‖, norm_pos_iff.mpr hy0, ?_⟩
    have h1 := eq_norm_mul_exp_posArg y
    rw [harg] at h1
    change y = (‖y‖ : ℂ) * rootPoint n j.val at h1
    have hv := vert_ne_zero i
    have hsub : z - vert i = (‖y‖ : ℂ) * dir n i j.val := by
      have hyz : z - vert i = y * vert i := by simp only [y]; rw [div_mul_cancel₀ _ hv]
      rw [hyz]
      conv_lhs => rw [h1]
      simp only [dir]
      ring
    linear_combination hsub

lemma compl_closedFan_eq_iUnion {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) :
    (closedFan n i)ᶜ = ⋃ j : Fin n, openSector n i j := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  ext z
  simp only [Set.mem_compl_iff, closedFan, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion, not_or, not_exists]
  constructor
  · rintro ⟨hzn, hnr⟩
    set θ := posArg ((z - vert i) / vert i)
    have hθ0 : 0 ≤ θ := posArg_nonneg _
    have hθ2 : θ < 2 * Real.pi := posArg_lt_two_pi _
    let jval := ⌊θ * n / (2 * Real.pi)⌋₊
    have hj_lt : jval < n := by
      rw [Nat.floor_lt (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    refine ⟨⟨jval, hj_lt⟩, ?_⟩
    rw [mem_openSector_iff_posArg hn]
    have hle : (jval : ℝ) ≤ θ * n / (2 * Real.pi) := Nat.floor_le (by positivity)
    have hlt : θ * n / (2 * Real.pi) < ((jval + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (θ * n / (2 * Real.pi))
    have hle' : 2 * Real.pi * jval / n ≤ θ := by
      rw [div_le_iff₀ hn0]
      rw [le_div_iff₀ (by positivity)] at hle
      linarith
    have hlt' : θ < 2 * Real.pi * ((jval + 1 : ℕ) : ℝ) / n := by
      rw [lt_div_iff₀ hn0]
      rw [div_lt_iff₀ (by positivity)] at hlt
      linarith
    have hne : θ ≠ 2 * Real.pi * jval / n := by
      intro heq
      exact hnr ⟨jval, hj_lt⟩ ((mem_openRay_iff_posArg hn i ⟨jval, hj_lt⟩ z).mpr ⟨hzn, heq⟩)
    exact ⟨hzn, lt_of_le_of_ne hle' hne.symm, hlt'⟩
  · rintro ⟨j, hj⟩
    rw [mem_openSector_iff_posArg hn] at hj
    refine ⟨hj.1, fun k hk => ?_⟩
    rw [mem_openRay_iff_posArg hn] at hk
    have hlt1 : 2 * Real.pi * j.val / n < 2 * Real.pi * k.val / n := by linarith [hj.2.1, hk.2]
    have hlt2 : 2 * Real.pi * k.val / n < 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / n := by
      linarith [hj.2.2, hk.2]
    have hk1 : (j.val : ℝ) < (k.val : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hn0] at hlt1
      exact lt_of_mul_lt_mul_left hlt1 (by positivity)
    have hk2 : (k.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hn0] at hlt2
      exact lt_of_mul_lt_mul_left hlt2 (by positivity)
    have : j.val < k.val := by exact_mod_cast hk1
    have : k.val < j.val + 1 := by exact_mod_cast hk2
    omega

/-- Section 2: `card_F3_eq_regionCount` -/
def F3 (n : ℕ) : Type :=
  {f : Fin 3 → Fin n // ∃ z : ℂ, ∀ i : Fin 3, z ∈ openSector n i (f i)}

lemma sum_inv_vert : (vert 0)⁻¹ + (vert 1)⁻¹ + (vert 2)⁻¹ = 0 := by
  have hω : rootPoint 3 1 ^ 3 = 1 := by
    have : rootPoint 3 1 ^ 3 = rootPoint 3 3 := by
      rw [pow_succ, pow_succ, pow_one, ← rootPoint_add, ← rootPoint_add]
    rw [this, rootPoint_self (by decide)]
  have hne : rootPoint 3 1 ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    unfold rootPoint at him
    rw [show (2 * Real.pi * (1 : ℕ) / (3 : ℕ) : ℝ) = 2 * Real.pi / 3 by norm_num,
      Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hsum : 1 + rootPoint 3 1 + rootPoint 3 2 = 0 := by
    have h2 : rootPoint 3 2 = rootPoint 3 1 ^ 2 := by
      rw [sq, ← rootPoint_add]
    rw [h2]
    have hfac : (rootPoint 3 1 - 1) * (1 + rootPoint 3 1 + rootPoint 3 1 ^ 2) = 0 := by
      linear_combination hω
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have h0 : (vert 0)⁻¹ = 1 := by simp [vert, rootPoint_zero]
  have h1 : (vert 1)⁻¹ = rootPoint 3 2 := by
    apply inv_eq_of_mul_eq_one_right
    change rootPoint 3 1 * rootPoint 3 2 = 1
    rw [← rootPoint_add, rootPoint_self (by decide)]
  have h2 : (vert 2)⁻¹ = rootPoint 3 1 := by
    apply inv_eq_of_mul_eq_one_right
    change rootPoint 3 2 * rootPoint 3 1 = 1
    rw [← rootPoint_add, rootPoint_self (by decide)]
  rw [h0, h1, h2]
  linear_combination hsum

lemma card_F3_eq_regionCount {n : ℕ} (hn : 3 ≤ n) :
    (Nat.card (F3 n) : ℤ) = regionCount n := by
  classical
  have hreg := OMA.R_oeis_a338122_R1.regions_by_sectors.1 n (by omega)
  rw [hreg]
  let S : Finset (Fin 3 → Fin n) :=
    Finset.univ.filter (fun f => ∃ z : ℂ, ∀ i : Fin 3, z ∈ openSector n i (f i))
  let T : Finset (Fin 3 → Fin n) :=
    Finset.univ.filter (fun f => (f 0 ≤ f 1 ∧ f 0 < f 2) ∧
      ∃ z : ℂ, ∀ i : Fin 3, z ∈ openSector n i (f i))
  have hcardF3 : Nat.card (F3 n) = S.card := by
    unfold F3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcardT : Nat.card {f : Fin 3 → Fin n //
      (f 0 ≤ f 1 ∧ f 0 < f 2) ∧ ∃ z : ℂ, ∀ i : Fin 3,
        let y := (z - rootPoint 3 i) / rootPoint 3 i
        0 < (y / rootPoint n (f i)).im ∧ (y / rootPoint n ((f i).val + 1)).im < 0} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  dsimp only at *
  rw [hcardF3, hcardT]
  -- Partition S into constant triples and non-constant triples
  let Sc := S.filter (fun f => f 0 = f 1 ∧ f 1 = f 2)
  let Snc := S.filter (fun f => ¬ (f 0 = f 1 ∧ f 1 = f 2))
  have hS_split : S.card = Snc.card + Sc.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not _).symm
  -- Rotation invariance of S
  let rot : (Fin 3 → Fin n) → (Fin 3 → Fin n) := fun f i =>
    match i with
    | ⟨0, _⟩ => f 1
    | ⟨1, _⟩ => f 2
    | ⟨2, _⟩ => f 0
  have hrot_mem : ∀ {f}, f ∈ S → rot f ∈ S := by
    intro f hf
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    obtain ⟨z, hz⟩ := hf
    refine ⟨z * (rootPoint 3 1)⁻¹, fun i => ?_⟩
    have hv_rot : ∀ (a b : Fin 3), vert b = vert a * rootPoint 3 1 →
        (z * (rootPoint 3 1)⁻¹ - vert a) / vert a = (z - vert b) / vert b := by
      intro a b hmul
      rw [hmul]
      have h1 := vert_ne_zero a
      have h2 := rootPoint_ne_zero 3 1
      field_simp [h1, h2]
    have hm01 : vert 1 = vert 0 * rootPoint 3 1 := by simp [vert, rootPoint_zero]
    have hm12 : vert 2 = vert 1 * rootPoint 3 1 := by
      change rootPoint 3 (1 + 1) = rootPoint 3 1 * rootPoint 3 1; exact rootPoint_add 3 1 1
    have hm20 : vert 0 = vert 2 * rootPoint 3 1 := by
      change rootPoint 3 0 = rootPoint 3 2 * rootPoint 3 1
      rw [← rootPoint_add, rootPoint_zero, rootPoint_self (by decide)]
    fin_cases i
    · change z * (rootPoint 3 1)⁻¹ ∈ openSector n 0 (f 1)
      simpa [openSector, hv_rot 0 1 hm01] using hz 1
    · change z * (rootPoint 3 1)⁻¹ ∈ openSector n 1 (f 2)
      simpa [openSector, hv_rot 1 2 hm12] using hz 2
    · change z * (rootPoint 3 1)⁻¹ ∈ openSector n 2 (f 0)
      simpa [openSector, hv_rot 2 0 hm20] using hz 0
  -- Bijection Fin 3 × T ≃ Snc via (k, f) ↦ rot^[k] f
  have hSnc : Snc.card = 3 * T.card := by
    let φ : Fin 3 × (Fin 3 → Fin n) → (Fin 3 → Fin n) := fun p =>
      match p.1 with
      | ⟨0, _⟩ => p.2
      | ⟨1, _⟩ => rot p.2
      | ⟨2, _⟩ => rot (rot p.2)
    have hcard_prod : ((Finset.univ : Finset (Fin 3)) ×ˢ T).card = 3 * T.card := by
      simp [Finset.card_product]
    rw [← hcard_prod]
    symm
    refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
    · intro ⟨k, f⟩ hp
      have hp' := (Finset.mem_product.mp hp).2
      have hfT := (Finset.mem_filter.mp hp').2
      have hfS : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfT.2⟩
      have hnc : ¬ (f 0 = f 1 ∧ f 1 = f 2) := by
        rintro ⟨h01, h12⟩; exact (ne_of_lt hfT.1.2) (h01.trans h12)
      fin_cases k
      · exact Finset.mem_filter.mpr ⟨hfS, hnc⟩
      · refine Finset.mem_filter.mpr ⟨hrot_mem hfS, ?_⟩
        rintro ⟨h1, h2⟩
        dsimp only [φ, rot] at h1 h2
        exact hnc ⟨(h1.trans h2).symm, h1⟩
      · refine Finset.mem_filter.mpr ⟨hrot_mem (hrot_mem hfS), ?_⟩
        rintro ⟨h1, h2⟩
        dsimp only [φ, rot] at h1 h2
        exact hnc ⟨h2, (h1.trans h2).symm⟩
    · intro ⟨k1, f1⟩ hp1 ⟨k2, f2⟩ hp2 heq
      have h1T := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).2).2.1
      have h2T := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).2.1
      have h1_01 : (f1 0).val ≤ (f1 1).val := h1T.1
      have h1_02 : (f1 0).val < (f1 2).val := h1T.2
      have h2_01 : (f2 0).val ≤ (f2 1).val := h2T.1
      have h2_02 : (f2 0).val < (f2 2).val := h2T.2
      have hk : k1 = k2 := by
        fin_cases k1 <;> fin_cases k2 <;> try rfl
        all_goals
          exfalso
          have e0 := congrArg Fin.val (congrFun heq 0)
          have e1 := congrArg Fin.val (congrFun heq 1)
          have e2 := congrArg Fin.val (congrFun heq 2)
          change _ = _ at e0 e1 e2
          simp only [φ, rot] at e0 e1 e2
          omega
      subst hk
      have hf_eq : f1 = f2 := by
        ext i
        have e0 := congrArg Fin.val (congrFun heq 0)
        have e1 := congrArg Fin.val (congrFun heq 1)
        have e2 := congrArg Fin.val (congrFun heq 2)
        fin_cases k1 <;> fin_cases i <;> simpa [φ, rot] using ‹_›
      rw [hf_eq]
    · intro g hg
      simp only [Snc, Finset.mem_filter] at hg
      obtain ⟨hgS, hnc⟩ := hg
      by_cases h0 : g 0 ≤ g 1 ∧ g 0 < g 2
      · refine ⟨(0, g), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, (Finset.mem_filter.mp hgS).2⟩⟩, rfl⟩
      · by_cases h1 : g 1 ≤ g 2 ∧ g 1 < g 0
        · refine ⟨(2, rot g), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1.1, h1.2⟩,
              (Finset.mem_filter.mp (hrot_mem hgS)).2⟩⟩, ?_⟩
          ext i; fin_cases i <;> rfl
        · have h2 : g 2 ≤ g 0 ∧ g 2 < g 1 := by
            by_contra hc
            have hlt1 : g 0 ≤ g 1 ∨ g 1 < g 0 := le_or_gt _ _
            have hlt2 : g 1 ≤ g 2 ∨ g 2 < g 1 := le_or_gt _ _
            have hlt3 : g 2 ≤ g 0 ∨ g 0 < g 2 := le_or_gt _ _
            have : g 0 = g 1 ∧ g 1 = g 2 := by
              constructor <;> apply Fin.ext <;> omega
            exact hnc this
          refine ⟨(1, rot (rot g)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h2.1, h2.2⟩,
              (Finset.mem_filter.mp (hrot_mem (hrot_mem hgS))).2⟩⟩, ?_⟩
          ext i; fin_cases i <;> rfl
  -- Constant triples Sc: card is n % 2
  have hSc : Sc.card = n % 2 := by
    have hconst_iff : ∀ j : Fin n,
        (fun _ : Fin 3 => j) ∈ Sc ↔ n % 2 = 1 ∧ j.val = n / 2 := by
      intro j
      simp only [Sc, S, Finset.mem_filter, Finset.mem_univ, true_and, and_self, and_true]
      constructor
      · rintro ⟨z, hz⟩
        -- Average of y_i = (z - vert i) / vert i is -1
        have havg : ((z - vert 0) / vert 0 + (z - vert 1) / vert 1 + (z - vert 2) / vert 2) / 3 =
            (-1 : ℂ) := by
          have h0 := vert_ne_zero 0
          have h1 := vert_ne_zero 1
          have h2 := vert_ne_zero 2
          have hs := sum_inv_vert
          have heq : (z - vert 0) / vert 0 + (z - vert 1) / vert 1 + (z - vert 2) / vert 2 =
              z * ((vert 0)⁻¹ + (vert 1)⁻¹ + (vert 2)⁻¹) - 3 := by
            field_simp [h0, h1, h2]; ring
          rw [heq, hs]; ring
        have h1 : 0 < ((-1 : ℂ) / rootPoint n j.val).im := by
          have ha := (hz 0).1; have hb := (hz 1).1; have hc := (hz 2).1
          have hdiv : ((z - vert 0) / vert 0 + (z - vert 1) / vert 1 + (z - vert 2) / vert 2) / 3 /
              rootPoint n j.val =
              ((z - vert 0) / vert 0 / rootPoint n j.val +
               (z - vert 1) / vert 1 / rootPoint n j.val +
               (z - vert 2) / vert 2 / rootPoint n j.val) / 3 := by ring
          rw [← havg, hdiv, Complex.div_ofNat_im, Complex.add_im, Complex.add_im]
          linarith
        have h2 : ((-1 : ℂ) / rootPoint n (j.val + 1)).im < 0 := by
          have ha := (hz 0).2; have hb := (hz 1).2; have hc := (hz 2).2
          have hdiv : ((z - vert 0) / vert 0 + (z - vert 1) / vert 1 + (z - vert 2) / vert 2) / 3 /
              rootPoint n (j.val + 1) =
              ((z - vert 0) / vert 0 / rootPoint n (j.val + 1) +
               (z - vert 1) / vert 1 / rootPoint n (j.val + 1) +
               (z - vert 2) / vert 2 / rootPoint n (j.val + 1)) / 3 := by ring
          rw [← havg, hdiv, Complex.div_ofNat_im, Complex.add_im, Complex.add_im]
          linarith
        -- That means 0 ∈ openSector n 0 j!
        have h0mem : (0 : ℂ) ∈ openSector n 0 j := by
          simpa [openSector, vert, rootPoint_zero] using And.intro h1 h2
        rw [mem_openSector_iff_posArg hn] at h0mem
        have harg_neg1 : posArg (((0 : ℂ) - vert 0) / vert 0) = Real.pi := by
          simp [vert, rootPoint_zero, posArg, Complex.arg_neg_one, Real.pi_pos.le]
        rw [harg_neg1] at h0mem
        have hn0 : (0 : ℝ) < n := by positivity
        have hpi : 0 < Real.pi := Real.pi_pos
        have hlo : (2 * j.val : ℝ) < n := by
          have := h0mem.2.1
          rw [div_lt_iff₀ hn0] at this
          nlinarith
        have hhi : (n : ℝ) < 2 * ((j.val + 1 : ℕ) : ℝ) := by
          have := h0mem.2.2
          rw [lt_div_iff₀ hn0] at this
          nlinarith
        have hlo' : 2 * j.val < n := by exact_mod_cast hlo
        have hhi' : n < 2 * (j.val + 1) := by exact_mod_cast hhi
        omega
      · rintro ⟨hodd, hj⟩
        refine ⟨0, fun i => ?_⟩
        rw [mem_openSector_iff_posArg hn]
        have harg : posArg (((0 : ℂ) - vert i) / vert i) = Real.pi := by
          have hv := vert_ne_zero i
          have : ((0 : ℂ) - vert i) / vert i = -1 := by rw [zero_sub, neg_div, div_self hv]
          rw [this]
          simp [posArg, Complex.arg_neg_one, Real.pi_pos.le]
        rw [harg]
        have hn0 : (0 : ℝ) < n := by positivity
        have hpi : 0 < Real.pi := Real.pi_pos
        refine ⟨(vert_ne_zero i).symm, ?_, ?_⟩
        · rw [div_lt_iff₀ hn0]
          have : (2 * j.val : ℝ) < n := by exact_mod_cast (show 2 * j.val < n by omega)
          nlinarith
        · rw [lt_div_iff₀ hn0]
          have : (n : ℝ) < 2 * ((j.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show n < 2 * (j.val + 1) by omega)
          nlinarith
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · rw [heven, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hf' := Finset.mem_filter.mp hf
      have heq : f = fun _ => f 0 := by
        ext i; fin_cases i
        · rfl
        · exact congrArg Fin.val hf'.2.1.symm
        · exact congrArg Fin.val (hf'.2.1.trans hf'.2.2).symm
      rw [heq] at hf
      have := (hconst_iff (f 0)).mp hf
      omega
    · rw [hodd]
      have hjlt : n / 2 < n := by omega
      have hSc_eq : Sc = {fun _ : Fin 3 => (⟨n / 2, hjlt⟩ : Fin n)} := by
        ext f
        simp only [Finset.mem_singleton]
        constructor
        · intro hf
          have hf' := Finset.mem_filter.mp hf
          have heq : f = fun _ => f 0 := by
            ext i; fin_cases i
            · rfl
            · exact congrArg Fin.val hf'.2.1.symm
            · exact congrArg Fin.val (hf'.2.1.trans hf'.2.2).symm
          rw [heq] at hf ⊢
          have hj := ((hconst_iff (f 0)).mp hf).2
          ext i; exact hj
        · rintro rfl
          exact (hconst_iff ⟨n / 2, hjlt⟩).mpr ⟨hodd, rfl⟩
      rw [hSc_eq, Finset.card_singleton]
  rw [hS_split, hSnc, hSc]
  push_cast
  ring

/-- Section 3: Unified master lemma for affine lines crossing disjoint open convex sets. -/
lemma affine_convex_partition_card {α : Type*} [Fintype α] [DecidableEq α]
    (p v : ℂ) (I : Set ℝ) (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conn : I.OrdConnected)
    (U : α → Set ℂ) (hU_open : ∀ a, IsOpen (U a)) (hU_conv : ∀ a, Convex ℝ (U a))
    (hU_disj : ∀ a b, a ≠ b → Disjoint (U a) (U b))
    (P : Finset ℝ) (hP_sub : ∀ x ∈ P, x ∈ I)
    (hcov : ∀ x ∈ I, (∃ a, p + (x : ℂ) * v ∈ U a) ↔ x ∉ P) :
    (Finset.univ.filter (fun a : α => ∃ x ∈ I, p + (x : ℂ) * v ∈ U a)).card = 1 + P.card := by
  classical
  -- Strong induction on P.card
  suffices h : ∀ k : ℕ, ∀ (I : Set ℝ) (P : Finset ℝ),
      P.card = k → I.Nonempty → IsOpen I → I.OrdConnected →
      (∀ x ∈ P, x ∈ I) →
      (∀ x ∈ I, (∃ a, p + (x : ℂ) * v ∈ U a) ↔ x ∉ P) →
      (Finset.univ.filter (fun a : α => ∃ x ∈ I, p + (x : ℂ) * v ∈ U a)).card = 1 + P.card by
    exact h P.card I P rfl hI_ne hI_open hI_conn hP_sub hcov
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro I P hcard hIne hIopen hIconn hPsub hcov'
    let L : ℝ → ℂ := fun x => p + (x : ℂ) * v
    have hL_cont : Continuous L := by fun_prop
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · -- Base case: P = ∅
      obtain ⟨x₀, hx₀⟩ := hIne
      have hex : ∃ a, L x₀ ∈ U a := (hcov' x₀ hx₀).mpr (by simp)
      obtain ⟨a₀, ha₀⟩ := hex
      have hsub : ∀ x ∈ I, L x ∈ U a₀ := by
        intro x hx
        have hIpre : IsPreconnected I := hIconn.isPreconnected
        have hLIpre : IsPreconnected (L '' I) := hIpre.image L hL_cont.continuousOn
        let V : Set ℂ := ⋃ b : {b : α // b ≠ a₀}, U b.val
        have hVopen : IsOpen V := isOpen_iUnion (fun b => hU_open b.val)
        have hcov_LI : L '' I ⊆ U a₀ ∪ V := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨a, ha⟩ := (hcov' y hy).mpr (by simp)
          by_cases heq : a = a₀
          · exact Or.inl (heq ▸ ha)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨a, heq⟩, ha⟩)
        have hdisj_UV : Disjoint (U a₀) V := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          obtain ⟨⟨b, hb⟩, hzb⟩ := Set.mem_iUnion.mp hz2
          exact Set.disjoint_left.mp (hU_disj a₀ b hb.symm) hz1 hzb
        by_contra hnot
        have hxV : L x ∈ V := (hcov_LI ⟨x, hx, rfl⟩).resolve_left hnot
        have hne1 : (L '' I ∩ U a₀).Nonempty := ⟨L x₀, ⟨x₀, hx₀, rfl⟩, ha₀⟩
        have hne2 : (L '' I ∩ V).Nonempty := ⟨L x, ⟨x, hx, rfl⟩, hxV⟩
        have hinter := hLIpre (U a₀) V (hU_open a₀) hVopen hcov_LI hne1 hne2
        obtain ⟨z, _, hz1, hz2⟩ := hinter
        exact Set.disjoint_left.mp hdisj_UV hz1 hz2
      have hfilt : Finset.univ.filter (fun a : α => ∃ x ∈ I, L x ∈ U a) = {a₀} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨x, hx, hxa⟩
          by_contra hne
          exact Set.disjoint_left.mp (hU_disj a a₀ hne) hxa (hsub x hx)
        · rintro rfl
          exact ⟨x₀, hx₀, ha₀⟩
      rw [hfilt, Finset.card_singleton, Finset.card_empty]
    · -- Inductive step: split at some x₀ ∈ P
      obtain ⟨x₀, hx₀P⟩ := hPne
      have hx₀I : x₀ ∈ I := hPsub x₀ hx₀P
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIopen x₀ hx₀I
      let I₁ : Set ℝ := I ∩ Set.Iio x₀
      let I₂ : Set ℝ := I ∩ Set.Ioi x₀
      let P₁ : Finset ℝ := P.filter (· < x₀)
      let P₂ : Finset ℝ := P.filter (x₀ < ·)
      have hI₁ne : I₁.Nonempty := ⟨x₀ - ε / 2, hball (by rw [Metric.mem_ball, Real.dist_eq, show x₀ - ε / 2 - x₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]; linarith), by change x₀ - ε / 2 < x₀; linarith⟩
      have hI₂ne : I₂.Nonempty := ⟨x₀ + ε / 2, hball (by rw [Metric.mem_ball, Real.dist_eq, show x₀ + ε / 2 - x₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]; linarith), by change x₀ < x₀ + ε / 2; linarith⟩
      have hI₁open : IsOpen I₁ := hIopen.inter isOpen_Iio
      have hI₂open : IsOpen I₂ := hIopen.inter isOpen_Ioi
      have hI₁conn : I₁.OrdConnected := hIconn.inter Set.ordConnected_Iio
      have hI₂conn : I₂.OrdConnected := hIconn.inter Set.ordConnected_Ioi
      have hP_disj : Disjoint P₁ P₂ := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [P₁, P₂, Finset.mem_filter] at h1 h2
        linarith
      have hx₀_not_u : x₀ ∉ P₁ ∪ P₂ := by
        simp [P₁, P₂]
      have hP_eq : P = insert x₀ (P₁ ∪ P₂) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, P₁, P₂, Finset.mem_filter]
        constructor
        · intro hx
          rcases lt_trichotomy x x₀ with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hx, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx, hgt⟩)
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
          · exact hx₀P
          · exact hx
          · exact hx
      have hcards : P.card = 1 + P₁.card + P₂.card := by
        rw [hP_eq, Finset.card_insert_of_notMem hx₀_not_u, Finset.card_union_of_disjoint hP_disj]
        omega
      have hcov₁ : ∀ x ∈ I₁, (∃ a, L x ∈ U a) ↔ x ∉ P₁ := by
        intro x ⟨hxI, hxlt⟩
        change x < x₀ at hxlt
        rw [hcov' x hxI]
        simp only [P₁, Finset.mem_filter, hxlt, and_true]
      have hcov₂ : ∀ x ∈ I₂, (∃ a, L x ∈ U a) ↔ x ∉ P₂ := by
        intro x ⟨hxI, hxgt⟩
        change x₀ < x at hxgt
        rw [hcov' x hxI]
        simp only [P₂, Finset.mem_filter, hxgt, and_true]
      have hIH₁ := ih P₁.card (by omega) I₁ P₁ rfl hI₁ne hI₁open hI₁conn
        (fun x hx => ⟨hPsub x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hcov₁
      have hIH₂ := ih P₂.card (by omega) I₂ P₂ rfl hI₂ne hI₂open hI₂conn
        (fun x hx => ⟨hPsub x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hcov₂
      let A := Finset.univ.filter (fun a : α => ∃ x ∈ I, L x ∈ U a)
      let A₁ := Finset.univ.filter (fun a : α => ∃ x ∈ I₁, L x ∈ U a)
      let A₂ := Finset.univ.filter (fun a : α => ∃ x ∈ I₂, L x ∈ U a)
      have hA_eq : A = A₁ ∪ A₂ := by
        ext a
        simp only [A, A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hxI, hxa⟩
          have hxne : x ≠ x₀ := by
            rintro rfl
            exact ((hcov' x hx₀I).mp ⟨a, hxa⟩) hx₀P
          rcases lt_or_gt_of_ne hxne with hlt | hgt
          · exact Or.inl ⟨x, ⟨hxI, hlt⟩, hxa⟩
          · exact Or.inr ⟨x, ⟨hxI, hgt⟩, hxa⟩
        · rintro (⟨x, ⟨hxI, _⟩, hxa⟩ | ⟨x, ⟨hxI, _⟩, hxa⟩) <;> exact ⟨x, hxI, hxa⟩
      have hA_disj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨x₁, ⟨_, hx₁⟩, hLx₁⟩ := h1
        obtain ⟨x₂, ⟨_, hx₂⟩, hLx₂⟩ := h2
        change x₁ < x₀ at hx₁
        change x₀ < x₂ at hx₂
        have hdiff : 0 < x₂ - x₁ := by linarith
        let s : ℝ := (x₂ - x₀) / (x₂ - x₁)
        let t : ℝ := (x₀ - x₁) / (x₂ - x₁)
        have hs : 0 ≤ s := div_nonneg (by linarith) hdiff.le
        have ht : 0 ≤ t := div_nonneg (by linarith) hdiff.le
        have hst : s + t = 1 := by simp only [s, t]; field_simp [hdiff.ne']; ring
        have hcomb : s • L x₁ + t • L x₂ = L x₀ := by
          simp only [L, Complex.real_smul]
          have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
          have hxC : (s : ℂ) * (x₁ : ℂ) + (t : ℂ) * (x₂ : ℂ) = (x₀ : ℂ) := by
            have : s * x₁ + t * x₂ = x₀ := by simp only [s, t]; field_simp [hdiff.ne']; ring
            exact_mod_cast this
          linear_combination p * hstC + v * hxC
        have hLx₀ : L x₀ ∈ U a := hcomb ▸ hU_conv a hLx₁ hLx₂ hs ht hst
        exact ((hcov' x₀ hx₀I).mp ⟨a, hLx₀⟩) hx₀P
      have hA1c : A₁.card = 1 + P₁.card := hIH₁
      have hA2c : A₂.card = 1 + P₂.card := hIH₂
      change A.card = 1 + P.card
      rw [hA_eq, Finset.card_union_of_disjoint hA_disj, hA1c, hA2c]
      omega

/-- Lemma B1: If `vert i ∈ U` and `U` is open, all `n` sectors meet `U`. -/
lemma convex_fan_card_mem {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) {U : Set ℂ}
    (hU_open : IsOpen U) (hmem : vert i ∈ U) :
    (Finset.univ.filter (fun j : Fin n => (U ∩ openSector n i j).Nonempty)).card = n := by
  classical
  have hall : Finset.univ.filter (fun j : Fin n => (U ∩ openSector n i j).Nonempty) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (vert i) hmem
    let w := dir n i j.val + dir n i (j.val + 1)
    have hw_norm : ‖w‖ ≤ 2 := by
      calc ‖w‖ ≤ ‖dir n i j.val‖ + ‖dir n i (j.val + 1)‖ := norm_add_le _ _
        _ = 2 := by rw [dir_norm, dir_norm]; norm_num
    let t : ℝ := ε / 4
    have ht : 0 < t := by positivity
    refine ⟨vert i + (t : ℂ) * w, ?_, ?_⟩
    · apply hball
      rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg ht.le]
      dsimp only [t]
      nlinarith
    · rw [mem_openSector_iff_cone hn]
      refine ⟨t, t, ht, ht, ?_⟩
      simp only [w]
      ring
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- Lemma B2: If `U` is nonempty, open, convex, and `vert i ∉ U`, then
`#{j | U meets sector j} = 1 + #{j | U meets openRay j}`. -/
lemma convex_fan_card_not_mem {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) {U : Set ℂ}
    (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hnot : vert i ∉ U) :
    (Finset.univ.filter (fun j : Fin n => (U ∩ openSector n i j).Nonempty)).card =
      1 + (Finset.univ.filter (fun j : Fin n => (U ∩ openRay n i j).Nonempty)).card := by
  classical
  -- Separating hyperplane via geometric Hahn-Banach
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hU_conv hU_open hnot
  let w : ℂ := ⟨f Complex.I, f 1⟩
  have hfw : ∀ q : ℂ, (q * w).im = f q := by
    intro q
    have hq : q = q.re • (1 : ℂ) + q.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_rhs => rw [hq]
    rw [map_add, map_smul, map_smul]
    simp [w, Complex.mul_im, smul_eq_mul]
  have hU_pos : ∀ z ∈ U, 0 < ((z - vert i) * w).im := by
    intro z hz
    rw [hfw, map_sub]
    linarith [hf z hz]
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨z, hz⟩ := hU_ne
    have := hU_pos z hz
    rw [hw0, mul_zero, Complex.zero_im] at this
    linarith
  let φ : ℂ → ℝ := fun q => -q.re / q.im
  let I : Set ℝ := (fun z => φ ((z - vert i) * w)) '' U
  have hI_ne : I.Nonempty := hU_ne.image _
  have hI_open : IsOpen I := by
    rw [Metric.isOpen_iff]
    rintro x ⟨z, hzU, rfl⟩
    set q := (z - vert i) * w
    have hqim : 0 < q.im := hU_pos z hzU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨ε * ‖w‖ / q.im, by positivity, ?_⟩
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    let δ : ℝ := -(y - φ q) * q.im
    have hδ : |δ| < ε * ‖w‖ := by
      simp only [δ, abs_mul, abs_neg, abs_of_pos hqim]
      rwa [lt_div_iff₀ hqim] at hy
    let z' : ℂ := z + (δ : ℂ) / w
    have hz'U : z' ∈ U := by
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq, show z' - z = (δ : ℂ) / w by simp [z'], norm_div,
        Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ hwn]
      exact hδ
    refine ⟨z', hz'U, ?_⟩
    have hq' : (z' - vert i) * w = q + (δ : ℂ) := by
      simp only [z', q]
      rw [add_sub_right_comm, add_mul, div_mul_cancel₀ _ hw_ne]
    dsimp only
    rw [hq']
    simp only [φ, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero, δ]
    field_simp [hqim.ne']
    ring
  have hI_conn : I.OrdConnected := by
    have hcont : ContinuousOn (fun z => φ ((z - vert i) * w)) U := by
      intro z hz
      have hqim : ((z - vert i) * w).im ≠ 0 := (hU_pos z hz).ne'
      exact ((Continuous.continuousAt (by fun_prop : Continuous fun z : ℂ => -((z - vert i) * w).re)).div
        (Continuous.continuousAt (by fun_prop : Continuous fun z : ℂ => ((z - vert i) * w).im))
        hqim).continuousWithinAt
    exact (hU_conv.isPreconnected.image _ hcont).ordConnected
  -- Affine line L(x) = vert i + ((-x + I) / w) = (vert i + I / w) + x * (-1 / w)
  let p0 : ℂ := vert i + Complex.I / w
  let v0 : ℂ := -(1 / w)
  have hL_eq : ∀ x : ℝ, p0 + (x : ℂ) * v0 = vert i + ((-(x : ℂ) + Complex.I) / w) := by
    intro x; simp only [p0, v0]; field_simp [hw_ne]; ring
  have hL_scale : ∀ z ∈ U, ∃ c : ℝ, 0 < c ∧
      z - vert i = (c : ℂ) * (p0 + (φ ((z - vert i) * w) : ℂ) * v0 - vert i) := by
    intro z hz
    set q := (z - vert i) * w
    have hqim : 0 < q.im := hU_pos z hz
    refine ⟨q.im, hqim, ?_⟩
    rw [hL_eq, add_sub_cancel_left]
    have hq_decomp : q = (q.im : ℂ) * (-(φ q : ℂ) + Complex.I) := by
      apply Complex.ext
      · simp only [φ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.neg_re, Complex.I_re, Complex.add_im, Complex.neg_im, Complex.I_im,
          add_zero, neg_zero, zero_mul, sub_zero]
        rw [neg_div, neg_neg, mul_div_cancel₀ _ hqim.ne']
      · simp only [φ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.neg_re, Complex.I_re, Complex.add_im, Complex.neg_im, Complex.I_im,
          add_zero, neg_zero, zero_mul, mul_one, zero_add]
    have : z - vert i = q / w := by simp only [q]; rw [mul_div_cancel_right₀ _ hw_ne]
    conv_lhs => rw [this, hq_decomp, mul_div_assoc]
  -- Scale invariance of openSector around vert i
  have hsec_scale : ∀ (j : Fin n) (z₁ z₂ : ℂ) (c : ℝ), 0 < c →
      z₁ - vert i = (c : ℂ) * (z₂ - vert i) → (z₁ ∈ openSector n i j ↔ z₂ ∈ openSector n i j) := by
    intro j z₁ z₂ c hc hsc
    simp only [openSector, Set.mem_ofPred_eq, hsc, mul_div_assoc,
      show ∀ u : ℂ, ((c : ℂ) * u).im = c * u.im by intro u; simp]
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨pos_of_mul_pos_right h1 hc.le, neg_of_mul_neg_right h2 hc.le⟩
    · exact ⟨mul_pos hc h1, mul_neg_of_pos_of_neg hc h2⟩
  -- Define P = {φ(dir n i j * w) | j meets U via openRay}
  let R_U : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (U ∩ openRay n i j).Nonempty)
  let P : Finset ℝ := R_U.image (fun j => φ (dir n i j.val * w))
  have hR_pos : ∀ j ∈ R_U, 0 < (dir n i j.val * w).im := by
    intro j hj
    obtain ⟨z, hzU, t, ht, hz⟩ := (Finset.mem_filter.mp hj).2
    have h1 := hU_pos z hzU
    rw [show z - vert i = (t : ℂ) * dir n i j.val by linear_combination hz, mul_assoc,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h1
    exact pos_of_mul_pos_right h1 ht.le
  have hP_card : P.card = R_U.card := by
    apply Finset.card_image_of_injOn
    intro j₁ hj₁ j₂ hj₂ heq
    have hp1 := hR_pos j₁ hj₁
    have hp2 := hR_pos j₂ hj₂
    set q₁ := dir n i j₁.val * w
    set q₂ := dir n i j₂.val * w
    have hrat : q₁.re * q₂.im = q₂.re * q₁.im := by
      have : -q₁.re / q₁.im = -q₂.re / q₂.im := heq
      field_simp [hp1.ne', hp2.ne'] at this
      linarith
    let c : ℝ := q₁.im / q₂.im
    have hc : 0 < c := div_pos hp1 hp2
    have hq_eq : q₁ = (c : ℂ) * q₂ := by
      apply Complex.ext
      · simp only [c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hp2.ne']; linarith
      · simp only [c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp [hp2.ne']
    have hdir_eq : dir n i j₁.val = (c : ℂ) * dir n i j₂.val := by
      apply mul_right_cancel₀ hw_ne
      simpa only [q₁, q₂, mul_assoc] using hq_eq
    have hc1 : c = 1 := by
      have := congrArg norm hdir_eq
      rw [dir_norm, norm_mul, Complex.norm_of_nonneg hc.le, dir_norm, mul_one] at this
      exact this.symm
    rw [hc1, Complex.ofReal_one, one_mul] at hdir_eq
    have hmem1 : vert i + dir n i j₁.val ∈ openRay n i j₁ := ⟨1, one_pos, by simp⟩
    have hmem2 : vert i + dir n i j₁.val ∈ openRay n i j₂ := ⟨1, one_pos, by rw [hdir_eq]; simp⟩
    rw [mem_openRay_iff_posArg hn] at hmem1 hmem2
    have harg := hmem1.2.symm.trans hmem2.2
    have hn0 : (0 : ℝ) < n := by positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by
      field_simp [hn0.ne'] at harg
      nlinarith
    exact Fin.ext (by exact_mod_cast hval)
  have hP_sub : ∀ x ∈ P, x ∈ I := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hzU, t, ht, hz⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨z, hzU, ?_⟩
    dsimp only
    rw [show z - vert i = (t : ℂ) * dir n i j.val by linear_combination hz, mul_assoc]
    simp only [φ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have ht0 : t ≠ 0 := ht.ne'
    have him0 : (dir n i j.val * w).im ≠ 0 := (hR_pos j hj).ne'
    field_simp [ht0, him0]
  have hcov : ∀ x ∈ I, (∃ j : Fin n, p0 + (x : ℂ) * v0 ∈ openSector n i j) ↔ x ∉ P := by
    intro x hxI
    obtain ⟨z, hzU, rfl⟩ := hxI
    obtain ⟨c, hc, hsc⟩ := hL_scale z hzU
    constructor
    · rintro ⟨j, hj⟩ hxP
      obtain ⟨k, hk, hxk⟩ := Finset.mem_image.mp hxP
      have hzk : z ∈ openRay n i k := by
        set q := (z - vert i) * w
        set d := dir n i k.val * w
        have hqim : 0 < q.im := hU_pos z hzU
        have hdim : 0 < d.im := hR_pos k hk
        let s : ℝ := q.im / d.im
        have hs : 0 < s := div_pos hqim hdim
        have hrat : q.re * d.im = d.re * q.im := by
          have h' : -d.re / d.im = -q.re / q.im := hxk
          rw [div_eq_div_iff hdim.ne' hqim.ne'] at h'
          linarith
        have h1 : q = (s : ℂ) * d := by
          apply Complex.ext
          · simp only [s, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [div_mul_eq_mul_div, mul_comm q.im d.re, ← hrat, mul_div_cancel_right₀ _ hdim.ne']
          · simp only [s, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            rw [div_mul_cancel₀ _ hdim.ne']
        refine ⟨s, hs, ?_⟩
        have h2 : z - vert i = (s : ℂ) * dir n i k.val := by
          apply mul_right_cancel₀ hw_ne
          simpa only [q, d, mul_assoc] using h1
        linear_combination h2
      have hzj : z ∈ openSector n i j := (hsec_scale j z _ c hc hsc).mpr hj
      have hnotfan : z ∉ closedFan n i := by
        rw [← Set.mem_compl_iff, compl_closedFan_eq_iUnion hn i]
        exact Set.mem_iUnion.mpr ⟨j, hzj⟩
      exact hnotfan (Or.inr (Set.mem_iUnion.mpr ⟨k, hzk⟩))
    · intro hnotP
      have hnotfan : z ∉ closedFan n i := by
        rintro (rfl | hray)
        · exact hnot hzU
        · obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hray
          have hkR : k ∈ R_U := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨z, hzU, hzk⟩⟩
          apply hnotP
          refine Finset.mem_image.mpr ⟨k, hkR, ?_⟩
          obtain ⟨t, ht, hz⟩ := hzk
          dsimp only
          rw [show z - vert i = (t : ℂ) * dir n i k.val by linear_combination hz, mul_assoc]
          simp only [φ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          have ht0 : t ≠ 0 := ht.ne'
          have him0 : (dir n i k.val * w).im ≠ 0 := (hR_pos k hkR).ne'
          field_simp [ht0, him0]
      rw [← Set.mem_compl_iff, compl_closedFan_eq_iUnion hn i] at hnotfan
      obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hnotfan
      exact ⟨j, (hsec_scale j z _ c hc hsc).mp hzj⟩
  have hfilt_eq : Finset.univ.filter (fun j : Fin n => (U ∩ openSector n i j).Nonempty) =
      Finset.univ.filter (fun j : Fin n => ∃ x ∈ I, p0 + (x : ℂ) * v0 ∈ openSector n i j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hzU, hzj⟩
      obtain ⟨c, hc, hsc⟩ := hL_scale z hzU
      exact ⟨φ ((z - vert i) * w), ⟨z, hzU, rfl⟩, (hsec_scale j z _ c hc hsc).mp hzj⟩
    · rintro ⟨_, ⟨z, hzU, rfl⟩, hLj⟩
      obtain ⟨c, hc, hsc⟩ := hL_scale z hzU
      exact ⟨z, hzU, (hsec_scale j z _ c hc hsc).mpr hLj⟩
  rw [hfilt_eq, ← hP_card]
  exact affine_convex_partition_card p0 v0 I hI_ne hI_open hI_conn
    (fun j => openSector n i j) (fun j => openSector_isOpen n i j)
    (fun j => openSector_convex hn i j) (fun _ _ hne => openSector_disjoint hn i hne)
    P hP_sub hcov

/-- Section 4: Ray-walking lemmas (direct corollaries of `affine_convex_partition_card`). -/
lemma ray_walk_card {α : Type*} [Fintype α] [DecidableEq α]
    (p v : ℂ) (U : α → Set ℂ) (hU_open : ∀ a, IsOpen (U a))
    (hU_conv : ∀ a, Convex ℝ (U a)) (hU_disj : ∀ a b, a ≠ b → Disjoint (U a) (U b))
    (P : Finset ℝ) (hP_pos : ∀ t ∈ P, 0 < t)
    (hcov : ∀ t : ℝ, 0 < t → ((∃ a, p + (t : ℂ) * v ∈ U a) ↔ t ∉ P)) :
    (Finset.univ.filter (fun a : α => ∃ t : ℝ, 0 < t ∧ p + (t : ℂ) * v ∈ U a)).card =
      1 + P.card := by
  exact affine_convex_partition_card p v (Set.Ioi (0 : ℝ)) ⟨(1 : ℝ), by simp⟩ isOpen_Ioi
    Set.ordConnected_Ioi U hU_open hU_conv hU_disj P (fun t ht => hP_pos t ht) (fun t ht => hcov t ht)

lemma ray_walk_card_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    (p v : ℂ) (U : α → Set ℂ) (hU_open : ∀ a, IsOpen (U a))
    (hU_conv : ∀ a, Convex ℝ (U a)) (hU_disj : ∀ a b, a ≠ b → Disjoint (U a) (U b))
    (P : Finset ℝ) (hP_pos : ∀ t ∈ P, 0 < t)
    (hcov : ∀ t : ℝ, 0 < t → ((∃ a, p + (t : ℂ) * v ∈ U a) ↔ t ∉ P))
    (a₀ : α) (ha₀ : p ∈ U a₀) :
    (Finset.univ.filter (fun a : α => a ≠ a₀ ∧ ∃ t : ℝ, 0 < t ∧ p + (t : ℂ) * v ∈ U a)).card =
      P.card := by
  classical
  have hmem : a₀ ∈ Finset.univ.filter (fun a : α => ∃ t : ℝ, 0 < t ∧ p + (t : ℂ) * v ∈ U a) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU_open a₀) p ha₀
    by_cases hv : v = 0
    · exact ⟨1, one_pos, by simpa [hv] using ha₀⟩
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨ε / (2 * ‖v‖), by positivity, hball ?_⟩
      rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul,
        Complex.norm_of_nonneg (by positivity)]
      field_simp [hvn.ne']
      linarith
  have hcard := ray_walk_card p v U hU_open hU_conv hU_disj P hP_pos hcov
  have hsub : Finset.univ.filter (fun a : α => a ≠ a₀ ∧ ∃ t : ℝ, 0 < t ∧ p + (t : ℂ) * v ∈ U a) =
      (Finset.univ.filter (fun a : α => ∃ t : ℝ, 0 < t ∧ p + (t : ℂ) * v ∈ U a)).erase a₀ := by
    ext a; simp [and_comm]
  rw [hsub, Finset.card_erase_of_mem hmem, hcard]
  omega

/-- Section 5A: Vertex hits, clipped rays, collinearity, and the S0/S1/S2 partition. -/
def clippedRay (n : ℕ) (i : Fin 3) (j : Fin n) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, 0 < t ∧
    z = vert i + (t : ℂ) * dir n i j.val ∧
    ∀ k : Fin 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
      vert k = vert i + (u : ℂ) * dir n i j.val → t < u}

def next3 (i : Fin 3) : Fin 3 :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

def prev3 (i : Fin 3) : Fin 3 :=
  match i with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

lemma vert_next_eq (i : Fin 3) : vert (next3 i) = vert i * rootPoint 3 1 := by
  fin_cases i
  · simp [vert, next3, rootPoint_zero]
  · change rootPoint 3 (1 + 1) = rootPoint 3 1 * rootPoint 3 1; exact rootPoint_add 3 1 1
  · change rootPoint 3 0 = rootPoint 3 2 * rootPoint 3 1
    rw [← rootPoint_add, rootPoint_zero, rootPoint_self (by decide)]

lemma vert_prev_eq (i : Fin 3) : vert (prev3 i) = vert i * rootPoint 3 2 := by
  fin_cases i
  · simp [vert, prev3, rootPoint_zero]
  · change rootPoint 3 0 = rootPoint 3 1 * rootPoint 3 2
    rw [← rootPoint_add, rootPoint_zero, rootPoint_self (by decide)]
  · change rootPoint 3 1 = rootPoint 3 2 * rootPoint 3 2
    rw [← rootPoint_add, ← rootPoint_mod (by decide : 0 < 3) 4]

lemma omega_sub_one :
    rootPoint 3 1 - 1 = (Real.sqrt 3 : ℂ) * Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I) := by
  have h1 : rootPoint 3 1 = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
    unfold rootPoint; congr 1; push_cast; ring
  have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]
  have hs56 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [h1]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc23, hc56]
    nlinarith
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hs23, hs56]
    ring

lemma omega2_sub_one :
    rootPoint 3 2 - 1 = (Real.sqrt 3 : ℂ) * Complex.exp ((7 * Real.pi / 6 : ℝ) * Complex.I) := by
  have h1 : rootPoint 3 2 = Complex.exp ((4 * Real.pi / 3 : ℝ) * Complex.I) := by
    unfold rootPoint; congr 1; push_cast; ring
  have hc43 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hs43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have hc76 : Real.cos (7 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show (7 * Real.pi / 6 : ℝ) = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_six]
  have hs76 : Real.sin (7 * Real.pi / 6) = -(1 / 2) := by
    rw [show (7 * Real.pi / 6 : ℝ) = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_six]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [h1]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc43, hc76]
    nlinarith
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hs43, hs76]
    ring

lemma vert_next_sub (i : Fin 3) :
    vert (next3 i) - vert i =
      (Real.sqrt 3 : ℂ) * (vert i * Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I)) := by
  rw [vert_next_eq, show vert i * rootPoint 3 1 - vert i = vert i * (rootPoint 3 1 - 1) by ring,
    omega_sub_one]
  ring

lemma vert_prev_sub (i : Fin 3) :
    vert (prev3 i) - vert i =
      (Real.sqrt 3 : ℂ) * (vert i * Complex.exp ((7 * Real.pi / 6 : ℝ) * Complex.I)) := by
  rw [vert_prev_eq, show vert i * rootPoint 3 2 - vert i = vert i * (rootPoint 3 2 - 1) by ring,
    omega2_sub_one]
  ring

lemma rootPoint_eq_exp_sixth_iff {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (a : ℕ) (ha : a < 12) :
    rootPoint n j.val = Complex.exp ((a * Real.pi / 6 : ℝ) * Complex.I) ↔
      12 * j.val = a * n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj_lt : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have ha_lt : (a : ℝ) < 12 := by exact_mod_cast ha
  unfold rootPoint
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      mul_one, mul_zero, zero_mul, add_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat,
      Complex.mul_re] at him
    have hlo1 : 0 ≤ 2 * Real.pi * j.val / n := by positivity
    have hhi1 : 2 * Real.pi * j.val / n < 2 * Real.pi := by rw [div_lt_iff₀ hn0]; nlinarith
    have hlo2 : 0 ≤ a * Real.pi / 6 := by positivity
    have hhi2 : a * Real.pi / 6 < 2 * Real.pi := by nlinarith
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hk0] at him
    have heq : (12 * j.val : ℝ) = (a * n : ℝ) := by
      have : 2 * Real.pi * j.val / n = a * Real.pi / 6 := by linarith
      rw [div_eq_div_iff hn0.ne' (by norm_num : (6 : ℝ) ≠ 0)] at this
      nlinarith
    exact_mod_cast heq
  · intro heq
    refine ⟨0, ?_⟩
    simp only [Int.cast_zero, zero_mul, add_zero]
    congr 1
    have heqR : (12 * j.val : ℝ) = (a * n : ℝ) := by exact_mod_cast heq
    have : (2 * Real.pi * j.val / n : ℝ) = a * Real.pi / 6 := by
      rw [div_eq_div_iff hn0.ne' (by norm_num : (6 : ℝ) ≠ 0)]
      nlinarith
    exact_mod_cast this

lemma ray_hits_vertex_iff {n : ℕ} (hn : 3 ≤ n) (i k : Fin 3) (hki : k ≠ i) (j : Fin n)
    (u : ℝ) (hu : 0 ≤ u) :
    vert k = vert i + (u : ℂ) * dir n i j.val ↔
      u = Real.sqrt 3 ∧
        ((k = next3 i ∧ 12 * j.val = 5 * n) ∨ (k = prev3 i ∧ 12 * j.val = 7 * n)) := by
  have hk_cases : k = next3 i ∨ k = prev3 i := by
    fin_cases i <;> fin_cases k <;> simp_all [next3, prev3]
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqC : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  constructor
  · intro h
    have hsub : vert k - vert i = (u : ℂ) * (vert i * rootPoint n j.val) := by
      simp only [dir] at h; linear_combination h
    rcases hk_cases with rfl | rfl
    · rw [vert_next_sub] at hsub
      have hu_eq : u = Real.sqrt 3 := by
        have hnorm := congrArg norm hsub
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hsq_pos.le, vert_norm,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
          norm_mul, norm_mul, Complex.norm_of_nonneg hu, vert_norm, rootPoint_norm,
          mul_one, mul_one] at hnorm
        exact hnorm.symm
      rw [hu_eq] at hsub
      have hroot : rootPoint n j.val = Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I) := by
        apply mul_left_cancel₀ (vert_ne_zero i)
        apply mul_left_cancel₀ hsqC
        exact hsub.symm
      exact ⟨hu_eq, Or.inl ⟨rfl, (rootPoint_eq_exp_sixth_iff hn j 5 (by decide)).mp hroot⟩⟩
    · rw [vert_prev_sub] at hsub
      have hu_eq : u = Real.sqrt 3 := by
        have hnorm := congrArg norm hsub
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hsq_pos.le, vert_norm,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
          norm_mul, norm_mul, Complex.norm_of_nonneg hu, vert_norm, rootPoint_norm,
          mul_one, mul_one] at hnorm
        exact hnorm.symm
      rw [hu_eq] at hsub
      have hroot : rootPoint n j.val = Complex.exp ((7 * Real.pi / 6 : ℝ) * Complex.I) := by
        apply mul_left_cancel₀ (vert_ne_zero i)
        apply mul_left_cancel₀ hsqC
        exact hsub.symm
      exact ⟨hu_eq, Or.inr ⟨rfl, (rootPoint_eq_exp_sixth_iff hn j 7 (by decide)).mp hroot⟩⟩
  · rintro ⟨rfl, ⟨rfl, h5⟩ | ⟨rfl, h7⟩⟩
    · have hroot : rootPoint n j.val = Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I) := by
        simpa using (rootPoint_eq_exp_sixth_iff hn j 5 (by decide)).mpr h5
      have := vert_next_sub i
      rw [← hroot] at this
      simp only [dir]
      linear_combination this
    · have hroot : rootPoint n j.val = Complex.exp ((7 * Real.pi / 6 : ℝ) * Complex.I) := by
        simpa using (rootPoint_eq_exp_sixth_iff hn j 7 (by decide)).mpr h7
      have := vert_prev_sub i
      rw [← hroot] at this
      simp only [dir]
      linear_combination this

lemma mem_clippedRay_iff_unclipped {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j : Fin n)
    (h5 : 12 * j.val ≠ 5 * n) (h7 : 12 * j.val ≠ 7 * n) (z : ℂ) :
    z ∈ clippedRay n i j ↔ z ∈ openRay n i j := by
  constructor
  · rintro ⟨t, ht, hz, _⟩; exact ⟨t, ht, hz⟩
  · rintro ⟨t, ht, hz⟩
    refine ⟨t, ht, hz, fun k hki u hu hhit => ?_⟩
    exfalso
    have := (ray_hits_vertex_iff hn i k hki j u hu).mp hhit
    rcases this.2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h5 h
    · exact h7 h

lemma mem_clippedRay_iff_five {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j : Fin n)
    (h5 : 12 * j.val = 5 * n) (z : ℂ) :
    z ∈ clippedRay n i j ↔ ∃ t : ℝ, 0 < t ∧ t < Real.sqrt 3 ∧ z = vert i + (t : ℂ) * dir n i j.val := by
  have hsq_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · rintro ⟨t, ht, hz, hclip⟩
    have hhit : vert (next3 i) = vert i + (Real.sqrt 3 : ℂ) * dir n i j.val :=
      (ray_hits_vertex_iff hn i (next3 i) (by fin_cases i <;> decide) j (Real.sqrt 3) hsq_nonneg).mpr
        ⟨rfl, Or.inl ⟨rfl, h5⟩⟩
    exact ⟨t, ht, hclip (next3 i) (by fin_cases i <;> decide) (Real.sqrt 3) hsq_nonneg hhit, hz⟩
  · rintro ⟨t, ht, htlt, hz⟩
    refine ⟨t, ht, hz, fun k hki u hu hhit => ?_⟩
    have := (ray_hits_vertex_iff hn i k hki j u hu).mp hhit
    rw [this.1]
    exact htlt

lemma clippedRay_subset_openRay {n : ℕ} (i : Fin 3) (j : Fin n) :
    clippedRay n i j ⊆ openRay n i j := by
  rintro z ⟨t, ht, hz, _⟩; exact ⟨t, ht, hz⟩

lemma clippedRay_disjoint_verts {n : ℕ} (i : Fin 3) (j : Fin n) {z : ℂ}
    (hz : z ∈ clippedRay n i j) (k : Fin 3) : z ≠ vert k := by
  obtain ⟨t, ht, hzeq, hclip⟩ := hz
  by_cases hki : k = i
  · subst hki
    intro h
    rw [h] at hzeq
    have : (t : ℂ) * dir n k j.val = 0 := by linear_combination -hzeq
    rcases mul_eq_zero.mp this with h1 | h2
    · exact ht.ne' (Complex.ofReal_eq_zero.mp h1)
    · exact dir_ne_zero n k j.val h2
  · intro h
    rw [h] at hzeq
    have := hclip k hki t ht.le hzeq
    linarith

lemma openRay_disjoint_same_vert {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) : Disjoint (openRay n i j₁) (openRay n i j₂) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  rw [mem_openRay_iff_posArg hn] at h1 h2
  have harg := h1.2.symm.trans h2.2
  have hn0 : (0 : ℝ) < n := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have : (j₁.val : ℝ) = (j₂.val : ℝ) := by
    field_simp [hn0.ne'] at harg
    nlinarith
  exact hne (Fin.ext (by exact_mod_cast this))

lemma openRay_five_eq {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j₅ j₁ : Fin n)
    (h5 : 12 * j₅.val = 5 * n) (h1 : 12 * j₁.val = n) :
    openRay n i j₅ = clippedRay n i j₅ ∪ {vert (next3 i)} ∪ clippedRay n (next3 i) j₁ := by
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdir_eq : dir n (next3 i) j₁.val = dir n i j₅.val := by
    simp only [dir, vert_next_eq]
    have hr5 := (rootPoint_eq_exp_sixth_iff hn j₅ 5 (by decide)).mpr h5
    have hr1 := (rootPoint_eq_exp_sixth_iff hn j₁ 1 (by decide)).mpr (by omega)
    rw [hr5, hr1, mul_assoc]
    congr 1
    unfold rootPoint
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hhit : vert (next3 i) = vert i + (Real.sqrt 3 : ℂ) * dir n i j₅.val :=
    (ray_hits_vertex_iff hn i (next3 i) (by fin_cases i <;> decide) j₅ (Real.sqrt 3) hsq_pos.le).mpr
      ⟨rfl, Or.inl ⟨rfl, h5⟩⟩
  have h1_uncl := mem_clippedRay_iff_unclipped hn (next3 i) j₁ (by omega) (by omega)
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_clippedRay_iff_five hn i j₅ h5, h1_uncl]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases lt_trichotomy t (Real.sqrt 3) with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨t, ht, hlt, rfl⟩)
    · exact Or.inl (Or.inr hhit.symm)
    · refine Or.inr ⟨t - Real.sqrt 3, by linarith, ?_⟩
      rw [hhit, hdir_eq]
      push_cast
      ring
  · rintro ((⟨t, ht, _, rfl⟩ | rfl) | ⟨s, hs, rfl⟩)
    · exact ⟨t, ht, rfl⟩
    · exact ⟨Real.sqrt 3, hsq_pos, hhit⟩
    · refine ⟨Real.sqrt 3 + s, by linarith, ?_⟩
      rw [hhit, hdir_eq]
      push_cast
      ring

lemma openRay_seven_eq {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) (j₇ j₅ j₁₁ : Fin n)
    (h7 : 12 * j₇.val = 7 * n) (h5 : 12 * j₅.val = 5 * n) (h11 : 12 * j₁₁.val = 11 * n) :
    openRay n i j₇ = clippedRay n (prev3 i) j₅ ∪ {vert (prev3 i)} ∪ clippedRay n (prev3 i) j₁₁ := by
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdir11 : dir n (prev3 i) j₁₁.val = dir n i j₇.val := by
    simp only [dir, vert_prev_eq]
    have hr7 := (rootPoint_eq_exp_sixth_iff hn j₇ 7 (by decide)).mpr h7
    have hr11 := (rootPoint_eq_exp_sixth_iff hn j₁₁ 11 (by decide)).mpr h11
    rw [hr7, hr11, mul_assoc]
    congr 1
    unfold rootPoint
    rw [← Complex.exp_add]
    have : ((2 * Real.pi * (2 : ℕ) / (3 : ℕ) : ℝ) : ℂ) * Complex.I +
        (((11 : ℕ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I =
        (((7 : ℕ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hdir5 : dir n (prev3 i) j₅.val = -dir n i j₇.val := by
    simp only [dir, vert_prev_eq]
    have hr7 := (rootPoint_eq_exp_sixth_iff hn j₇ 7 (by decide)).mpr h7
    have hr5 := (rootPoint_eq_exp_sixth_iff hn j₅ 5 (by decide)).mpr h5
    rw [hr7, hr5, mul_assoc, ← mul_neg]
    congr 1
    unfold rootPoint
    rw [← Complex.exp_add]
    have : ((2 * Real.pi * (2 : ℕ) / (3 : ℕ) : ℝ) : ℂ) * Complex.I +
        (((5 : ℕ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I =
        (((7 : ℕ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hhit : vert (prev3 i) = vert i + (Real.sqrt 3 : ℂ) * dir n i j₇.val :=
    (ray_hits_vertex_iff hn i (prev3 i) (by fin_cases i <;> decide) j₇ (Real.sqrt 3) hsq_pos.le).mpr
      ⟨rfl, Or.inr ⟨rfl, h7⟩⟩
  have h11_uncl := mem_clippedRay_iff_unclipped hn (prev3 i) j₁₁ (by omega) (by omega)
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_clippedRay_iff_five hn (prev3 i) j₅ h5, h11_uncl]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases lt_trichotomy t (Real.sqrt 3) with hlt | rfl | hgt
    · refine Or.inl (Or.inl ⟨Real.sqrt 3 - t, by linarith, by linarith, ?_⟩)
      rw [hhit, hdir5]
      push_cast
      ring
    · exact Or.inl (Or.inr hhit.symm)
    · refine Or.inr ⟨t - Real.sqrt 3, by linarith, ?_⟩
      rw [hhit, hdir11]
      push_cast
      ring
  · rintro ((⟨s, hs, hslt, rfl⟩ | rfl) | ⟨s, hs, rfl⟩)
    · refine ⟨Real.sqrt 3 - s, by linarith, ?_⟩
      rw [hhit, hdir5]
      push_cast
      ring
    · exact ⟨Real.sqrt 3, hsq_pos, hhit⟩
    · refine ⟨Real.sqrt 3 + s, by linarith, ?_⟩
      rw [hhit, hdir11]
      push_cast
      ring

lemma two_ray_collinear {n : ℕ} (hn : 3 ≤ n) {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂)
    {j₁ j₂ : Fin n} {z₁ z₂ : ℂ} (hzne : z₁ ≠ z₂)
    (h11 : z₁ ∈ openRay n i₁ j₁) (h12 : z₂ ∈ openRay n i₁ j₁)
    (h21 : z₁ ∈ openRay n i₂ j₂) (h22 : z₂ ∈ openRay n i₂ j₂) :
    (i₂ = next3 i₁ ∧ (12 * j₁.val = 5 * n ∨ 12 * j₁.val = 11 * n) ∧
      (12 * j₂.val = n ∨ 12 * j₂.val = 7 * n)) ∨
    (i₂ = prev3 i₁ ∧ (12 * j₁.val = n ∨ 12 * j₁.val = 7 * n) ∧
      (12 * j₂.val = 5 * n ∨ 12 * j₂.val = 11 * n)) := by
  obtain ⟨t₁, _, hz₁⟩ := h11
  obtain ⟨t₁', _, hz₁'⟩ := h12
  obtain ⟨t₂, _, hz₂⟩ := h21
  obtain ⟨t₂', _, hz₂'⟩ := h22
  have ht1 : t₁' - t₁ ≠ 0 := by
    intro h
    apply hzne
    have heq : t₁' = t₁ := by linarith
    rw [hz₁, hz₁', heq]
  have ht2 : t₂' - t₂ ≠ 0 := by
    intro h
    apply hzne
    have heq : t₂' = t₂ := by linarith
    rw [hz₂, hz₂', heq]
  have hdiff : ((t₁' - t₁ : ℝ) : ℂ) * dir n i₁ j₁.val =
      ((t₂' - t₂ : ℝ) : ℂ) * dir n i₂ j₂.val := by
    have : z₂ - z₁ = ((t₁' - t₁ : ℝ) : ℂ) * dir n i₁ j₁.val := by
      rw [hz₁', hz₁]; push_cast; ring
    have : z₂ - z₁ = ((t₂' - t₂ : ℝ) : ℂ) * dir n i₂ j₂.val := by
      rw [hz₂', hz₂]; push_cast; ring
    linear_combination ‹z₂ - z₁ = ((t₂' - t₂ : ℝ) : ℂ) * dir n i₂ j₂.val› -
      ‹z₂ - z₁ = ((t₁' - t₁ : ℝ) : ℂ) * dir n i₁ j₁.val›
  -- Taking norms gives |t₁' - t₁| = |t₂' - t₂|, hence dir i₂ j₂ = ± dir i₁ j₁
  have hnorm_eq : |t₁' - t₁| = |t₂' - t₂| := by
    have hnrm := congrArg norm hdiff
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      dir_norm, dir_norm, mul_one, mul_one] at hnrm
    exact hnrm
  have hpm : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ dir n i₂ j₂.val = (s : ℂ) * dir n i₁ j₁.val := by
    rcases abs_eq_abs.mp hnorm_eq with hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hdiff' : ((t₂' - t₂ : ℝ) : ℂ) * dir n i₁ j₁.val =
          ((t₂' - t₂ : ℝ) : ℂ) * dir n i₂ j₂.val := by
        rw [hpos] at hdiff; exact hdiff
      have hneC : ((t₂' - t₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht2
      have := mul_left_cancel₀ hneC hdiff'
      simpa using this.symm
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hdiff' : ((t₂' - t₂ : ℝ) : ℂ) * (-dir n i₁ j₁.val) =
          ((t₂' - t₂ : ℝ) : ℂ) * dir n i₂ j₂.val := by
        have h1 : ((t₁' - t₁ : ℝ) : ℂ) = -((t₂' - t₂ : ℝ) : ℂ) := by
          rw [hneg]; exact Complex.ofReal_neg _
        rw [h1] at hdiff
        linear_combination hdiff
      have hneC : ((t₂' - t₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht2
      have := mul_left_cancel₀ hneC hdiff'
      simpa using this.symm
  obtain ⟨s, hs, hdir_rel⟩ := hpm
  -- Then vert i₂ - vert i₁ = (t₁ - s * t₂) * dir n i₁ j₁
  have hv_rel : vert i₂ - vert i₁ = ((t₁ - s * t₂ : ℝ) : ℂ) * dir n i₁ j₁.val := by
    have : vert i₁ + (t₁ : ℂ) * dir n i₁ j₁.val = vert i₂ + (t₂ : ℂ) * dir n i₂ j₂.val :=
      hz₁.symm.trans hz₂
    rw [hdir_rel] at this
    push_cast
    linear_combination -this
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqC : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have h_helper : ∀ (a b : ℕ) (j : Fin n) (r : ℝ) (c : ℂ),
      a < 12 → b < 12 → (a + 6) % 12 = b →
      (Real.sqrt 3 : ℂ) * Complex.exp ((a * Real.pi / 6 : ℝ) * Complex.I) =
        (r : ℂ) * rootPoint n j.val →
      12 * j.val = a * n ∨ 12 * j.val = b * n := by
    intro a b j r _ ha hb hab heq
    have hrabs : |r| = Real.sqrt 3 := by
      have hnm := congrArg norm heq
      rw [norm_mul, Complex.norm_of_nonneg hsq_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, rootPoint_norm, mul_one] at hnm
      exact hnm.symm
    rcases eq_or_eq_neg_of_abs_eq hrabs with rfl | rfl
    · left
      have hroot : rootPoint n j.val = Complex.exp ((a * Real.pi / 6 : ℝ) * Complex.I) :=
        mul_left_cancel₀ hsqC heq.symm
      exact (rootPoint_eq_exp_sixth_iff hn j a ha).mp hroot
    · right
      have hneg : rootPoint n j.val = -Complex.exp ((a * Real.pi / 6 : ℝ) * Complex.I) := by
        apply mul_left_cancel₀ hsqC
        simp only [Complex.ofReal_neg] at heq
        linear_combination heq
      have hneg_exp : -Complex.exp ((a * Real.pi / 6 : ℝ) * Complex.I) =
          Complex.exp ((b * Real.pi / 6 : ℝ) * Complex.I) := by
        rw [show -Complex.exp ((a * Real.pi / 6 : ℝ) * Complex.I) =
            Complex.exp ((a * Real.pi / 6 : ℝ) * Complex.I) * Complex.exp (Real.pi * Complex.I) by
          rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add]
        rw [Complex.exp_eq_exp_iff_exists_int]
        by_cases hlt6 : a < 6
        · refine ⟨0, ?_⟩
          have hb_eq : b = a + 6 := by omega
          rw [hb_eq]; push_cast; ring
        · refine ⟨1, ?_⟩
          have hb_eq : b + 12 = a + 6 := by omega
          have hbR : (a : ℝ) - (b : ℝ) = 6 := by
            have : (b : ℝ) + 12 = (a : ℝ) + 6 := by exact_mod_cast hb_eq
            linarith
          have : ((a : ℝ) * Real.pi / 6 + Real.pi : ℝ) = (b : ℝ) * Real.pi / 6 + 2 * Real.pi := by
            linear_combination (Real.pi / 6) * hbR
          have hC : ((a : ℂ) * Real.pi / 6 + Real.pi) = (b : ℂ) * Real.pi / 6 + 2 * Real.pi := by
            exact_mod_cast this
          push_cast
          linear_combination hC * Complex.I
      rw [hneg_exp] at hneg
      exact (rootPoint_eq_exp_sixth_iff hn j b hb).mp hneg
  have hv_rel2 : vert i₁ - vert i₂ = ((t₂ - s * t₁ : ℝ) : ℂ) * dir n i₂ j₂.val := by
    have hdir_rel' : dir n i₁ j₁.val = (s : ℂ) * dir n i₂ j₂.val := by
      rw [hdir_rel]; rcases hs with rfl | rfl <;> simp
    have : vert i₁ + (t₁ : ℂ) * dir n i₁ j₁.val = vert i₂ + (t₂ : ℂ) * dir n i₂ j₂.val :=
      hz₁.symm.trans hz₂
    rw [hdir_rel'] at this
    push_cast
    linear_combination this
  have hcases : i₂ = next3 i₁ ∨ i₂ = prev3 i₁ := by
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [next3, prev3]
  rcases hcases with rfl | rfl
  · left
    refine ⟨rfl, ?_, ?_⟩
    · rw [vert_next_sub] at hv_rel
      have hdiv : (Real.sqrt 3 : ℂ) * Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I) =
          ((t₁ - s * t₂ : ℝ) : ℂ) * rootPoint n j₁.val := by
        apply mul_left_cancel₀ (vert_ne_zero i₁)
        simp only [dir] at hv_rel
        linear_combination hv_rel
      exact h_helper 5 11 j₁ (t₁ - s * t₂) 0 (by decide) (by decide) rfl hdiv
    · have hp : i₁ = prev3 (next3 i₁) := by fin_cases i₁ <;> decide
      have hv_rel2' : vert (prev3 (next3 i₁)) - vert (next3 i₁) =
          ((t₂ - s * t₁ : ℝ) : ℂ) * dir n (next3 i₁) j₂.val := by
        simpa [← hp] using hv_rel2
      rw [vert_prev_sub] at hv_rel2'
      have hdiv : (Real.sqrt 3 : ℂ) * Complex.exp ((7 * Real.pi / 6 : ℝ) * Complex.I) =
          ((t₂ - s * t₁ : ℝ) : ℂ) * rootPoint n j₂.val := by
        apply mul_left_cancel₀ (vert_ne_zero (next3 i₁))
        simp only [dir] at hv_rel2'
        linear_combination hv_rel2'
      exact (h_helper 7 1 j₂ (t₂ - s * t₁) 0 (by decide) (by decide) rfl hdiv).symm.imp
        (fun h => by omega) id
  · right
    refine ⟨rfl, ?_, ?_⟩
    · rw [vert_prev_sub] at hv_rel
      have hdiv : (Real.sqrt 3 : ℂ) * Complex.exp ((7 * Real.pi / 6 : ℝ) * Complex.I) =
          ((t₁ - s * t₂ : ℝ) : ℂ) * rootPoint n j₁.val := by
        apply mul_left_cancel₀ (vert_ne_zero i₁)
        simp only [dir] at hv_rel
        linear_combination hv_rel
      exact (h_helper 7 1 j₁ (t₁ - s * t₂) 0 (by decide) (by decide) rfl hdiv).symm.imp
        (fun h => by omega) id
    · have hn' : i₁ = next3 (prev3 i₁) := by fin_cases i₁ <;> decide
      have hv_rel2' : vert (next3 (prev3 i₁)) - vert (prev3 i₁) =
          ((t₂ - s * t₁ : ℝ) : ℂ) * dir n (prev3 i₁) j₂.val := by
        simpa [← hn'] using hv_rel2
      rw [vert_next_sub] at hv_rel2'
      have hdiv : (Real.sqrt 3 : ℂ) * Complex.exp ((5 * Real.pi / 6 : ℝ) * Complex.I) =
          ((t₂ - s * t₁ : ℝ) : ℂ) * rootPoint n j₂.val := by
        apply mul_left_cancel₀ (vert_ne_zero (prev3 i₁))
        simp only [dir] at hv_rel2'
        linear_combination hv_rel2'
      exact h_helper 5 11 j₂ (t₂ - s * t₁) 0 (by decide) (by decide) rfl hdiv

/-- The partition S0, S1, S2 of deduplicated open clipped rays. -/
def dedupRays (n : ℕ) : Finset (Fin 3 × Fin n) :=
  Finset.univ.filter (fun r => 12 * r.2.val ≠ 7 * n)

def part0 (n : ℕ) : Finset (Fin 3 × Fin n) :=
  (dedupRays n).filter (fun r =>
    r.1 = 0 ∨ (r.1 = 1 ∧ 12 * r.2.val = n) ∨
    (r.1 = 2 ∧ (12 * r.2.val = 5 * n ∨ 12 * r.2.val = 11 * n)))

def part1 (n : ℕ) : Finset (Fin 3 × Fin n) :=
  (dedupRays n).filter (fun r =>
    (r.1 = 1 ∧ 12 * r.2.val ≠ n) ∨ (r.1 = 2 ∧ 12 * r.2.val = n))

def part2 (n : ℕ) : Finset (Fin 3 × Fin n) :=
  (dedupRays n).filter (fun r =>
    r.1 = 2 ∧ 12 * r.2.val ≠ n ∧ 12 * r.2.val ≠ 5 * n ∧ 12 * r.2.val ≠ 11 * n)

lemma parts_disjoint_01 (n : ℕ) : Disjoint (part0 n) (part1 n) := by
  rw [Finset.disjoint_left]
  intro ⟨i, j⟩ h0 h1
  have := j.isLt
  simp only [part0, part1, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
  fin_cases i
  · simp_all
  · simp_all
  · simp_all; omega

lemma parts_disjoint_02 (n : ℕ) : Disjoint (part0 n) (part2 n) := by
  rw [Finset.disjoint_left]
  intro ⟨i, j⟩ h0 h2
  simp only [part0, part2, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h2
  fin_cases i <;> simp_all

lemma parts_disjoint_12 (n : ℕ) : Disjoint (part1 n) (part2 n) := by
  rw [Finset.disjoint_left]
  intro ⟨i, j⟩ h1 h2
  simp only [part1, part2, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  fin_cases i <;> simp_all

lemma parts_union (n : ℕ) : part0 n ∪ part1 n ∪ part2 n = dedupRays n := by
  ext ⟨i, j⟩
  simp only [Finset.mem_union, part0, part1, part2, dedupRays, Finset.mem_filter, Finset.mem_univ,
    true_and]
  fin_cases i <;> simp <;> tauto

lemma part0_subset_fan0 {n : ℕ} (hn : 3 ≤ n) {r : Fin 3 × Fin n} (hr : r ∈ part0 n) :
    clippedRay n r.1 r.2 ⊆ closedFan n 0 := by
  simp only [part0, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rcases hr with ⟨h7, h0 | ⟨h1, h1n⟩ | ⟨h2, h25 | h211⟩⟩
  · rw [h0]
    exact (clippedRay_subset_openRay 0 r.2).trans (fun z hz => Or.inr (Set.mem_iUnion.mpr ⟨r.2, hz⟩))
  · rw [h1]
    have hdiv : 12 ∣ n := ⟨r.2.val, by omega⟩
    let j₅ : Fin n := ⟨5 * r.2.val, by omega⟩
    have h5 := openRay_five_eq hn 0 j₅ r.2 (by dsimp [j₅]; omega) h1n
    intro z hz
    refine Or.inr (Set.mem_iUnion.mpr ⟨j₅, ?_⟩)
    rw [h5]; exact Or.inr hz
  · rw [h2]
    have hdiv : 12 ∣ n := ⟨n / 12, by omega⟩
    let j₇ : Fin n := ⟨7 * (n / 12), by omega⟩
    let j₁₁ : Fin n := ⟨11 * (n / 12), by omega⟩
    have h7eq := openRay_seven_eq hn 0 j₇ r.2 j₁₁ (by dsimp [j₇]; omega) h25 (by dsimp [j₁₁]; omega)
    intro z hz
    refine Or.inr (Set.mem_iUnion.mpr ⟨j₇, ?_⟩)
    rw [h7eq]; exact Or.inl (Or.inl hz)
  · rw [h2]
    have hdiv : 12 ∣ n := ⟨n / 12, by omega⟩
    let j₇ : Fin n := ⟨7 * (n / 12), by omega⟩
    let j₅ : Fin n := ⟨5 * (n / 12), by omega⟩
    have h7eq := openRay_seven_eq hn 0 j₇ j₅ r.2 (by dsimp [j₇]; omega) (by dsimp [j₅]; omega) h211
    intro z hz
    refine Or.inr (Set.mem_iUnion.mpr ⟨j₇, ?_⟩)
    rw [h7eq]; exact Or.inr hz

lemma part1_subset_fan1 {n : ℕ} (hn : 3 ≤ n) {r : Fin 3 × Fin n} (hr : r ∈ part1 n) :
    clippedRay n r.1 r.2 ⊆ closedFan n 1 := by
  simp only [part1, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  rcases hr with ⟨h7, ⟨h1, _⟩ | ⟨h2, h2n⟩⟩
  · rw [h1]
    exact (clippedRay_subset_openRay 1 r.2).trans (fun z hz => Or.inr (Set.mem_iUnion.mpr ⟨r.2, hz⟩))
  · rw [h2]
    let j₅ : Fin n := ⟨5 * r.2.val, by omega⟩
    have h5 := openRay_five_eq hn 1 j₅ r.2 (by dsimp [j₅]; omega) h2n
    intro z hz
    refine Or.inr (Set.mem_iUnion.mpr ⟨j₅, ?_⟩)
    rw [h5]; exact Or.inr hz

lemma part0_pairwise_disjoint {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : Fin 3 × Fin n}
    (h1 : r₁ ∈ part0 n) (h2 : r₂ ∈ part0 n) (hne : r₁ ≠ r₂) :
    Disjoint (clippedRay n r₁.1 r₁.2) (clippedRay n r₂.1 r₂.2) := by
  -- Map each r ∈ part0 to its parent openRay index j₀ in Fan 0!
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hdisj_same : ∀ (i : Fin 3) (a b : Fin n), a ≠ b →
      z ∈ clippedRay n i a → z ∈ clippedRay n i b → False := by
    intro i a b hab ha hb
    exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn i hab)
      (clippedRay_subset_openRay i a ha) (clippedRay_subset_openRay i b hb)
  -- Helper: clippedRay (0, j) lies in openRay 0 j; (1, m) in openRay 0 (5m); (2, 5m) and (2, 11m) in openRay 0 (7m)
  have hparent : ∀ r ∈ part0 n, ∃ j₀ : Fin n, z ∈ clippedRay n r.1 r.2 → z ∈ openRay n 0 j₀ ∧
      ((r.1 = 0 ∧ j₀ = r.2) ∨ (r.1 = 1 ∧ 12 * j₀.val = 5 * n) ∨ (r.1 = 2 ∧ 12 * j₀.val = 7 * n)) := by
    intro r hr
    simp only [part0, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨_, h0 | ⟨h1, h1n⟩ | ⟨h2, h25 | h211⟩⟩
    · refine ⟨r.2, fun hz => ⟨?_, Or.inl ⟨h0, rfl⟩⟩⟩
      rw [h0] at hz; exact clippedRay_subset_openRay 0 r.2 hz
    · let j₅ : Fin n := ⟨5 * r.2.val, by omega⟩
      refine ⟨j₅, fun hz => ⟨?_, Or.inr (Or.inl ⟨h1, by dsimp [j₅]; omega⟩)⟩⟩
      rw [h1] at hz
      rw [openRay_five_eq hn 0 j₅ r.2 (by dsimp [j₅]; omega) h1n]
      exact Or.inr hz
    · let j₇ : Fin n := ⟨7 * (n / 12), by omega⟩
      let j₁₁ : Fin n := ⟨11 * (n / 12), by omega⟩
      refine ⟨j₇, fun hz => ⟨?_, Or.inr (Or.inr ⟨h2, by dsimp [j₇]; omega⟩)⟩⟩
      rw [h2] at hz
      rw [openRay_seven_eq hn 0 j₇ r.2 j₁₁ (by dsimp [j₇]; omega) h25 (by dsimp [j₁₁]; omega)]
      exact Or.inl (Or.inl hz)
    · let j₇ : Fin n := ⟨7 * (n / 12), by omega⟩
      let j₅ : Fin n := ⟨5 * (n / 12), by omega⟩
      refine ⟨j₇, fun hz => ⟨?_, Or.inr (Or.inr ⟨h2, by dsimp [j₇]; omega⟩)⟩⟩
      rw [h2] at hz
      rw [openRay_seven_eq hn 0 j₇ j₅ r.2 (by dsimp [j₇]; omega) (by dsimp [j₅]; omega) h211]
      exact Or.inr hz
  obtain ⟨j₁, hj₁⟩ := hparent r₁ h1
  obtain ⟨j₂, hj₂⟩ := hparent r₂ h2
  obtain ⟨hmem1, htag1⟩ := hj₁ hz1
  obtain ⟨hmem2, htag2⟩ := hj₂ hz2
  have hj_eq : j₁ = j₂ := by
    by_contra hne_j
    exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn 0 hne_j) hmem1 hmem2
  subst hj_eq
  -- Now both r₁, r₂ share the same parent j₁ in Fan 0!
  rcases htag1 with ⟨hr1, rfl⟩ | ⟨hr1, h5⟩ | ⟨hr1, h7⟩ <;>
  rcases htag2 with ⟨hr2, hjeq⟩ | ⟨hr2, h5'⟩ | ⟨hr2, h7'⟩
  · exact hne (Prod.ext (hr1.trans hr2.symm) hjeq)
  · -- r₁ = (0, 5m), r₂ = (1, m): check t < sqrt 3 vs t > sqrt 3!
    simp only [part0, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    have h1n : 12 * r₂.2.val = n := by rw [hr2] at h2; simp_all
    rw [hr1] at hz1; rw [hr2] at hz2
    rw [mem_clippedRay_iff_five hn 0 r₁.2 h5'] at hz1
    obtain ⟨t, ht, htlt, hzeq1⟩ := hz1
    obtain ⟨s, hs, hzeq2⟩ := clippedRay_subset_openRay 1 r₂.2 hz2
    have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hdir_eq : dir n 1 r₂.2.val = dir n 0 r₁.2.val := by
      have := vert_next_eq 0
      simp only [dir, next3] at this ⊢; rw [this]
      have ha := (rootPoint_eq_exp_sixth_iff hn r₁.2 5 (by decide)).mpr h5'
      have hb := (rootPoint_eq_exp_sixth_iff hn r₂.2 1 (by decide)).mpr (by omega)
      rw [ha, hb, mul_assoc]; congr 1; unfold rootPoint; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hhit : vert 1 = vert 0 + (Real.sqrt 3 : ℂ) * dir n 0 r₁.2.val :=
      (ray_hits_vertex_iff hn 0 1 (by decide) r₁.2 (Real.sqrt 3) hsq_pos.le).mpr
        ⟨rfl, Or.inl ⟨rfl, h5'⟩⟩
    rw [hhit, hdir_eq] at hzeq2
    have heq : ((Real.sqrt 3 + s - t : ℝ) : ℂ) * dir n 0 r₁.2.val = 0 := by
      push_cast; linear_combination hzeq1 - hzeq2
    have hzero : Real.sqrt 3 + s - t = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (dir_ne_zero n 0 r₁.2.val))
    linarith
  · simp only [part0, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact h1.1 h7'
  · -- symmetric to above: r₁ = (1, m), r₂ = (0, 5m)
    simp only [part0, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    have h1n : 12 * r₁.2.val = n := by rw [hr1] at h1; simp_all
    rw [hr1] at hz1; rw [hr2] at hz2
    rw [← hjeq] at hz2
    rw [mem_clippedRay_iff_five hn 0 j₁ h5] at hz2
    obtain ⟨t, ht, htlt, hzeq2⟩ := hz2
    obtain ⟨s, hs, hzeq1⟩ := clippedRay_subset_openRay 1 r₁.2 hz1
    have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hdir_eq : dir n 1 r₁.2.val = dir n 0 j₁.val := by
      have := vert_next_eq 0
      simp only [dir, next3] at this ⊢; rw [this]
      have ha := (rootPoint_eq_exp_sixth_iff hn j₁ 5 (by decide)).mpr h5
      have hb := (rootPoint_eq_exp_sixth_iff hn r₁.2 1 (by decide)).mpr (by omega)
      rw [ha, hb, mul_assoc]; congr 1; unfold rootPoint; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hhit : vert 1 = vert 0 + (Real.sqrt 3 : ℂ) * dir n 0 j₁.val :=
      (ray_hits_vertex_iff hn 0 1 (by decide) j₁ (Real.sqrt 3) hsq_pos.le).mpr
        ⟨rfl, Or.inl ⟨rfl, h5⟩⟩
    rw [hhit, hdir_eq] at hzeq1
    have heq : ((Real.sqrt 3 + s - t : ℝ) : ℂ) * dir n 0 j₁.val = 0 := by
      push_cast; linear_combination hzeq2 - hzeq1
    have hzero : Real.sqrt 3 + s - t = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (dir_ne_zero n 0 j₁.val))
    linarith
  · exact hdisj_same 1 r₁.2 r₂.2 (fun h => hne (Prod.ext (hr1.trans hr2.symm) h)) (hr1 ▸ hz1) (hr2 ▸ hz2)
  · omega
  · simp only [part0, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rw [hjeq] at h7; exact h2.1 h7
  · omega
  · exact hdisj_same 2 r₁.2 r₂.2 (fun h => hne (Prod.ext (hr1.trans hr2.symm) h)) (hr1 ▸ hz1) (hr2 ▸ hz2)

lemma part1_pairwise_disjoint {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : Fin 3 × Fin n}
    (h1 : r₁ ∈ part1 n) (h2 : r₂ ∈ part1 n) (hne : r₁ ≠ r₂) :
    Disjoint (clippedRay n r₁.1 r₁.2) (clippedRay n r₂.1 r₂.2) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hparent : ∀ r ∈ part1 n, ∃ j₁ : Fin n, z ∈ clippedRay n r.1 r.2 → z ∈ openRay n 1 j₁ ∧
      ((r.1 = 1 ∧ j₁ = r.2) ∨ (r.1 = 2 ∧ 12 * j₁.val = 5 * n)) := by
    intro r hr
    simp only [part1, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨_, ⟨h1', _⟩ | ⟨h2', h2n⟩⟩
    · refine ⟨r.2, fun hz => ⟨?_, Or.inl ⟨h1', rfl⟩⟩⟩
      rw [h1'] at hz; exact clippedRay_subset_openRay 1 r.2 hz
    · let j₅ : Fin n := ⟨5 * r.2.val, by omega⟩
      refine ⟨j₅, fun hz => ⟨?_, Or.inr ⟨h2', by dsimp [j₅]; omega⟩⟩⟩
      rw [h2'] at hz
      rw [openRay_five_eq hn 1 j₅ r.2 (by dsimp [j₅]; omega) h2n]
      exact Or.inr hz
  obtain ⟨j₁, hj₁⟩ := hparent r₁ h1
  obtain ⟨j₂, hj₂⟩ := hparent r₂ h2
  obtain ⟨hmem1, htag1⟩ := hj₁ hz1
  obtain ⟨hmem2, htag2⟩ := hj₂ hz2
  have hj_eq : j₁ = j₂ := by
    by_contra hne_j
    exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn 1 hne_j) hmem1 hmem2
  subst hj_eq
  rcases htag1 with ⟨hr1, rfl⟩ | ⟨hr1, h5⟩ <;> rcases htag2 with ⟨hr2, hjeq⟩ | ⟨hr2, h5'⟩
  · exact hne (Prod.ext (hr1.trans hr2.symm) hjeq)
  · simp only [part1, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    have h2n : 12 * r₂.2.val = n := by rw [hr2] at h2; simp_all
    rw [hr1] at hz1; rw [hr2] at hz2
    rw [mem_clippedRay_iff_five hn 1 r₁.2 h5'] at hz1
    obtain ⟨t, _, htlt, hzeq1⟩ := hz1
    obtain ⟨s, hs, hzeq2⟩ := clippedRay_subset_openRay 2 r₂.2 hz2
    have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hdir_eq : dir n 2 r₂.2.val = dir n 1 r₁.2.val := by
      have := vert_next_eq 1
      simp only [dir, next3] at this ⊢; rw [this]
      have ha := (rootPoint_eq_exp_sixth_iff hn r₁.2 5 (by decide)).mpr h5'
      have hb := (rootPoint_eq_exp_sixth_iff hn r₂.2 1 (by decide)).mpr (by omega)
      rw [ha, hb, mul_assoc]; congr 1; unfold rootPoint; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hhit : vert 2 = vert 1 + (Real.sqrt 3 : ℂ) * dir n 1 r₁.2.val :=
      (ray_hits_vertex_iff hn 1 2 (by decide) r₁.2 (Real.sqrt 3) hsq_pos.le).mpr
        ⟨rfl, Or.inl ⟨rfl, h5'⟩⟩
    rw [hhit, hdir_eq] at hzeq2
    have heq : ((Real.sqrt 3 + s - t : ℝ) : ℂ) * dir n 1 r₁.2.val = 0 := by
      push_cast; linear_combination hzeq1 - hzeq2
    have hzero : Real.sqrt 3 + s - t = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (dir_ne_zero n 1 r₁.2.val))
    linarith
  · simp only [part1, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    have h1n : 12 * r₁.2.val = n := by rw [hr1] at h1; simp_all
    rw [hr1] at hz1; rw [hr2] at hz2; rw [← hjeq] at hz2
    rw [mem_clippedRay_iff_five hn 1 j₁ h5] at hz2
    obtain ⟨t, _, htlt, hzeq2⟩ := hz2
    obtain ⟨s, hs, hzeq1⟩ := clippedRay_subset_openRay 2 r₁.2 hz1
    have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hdir_eq : dir n 2 r₁.2.val = dir n 1 j₁.val := by
      have := vert_next_eq 1
      simp only [dir, next3] at this ⊢; rw [this]
      have ha := (rootPoint_eq_exp_sixth_iff hn j₁ 5 (by decide)).mpr h5
      have hb := (rootPoint_eq_exp_sixth_iff hn r₁.2 1 (by decide)).mpr (by omega)
      rw [ha, hb, mul_assoc]; congr 1; unfold rootPoint; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hhit : vert 2 = vert 1 + (Real.sqrt 3 : ℂ) * dir n 1 j₁.val :=
      (ray_hits_vertex_iff hn 1 2 (by decide) j₁ (Real.sqrt 3) hsq_pos.le).mpr
        ⟨rfl, Or.inl ⟨rfl, h5⟩⟩
    rw [hhit, hdir_eq] at hzeq1
    have heq : ((Real.sqrt 3 + s - t : ℝ) : ℂ) * dir n 1 j₁.val = 0 := by
      push_cast; linear_combination hzeq2 - hzeq1
    have hzero : Real.sqrt 3 + s - t = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (dir_ne_zero n 1 j₁.val))
    linarith
  · exact Set.disjoint_left.mp
      (openRay_disjoint_same_vert hn 2 (fun h => hne (Prod.ext (hr1.trans hr2.symm) h)))
      (clippedRay_subset_openRay 2 r₁.2 (hr1 ▸ hz1)) (clippedRay_subset_openRay 2 r₂.2 (hr2 ▸ hz2))

lemma part2_pairwise_disjoint {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : Fin 3 × Fin n}
    (h1 : r₁ ∈ part2 n) (h2 : r₂ ∈ part2 n) (hne : r₁ ≠ r₂) :
    Disjoint (clippedRay n r₁.1 r₁.2) (clippedRay n r₂.1 r₂.2) := by
  simp only [part2, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hjne : r₁.2 ≠ r₂.2 := fun h => hne (Prod.ext (h1.2.1.trans h2.2.1.symm) h)
  rw [h1.2.1, h2.2.1]
  exact (openRay_disjoint_same_vert hn 2 hjne).mono
    (clippedRay_subset_openRay 2 r₁.2) (clippedRay_subset_openRay 2 r₂.2)

lemma cross_part_subsingleton {n : ℕ} (hn : 3 ≤ n) {r₁ r₂ : Fin 3 × Fin n}
    (hdiff : (r₁ ∈ part0 n ∧ r₂ ∈ part1 n) ∨ (r₁ ∈ part0 n ∧ r₂ ∈ part2 n) ∨
      (r₁ ∈ part1 n ∧ r₂ ∈ part2 n)) :
    (clippedRay n r₁.1 r₁.2 ∩ clippedRay n r₂.1 r₂.2).Subsingleton := by
  intro z₁ ⟨h11, h21⟩ z₂ ⟨h12, h22⟩
  by_contra hzne
  by_cases hi : r₁.1 = r₂.1
  · have hjne : r₁.2 ≠ r₂.2 := by
      intro h
      have heq : r₁ = r₂ := Prod.ext hi h
      subst heq
      rcases hdiff with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Finset.disjoint_left.mp (parts_disjoint_01 n) a b
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) a b
      · exact Finset.disjoint_left.mp (parts_disjoint_12 n) a b
    exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn r₁.1 hjne)
      (clippedRay_subset_openRay r₁.1 r₁.2 h11) (hi ▸ clippedRay_subset_openRay r₂.1 r₂.2 h21)
  · have hcol := two_ray_collinear hn hi hzne
      (clippedRay_subset_openRay _ _ h11) (clippedRay_subset_openRay _ _ h12)
      (clippedRay_subset_openRay _ _ h21) (clippedRay_subset_openRay _ _ h22)
    rcases hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    · simp only [part0, part1, part2, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases r₁ with ⟨i₁, j₁⟩; rcases r₂ with ⟨i₂, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [next3, prev3] <;> omega

/-- Section 5B: Fan decompositions, crossing counts, Step 1, Step 2, and main theorem. -/

lemma fin3_exhaust {a b c i : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a = i ∨ b = i ∨ c = i := by
  have : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  have h : a.val = i.val ∨ b.val = i.val ∨ c.val = i.val := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

lemma dvd_12_of_mul5 {j n : ℕ} (h : 12 * j = 5 * n) : 12 ∣ n := ⟨5 * j - 2 * n, by omega⟩
lemma dvd_12_of_mul7 {j n : ℕ} (h : 12 * j = 7 * n) : 12 ∣ n := ⟨7 * j - 4 * n, by omega⟩
lemma dvd_12_of_mul11 {j n : ℕ} (h : 12 * j = 11 * n) : 12 ∣ n := ⟨n - j, by omega⟩

lemma vert_mem_closedFan_iff {n : ℕ} (hn : 3 ≤ n) (i k : Fin 3) (hki : k ≠ i) :
    vert k ∈ closedFan n i ↔ 12 ∣ n := by
  have hk_cases : k = next3 i ∨ k = prev3 i := by
    fin_cases i <;> fin_cases k <;> simp_all [next3, prev3]
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro (heq | hray)
    · exfalso
      have hne : vert k ≠ vert i := by
        intro h
        have hsub : vert k - vert i = 0 := sub_eq_zero.mpr h
        rcases hk_cases with rfl | rfl
        · rw [vert_next_sub] at hsub
          have hnm := congrArg norm hsub
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg hsq_pos.le, vert_norm,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, norm_zero] at hnm
          linarith
        · rw [vert_prev_sub] at hsub
          have hnm := congrArg norm hsub
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg hsq_pos.le, vert_norm,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, norm_zero] at hnm
          linarith
      exact hne heq
    · obtain ⟨j, t, ht, hhit⟩ := Set.mem_iUnion.mp hray
      have := (ray_hits_vertex_iff hn i k hki j t ht.le).mp hhit
      rcases this.2 with ⟨_, h5⟩ | ⟨_, h7⟩
      · exact dvd_12_of_mul5 h5
      · exact dvd_12_of_mul7 h7
  · rintro ⟨m, rfl⟩
    have hm : 0 < m := by omega
    refine Or.inr ?_
    rcases hk_cases with rfl | rfl
    · let j₅ : Fin (12 * m) := ⟨5 * m, by omega⟩
      refine Set.mem_iUnion.mpr ⟨j₅, Real.sqrt 3, hsq_pos, ?_⟩
      exact (ray_hits_vertex_iff hn i (next3 i) (by fin_cases i <;> decide) j₅ (Real.sqrt 3)
        hsq_pos.le).mpr ⟨rfl, Or.inl ⟨rfl, by dsimp [j₅]; ring⟩⟩
    · let j₇ : Fin (12 * m) := ⟨7 * m, by omega⟩
      refine Set.mem_iUnion.mpr ⟨j₇, Real.sqrt 3, hsq_pos, ?_⟩
      exact (ray_hits_vertex_iff hn i (prev3 i) (by fin_cases i <;> decide) j₇ (Real.sqrt 3)
        hsq_pos.le).mpr ⟨rfl, Or.inr ⟨rfl, by dsimp [j₇]; ring⟩⟩

lemma closedFan0_decomp {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hzv : ∀ k : Fin 3, z ≠ vert k) :
    z ∈ closedFan n 0 ↔ ∃ r ∈ part0 n, z ∈ clippedRay n r.1 r.2 := by
  constructor
  · rintro (hz0 | hray)
    · exact absurd hz0 (hzv 0)
    · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hray
      by_cases h5 : 12 * j₀.val = 5 * n
      · obtain ⟨m, hm⟩ := dvd_12_of_mul5 h5
        let j₁ : Fin n := ⟨m, by omega⟩
        have h1n : 12 * j₁.val = n := by dsimp [j₁]; omega
        rw [openRay_five_eq hn 0 j₀ j₁ h5 h1n] at hj₀
        rcases hj₀ with (hc | hv) | hc
        · exact ⟨(0, j₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Or.inl rfl⟩, hc⟩
        · exact absurd hv (hzv 1)
        · exact ⟨(1, j₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j₁]; omega⟩, Or.inr (Or.inl ⟨rfl, h1n⟩)⟩, hc⟩
      · by_cases h7 : 12 * j₀.val = 7 * n
        · obtain ⟨m, hm⟩ := dvd_12_of_mul7 h7
          let j₅ : Fin n := ⟨5 * m, by omega⟩
          let j₁₁ : Fin n := ⟨11 * m, by omega⟩
          have h5' : 12 * j₅.val = 5 * n := by dsimp [j₅]; omega
          have h11' : 12 * j₁₁.val = 11 * n := by dsimp [j₁₁]; omega
          rw [openRay_seven_eq hn 0 j₀ j₅ j₁₁ h7 h5' h11'] at hj₀
          rcases hj₀ with (hc | hv) | hc
          · exact ⟨(2, j₅), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j₅]; omega⟩, Or.inr (Or.inr ⟨rfl, Or.inl h5'⟩)⟩, hc⟩
          · exact absurd hv (hzv 2)
          · exact ⟨(2, j₁₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j₁₁]; omega⟩, Or.inr (Or.inr ⟨rfl, Or.inr h11'⟩)⟩, hc⟩
        · refine ⟨(0, j₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7⟩, Or.inl rfl⟩, ?_⟩
          exact (mem_clippedRay_iff_unclipped hn 0 j₀ h5 h7 z).mpr hj₀
  · rintro ⟨r, hr, hzr⟩
    exact part0_subset_fan0 hn hr hzr

lemma closedFan01_decomp {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hzv : ∀ k : Fin 3, z ≠ vert k) :
    z ∈ closedFan n 0 ∪ closedFan n 1 ↔
      (∃ r ∈ part0 n, z ∈ clippedRay n r.1 r.2) ∨ (∃ r ∈ part1 n, z ∈ clippedRay n r.1 r.2) := by
  constructor
  · rintro (h0 | h1)
    · exact Or.inl ((closedFan0_decomp hn hzv).mp h0)
    · rcases h1 with hz1 | hray
      · exact absurd hz1 (hzv 1)
      · obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hray
        by_cases h1n : 12 * j₁.val = n
        · left
          refine ⟨(1, j₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Or.inr (Or.inl ⟨rfl, h1n⟩)⟩, ?_⟩
          exact (mem_clippedRay_iff_unclipped hn 1 j₁ (by omega) (by omega) z).mpr hj₁
        · by_cases h7 : 12 * j₁.val = 7 * n
          · left
            obtain ⟨m, hm⟩ := dvd_12_of_mul7 h7
            let j₅ : Fin n := ⟨5 * m, by omega⟩
            let j₁₁ : Fin n := ⟨11 * m, by omega⟩
            have h5' : 12 * j₅.val = 5 * n := by dsimp [j₅]; omega
            have h11' : 12 * j₁₁.val = 11 * n := by dsimp [j₁₁]; omega
            rw [openRay_seven_eq hn 1 j₁ j₅ j₁₁ h7 h5' h11'] at hj₁
            rcases hj₁ with (hc | hv) | hc
            · exact ⟨(0, j₅), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j₅]; omega⟩, Or.inl rfl⟩, hc⟩
            · exact absurd hv (hzv 0)
            · exact ⟨(0, j₁₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j₁₁]; omega⟩, Or.inl rfl⟩, hc⟩
          · right
            by_cases h5 : 12 * j₁.val = 5 * n
            · obtain ⟨m, hm⟩ := dvd_12_of_mul5 h5
              let j₂ : Fin n := ⟨m, by omega⟩
              have h2n : 12 * j₂.val = n := by dsimp [j₂]; omega
              rw [openRay_five_eq hn 1 j₁ j₂ h5 h2n] at hj₁
              rcases hj₁ with (hc | hv) | hc
              · exact ⟨(1, j₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7⟩, Or.inl ⟨rfl, h1n⟩⟩, hc⟩
              · exact absurd hv (hzv 2)
              · exact ⟨(2, j₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j₂]; omega⟩, Or.inr ⟨rfl, h2n⟩⟩, hc⟩
            · refine ⟨(1, j₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7⟩, Or.inl ⟨rfl, h1n⟩⟩, ?_⟩
              exact (mem_clippedRay_iff_unclipped hn 1 j₁ h5 h7 z).mpr hj₁
  · rintro (⟨r, hr, hzr⟩ | ⟨r, hr, hzr⟩)
    · exact Or.inl (part0_subset_fan0 hn hr hzr)
    · exact Or.inr (part1_subset_fan1 hn hr hzr)

noncomputable def crossPairs (n : ℕ) (A B : Finset (Fin 3 × Fin n)) : Finset ((Fin 3 × Fin n) × (Fin 3 × Fin n)) :=
  (A ×ˢ B).filter (fun p => (clippedRay n p.1.1 p.1.2 ∩ clippedRay n p.2.1 p.2.2).Nonempty)

noncomputable def crossTriples (n : ℕ) : Finset (((Fin 3 × Fin n) × (Fin 3 × Fin n)) × (Fin 3 × Fin n)) :=
  ((part0 n ×ˢ part1 n) ×ˢ part2 n).filter (fun t =>
    (clippedRay n t.1.1.1 t.1.1.2 ∩ clippedRay n t.1.2.1 t.1.2.2 ∩ clippedRay n t.2.1 t.2.2).Nonempty)

lemma pairCrossings_eq {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
      p.1.1 < p.2.1 ∧
      12 * p.1.2.val ≠ 7 * n ∧ 12 * p.2.2.val ≠ 7 * n ∧
      ∃ z : ℂ, clippedRay n p.1.1 p.1.2 z ∧ clippedRay n p.2.1 p.2.2 z} =
    (crossPairs n (part0 n) (part1 n)).card +
      (crossPairs n (part0 n) (part2 n)).card +
      (crossPairs n (part1 n) (part2 n)).card := by
  let LHS : Finset ((Fin 3 × Fin n) × (Fin 3 × Fin n)) :=
    Finset.univ.filter (fun p => p.1.1 < p.2.1 ∧ p.1 ∈ dedupRays n ∧ p.2 ∈ dedupRays n ∧
      (clippedRay n p.1.1 p.1.2 ∩ clippedRay n p.2.1 p.2.2).Nonempty)
  have hLHS : Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
      p.1.1 < p.2.1 ∧
      12 * p.1.2.val ≠ 7 * n ∧ 12 * p.2.2.val ≠ 7 * n ∧
      ∃ z : ℂ, clippedRay n p.1.1 p.1.2 z ∧ clippedRay n p.2.1 p.2.2 z} = LHS.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext p
    simp only [LHS, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty,
      Set.mem_inter_iff]
    rfl
  rw [hLHS]
  let C01 := crossPairs n (part0 n) (part1 n)
  let C02 := crossPairs n (part0 n) (part2 n)
  let C12 := crossPairs n (part1 n) (part2 n)
  have hd01_02 : Disjoint C01 C02 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp (parts_disjoint_12 n)
      (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
  have hd01_12 : Disjoint C01 C12 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp (parts_disjoint_01 n)
      (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  have hd02_12 : Disjoint C02 C12 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp (parts_disjoint_01 n)
      (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  let RHS := C01 ∪ C02 ∪ C12
  have hRHS : RHS.card = C01.card + C02.card + C12.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd01_12, hd02_12⟩),
      Finset.card_union_of_disjoint hd01_02]
  rw [← hRHS]
  -- Bijection RHS → LHS: order pair p = (a, b) by vertex index (a.1 < b.1 ? (a, b) : (b, a))
  symm
  let ordV : (Fin 3 × Fin n) × (Fin 3 × Fin n) → (Fin 3 × Fin n) × (Fin 3 × Fin n) :=
    fun p => if p.1.1 < p.2.1 then p else (p.2, p.1)
  have hmem_dedup : ∀ r, r ∈ part0 n ∨ r ∈ part1 n ∨ r ∈ part2 n → r ∈ dedupRays n := by
    intro r hr; rw [← parts_union n]; simp only [Finset.mem_union]; tauto
  have hne_vert : ∀ p ∈ RHS, p.1.1 ≠ p.2.1 := by
    intro p hp heq
    have hdisj_p : p.1 ≠ p.2 := by
      rintro heq'
      simp only [RHS, Finset.mem_union, C01, C02, C12, crossPairs, Finset.mem_filter,
        Finset.mem_product] at hp
      rcases hp with (⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩) | ⟨⟨ha, hb⟩, _⟩
      · exact Finset.disjoint_left.mp (parts_disjoint_01 n) ha (heq' ▸ hb)
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) ha (heq' ▸ hb)
      · exact Finset.disjoint_left.mp (parts_disjoint_12 n) ha (heq' ▸ hb)
    have hne_j : p.1.2 ≠ p.2.2 := fun h => hdisj_p (Prod.ext heq h)
    have hne_inter : (clippedRay n p.1.1 p.1.2 ∩ clippedRay n p.2.1 p.2.2).Nonempty := by
      simp only [RHS, Finset.mem_union, C01, C02, C12, crossPairs, Finset.mem_filter] at hp
      rcases hp with (h | h) | h <;> exact h.2
    obtain ⟨z, h1, h2⟩ := hne_inter
    exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn p.1.1 hne_j)
      (clippedRay_subset_openRay _ _ h1) (heq ▸ clippedRay_subset_openRay _ _ h2)
  refine Finset.card_bij (fun p _ => ordV p) ?_ ?_ ?_
  · intro p hp
    have hvne := hne_vert p hp
    have ⟨hd1, hd2, hinter⟩ : p.1 ∈ dedupRays n ∧ p.2 ∈ dedupRays n ∧
        (clippedRay n p.1.1 p.1.2 ∩ clippedRay n p.2.1 p.2.2).Nonempty := by
      simp only [RHS, Finset.mem_union, C01, C02, C12, crossPairs, Finset.mem_filter,
        Finset.mem_product] at hp
      rcases hp with (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩) | ⟨⟨ha, hb⟩, h⟩
      · exact ⟨hmem_dedup _ (Or.inl ha), hmem_dedup _ (Or.inr (Or.inl hb)), h⟩
      · exact ⟨hmem_dedup _ (Or.inl ha), hmem_dedup _ (Or.inr (Or.inr hb)), h⟩
      · exact ⟨hmem_dedup _ (Or.inr (Or.inl ha)), hmem_dedup _ (Or.inr (Or.inr hb)), h⟩
    simp only [ordV, LHS, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hlt
    · exact ⟨hlt, hd1, hd2, hinter⟩
    · refine ⟨lt_of_le_of_ne (not_lt.mp hlt) hvne.symm, hd2, hd1, ?_⟩
      obtain ⟨z, h1, h2⟩ := hinter; exact ⟨z, h2, h1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hdisj_parts : ∀ a b, (a, b) ∈ RHS → (b, a) ∉ RHS := by
      intro a b h1 h2
      simp only [RHS, Finset.mem_union, C01, C02, C12, crossPairs, Finset.mem_filter,
        Finset.mem_product] at h1 h2
      rcases h1 with (⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩) | ⟨⟨ha, hb⟩, _⟩ <;>
      rcases h2 with (⟨⟨hb', ha'⟩, _⟩ | ⟨⟨hb', ha'⟩, _⟩) | ⟨⟨hb', ha'⟩, _⟩
      · exact Finset.disjoint_left.mp (parts_disjoint_01 n) ha ha'
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) ha ha'
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) ha ha'
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) hb' hb
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) hb' hb
      · exact Finset.disjoint_left.mp (parts_disjoint_12 n) hb' hb
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) hb' hb
      · exact Finset.disjoint_left.mp (parts_disjoint_02 n) hb' hb
      · exact Finset.disjoint_left.mp (parts_disjoint_12 n) hb' hb
    simp only [ordV] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · exfalso; rw [heq] at hp₁; exact hdisj_parts _ _ hp₂ hp₁
    · exfalso; rw [← heq] at hp₂; exact hdisj_parts _ _ hp₁ hp₂
    · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro q hq
    simp only [LHS, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hlt, hd1, hd2, hinter⟩ := hq
    have h1p : q.1 ∈ part0 n ∨ q.1 ∈ part1 n ∨ q.1 ∈ part2 n := by
      rw [← parts_union n] at hd1; simp only [Finset.mem_union] at hd1; tauto
    have h2p : q.2 ∈ part0 n ∨ q.2 ∈ part1 n ∨ q.2 ∈ part2 n := by
      rw [← parts_union n] at hd2; simp only [Finset.mem_union] at hd2; tauto
    have hqne : q.1 ≠ q.2 := fun h => (ne_of_lt hlt) (congrArg Prod.fst h)
    have hswap : (clippedRay n q.2.1 q.2.2 ∩ clippedRay n q.1.1 q.1.2).Nonempty := by
      obtain ⟨z, a, b⟩ := hinter; exact ⟨z, b, a⟩
    rcases h1p with h10 | h11 | h12 <;> rcases h2p with h20 | h21 | h22
    · exfalso; obtain ⟨z, a, b⟩ := hinter
      exact Set.disjoint_left.mp (part0_pairwise_disjoint hn h10 h20 hqne) a b
    · refine ⟨q, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h10, h21⟩, hinter⟩)))), ?_⟩
      simp [ordV, hlt]
    · refine ⟨q, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h10, h22⟩, hinter⟩)))), ?_⟩
      simp [ordV, hlt]
    · refine ⟨(q.2, q.1), Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h20, h11⟩, hswap⟩)))), ?_⟩
      simp [ordV, not_lt.mpr hlt.le]
    · exfalso; obtain ⟨z, a, b⟩ := hinter
      exact Set.disjoint_left.mp (part1_pairwise_disjoint hn h11 h21 hqne) a b
    · refine ⟨q, Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h11, h22⟩, hinter⟩)), ?_⟩
      simp [ordV, hlt]
    · refine ⟨(q.2, q.1), Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h20, h12⟩, hswap⟩)))), ?_⟩
      simp [ordV, not_lt.mpr hlt.le]
    · refine ⟨(q.2, q.1), Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h21, h12⟩, hswap⟩)), ?_⟩
      simp [ordV, not_lt.mpr hlt.le]
    · exfalso; obtain ⟨z, a, b⟩ := hinter
      exact Set.disjoint_left.mp (part2_pairwise_disjoint hn h12 h22 hqne) a b

lemma tripleCrossings_eq {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {f : Fin 3 → Fin n //
      (∀ i : Fin 3, 12 * (f i).val ≠ 7 * n) ∧
      ∃ z : ℂ, ∀ i : Fin 3, clippedRay n i (f i) z} =
    (crossTriples n).card := by
  let LHS : Finset (Fin 3 → Fin n) :=
    Finset.univ.filter (fun f => (∀ i : Fin 3, (i, f i) ∈ dedupRays n) ∧
      ∃ z : ℂ, ∀ i : Fin 3, z ∈ clippedRay n i (f i))
  have hLHS : Nat.card {f : Fin 3 → Fin n //
      (∀ i : Fin 3, 12 * (f i).val ≠ 7 * n) ∧
      ∃ z : ℂ, ∀ i : Fin 3, clippedRay n i (f i) z} = LHS.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext f
    simp only [LHS, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hLHS]
  symm
  -- Given t = ((r0, r1), r2) ∈ crossTriples n, their vertices r0.1, r1.1, r2.1 are pairwise distinct!
  let toFun : ((Fin 3 × Fin n) × (Fin 3 × Fin n)) × (Fin 3 × Fin n) → (Fin 3 → Fin n) :=
    fun t i => if t.1.1.1 = i then t.1.1.2 else if t.1.2.1 = i then t.1.2.2 else t.2.2
  have ht_distinct : ∀ t ∈ crossTriples n,
      t.1.1.1 ≠ t.1.2.1 ∧ t.1.1.1 ≠ t.2.1 ∧ t.1.2.1 ≠ t.2.1 := by
    intro t ht
    simp only [crossTriples, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, z, ⟨hz0, hz1⟩, hz2⟩ := ht
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hne : t.1.1 ≠ t.1.2 := fun h => Finset.disjoint_left.mp (parts_disjoint_01 n) h0 (h ▸ h1)
      have hjne : t.1.1.2 ≠ t.1.2.2 := fun h => hne (Prod.ext heq h)
      exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn t.1.1.1 hjne)
        (clippedRay_subset_openRay _ _ hz0) (heq ▸ clippedRay_subset_openRay _ _ hz1)
    · intro heq
      have hne : t.1.1 ≠ t.2 := fun h => Finset.disjoint_left.mp (parts_disjoint_02 n) h0 (h ▸ h2)
      have hjne : t.1.1.2 ≠ t.2.2 := fun h => hne (Prod.ext heq h)
      exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn t.1.1.1 hjne)
        (clippedRay_subset_openRay _ _ hz0) (heq ▸ clippedRay_subset_openRay _ _ hz2)
    · intro heq
      have hne : t.1.2 ≠ t.2 := fun h => Finset.disjoint_left.mp (parts_disjoint_12 n) h1 (h ▸ h2)
      have hjne : t.1.2.2 ≠ t.2.2 := fun h => hne (Prod.ext heq h)
      exact Set.disjoint_left.mp (openRay_disjoint_same_vert hn t.1.2.1 hjne)
        (clippedRay_subset_openRay _ _ hz1) (heq ▸ clippedRay_subset_openRay _ _ hz2)
  have hmem_dedup : ∀ r, r ∈ part0 n ∨ r ∈ part1 n ∨ r ∈ part2 n → r ∈ dedupRays n := by
    intro r hr; rw [← parts_union n]; simp only [Finset.mem_union]; tauto
  refine Finset.card_bij (fun t _ => toFun t) ?_ ?_ ?_
  · intro t ht
    have hdist := ht_distinct t ht
    simp only [crossTriples, Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, z, ⟨hz0, hz1⟩, hz2⟩ := ht
    have hcov3 : ∀ i : Fin 3, t.1.1.1 = i ∨ t.1.2.1 = i ∨ t.2.1 = i := fun i =>
      fin3_exhaust hdist.1 hdist.2.1 hdist.2.2
    simp only [LHS, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => ?_, z, fun i => ?_⟩
    · simp only [toFun]
      split_ifs with h1' h2'
      · rw [← h1']; exact hmem_dedup _ (Or.inl h0)
      · rw [← h2']; exact hmem_dedup _ (Or.inr (Or.inl h1))
      · have h3' : t.2.1 = i := by rcases hcov3 i with h | h | h <;> simp_all
        rw [← h3']; exact hmem_dedup _ (Or.inr (Or.inr h2))
    · simp only [toFun]
      split_ifs with h1' h2'
      · rw [← h1']; exact hz0
      · rw [← h2']; exact hz1
      · have h3' : t.2.1 = i := by rcases hcov3 i with h | h | h <;> simp_all
        rw [← h3']; exact hz2
  · intro t₁ ht₁ t₂ ht₂ heq
    have hd1 := ht_distinct t₁ ht₁
    have hd2 := ht_distinct t₂ ht₂
    simp only [crossTriples, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
    have hpair_in : ∀ t, t.1.1.1 ≠ t.1.2.1 → t.1.1.1 ≠ t.2.1 → t.1.2.1 ≠ t.2.1 →
        (t.1.1.1, toFun t t.1.1.1) = t.1.1 ∧
        (t.1.2.1, toFun t t.1.2.1) = t.1.2 ∧
        (t.2.1, toFun t t.2.1) = t.2 := by
      intro t a b c
      refine ⟨Prod.ext rfl (by simp only [toFun, if_pos rfl]),
        Prod.ext rfl (by simp only [toFun, if_neg a, ↓reduceIte]),
        Prod.ext rfl (by simp only [toFun, if_neg b, if_neg c])⟩
    have h1 := hpair_in t₁ hd1.1 hd1.2.1 hd1.2.2
    have h2 := hpair_in t₂ hd2.1 hd2.2.1 hd2.2.2
    have hmem_set : ∀ r, (r = t₁.1.1 ∨ r = t₁.1.2 ∨ r = t₁.2) →
        (r = t₂.1.1 ∨ r = t₂.1.2 ∨ r = t₂.2) := by
      intro r hr
      have hf : (r.1, toFun t₁ r.1) = r := by
        rcases hr with rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2
      rw [heq] at hf
      have hcov3 : t₂.1.1.1 = r.1 ∨ t₂.1.2.1 = r.1 ∨ t₂.2.1 = r.1 :=
        fin3_exhaust hd2.1 hd2.2.1 hd2.2.2
      rcases hcov3 with h | h | h
      · left; rw [← hf, ← h, h2.1]
      · right; left; rw [← hf, ← h, h2.2.1]
      · right; right; rw [← hf, ← h, h2.2.2]
    have e0 : t₁.1.1 = t₂.1.1 := by
      rcases hmem_set t₁.1.1 (Or.inl rfl) with h | h | h
      · exact h
      · exfalso; exact Finset.disjoint_left.mp (parts_disjoint_01 n) ht₁.1.1.1 (h ▸ ht₂.1.1.2)
      · exfalso; exact Finset.disjoint_left.mp (parts_disjoint_02 n) ht₁.1.1.1 (h ▸ ht₂.1.2)
    have e1 : t₁.1.2 = t₂.1.2 := by
      rcases hmem_set t₁.1.2 (Or.inr (Or.inl rfl)) with h | h | h
      · exfalso; exact Finset.disjoint_left.mp (parts_disjoint_01 n) (h ▸ ht₂.1.1.1) ht₁.1.1.2
      · exact h
      · exfalso; exact Finset.disjoint_left.mp (parts_disjoint_12 n) ht₁.1.1.2 (h ▸ ht₂.1.2)
    have e2 : t₁.2 = t₂.2 := by
      rcases hmem_set t₁.2 (Or.inr (Or.inr rfl)) with h | h | h
      · exfalso; exact Finset.disjoint_left.mp (parts_disjoint_02 n) (h ▸ ht₂.1.1.1) ht₁.1.2
      · exfalso; exact Finset.disjoint_left.mp (parts_disjoint_12 n) (h ▸ ht₂.1.1.2) ht₁.1.2
      · exact h
    exact Prod.ext (Prod.ext e0 e1) e2
  · intro f hf
    simp only [LHS, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hded, z, hz⟩ := hf
    have hp (i : Fin 3) : (i, f i) ∈ part0 n ∨ (i, f i) ∈ part1 n ∨ (i, f i) ∈ part2 n := by
      have := hded i; rw [← parts_union n] at this; simp only [Finset.mem_union] at this; tauto
    -- No two distinct i, j can lie in the same part because z lies in both clippedRay
    have hno0 : ∀ i j : Fin 3, i ≠ j → (i, f i) ∈ part0 n → (j, f j) ∈ part0 n → False := fun i j hij h1 h2 =>
      Set.disjoint_left.mp (part0_pairwise_disjoint hn h1 h2 (fun h => hij (congrArg Prod.fst h))) (hz i) (hz j)
    have hno1 : ∀ i j : Fin 3, i ≠ j → (i, f i) ∈ part1 n → (j, f j) ∈ part1 n → False := fun i j hij h1 h2 =>
      Set.disjoint_left.mp (part1_pairwise_disjoint hn h1 h2 (fun h => hij (congrArg Prod.fst h))) (hz i) (hz j)
    have hno2 : ∀ i j : Fin 3, i ≠ j → (i, f i) ∈ part2 n → (j, f j) ∈ part2 n → False := fun i j hij h1 h2 =>
      Set.disjoint_left.mp (part2_pairwise_disjoint hn h1 h2 (fun h => hij (congrArg Prod.fst h))) (hz i) (hz j)
    have hex0 : ∃ i₀ : Fin 3, (i₀, f i₀) ∈ part0 n := by
      by_contra hall; push Not at hall
      rcases hp 0 with h0 | h0 | h0; · exact hall 0 h0
      all_goals rcases hp 1 with h1 | h1 | h1; · exact hall 1 h1
      all_goals rcases hp 2 with h2 | h2 | h2; · exact hall 2 h2
      all_goals first | exact hno1 0 1 (by decide) h0 h1 | exact hno1 0 2 (by decide) h0 h2 |
        exact hno1 1 2 (by decide) h1 h2 | exact hno2 0 1 (by decide) h0 h1 |
        exact hno2 0 2 (by decide) h0 h2 | exact hno2 1 2 (by decide) h1 h2
    have hex1 : ∃ i₁ : Fin 3, (i₁, f i₁) ∈ part1 n := by
      by_contra hall; push Not at hall
      rcases hp 0 with h0 | h0 | h0
      · rcases hp 1 with h1 | h1 | h1
        · exact hno0 0 1 (by decide) h0 h1
        · exact hall 1 h1
        · rcases hp 2 with h2 | h2 | h2
          · exact hno0 0 2 (by decide) h0 h2
          · exact hall 2 h2
          · exact hno2 1 2 (by decide) h1 h2
      · exact hall 0 h0
      · rcases hp 1 with h1 | h1 | h1
        · rcases hp 2 with h2 | h2 | h2
          · exact hno0 1 2 (by decide) h1 h2
          · exact hall 2 h2
          · exact hno2 0 2 (by decide) h0 h2
        · exact hall 1 h1
        · exact hno2 0 1 (by decide) h0 h1
    have hex2 : ∃ i₂ : Fin 3, (i₂, f i₂) ∈ part2 n := by
      by_contra hall; push Not at hall
      rcases hp 0 with h0 | h0 | h0
      · rcases hp 1 with h1 | h1 | h1
        · exact hno0 0 1 (by decide) h0 h1
        · rcases hp 2 with h2 | h2 | h2
          · exact hno0 0 2 (by decide) h0 h2
          · exact hno1 1 2 (by decide) h1 h2
          · exact hall 2 h2
        · exact hall 1 h1
      · rcases hp 1 with h1 | h1 | h1
        · rcases hp 2 with h2 | h2 | h2
          · exact hno0 1 2 (by decide) h1 h2
          · exact hno1 0 2 (by decide) h0 h2
          · exact hall 2 h2
        · exact hno1 0 1 (by decide) h0 h1
        · exact hall 1 h1
      · exact hall 0 h0
    obtain ⟨i₀, hi₀⟩ := hex0
    obtain ⟨i₁, hi₁⟩ := hex1
    obtain ⟨i₂, hi₂⟩ := hex2
    have h01 : i₀ ≠ i₁ := fun h => Finset.disjoint_left.mp (parts_disjoint_01 n) hi₀ (h ▸ hi₁)
    have h02 : i₀ ≠ i₂ := fun h => Finset.disjoint_left.mp (parts_disjoint_02 n) hi₀ (h ▸ hi₂)
    have h12 : i₁ ≠ i₂ := fun h => Finset.disjoint_left.mp (parts_disjoint_12 n) hi₁ (h ▸ hi₂)
    refine ⟨(((i₀, f i₀), (i₁, f i₁)), (i₂, f i₂)), ?_, ?_⟩
    · simp only [crossTriples, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hi₀, hi₁⟩, hi₂⟩, z, ⟨hz i₀, hz i₁⟩, hz i₂⟩
    · ext i
      simp only [toFun]
      split_ifs with h1' h2'
      · rw [h1']
      · rw [h2']
      · have h3' : i₂ = i := by
          rcases fin3_exhaust h01 h02 h12 (i := i) with h | h | h <;> simp_all
        rw [h3']

/-- Reusable bijection between crossing times on a ray segment and crossing partner rays in a disjoint part. -/
lemma crossingTimes_bijection {n : ℕ} (i : Fin 3) (j : Fin n)
    (r : Fin 3 × Fin n) (B : Finset (Fin 3 × Fin n))
    (hB_disj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (clippedRay n b₁.1 b₁.2) (clippedRay n b₂.1 b₂.2))
    (hsub : ∀ b ∈ B, (clippedRay n b.1 b.2 ∩ clippedRay n r.1 r.2).Subsingleton)
    (I : Set ℝ)
    (hI_eq : ∀ z : ℂ, z ∈ clippedRay n r.1 r.2 ↔ ∃ t ∈ I, z = vert i + (t : ℂ) * dir n i j.val) :
    ∃ P : Finset ℝ,
      (∀ t ∈ P, t ∈ I) ∧
      (∀ t ∈ I, t ∈ P ↔ ∃ b ∈ B, vert i + (t : ℂ) * dir n i j.val ∈ clippedRay n b.1 b.2) ∧
      P.card = (B.filter (fun b => (clippedRay n b.1 b.2 ∩ clippedRay n r.1 r.2).Nonempty)).card := by
  let B' := B.filter (fun b => (clippedRay n b.1 b.2 ∩ clippedRay n r.1 r.2).Nonempty)
  have hex_t : ∀ b ∈ B', ∃ t ∈ I, vert i + (t : ℂ) * dir n i j.val ∈ clippedRay n b.1 b.2 := by
    intro b hb
    obtain ⟨z, hzb, hzr⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨t, htI, rfl⟩ := (hI_eq z).mp hzr
    exact ⟨t, htI, hzb⟩
  let f : Fin 3 × Fin n → ℝ := fun b =>
    if h : b ∈ B' then Classical.choose (hex_t b h) else 0
  have hf_spec : ∀ b (hb : b ∈ B'), f b ∈ I ∧
      vert i + (f b : ℂ) * dir n i j.val ∈ clippedRay n b.1 b.2 := by
    intro b hb
    simp only [f, dif_pos hb]
    exact Classical.choose_spec (hex_t b hb)
  let P := B'.image f
  have hf_inj : Set.InjOn f B' := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hs1 := hf_spec b₁ hb₁
    have hs2 := hf_spec b₂ hb₂
    rw [heq] at hs1
    by_contra hne
    exact Set.disjoint_left.mp
      (hB_disj b₁ (Finset.mem_filter.mp hb₁).1 b₂ (Finset.mem_filter.mp hb₂).1 hne)
      hs1.2 hs2.2
  refine ⟨P, ?_, ?_, Finset.card_image_of_injOn hf_inj⟩
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact (hf_spec b hb).1
  · intro t htI
    constructor
    · intro htP
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp htP
      exact ⟨b, (Finset.mem_filter.mp hb).1, (hf_spec b hb).2⟩
    · rintro ⟨b, hbB, hzb⟩
      have hzr : vert i + (t : ℂ) * dir n i j.val ∈ clippedRay n r.1 r.2 :=
        (hI_eq _).mpr ⟨t, htI, rfl⟩
      have hbB' : b ∈ B' := Finset.mem_filter.mpr ⟨hbB, ⟨_, hzb, hzr⟩⟩
      have hsf := hf_spec b hbB'
      have hzr' : vert i + (f b : ℂ) * dir n i j.val ∈ clippedRay n r.1 r.2 :=
        (hI_eq _).mpr ⟨f b, hsf.1, rfl⟩
      have hzeq : vert i + (f b : ℂ) * dir n i j.val = vert i + (t : ℂ) * dir n i j.val :=
        hsub b hbB ⟨hsf.2, hzr'⟩ ⟨hzb, hzr⟩
      have hteq : f b = t := by
        have h0 : ((f b - t : ℝ) : ℂ) * dir n i j.val = 0 := by push_cast; linear_combination hzeq
        have := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (dir_ne_zero n i j.val))
        linarith
      exact hteq ▸ Finset.mem_image_of_mem f hbB'

/-- Step 1A (12 ∣ n): Number of nonempty Fan 0 + Fan 1 sector pairs is `2*n - 1 + |crossPairs part0 part1|`. -/
lemma card_F2_eq_dvd {n : ℕ} (hn : 3 ≤ n) (h12 : 12 ∣ n) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => (openSector n 0 p.1 ∩ openSector n 1 p.2).Nonempty)).card =
    2 * n - 1 + (crossPairs n (part0 n) (part1 n)).card := by
  let F2 := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => (openSector n 0 p.1 ∩ openSector n 1 p.2).Nonempty)
  have hF2_sum : F2.card = ∑ j₀ : Fin n,
      (Finset.univ.filter (fun j₁ : Fin n => (openSector n 0 j₀ ∩ openSector n 1 j₁).Nonempty)).card := by
    rw [Finset.card_eq_sum_ones]
    have hprod : (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ := by ext p; simp
    simp only [F2, Finset.sum_filter, hprod, Finset.sum_product]
    congr 1; ext j₀; rw [Finset.card_filter]
  have hv1_fan0 : vert 1 ∈ closedFan n 0 :=
    (vert_mem_closedFan_iff hn 0 1 (by decide)).mpr h12
  have hnot : ∀ j₀ : Fin n, vert 1 ∉ openSector n 0 j₀ := by
    intro j₀ hmem
    have : vert 1 ∈ (closedFan n 0)ᶜ := by
      rw [compl_closedFan_eq_iUnion hn 0]; exact Set.mem_iUnion.mpr ⟨j₀, hmem⟩
    exact this hv1_fan0
  have hstep1 : F2.card = n + ∑ j₁ : Fin n,
      (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card := by
    rw [hF2_sum]
    have hterm (j₀ : Fin n) :
        (Finset.univ.filter (fun j₁ : Fin n => (openSector n 0 j₀ ∩ openSector n 1 j₁).Nonempty)).card =
        1 + (Finset.univ.filter (fun j₁ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card :=
      convex_fan_card_not_mem hn 1 (openSector_nonempty hn 0 j₀) (openSector_isOpen n 0 j₀)
        (openSector_convex hn 0 j₀) (hnot j₀)
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    congr 1
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hstep1]
  obtain ⟨m, hm_eq⟩ := h12
  have hm_pos : 0 < m := by omega
  let jm1 : Fin n := ⟨m, by omega⟩
  let jm5 : Fin n := ⟨5 * m, by omega⟩
  let jm7 : Fin n := ⟨7 * m, by omega⟩
  let jm11 : Fin n := ⟨11 * m, by omega⟩
  have hjm1_p0 : (1, jm1) ∈ part0 n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩ <;>
      (dsimp only [jm1]; omega)
  have hjm5_p0 : (0, jm5) ∈ part0 n :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [jm5]; omega⟩, Or.inl rfl⟩
  have hjm11_p0 : (0, jm11) ∈ part0 n :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [jm11]; omega⟩, Or.inl rfl⟩
  have hzero_jm1 : (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 jm1).Nonempty)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro j₀ hj₀
    obtain ⟨z, hz0, hz1⟩ := (Finset.mem_filter.mp hj₀).2
    have h1c : z ∈ clippedRay n 1 jm1 :=
      (mem_clippedRay_iff_unclipped hn 1 jm1 (by dsimp [jm1]; omega) (by dsimp [jm1]; omega) z).mpr hz1
    have : z ∈ (closedFan n 0)ᶜ := by rw [compl_closedFan_eq_iUnion hn 0]; exact Set.mem_iUnion.mpr ⟨j₀, hz0⟩
    exact this (part0_subset_fan0 hn hjm1_p0 h1c)
  have hzero_jm7 : (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 jm7).Nonempty)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro j₀ hj₀
    obtain ⟨z, hz0, hz1⟩ := (Finset.mem_filter.mp hj₀).2
    have h7eq := openRay_seven_eq hn 1 jm7 jm5 jm11 (by dsimp [jm7]; omega)
      (by dsimp [jm5]; omega) (by dsimp [jm11]; omega)
    rw [h7eq] at hz1
    have hfan0 : z ∈ closedFan n 0 := by
      rcases hz1 with (hc | rfl) | hc
      · exact part0_subset_fan0 hn hjm5_p0 hc
      · exact Or.inl rfl
      · exact part0_subset_fan0 hn hjm11_p0 hc
    have : z ∈ (closedFan n 0)ᶜ := by rw [compl_closedFan_eq_iUnion hn 0]; exact Set.mem_iUnion.mpr ⟨j₀, hz0⟩
    exact this hfan0
  have hwalk_reg : ∀ j₁ : Fin n, j₁ ≠ jm1 → j₁ ≠ jm7 → j₁ ≠ jm5 →
      (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card =
      1 + ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 1 j₁).Nonempty)).card := by
    intro j₁ hne1 hne7 hne5
    have h1n : 12 * j₁.val ≠ n := fun h => hne1 (Fin.ext (by dsimp [jm1]; omega))
    have h7n : 12 * j₁.val ≠ 7 * n := fun h => hne7 (Fin.ext (by dsimp [jm7]; omega))
    have h5n : 12 * j₁.val ≠ 5 * n := fun h => hne5 (Fin.ext (by dsimp [jm5]; omega))
    have hr1_p1 : (1, j₁) ∈ part1 n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7n⟩, Or.inl ⟨rfl, h1n⟩⟩
    obtain ⟨P, hP_pos, hP_iff, hP_card⟩ := crossingTimes_bijection 1 j₁ (1, j₁) (part0 n)
      (fun a ha b hb hne => part0_pairwise_disjoint hn ha hb hne)
      (fun a ha => cross_part_subsingleton hn (Or.inl ⟨ha, hr1_p1⟩))
      (Set.Ioi (0 : ℝ))
      (fun z => by rw [mem_clippedRay_iff_unclipped hn 1 j₁ h5n h7n]; rfl)
    have hcov : ∀ t : ℝ, 0 < t → ((∃ j₀ : Fin n, vert 1 + (t : ℂ) * dir n 1 j₁.val ∈ openSector n 0 j₀) ↔ t ∉ P) := by
      intro t ht
      have hzv : ∀ k : Fin 3, vert 1 + (t : ℂ) * dir n 1 j₁.val ≠ vert k := fun k =>
        clippedRay_disjoint_verts 1 j₁ ((mem_clippedRay_iff_unclipped hn 1 j₁ h5n h7n _).mpr ⟨t, ht, rfl⟩) k
      rw [← Set.mem_iUnion, ← compl_closedFan_eq_iUnion hn 0, Set.mem_compl_iff,
        closedFan0_decomp hn hzv, hP_iff t ht]
    have heq_f : Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty) =
        Finset.univ.filter (fun j₀ : Fin n => ∃ t : ℝ, 0 < t ∧ vert 1 + (t : ℂ) * dir n 1 j₁.val ∈ openSector n 0 j₀) := by
      ext j₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty, Set.mem_inter_iff, openRay]
      constructor
      · rintro ⟨z, hz0, t, ht, rfl⟩; exact ⟨t, ht, hz0⟩
      · rintro ⟨t, ht, hz0⟩; exact ⟨_, hz0, t, ht, rfl⟩
    rw [heq_f, ← hP_card]
    exact ray_walk_card (vert 1) (dir n 1 j₁.val) (fun j₀ => openSector n 0 j₀)
      (fun j₀ => openSector_isOpen n 0 j₀) (fun j₀ => openSector_convex hn 0 j₀)
      (fun _ _ h => openSector_disjoint hn 0 h) P hP_pos hcov
  have hwalk_jm5 :
      (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 jm5).Nonempty)).card =
      2 + ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 1 jm5).Nonempty)).card +
        ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 2 jm1).Nonempty)).card := by
    have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h5n : 12 * jm5.val = 5 * n := by dsimp [jm5]; omega
    have h1n : 12 * jm1.val = n := by dsimp [jm1]; omega
    have hr1_p1 : (1, jm5) ∈ part1 n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [jm5]; omega⟩, Or.inl ⟨rfl, by dsimp only [jm5]; omega⟩⟩
    have hr2_p1 : (2, jm1) ∈ part1 n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [jm1]; omega⟩, Or.inr ⟨rfl, h1n⟩⟩
    have hhit2 : vert 2 = vert 1 + (Real.sqrt 3 : ℂ) * dir n 1 jm5.val :=
      (ray_hits_vertex_iff hn 1 2 (by decide) jm5 (Real.sqrt 3) hsq_pos.le).mpr ⟨rfl, Or.inl ⟨rfl, h5n⟩⟩
    have hdir_eq : dir n 2 jm1.val = dir n 1 jm5.val := by
      have := vert_next_eq 1; simp only [dir, next3] at this ⊢; rw [this]
      have ha := (rootPoint_eq_exp_sixth_iff hn jm5 5 (by decide)).mpr h5n
      have hb := (rootPoint_eq_exp_sixth_iff hn jm1 1 (by decide)).mpr (by omega)
      rw [ha, hb, mul_assoc]; congr 1; unfold rootPoint; rw [← Complex.exp_add]; congr 1; push_cast; ring
    obtain ⟨P₁, hP₁_sub, hP₁_iff, hP₁_card⟩ := crossingTimes_bijection 1 jm5 (1, jm5) (part0 n)
      (fun a ha b hb hne => part0_pairwise_disjoint hn ha hb hne)
      (fun a ha => cross_part_subsingleton hn (Or.inl ⟨ha, hr1_p1⟩))
      (Set.Ioo (0 : ℝ) (Real.sqrt 3))
      (fun z => by
        rw [mem_clippedRay_iff_five hn 1 jm5 h5n]
        constructor
        · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3⟩
        · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, h1, h2, h3⟩)
    obtain ⟨P₂, hP₂_sub, hP₂_iff, hP₂_card⟩ := crossingTimes_bijection 1 jm5 (2, jm1) (part0 n)
      (fun a ha b hb hne => part0_pairwise_disjoint hn ha hb hne)
      (fun a ha => cross_part_subsingleton hn (Or.inl ⟨ha, hr2_p1⟩))
      (Set.Ioi (Real.sqrt 3))
      (fun z => by
        rw [mem_clippedRay_iff_unclipped hn 2 jm1 (by omega) (by omega)]
        constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨Real.sqrt 3 + s, by change Real.sqrt 3 < Real.sqrt 3 + s; linarith, ?_⟩
          rw [hhit2, hdir_eq]; push_cast; ring
        · rintro ⟨t, ht, rfl⟩
          change Real.sqrt 3 < t at ht
          refine ⟨t - Real.sqrt 3, by linarith, ?_⟩
          rw [hhit2, hdir_eq]; push_cast; ring)
    let P := insert (Real.sqrt 3) (P₁ ∪ P₂)
    have hdisj12 : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have a := (hP₁_sub t h1).2; have b := hP₂_sub t h2; change Real.sqrt 3 < t at b; linarith
    have hnot_sq : Real.sqrt 3 ∉ P₁ ∪ P₂ := by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · linarith [(hP₁_sub _ h1).2]
      · have b := hP₂_sub _ h2; change Real.sqrt 3 < Real.sqrt 3 at b; linarith
    have hP_card : P.card = 1 + P₁.card + P₂.card := by
      rw [Finset.card_insert_of_notMem hnot_sq, Finset.card_union_of_disjoint hdisj12]; omega
    have hP_pos : ∀ t ∈ P, 0 < t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hu
      · exact hsq_pos
      · rcases Finset.mem_union.mp hu with h1 | h2
        · exact (hP₁_sub t h1).1
        · exact hsq_pos.trans (hP₂_sub t h2)
    have hv2_fan0 : vert 2 ∈ closedFan n 0 :=
      (vert_mem_closedFan_iff hn 0 2 (by decide)).mpr ⟨m, hm_eq⟩
    have hcov : ∀ t : ℝ, 0 < t → ((∃ j₀ : Fin n, vert 1 + (t : ℂ) * dir n 1 jm5.val ∈ openSector n 0 j₀) ↔ t ∉ P) := by
      intro t ht
      rw [← Set.mem_iUnion, ← compl_closedFan_eq_iUnion hn 0, Set.mem_compl_iff]
      rcases lt_trichotomy t (Real.sqrt 3) with hlt | rfl | hgt
      · have hzv : ∀ k : Fin 3, vert 1 + (t : ℂ) * dir n 1 jm5.val ≠ vert k := fun k =>
          clippedRay_disjoint_verts 1 jm5 ((mem_clippedRay_iff_five hn 1 jm5 h5n _).mpr ⟨t, ht, hlt, rfl⟩) k
        rw [closedFan0_decomp hn hzv]
        have hmemP : t ∈ P ↔ t ∈ P₁ := by
          simp only [P, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro (rfl | h1 | h2)
            · linarith
            · exact h1
            · have b := hP₂_sub t h2; change Real.sqrt 3 < t at b; linarith
          · exact fun h => Or.inr (Or.inl h)
        rw [hmemP, hP₁_iff t ⟨ht, hlt⟩]
      · rw [← hhit2]
        simp [P, hv2_fan0]
      · have hz2 : vert 1 + (t : ℂ) * dir n 1 jm5.val ∈ clippedRay n 2 jm1 := by
          rw [mem_clippedRay_iff_unclipped hn 2 jm1 (by omega) (by omega)]
          refine ⟨t - Real.sqrt 3, by linarith, ?_⟩
          rw [hhit2, hdir_eq]; push_cast; ring
        have hzv : ∀ k : Fin 3, vert 1 + (t : ℂ) * dir n 1 jm5.val ≠ vert k := fun k =>
          clippedRay_disjoint_verts 2 jm1 hz2 k
        rw [closedFan0_decomp hn hzv]
        have hmemP : t ∈ P ↔ t ∈ P₂ := by
          simp only [P, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro (rfl | h1 | h2)
            · linarith
            · linarith [(hP₁_sub t h1).2]
            · exact h2
          · exact fun h => Or.inr (Or.inr h)
        rw [hmemP, hP₂_iff t hgt]
    have heq_f : Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 jm5).Nonempty) =
        Finset.univ.filter (fun j₀ : Fin n => ∃ t : ℝ, 0 < t ∧ vert 1 + (t : ℂ) * dir n 1 jm5.val ∈ openSector n 0 j₀) := by
      ext j₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty, Set.mem_inter_iff, openRay]
      constructor
      · rintro ⟨z, hz0, t, ht, rfl⟩; exact ⟨t, ht, hz0⟩
      · rintro ⟨t, ht, hz0⟩; exact ⟨_, hz0, t, ht, rfl⟩
    rw [heq_f, ray_walk_card (vert 1) (dir n 1 jm5.val) (fun j₀ => openSector n 0 j₀)
      (fun j₀ => openSector_isOpen n 0 j₀) (fun j₀ => openSector_convex hn 0 j₀)
      (fun _ _ h => openSector_disjoint hn 0 h) P hP_pos hcov, hP_card, hP₁_card, hP₂_card]
    dsimp only
    omega
  have hX01 : (crossPairs n (part0 n) (part1 n)).card =
      ∑ r₁ ∈ part1 n, ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n r₁.1 r₁.2).Nonempty)).card := by
    simp only [crossPairs, Finset.card_filter, Finset.sum_product_right]
  let Jreg : Finset (Fin n) := Finset.univ.filter (fun j₁ : Fin n => j₁ ≠ jm1 ∧ j₁ ≠ jm7)
  have hp1_eq : part1 n = insert (2, jm1) (Jreg.image (fun j₁ => (1, j₁))) := by
    ext ⟨i, j⟩
    simp only [part1, dedupRays, Jreg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi
    · have hi0 : i = 0 := Fin.ext hi; subst hi0; simp
    · have hi1 : i = 1 := Fin.ext hi; subst hi1
      simp only [Prod.mk.injEq, show (1 : Fin 3) ≠ 2 by decide, false_and, false_or, true_and,
        or_false, exists_eq_right]
      constructor
      · rintro ⟨h7, h1⟩; exact ⟨fun h => h1 (by rw [h]; dsimp [jm1]; omega), fun h => h7 (by rw [h]; dsimp [jm7]; omega)⟩
      · rintro ⟨h1, h7⟩; exact ⟨fun h => h7 (Fin.ext (by dsimp [jm7]; omega)), fun h => h1 (Fin.ext (by dsimp [jm1]; omega))⟩
    · have hi2 : i = 2 := Fin.ext hi; subst hi2
      simp only [Prod.mk.injEq, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
        false_and, and_false, false_or, true_and, exists_false, or_false]
      constructor
      · rintro ⟨_, h1⟩; exact Fin.ext (by dsimp [jm1]; omega)
      · rintro rfl; exact ⟨by dsimp [jm1]; omega, by dsimp [jm1]; omega⟩
  have hjm5_in : jm5 ∈ Jreg := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by intro h; have := congrArg Fin.val h; dsimp [jm5, jm1] at this; omega,
    by intro h; have := congrArg Fin.val h; dsimp [jm5, jm7] at this; omega⟩
  have hJreg_card : Jreg.card = n - 2 := by
    have hne17 : jm1 ≠ jm7 := by intro h; have := congrArg Fin.val h; dsimp [jm1, jm7] at this; omega
    have heq : Jreg = (Finset.univ.erase jm1).erase jm7 := by
      ext j; simp only [Jreg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne17.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_j1 : ∑ j₁ : Fin n,
      (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card =
      ∑ j₁ ∈ Jreg,
        (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j₁ _ hj₁
    simp only [Jreg, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hj₁
    rcases hj₁ with rfl | rfl
    · exact hzero_jm1
    · exact hzero_jm7
  rw [hsum_j1, ← Finset.add_sum_erase _ _ hjm5_in, hwalk_jm5]
  have herase_sum : ∑ j₁ ∈ Jreg.erase jm5,
      (Finset.univ.filter (fun j₀ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card =
      (Jreg.erase jm5).card + ∑ j₁ ∈ Jreg.erase jm5,
        ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 1 j₁).Nonempty)).card := by
    rw [← mul_one (Jreg.erase jm5).card, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j₁ hj₁
    have hne5 := (Finset.mem_erase.mp hj₁).1
    have h17 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁).2).2
    simpa using hwalk_reg j₁ h17.1 h17.2 hne5
  rw [herase_sum, Finset.card_erase_of_mem hjm5_in, hJreg_card, hX01, hp1_eq,
    Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2),
    ← Finset.add_sum_erase _ _ hjm5_in]
  dsimp only
  omega

/-- Step 1B (¬ 12 ∣ n): Number of nonempty Fan 0 + Fan 1 sector pairs is `2*n - 1 + |crossPairs part0 part1|`. -/
lemma card_F2_eq_not_dvd {n : ℕ} (hn : 3 ≤ n) (h12 : ¬ 12 ∣ n) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => (openSector n 0 p.1 ∩ openSector n 1 p.2).Nonempty)).card =
    2 * n - 1 + (crossPairs n (part0 n) (part1 n)).card := by
  let F2 := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => (openSector n 0 p.1 ∩ openSector n 1 p.2).Nonempty)
  have hF2_sum : F2.card = ∑ j₀ : Fin n,
      (Finset.univ.filter (fun j₁ : Fin n => (openSector n 0 j₀ ∩ openSector n 1 j₁).Nonempty)).card := by
    rw [Finset.card_eq_sum_ones]
    have hprod : (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ := by ext p; simp
    simp only [F2, Finset.sum_filter, hprod, Finset.sum_product]
    congr 1; ext j₀; rw [Finset.card_filter]
  have hv1_not : vert 1 ∉ closedFan n 0 := by
    rwa [vert_mem_closedFan_iff hn 0 1 (by decide)]
  have hv1_mem : vert 1 ∈ ⋃ j₀ : Fin n, openSector n 0 j₀ := by
    rw [← compl_closedFan_eq_iUnion hn 0]; exact hv1_not
  obtain ⟨j₀s, hj₀s⟩ := Set.mem_iUnion.mp hv1_mem
  have hnot_other : ∀ j₀ : Fin n, j₀ ≠ j₀s → vert 1 ∉ openSector n 0 j₀ := fun j₀ hne h =>
    Set.disjoint_left.mp (openSector_disjoint hn 0 hne) h hj₀s
  rw [hF2_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀s),
    convex_fan_card_mem hn 1 (openSector_isOpen n 0 j₀s) hj₀s]
  have hsum_other : ∑ j₀ ∈ Finset.univ.erase j₀s,
      (Finset.univ.filter (fun j₁ : Fin n => (openSector n 0 j₀ ∩ openSector n 1 j₁).Nonempty)).card =
      (n - 1) + ∑ j₁ : Fin n,
        (Finset.univ.filter (fun j₀ : Fin n => j₀ ≠ j₀s ∧ (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card := by
    have hterm : ∀ j₀ ∈ Finset.univ.erase j₀s,
        (Finset.univ.filter (fun j₁ : Fin n => (openSector n 0 j₀ ∩ openSector n 1 j₁).Nonempty)).card =
        1 + (Finset.univ.filter (fun j₁ : Fin n => (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card :=
      fun j₀ hj₀ => convex_fan_card_not_mem hn 1 (openSector_nonempty hn 0 j₀)
        (openSector_isOpen n 0 j₀) (openSector_convex hn 0 j₀) (hnot_other j₀ (Finset.mem_erase.mp hj₀).1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₁ _
    trans (∑ j₀ ∈ Finset.univ.erase j₀s, if j₀ ≠ j₀s ∧ (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty then 1 else 0)
    · apply Finset.sum_congr rfl
      intro j₀ hj₀
      have hne : j₀ ≠ j₀s := (Finset.mem_erase.mp hj₀).1
      simp [hne]
    · apply Finset.sum_subset (Finset.subset_univ _)
      intro j₀ _ hj₀
      have heq : j₀ = j₀s := by simpa [Finset.mem_erase] using hj₀
      simp [heq]
  rw [hsum_other]
  have hwalk : ∀ j₁ : Fin n,
      (Finset.univ.filter (fun j₀ : Fin n => j₀ ≠ j₀s ∧ (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty)).card =
      ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 1 j₁).Nonempty)).card := by
    intro j₁
    have h1n : 12 * j₁.val ≠ n := fun h => h12 ⟨j₁.val, by omega⟩
    have h5n : 12 * j₁.val ≠ 5 * n := fun h => h12 (dvd_12_of_mul5 h)
    have h7n : 12 * j₁.val ≠ 7 * n := fun h => h12 (dvd_12_of_mul7 h)
    have hr1_p1 : (1, j₁) ∈ part1 n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7n⟩, Or.inl ⟨rfl, h1n⟩⟩
    obtain ⟨P, hP_pos, hP_iff, hP_card⟩ := crossingTimes_bijection 1 j₁ (1, j₁) (part0 n)
      (fun a ha b hb hne => part0_pairwise_disjoint hn ha hb hne)
      (fun a ha => cross_part_subsingleton hn (Or.inl ⟨ha, hr1_p1⟩))
      (Set.Ioi (0 : ℝ))
      (fun z => by rw [mem_clippedRay_iff_unclipped hn 1 j₁ h5n h7n]; rfl)
    have hcov : ∀ t : ℝ, 0 < t → ((∃ j₀ : Fin n, vert 1 + (t : ℂ) * dir n 1 j₁.val ∈ openSector n 0 j₀) ↔ t ∉ P) := by
      intro t ht
      have hzv : ∀ k : Fin 3, vert 1 + (t : ℂ) * dir n 1 j₁.val ≠ vert k := fun k =>
        clippedRay_disjoint_verts 1 j₁ ((mem_clippedRay_iff_unclipped hn 1 j₁ h5n h7n _).mpr ⟨t, ht, rfl⟩) k
      rw [← Set.mem_iUnion, ← compl_closedFan_eq_iUnion hn 0, Set.mem_compl_iff,
        closedFan0_decomp hn hzv, hP_iff t ht]
    have heq_f : Finset.univ.filter (fun j₀ : Fin n => j₀ ≠ j₀s ∧ (openSector n 0 j₀ ∩ openRay n 1 j₁).Nonempty) =
        Finset.univ.filter (fun j₀ : Fin n => j₀ ≠ j₀s ∧ ∃ t : ℝ, 0 < t ∧ vert 1 + (t : ℂ) * dir n 1 j₁.val ∈ openSector n 0 j₀) := by
      ext j₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty, Set.mem_inter_iff, openRay]
      constructor
      · rintro ⟨hne, z, hz0, t, ht, rfl⟩; exact ⟨hne, t, ht, hz0⟩
      · rintro ⟨hne, t, ht, hz0⟩; exact ⟨hne, _, hz0, t, ht, rfl⟩
    rw [heq_f, ← hP_card]
    exact ray_walk_card_of_mem (vert 1) (dir n 1 j₁.val) (fun j₀ => openSector n 0 j₀)
      (fun j₀ => openSector_isOpen n 0 j₀) (fun j₀ => openSector_convex hn 0 j₀)
      (fun _ _ h => openSector_disjoint hn 0 h) P hP_pos hcov j₀s hj₀s
  simp_rw [hwalk]
  have hp1_eq : part1 n = Finset.univ.image (fun j₁ : Fin n => (1, j₁)) := by
    ext ⟨i, j⟩
    simp only [part1, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi
    · have hi0 : i = 0 := Fin.ext hi; subst hi0; simp
    · have hi1 : i = 1 := Fin.ext hi; subst hi1
      simp only [Prod.mk.injEq, show (1 : Fin 3) ≠ 2 by decide, false_and, or_false, true_and]
      exact ⟨fun _ => ⟨j, rfl⟩, fun _ => ⟨fun h => h12 (dvd_12_of_mul7 h), fun h => h12 ⟨j.val, by omega⟩⟩⟩
    · have hi2 : i = 2 := Fin.ext hi; subst hi2
      simp only [Prod.mk.injEq, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
        false_and, false_or, true_and, exists_false, iff_false]
      rintro ⟨_, h⟩
      exact h12 ⟨j.val, by omega⟩
  have hX01 : (crossPairs n (part0 n) (part1 n)).card =
      ∑ j₁ : Fin n, ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 1 j₁).Nonempty)).card := by
    simp only [crossPairs, Finset.card_filter, Finset.sum_product_right, hp1_eq,
      Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  rw [hX01]; omega

lemma card_F2_eq {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => (openSector n 0 p.1 ∩ openSector n 1 p.2).Nonempty)).card =
    2 * n - 1 + (crossPairs n (part0 n) (part1 n)).card := by
  by_cases h12 : 12 ∣ n
  · exact card_F2_eq_dvd hn h12
  · exact card_F2_eq_not_dvd hn h12

/-- Crossing times for a `part2` ray `(2, j₂)` against `closedFan 0 ∪ closedFan 1`. -/
lemma part2_crossingTimes {n : ℕ} (hn : 3 ≤ n) (j₂ : Fin n) (hj₂ : (2, j₂) ∈ part2 n) :
    ∃ P : Finset ℝ, (∀ t ∈ P, 0 < t) ∧
      (∀ t : ℝ, 0 < t →
        ((∃ p : Fin n × Fin n, vert 2 + (t : ℂ) * dir n 2 j₂.val ∈ openSector n 0 p.1 ∩ openSector n 1 p.2) ↔ t ∉ P)) ∧
      (P.card : ℤ) =
        ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 2 j₂).Nonempty)).card +
        ((part1 n).filter (fun r₁ => (clippedRay n r₁.1 r₁.2 ∩ clippedRay n 2 j₂).Nonempty)).card -
        ((part0 n ×ˢ part1 n).filter (fun q =>
          (clippedRay n q.1.1 q.1.2 ∩ clippedRay n q.2.1 q.2.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
  have hU2_cov : (closedFan n 0 ∪ closedFan n 1)ᶜ =
      ⋃ p : Fin n × Fin n, openSector n 0 p.1 ∩ openSector n 1 p.2 := by
    rw [Set.compl_union, compl_closedFan_eq_iUnion hn 0, compl_closedFan_eq_iUnion hn 1]
    ext z; simp
  have h2mem := Finset.mem_filter.mp hj₂
  have h7 : 12 * j₂.val ≠ 7 * n := (Finset.mem_filter.mp h2mem.1).2
  have h5 : 12 * j₂.val ≠ 5 * n := h2mem.2.2.2.1
  obtain ⟨P₀, hP₀_pos, hP₀_iff, hP₀_card⟩ := crossingTimes_bijection 2 j₂ (2, j₂) (part0 n)
    (fun a ha b hb hne => part0_pairwise_disjoint hn ha hb hne)
    (fun a ha => cross_part_subsingleton hn (Or.inr (Or.inl ⟨ha, hj₂⟩)))
    (Set.Ioi (0 : ℝ))
    (fun z => by rw [mem_clippedRay_iff_unclipped hn 2 j₂ h5 h7]; rfl)
  obtain ⟨P₁, hP₁_pos, hP₁_iff, hP₁_card⟩ := crossingTimes_bijection 2 j₂ (2, j₂) (part1 n)
    (fun a ha b hb hne => part1_pairwise_disjoint hn ha hb hne)
    (fun a ha => cross_part_subsingleton hn (Or.inr (Or.inr ⟨ha, hj₂⟩)))
    (Set.Ioi (0 : ℝ))
    (fun z => by rw [mem_clippedRay_iff_unclipped hn 2 j₂ h5 h7]; rfl)
  have hinter_card : (P₀ ∩ P₁).card =
      ((part0 n ×ˢ part1 n).filter (fun q =>
        (clippedRay n q.1.1 q.1.2 ∩ clippedRay n q.2.1 q.2.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    let T2 := (part0 n ×ˢ part1 n).filter (fun q =>
      (clippedRay n q.1.1 q.1.2 ∩ clippedRay n q.2.1 q.2.2 ∩ clippedRay n 2 j₂).Nonempty)
    have hex_q : ∀ t ∈ P₀ ∩ P₁, ∃ q ∈ T2,
        vert 2 + (t : ℂ) * dir n 2 j₂.val ∈ clippedRay n q.1.1 q.1.2 ∧
        vert 2 + (t : ℂ) * dir n 2 j₂.val ∈ clippedRay n q.2.1 q.2.2 := by
      intro t ht
      have ht0 := (Finset.mem_inter.mp ht).1
      have ht1 := (Finset.mem_inter.mp ht).2
      have hpos : 0 < t := hP₀_pos t ht0
      obtain ⟨r₀, hr₀, hz0⟩ := (hP₀_iff t hpos).mp ht0
      obtain ⟨r₁, hr₁, hz1⟩ := (hP₁_iff t hpos).mp ht1
      have hz2 : vert 2 + (t : ℂ) * dir n 2 j₂.val ∈ clippedRay n 2 j₂ :=
        (mem_clippedRay_iff_unclipped hn 2 j₂ h5 h7 _).mpr ⟨t, hpos, rfl⟩
      exact ⟨(r₀, r₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₀, hr₁⟩, ⟨_, ⟨hz0, hz1⟩, hz2⟩⟩,
        hz0, hz1⟩
    refine Finset.card_bij (fun t ht => Classical.choose (hex_q t ht)) ?_ ?_ ?_
    · intro t ht; exact (Classical.choose_spec (hex_q t ht)).1
    · intro t₁ ht₁ t₂ ht₂ heq
      have hs1 := Classical.choose_spec (hex_q t₁ ht₁)
      have hs2 := Classical.choose_spec (hex_q t₂ ht₂)
      rw [heq] at hs1
      set q := Classical.choose (hex_q t₂ ht₂)
      have hq0 : q.1 ∈ part0 n := (Finset.mem_product.mp (Finset.mem_filter.mp hs2.1).1).1
      have hz1_2 : vert 2 + (t₁ : ℂ) * dir n 2 j₂.val ∈ clippedRay n 2 j₂ :=
        (mem_clippedRay_iff_unclipped hn 2 j₂ h5 h7 _).mpr ⟨t₁, hP₀_pos t₁ (Finset.mem_inter.mp ht₁).1, rfl⟩
      have hz2_2 : vert 2 + (t₂ : ℂ) * dir n 2 j₂.val ∈ clippedRay n 2 j₂ :=
        (mem_clippedRay_iff_unclipped hn 2 j₂ h5 h7 _).mpr ⟨t₂, hP₀_pos t₂ (Finset.mem_inter.mp ht₂).1, rfl⟩
      have hzeq := cross_part_subsingleton hn (Or.inr (Or.inl ⟨hq0, hj₂⟩)) ⟨hs1.2.1, hz1_2⟩ ⟨hs2.2.1, hz2_2⟩
      have h0 : ((t₁ - t₂ : ℝ) : ℂ) * dir n 2 j₂.val = 0 := by push_cast; linear_combination hzeq
      have := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (dir_ne_zero n 2 j₂.val))
      linarith
    · intro q hq
      obtain ⟨hq_prod, z, ⟨hz0, hz1⟩, hz2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq0, hq1⟩ := Finset.mem_product.mp hq_prod
      obtain ⟨t, ht, rfl⟩ := clippedRay_subset_openRay 2 j₂ hz2
      have ht0 : t ∈ P₀ := (hP₀_iff t ht).mpr ⟨q.1, hq0, hz0⟩
      have ht1 : t ∈ P₁ := (hP₁_iff t ht).mpr ⟨q.2, hq1, hz1⟩
      have hti : t ∈ P₀ ∩ P₁ := Finset.mem_inter.mpr ⟨ht0, ht1⟩
      refine ⟨t, hti, ?_⟩
      have hsp := Classical.choose_spec (hex_q t hti)
      set q' := Classical.choose (hex_q t hti)
      have hq'0 : q'.1 ∈ part0 n := (Finset.mem_product.mp (Finset.mem_filter.mp hsp.1).1).1
      have hq'1 : q'.2 ∈ part1 n := (Finset.mem_product.mp (Finset.mem_filter.mp hsp.1).1).2
      have e1 : q'.1 = q.1 := by
        by_contra hne
        exact Set.disjoint_left.mp (part0_pairwise_disjoint hn hq'0 hq0 hne) hsp.2.1 hz0
      have e2 : q'.2 = q.2 := by
        by_contra hne
        exact Set.disjoint_left.mp (part1_pairwise_disjoint hn hq'1 hq1 hne) hsp.2.2 hz1
      exact Prod.ext e1 e2
  refine ⟨P₀ ∪ P₁, ?_, ?_, ?_⟩
  · intro t ht; rcases Finset.mem_union.mp ht with h | h; exact hP₀_pos t h; exact hP₁_pos t h
  · intro t ht
    have hzv : ∀ k : Fin 3, vert 2 + (t : ℂ) * dir n 2 j₂.val ≠ vert k := fun k =>
      clippedRay_disjoint_verts 2 j₂ ((mem_clippedRay_iff_unclipped hn 2 j₂ h5 h7 _).mpr ⟨t, ht, rfl⟩) k
    rw [← Set.mem_iUnion, ← hU2_cov, Set.mem_compl_iff, closedFan01_decomp hn hzv,
      Finset.mem_union, hP₀_iff t ht, hP₁_iff t ht]
  · have hu := Finset.card_union_add_card_inter P₀ P₁
    rw [hP₀_card, hP₁_card, hinter_card] at hu
    zify at hu
    linarith

lemma card_F3_sum_F2 {n : ℕ} :
    Nat.card (F3 n) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => (openSector n 0 p.1 ∩ openSector n 1 p.2).Nonempty),
        (Finset.univ.filter (fun j₂ : Fin n =>
          ((openSector n 0 p.1 ∩ openSector n 1 p.2) ∩ openSector n 2 j₂).Nonempty)).card := by
  let U2 (p : Fin n × Fin n) : Set ℂ := openSector n 0 p.1 ∩ openSector n 1 p.2
  let F2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (U2 p).Nonempty)
  let S3 : Finset (Fin 3 → Fin n) :=
    Finset.univ.filter (fun f => ∃ z : ℂ, ∀ i : Fin 3, z ∈ openSector n i (f i))
  have hcardF3 : Nat.card (F3 n) = S3.card := by
    unfold F3; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcardF3]
  let P3 : Finset ((Fin n × Fin n) × Fin n) :=
    (F2 ×ˢ Finset.univ).filter (fun q => (U2 q.1 ∩ openSector n 2 q.2).Nonempty)
  have hP3_sum : P3.card = ∑ p ∈ F2,
      (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openSector n 2 j₂).Nonempty)).card := by
    simp only [P3, Finset.card_filter, Finset.sum_product]
  rw [← hP3_sum]
  refine Finset.card_bij (fun f _ => ((f 0, f 1), f 2)) ?_ ?_ ?_
  · intro f hf
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz 0, hz 1⟩⟩, Finset.mem_univ _⟩,
      ⟨z, ⟨hz 0, hz 1⟩, hz 2⟩⟩
  · intro f₁ _ f₂ _ heq
    ext i; fin_cases i
    · exact congrArg (fun x => x.1.1.val) heq
    · exact congrArg (fun x => x.1.2.val) heq
    · exact congrArg (fun x => x.2.val) heq
  · intro ⟨⟨j₀, j₁⟩, j₂⟩ hq
    obtain ⟨z, ⟨hz0, hz1⟩, hz2⟩ := (Finset.mem_filter.mp hq).2
    let f : Fin 3 → Fin n := fun i => match i with | ⟨0, _⟩ => j₀ | ⟨1, _⟩ => j₁ | ⟨2, _⟩ => j₂
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, fun i => ?_⟩, rfl⟩
    fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2

/-- Step 2A (12 ∣ n): Counting F3 from F2 by adding Fan 2. -/
lemma card_F3_eq_dvd {n : ℕ} (hn : 3 ≤ n) (h12 : 12 ∣ n) :
    ((Nat.card (F3 n)) : ℤ) =
      (3 * (n : ℤ) - 2 - 3) +
        ((crossPairs n (part0 n) (part1 n)).card +
         (crossPairs n (part0 n) (part2 n)).card +
         (crossPairs n (part1 n) (part2 n)).card : ℕ) -
        (crossTriples n).card := by
  let U2 (p : Fin n × Fin n) : Set ℂ := openSector n 0 p.1 ∩ openSector n 1 p.2
  have hU2_open (p) : IsOpen (U2 p) := (openSector_isOpen n 0 p.1).inter (openSector_isOpen n 1 p.2)
  have hU2_conv (p) : Convex ℝ (U2 p) := (openSector_convex hn 0 p.1).inter (openSector_convex hn 1 p.2)
  have hU2_disj : ∀ p₁ p₂ : Fin n × Fin n, p₁ ≠ p₂ → Disjoint (U2 p₁) (U2 p₂) := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext h1 h)
      exact (openSector_disjoint hn 1 h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (openSector_disjoint hn 0 h1).mono Set.inter_subset_left Set.inter_subset_left
  have hU2_cov : (closedFan n 0 ∪ closedFan n 1)ᶜ = ⋃ p : Fin n × Fin n, U2 p := by
    rw [Set.compl_union, compl_closedFan_eq_iUnion hn 0, compl_closedFan_eq_iUnion hn 1]
    ext z; simp [U2]
  let F2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (U2 p).Nonempty)
  have hF2_card : F2.card = 2 * n - 1 + (crossPairs n (part0 n) (part1 n)).card := card_F2_eq hn
  have hv2_fan0 : vert 2 ∈ closedFan n 0 := (vert_mem_closedFan_iff hn 0 2 (by decide)).mpr h12
  have hnot : ∀ p ∈ F2, vert 2 ∉ U2 p := by
    intro p _ hmem
    have : vert 2 ∈ (closedFan n 0)ᶜ := by
      rw [compl_closedFan_eq_iUnion hn 0]; exact Set.mem_iUnion.mpr ⟨p.1, hmem.1⟩
    exact this hv2_fan0
  rw [card_F3_sum_F2]
  have hstep2 : ∑ p ∈ F2, (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openSector n 2 j₂).Nonempty)).card =
      F2.card + ∑ j₂ : Fin n,
        (Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card := by
    have hterm : ∀ p ∈ F2,
        (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openSector n 2 j₂).Nonempty)).card =
        1 + (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card :=
      fun p hp => convex_fan_card_not_mem hn 2 (Finset.mem_filter.mp hp).2 (hU2_open p) (hU2_conv p) (hnot p hp)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₂ _
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [if_neg]
    rintro ⟨z, hz, _⟩; exact hp ⟨z, hz⟩
  change ((∑ p ∈ F2, (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openSector n 2 j₂).Nonempty)).card : ℕ) : ℤ) = _
  rw [hstep2]
  obtain ⟨m, hm_eq⟩ := h12
  have hm_pos : 0 < m := by omega
  let b1 : Fin n := ⟨m, by omega⟩
  let b5 : Fin n := ⟨5 * m, by omega⟩
  let b7 : Fin n := ⟨7 * m, by omega⟩
  let b11 : Fin n := ⟨11 * m, by omega⟩
  have hb5_p1 : (1, b5) ∈ part1 n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨rfl, ?_⟩⟩ <;>
      (dsimp only [b5]; omega)
  have hb11_p1 : (1, b11) ∈ part1 n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨rfl, ?_⟩⟩ <;>
      (dsimp only [b11]; omega)
  have hb1_p0 : (0, b1) ∈ part0 n :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [b1]; omega⟩, Or.inl rfl⟩
  let J2 : Finset (Fin n) := Finset.univ.filter (fun j₂ : Fin n => (2, j₂) ∈ part2 n)
  have hzero_out : ∀ j₂ : Fin n, j₂ ∉ J2 →
      (Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card = 0 := by
    intro j₂ hj₂
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro p hp
    obtain ⟨z, hzU, hz2⟩ := (Finset.mem_filter.mp hp).2
    have hsub : z ∈ closedFan n 0 ∪ closedFan n 1 := by
      simp only [J2, part2, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and_or, not_not] at hj₂
      rcases hj₂ with h7 | h1 | h5 | h11
      · rw [openRay_seven_eq hn 2 j₂ b5 b11 h7 (by dsimp [b5]; omega) (by dsimp [b11]; omega)] at hz2
        rcases hz2 with (hc | rfl) | hc
        · exact Or.inr (part1_subset_fan1 hn hb5_p1 hc)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (part1_subset_fan1 hn hb11_p1 hc)
      · have hmem : (2, j₂) ∈ part1 n :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Or.inr ⟨rfl, h1⟩⟩
        exact Or.inr (part1_subset_fan1 hn hmem ((mem_clippedRay_iff_unclipped hn 2 j₂ (by omega) (by omega) z).mpr hz2))
      · rw [openRay_five_eq hn 2 j₂ b1 h5 (by dsimp [b1]; omega)] at hz2
        have hmem : (2, j₂) ∈ part0 n :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Or.inr (Or.inr ⟨rfl, Or.inl h5⟩)⟩
        rcases hz2 with (hc | rfl) | hc
        · exact Or.inl (part0_subset_fan0 hn hmem hc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (part0_subset_fan0 hn hb1_p0 hc)
      · have hmem : (2, j₂) ∈ part0 n :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Or.inr (Or.inr ⟨rfl, Or.inr h11⟩)⟩
        exact Or.inl (part0_subset_fan0 hn hmem ((mem_clippedRay_iff_unclipped hn 2 j₂ (by omega) (by omega) z).mpr hz2))
    have : z ∈ (closedFan n 0 ∪ closedFan n 1)ᶜ := by rw [hU2_cov]; exact Set.mem_iUnion.mpr ⟨p, hzU⟩
    exact this hsub
  have hsum_J2 : ∑ j₂ : Fin n,
      (Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card =
      ∑ j₂ ∈ J2,
        (Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card := by
    symm; exact Finset.sum_subset (Finset.subset_univ _) (fun j₂ _ hj₂ => hzero_out j₂ hj₂)
  have hJ2_card : J2.card = n - 4 := by
    have heq : J2 = (((Finset.univ.erase b1).erase b5).erase b7).erase b11 := by
      ext j
      simp only [J2, part2, dedupRays, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_erase]
      constructor
      · rintro ⟨h7, h1, h5, h11⟩
        refine ⟨fun h => h11 (by rw [h]; dsimp [b11]; omega),
          fun h => h7 (by rw [h]; dsimp [b7]; omega),
          fun h => h5 (by rw [h]; dsimp [b5]; omega),
          fun h => h1 (by rw [h]; dsimp [b1]; omega)⟩
      · rintro ⟨h11, h7, h5, h1⟩
        refine ⟨fun h => h7 (Fin.ext (by dsimp [b7]; omega)),
          fun h => h1 (Fin.ext (by dsimp [b1]; omega)),
          fun h => h5 (Fin.ext (by dsimp [b5]; omega)),
          fun h => h11 (Fin.ext (by dsimp [b11]; omega))⟩
    rw [heq]
    have hne : b11 ≠ b7 ∧ b11 ≠ b5 ∧ b11 ≠ b1 ∧ b7 ≠ b5 ∧ b7 ≠ b1 ∧ b5 ≠ b1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
        (have := congrArg Fin.val h; dsimp [b1, b5, b7, b11] at this; omega)
    rw [Finset.card_erase_of_mem (by simp [hne]),
      Finset.card_erase_of_mem (by simp [hne]),
      Finset.card_erase_of_mem (by simp [hne]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hwalk_J2 : ∀ j₂ ∈ J2,
      ((Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card : ℤ) =
      1 + ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 2 j₂).Nonempty)).card +
          ((part1 n).filter (fun r₁ => (clippedRay n r₁.1 r₁.2 ∩ clippedRay n 2 j₂).Nonempty)).card -
          ((part0 n ×ˢ part1 n).filter (fun q =>
            (clippedRay n q.1.1 q.1.2 ∩ clippedRay n q.2.1 q.2.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    intro j₂ hj₂
    obtain ⟨P, hP_pos, hP_cov, hP_card⟩ := part2_crossingTimes hn j₂ (Finset.mem_filter.mp hj₂).2
    have heq_f : Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty) =
        Finset.univ.filter (fun p : Fin n × Fin n => ∃ t : ℝ, 0 < t ∧ vert 2 + (t : ℂ) * dir n 2 j₂.val ∈ U2 p) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty, Set.mem_inter_iff, openRay]
      constructor
      · rintro ⟨z, hz, t, ht, rfl⟩; exact ⟨t, ht, hz⟩
      · rintro ⟨t, ht, hz⟩; exact ⟨_, hz, t, ht, rfl⟩
    rw [heq_f, ray_walk_card (vert 2) (dir n 2 j₂.val) U2 hU2_open hU2_conv hU2_disj P hP_pos hP_cov]
    push_cast; linarith
  have hp2_eq : part2 n = J2.image (fun j₂ => (2, j₂)) := by
    ext ⟨i, j⟩
    simp only [J2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hi : i = 2 := (Finset.mem_filter.mp h).2.1
      exact ⟨j, hi ▸ h, Prod.ext hi.symm rfl⟩
    · rintro ⟨j', hj', h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hj'
  have hX02 : (crossPairs n (part0 n) (part2 n)).card =
      ∑ j₂ ∈ J2, ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    simp only [crossPairs, Finset.card_filter, Finset.sum_product_right, hp2_eq,
      Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  have hX12 : (crossPairs n (part1 n) (part2 n)).card =
      ∑ j₂ ∈ J2, ((part1 n).filter (fun r₁ => (clippedRay n r₁.1 r₁.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    simp only [crossPairs, Finset.card_filter, Finset.sum_product_right, hp2_eq,
      Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  have hT012 : (crossTriples n).card =
      ∑ j₂ ∈ J2, ((part0 n ×ˢ part1 n).filter (fun q =>
        (clippedRay n q.1.1 q.1.2 ∩ clippedRay n q.2.1 q.2.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    simp only [crossTriples, Finset.card_filter, Finset.sum_product_right, hp2_eq,
      Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  rw [hsum_J2]
  have hsumZ : (∑ j₂ ∈ J2, ((Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card : ℤ)) =
      (J2.card : ℤ) + (crossPairs n (part0 n) (part2 n)).card +
      (crossPairs n (part1 n) (part2 n)).card - (crossTriples n).card := by
    rw [Finset.sum_congr rfl hwalk_J2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hX02, hX12, hT012]
    push_cast; ring
  have hcast : ((F2.card + ∑ j₂ ∈ J2, (Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card : ℕ) : ℤ) =
      (F2.card : ℤ) + ∑ j₂ ∈ J2, ((Finset.univ.filter (fun p : Fin n × Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card : ℤ) := by
    push_cast; rfl
  rw [hcast, hsumZ, hF2_card, hJ2_card]
  have hn4 : 4 ≤ n := by omega
  have h2n1 : 1 ≤ 2 * n := by omega
  omega

/-- Step 2B (¬ 12 ∣ n): Counting F3 from F2 by adding Fan 2. -/
lemma card_F3_eq_not_dvd {n : ℕ} (hn : 3 ≤ n) (h12 : ¬ 12 ∣ n) :
    ((Nat.card (F3 n)) : ℤ) =
      (3 * (n : ℤ) - 2 - 0) +
        ((crossPairs n (part0 n) (part1 n)).card +
         (crossPairs n (part0 n) (part2 n)).card +
         (crossPairs n (part1 n) (part2 n)).card : ℕ) -
        (crossTriples n).card := by
  let U2 (p : Fin n × Fin n) : Set ℂ := openSector n 0 p.1 ∩ openSector n 1 p.2
  have hU2_open (p) : IsOpen (U2 p) := (openSector_isOpen n 0 p.1).inter (openSector_isOpen n 1 p.2)
  have hU2_conv (p) : Convex ℝ (U2 p) := (openSector_convex hn 0 p.1).inter (openSector_convex hn 1 p.2)
  have hU2_disj : ∀ p₁ p₂ : Fin n × Fin n, p₁ ≠ p₂ → Disjoint (U2 p₁) (U2 p₂) := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext h1 h)
      exact (openSector_disjoint hn 1 h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (openSector_disjoint hn 0 h1).mono Set.inter_subset_left Set.inter_subset_left
  have hU2_cov : (closedFan n 0 ∪ closedFan n 1)ᶜ = ⋃ p : Fin n × Fin n, U2 p := by
    rw [Set.compl_union, compl_closedFan_eq_iUnion hn 0, compl_closedFan_eq_iUnion hn 1]
    ext z; simp [U2]
  let F2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (U2 p).Nonempty)
  have hF2_card : F2.card = 2 * n - 1 + (crossPairs n (part0 n) (part1 n)).card := card_F2_eq hn
  have hv2_not : vert 2 ∉ closedFan n 0 ∪ closedFan n 1 := by
    rintro (h0 | h1)
    · exact h12 ((vert_mem_closedFan_iff hn 0 2 (by decide)).mp h0)
    · exact h12 ((vert_mem_closedFan_iff hn 1 2 (by decide)).mp h1)
  have hv2_mem : vert 2 ∈ ⋃ p : Fin n × Fin n, U2 p := by rw [← hU2_cov]; exact hv2_not
  obtain ⟨ps, hps⟩ := Set.mem_iUnion.mp hv2_mem
  have hps_F2 : ps ∈ F2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vert 2, hps⟩⟩
  have hnot_other : ∀ p : Fin n × Fin n, p ≠ ps → vert 2 ∉ U2 p := fun p hne h =>
    Set.disjoint_left.mp (hU2_disj p ps hne) h hps
  rw [card_F3_sum_F2]
  change ((∑ p ∈ F2, (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openSector n 2 j₂).Nonempty)).card : ℕ) : ℤ) = _
  rw [← Finset.add_sum_erase _ _ hps_F2, convex_fan_card_mem hn 2 (hU2_open ps) hps]
  have hsum_other : ∑ p ∈ F2.erase ps,
      (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openSector n 2 j₂).Nonempty)).card =
      (F2.card - 1) + ∑ j₂ : Fin n,
        (Finset.univ.filter (fun p : Fin n × Fin n => p ≠ ps ∧ (U2 p ∩ openRay n 2 j₂).Nonempty)).card := by
    have hterm : ∀ p ∈ F2.erase ps,
        (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openSector n 2 j₂).Nonempty)).card =
        1 + (Finset.univ.filter (fun j₂ : Fin n => (U2 p ∩ openRay n 2 j₂).Nonempty)).card :=
      fun p hp => convex_fan_card_not_mem hn 2 (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
        (hU2_open p) (hU2_conv p) (hnot_other p (Finset.mem_erase.mp hp).1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem hps_F2, smul_eq_mul, mul_one]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₂ _
    trans (∑ p ∈ F2.erase ps, if p ≠ ps ∧ (U2 p ∩ openRay n 2 j₂).Nonempty then 1 else 0)
    · apply Finset.sum_congr rfl
      intro p hp
      have hne : p ≠ ps := (Finset.mem_erase.mp hp).1
      simp [hne]
    · apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      simp only [Finset.mem_erase, F2, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hp
      rw [if_neg]
      rintro ⟨hne, z, hz, _⟩
      rcases hp with rfl | hneU
      · exact hne rfl
      · exact hneU ⟨z, hz⟩
  rw [hsum_other]
  have hall_p2 : ∀ j₂ : Fin n, (2, j₂) ∈ part2 n := by
    intro j₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => h12 (dvd_12_of_mul7 h)⟩,
      rfl,
      fun h => h12 ⟨j₂.val, by omega⟩,
      fun h => h12 (dvd_12_of_mul5 h),
      fun h => h12 (dvd_12_of_mul11 h)⟩
  have hwalk : ∀ j₂ : Fin n,
      ((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ ps ∧ (U2 p ∩ openRay n 2 j₂).Nonempty)).card : ℤ) =
      ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 2 j₂).Nonempty)).card +
      ((part1 n).filter (fun r₁ => (clippedRay n r₁.1 r₁.2 ∩ clippedRay n 2 j₂).Nonempty)).card -
      ((part0 n ×ˢ part1 n).filter (fun q =>
        (clippedRay n q.1.1 q.1.2 ∩ clippedRay n q.2.1 q.2.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    intro j₂
    obtain ⟨P, hP_pos, hP_cov, hP_card⟩ := part2_crossingTimes hn j₂ (hall_p2 j₂)
    have heq_f : Finset.univ.filter (fun p : Fin n × Fin n => p ≠ ps ∧ (U2 p ∩ openRay n 2 j₂).Nonempty) =
        Finset.univ.filter (fun p : Fin n × Fin n => p ≠ ps ∧ ∃ t : ℝ, 0 < t ∧ vert 2 + (t : ℂ) * dir n 2 j₂.val ∈ U2 p) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty, Set.mem_inter_iff, openRay]
      constructor
      · rintro ⟨hne, z, hz, t, ht, rfl⟩; exact ⟨hne, t, ht, hz⟩
      · rintro ⟨hne, t, ht, hz⟩; exact ⟨hne, _, hz, t, ht, rfl⟩
    rw [heq_f, ray_walk_card_of_mem (vert 2) (dir n 2 j₂.val) U2 hU2_open hU2_conv hU2_disj P hP_pos hP_cov ps hps]
    exact hP_card
  have hp2_eq : part2 n = Finset.univ.image (fun j₂ : Fin n => (2, j₂)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hi : i = 2 := (Finset.mem_filter.mp h).2.1
      exact ⟨j, Prod.ext hi.symm rfl⟩
    · rintro ⟨j', h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hall_p2 j'
  have hX02 : (crossPairs n (part0 n) (part2 n)).card =
      ∑ j₂ : Fin n, ((part0 n).filter (fun r₀ => (clippedRay n r₀.1 r₀.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    simp only [crossPairs, Finset.card_filter, Finset.sum_product_right, hp2_eq,
      Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  have hX12 : (crossPairs n (part1 n) (part2 n)).card =
      ∑ j₂ : Fin n, ((part1 n).filter (fun r₁ => (clippedRay n r₁.1 r₁.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    simp only [crossPairs, Finset.card_filter, Finset.sum_product_right, hp2_eq,
      Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  have hT012 : (crossTriples n).card =
      ∑ j₂ : Fin n, ((part0 n ×ˢ part1 n).filter (fun q =>
        (clippedRay n q.1.1 q.1.2 ∩ clippedRay n q.2.1 q.2.2 ∩ clippedRay n 2 j₂).Nonempty)).card := by
    simp only [crossTriples, Finset.card_filter, Finset.sum_product_right, hp2_eq,
      Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  have hsumZ : (∑ j₂ : Fin n, ((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ ps ∧ (U2 p ∩ openRay n 2 j₂).Nonempty)).card : ℤ)) =
      (crossPairs n (part0 n) (part2 n)).card +
      (crossPairs n (part1 n) (part2 n)).card - (crossTriples n).card := by
    rw [Finset.sum_congr rfl (fun j₂ _ => hwalk j₂), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hX02, hX12, hT012]
    push_cast; ring
  have hcast : ((n + (F2.card - 1 + ∑ j₂ : Fin n,
      (Finset.univ.filter (fun p : Fin n × Fin n => p ≠ ps ∧ (U2 p ∩ openRay n 2 j₂).Nonempty)).card) : ℕ) : ℤ) =
      (n : ℤ) + ((F2.card - 1 : ℕ) : ℤ) +
      ∑ j₂ : Fin n, ((Finset.univ.filter (fun p : Fin n × Fin n => p ≠ ps ∧ (U2 p ∩ openRay n 2 j₂).Nonempty)).card : ℤ) := by
    push_cast; ring
  rw [hcast, hsumZ, hF2_card]
  have hF2_pos : 1 ≤ 2 * n - 1 + (crossPairs n (part0 n) (part1 n)).card := by omega
  omega

lemma card_F3_eq {n : ℕ} (hn : 3 ≤ n) :
    ((Nat.card (F3 n)) : ℤ) =
      (3 * (n : ℤ) - 2 - (if 12 ∣ n then 3 else 0)) +
        ((crossPairs n (part0 n) (part1 n)).card +
         (crossPairs n (part0 n) (part2 n)).card +
         (crossPairs n (part1 n) (part2 n)).card : ℕ) -
        (crossTriples n).card := by
  by_cases h12 : 12 ∣ n
  · rw [if_pos h12]; exact card_F3_eq_dvd hn h12
  · rw [if_neg h12]; exact card_F3_eq_not_dvd hn h12

end H1Proof

theorem OMA.solution : OMA.R_oeis_a338122_R1_H2_R1.H1 := by
  intro n hn
  have h1 := H1Proof.card_F3_eq_regionCount hn
  have h2 := H1Proof.card_F3_eq hn
  have h3 := H1Proof.pairCrossings_eq hn
  have h4 := H1Proof.tripleCrossings_eq hn
  dsimp only [OMA.R_oeis_a338122_R1_H2_R1.H1] at *
  change regionCount n = (3 * (n : ℤ) - 2 - if 12 ∣ n then 3 else 0) +
    (Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
      p.1.1 < p.2.1 ∧ 12 * p.1.2.val ≠ 7 * n ∧ 12 * p.2.2.val ≠ 7 * n ∧
      ∃ z : ℂ, H1Proof.clippedRay n p.1.1 p.1.2 z ∧ H1Proof.clippedRay n p.2.1 p.2.2 z} : ℤ) -
    (Nat.card {f : Fin 3 → Fin n // (∀ i : Fin 3, 12 * (f i).val ≠ 7 * n) ∧
      ∃ z : ℂ, ∀ i : Fin 3, H1Proof.clippedRay n i (f i) z} : ℤ)
  rw [← h1, h2, h3, h4]
