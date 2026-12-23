import OMAReductions.R_oeis_a338122_R1_H2_R1

-- Step oeis-a338122.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a338122.R1.H2.R1
-- Credit: @ordinarybob

namespace OMA.Proof_oeis_a338122_R1_H2_R1_H2

open OMA.S_oeis_a338122 Finset Real

/-! ## Part 1: Unit-circle angles, complex cross product, and 2D linear solver -/

noncomputable def cis (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

lemma rootPoint_eq_cis (m i : ℕ) :
    rootPoint m i = cis (2 * Real.pi * (i : ℝ) / (m : ℝ)) := rfl

lemma cis_re (θ : ℝ) : (cis θ).re = Real.cos θ :=
  Complex.exp_ofReal_mul_I_re θ

lemma cis_im (θ : ℝ) : (cis θ).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ

lemma cis_zero : cis 0 = 1 := by
  simp [cis]

lemma cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add]

lemma cis_neg (a : ℝ) : cis (-a) = (cis a)⁻¹ := by
  unfold cis
  push_cast
  rw [neg_mul, Complex.exp_neg]

lemma cis_sub (a b : ℝ) : cis (a - b) = cis a * (cis b)⁻¹ := by
  rw [sub_eq_add_neg, cis_add, cis_neg]

lemma cis_ne_zero (θ : ℝ) : cis θ ≠ 0 :=
  Complex.exp_ne_zero _

lemma norm_cis (θ : ℝ) : ‖cis θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

lemma cis_two_pi_mul_int (k : ℤ) : cis (2 * Real.pi * (k : ℝ)) = 1 := by
  unfold cis
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma cis_eq_iff (a b : ℝ) : cis a = cis b ↔ ∃ k : ℤ, a - b = 2 * Real.pi * (k : ℝ) := by
  constructor
  · intro h
    have h1 : cis (a - b) = 1 := by
      rw [cis_sub, h, mul_inv_cancel₀ (cis_ne_zero b)]
    rw [cis, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  · rintro ⟨k, hk⟩
    have ha : a = b + 2 * Real.pi * (k : ℝ) := by linarith
    rw [ha, cis_add, cis_two_pi_mul_int, mul_one]

lemma cis_pos_smul_eq_iff {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (a b : ℝ) :
    (r : ℂ) * cis a = (u : ℂ) * cis b ↔
      u = r ∧ ∃ k : ℤ, b - a = 2 * Real.pi * (k : ℝ) := by
  constructor
  · intro h
    have hnorm := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cis, mul_one,
      abs_of_pos hr, abs_of_nonneg hu] at hnorm
    rcases hnorm with rfl
    have hcis : cis b = cis a := by
      have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      exact (mul_left_cancel₀ hne h).symm
    exact ⟨rfl, (cis_eq_iff b a).mp hcis⟩
  · rintro ⟨rfl, k, hk⟩
    rw [(cis_eq_iff b a).mpr ⟨k, hk⟩]

def cross (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

lemma cross_cis (a b : ℝ) : cross (cis a) (cis b) = Real.sin (b - a) := by
  unfold cross
  rw [cis_re, cis_im, cis_re, cis_im, Real.sin_sub]
  ring

lemma cross_smul_left (t : ℝ) (a b : ℂ) : cross ((t : ℂ) * a) b = t * cross a b := by
  unfold cross; simp; ring

lemma cross_smul_right (t : ℝ) (a b : ℂ) : cross a ((t : ℂ) * b) = t * cross a b := by
  unfold cross; simp; ring

lemma cross_sub_left (a b c : ℂ) : cross (a - b) c = cross a c - cross b c := by
  unfold cross; simp; ring

lemma cross_self (a : ℂ) : cross a a = 0 := by
  unfold cross; ring

lemma cross_antisymm (a b : ℂ) : cross a b = -cross b a := by
  unfold cross; ring

lemma solve_2d {a b w : ℂ} (hD : cross a b ≠ 0) (t s : ℝ) :
    (t : ℂ) * a - (s : ℂ) * b = w ↔
      t = cross w b / cross a b ∧ s = cross w a / cross a b := by
  constructor
  · intro h
    have h1 : cross ((t : ℂ) * a - (s : ℂ) * b) b = cross w b := congrArg (fun z => cross z b) h
    rw [cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, sub_zero] at h1
    have h2 : cross ((t : ℂ) * a - (s : ℂ) * b) a = cross w a := congrArg (fun z => cross z a) h
    rw [cross_sub_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, zero_sub,
      cross_antisymm b a, mul_neg, neg_neg] at h2
    exact ⟨eq_div_of_mul_eq hD h1, eq_div_of_mul_eq hD h2⟩
  · rintro ⟨rfl, rfl⟩
    have hD' : a.re * b.im - a.im * b.re ≠ 0 := hD
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      unfold cross
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hD']
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      unfold cross
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hD']
      ring

/-! ## Part 2: Equilateral-triangle vertices and 3-fold rotational symmetry -/

lemma rootPoint_three_zero : rootPoint 3 0 = 1 := by
  rw [rootPoint_eq_cis]
  simp [cis_zero]

lemma rootPoint_three_one_sub_zero :
    rootPoint 3 1 - rootPoint 3 0 = (Real.sqrt 3 : ℂ) * cis (5 * Real.pi / 6) := by
  rw [rootPoint_three_zero, rootPoint_eq_cis]
  have harg : (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.pi - Real.pi / 3 := by
    push_cast; ring
  have harg2 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  rw [harg, harg2]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, cis_re, Real.cos_pi_sub,
      Real.cos_pi_div_three, Real.cos_pi_div_six]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, cis_im, Real.sin_pi_sub,
      Real.sin_pi_div_three, Real.sin_pi_div_six]
    ring

lemma rootPoint_three_two_sub_zero :
    rootPoint 3 2 - rootPoint 3 0 = (Real.sqrt 3 : ℂ) * cis (7 * Real.pi / 6) := by
  rw [rootPoint_three_zero, rootPoint_eq_cis]
  have harg : (2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.pi / 3 + Real.pi := by
    push_cast; ring
  have harg2 : 7 * Real.pi / 6 = Real.pi / 6 + Real.pi := by ring
  rw [harg, harg2]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, cis_re, Real.cos_add_pi,
      Real.cos_pi_div_three, Real.cos_pi_div_six]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, cis_im, Real.sin_add_pi,
      Real.sin_pi_div_three, Real.sin_pi_div_six]
    ring

def rot3 : Fin 3 ≃ Fin 3 where
  toFun := fun i =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
  invFun := fun i =>
    match i with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  left_inv := by decide
  right_inv := by decide

lemma rootPoint_three_rot3 (i : Fin 3) :
    rootPoint 3 1 * rootPoint 3 i.val = rootPoint 3 (rot3 i).val := by
  fin_cases i
  · change rootPoint 3 1 * rootPoint 3 0 = rootPoint 3 1
    rw [rootPoint_three_zero, mul_one]
  · change rootPoint 3 1 * rootPoint 3 1 = rootPoint 3 2
    simp only [rootPoint_eq_cis, ← cis_add]
    congr 1; push_cast; ring
  · change rootPoint 3 1 * rootPoint 3 2 = rootPoint 3 0
    simp only [rootPoint_eq_cis, ← cis_add]
    have h : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) +
        2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 * Real.pi * ((1 : ℤ) : ℝ) := by
      push_cast; ring
    rw [h, cis_two_pi_mul_int]
    simp [cis_zero]

def onOpenClippedRay (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) ∧
    ∀ k : Fin 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
      rootPoint 3 k.val =
        rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) → t < u

lemma onOpenClippedRay_rot3 (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) :
    onOpenClippedRay n (rot3 i) j (rootPoint 3 1 * z) ↔ onOpenClippedRay n i j z := by
  have hω : rootPoint 3 1 ≠ 0 := cis_ne_zero _
  unfold onOpenClippedRay
  constructor
  · rintro ⟨t, ht, hz, hclip⟩
    refine ⟨t, ht, ?_, ?_⟩
    · apply mul_left_cancel₀ hω
      have h1 := rootPoint_three_rot3 i
      linear_combination hz - h1 - (t : ℂ) * rootPoint n j.val * h1
    · intro k hki u hu hk
      apply hclip (rot3 k) (fun h => hki (rot3.injective h)) u hu
      have h1 := rootPoint_three_rot3 i
      have h2 := rootPoint_three_rot3 k
      linear_combination -h2 + rootPoint 3 1 * hk + h1 + (u : ℂ) * rootPoint n j.val * h1
  · rintro ⟨t, ht, hz, hclip⟩
    refine ⟨t, ht, ?_, ?_⟩
    · have h1 := rootPoint_three_rot3 i
      linear_combination rootPoint 3 1 * hz + h1 + (t : ℂ) * rootPoint n j.val * h1
    · intro k hki u hu hk
      apply hclip (rot3.symm k) (fun h => hki (by rw [← h, Equiv.apply_symm_apply])) u hu
      apply mul_left_cancel₀ hω
      have h1 := rootPoint_three_rot3 i
      have h2 := rootPoint_three_rot3 (rot3.symm k)
      rw [Equiv.apply_symm_apply] at h2
      linear_combination h2 + hk - h1 - (u : ℂ) * rootPoint n j.val * h1

def crosses (n : ℕ) (i1 i2 : Fin 3) (j1 j2 : Fin n) : Prop :=
  12 * j1.val ≠ 7 * n ∧ 12 * j2.val ≠ 7 * n ∧
    ∃ z : ℂ, onOpenClippedRay n i1 j1 z ∧ onOpenClippedRay n i2 j2 z

lemma crosses_rot3 (n : ℕ) (i1 i2 : Fin 3) (j1 j2 : Fin n) :
    crosses n (rot3 i1) (rot3 i2) j1 j2 ↔ crosses n i1 i2 j1 j2 := by
  have hω : rootPoint 3 1 ≠ 0 := cis_ne_zero _
  unfold crosses
  constructor
  · rintro ⟨h1, h2, z, hz1, hz2⟩
    refine ⟨h1, h2, (rootPoint 3 1)⁻¹ * z, ?_, ?_⟩
    · rw [← onOpenClippedRay_rot3, mul_inv_cancel_left₀ hω]; exact hz1
    · rw [← onOpenClippedRay_rot3, mul_inv_cancel_left₀ hω]; exact hz2
  · rintro ⟨h1, h2, z, hz1, hz2⟩
    refine ⟨h1, h2, rootPoint 3 1 * z, ?_, ?_⟩
    · rwa [onOpenClippedRay_rot3]
    · rwa [onOpenClippedRay_rot3]

lemma crosses_symm (n : ℕ) (i1 i2 : Fin 3) (j1 j2 : Fin n) :
    crosses n i1 i2 j1 j2 ↔ crosses n i2 i1 j2 j1 := by
  unfold crosses
  tauto

lemma pairCrossings_eq_three_mul (n : ℕ) :
    Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
      p.1.1 < p.2.1 ∧ crosses n p.1.1 p.2.1 p.1.2 p.2.2} =
      3 * Nat.card {q : Fin n × Fin n // crosses n 0 1 q.1 q.2} := by
  classical
  let A := {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
    p.1.1 < p.2.1 ∧ crosses n p.1.1 p.2.1 p.1.2 p.2.2}
  let B := Fin 3 × {q : Fin n × Fin n // crosses n 0 1 q.1 q.2}
  have heq : A ≃ B :=
    { toFun := fun ⟨⟨⟨i1, j1⟩, ⟨i2, j2⟩⟩, hlt, hc⟩ =>
        match i1, i2, hlt, hc with
        | ⟨0, _⟩, ⟨1, _⟩, _, hc => ⟨0, ⟨(j1, j2), hc⟩⟩
        | ⟨1, _⟩, ⟨2, _⟩, _, hc => ⟨1, ⟨(j1, j2), (crosses_rot3 n 0 1 j1 j2).mp hc⟩⟩
        | ⟨0, _⟩, ⟨2, _⟩, _, hc =>
          ⟨2, ⟨(j2, j1), by
            have h1 : crosses n (rot3 1) (rot3 2) j2 j1 := (crosses_symm n 0 2 j1 j2).mp hc
            have h2 := (crosses_rot3 n 1 2 j2 j1).mp h1
            exact (crosses_rot3 n 0 1 j2 j1).mp h2⟩⟩
        | ⟨0, _⟩, ⟨0, _⟩, hlt, _ => absurd hlt (by simp)
        | ⟨1, _⟩, ⟨0, _⟩, hlt, _ => absurd hlt (by simp)
        | ⟨1, _⟩, ⟨1, _⟩, hlt, _ => absurd hlt (by simp)
        | ⟨2, _⟩, ⟨0, _⟩, hlt, _ => absurd hlt (by simp)
        | ⟨2, _⟩, ⟨1, _⟩, hlt, _ => absurd hlt (by simp)
        | ⟨2, _⟩, ⟨2, _⟩, hlt, _ => absurd hlt (by simp)
      invFun := fun ⟨k, ⟨⟨j1, j2⟩, hc⟩⟩ =>
        match k with
        | ⟨0, _⟩ => ⟨⟨(0, j1), (1, j2)⟩, by simp, hc⟩
        | ⟨1, _⟩ => ⟨⟨(1, j1), (2, j2)⟩, by simp, (crosses_rot3 n 0 1 j1 j2).mpr hc⟩
        | ⟨2, _⟩ =>
          ⟨⟨(0, j2), (2, j1)⟩, by simp, by
            have h1 := (crosses_rot3 n 0 1 j1 j2).mpr hc
            have h2 := (crosses_rot3 n 1 2 j1 j2).mpr h1
            exact (crosses_symm n 2 0 j1 j2).mp h2⟩
      left_inv := by
        rintro ⟨⟨⟨i1, j1⟩, ⟨i2, j2⟩⟩, hlt, hc⟩
        fin_cases i1 <;> fin_cases i2 <;>
          first | rfl | exact absurd hlt (by simp)
      right_inv := by
        rintro ⟨k, ⟨⟨j1, j2⟩, hc⟩⟩
        fin_cases k <;> rfl }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]

/-! ## Part 3: Exact trigonometric and integer characterization of `crosses n 0 1` -/

lemma onOpenClippedRay_zero_iff {n : ℕ} (hn : 1 ≤ n) {j : Fin n} (h7 : 12 * j.val ≠ 7 * n)
    (z : ℂ) :
    onOpenClippedRay n 0 j z ↔
      ∃ t : ℝ, 0 < t ∧ z = 1 + (t : ℂ) * rootPoint n j.val ∧
        (12 * j.val = 5 * n → t < Real.sqrt 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hhit1 : ∀ u : ℝ, 0 ≤ u →
      (rootPoint 3 1 = 1 + (u : ℂ) * rootPoint n j.val ↔ u = Real.sqrt 3 ∧ 12 * j.val = 5 * n) := by
    intro u hu
    have heq : rootPoint 3 1 = 1 + (u : ℂ) * rootPoint n j.val ↔
        (Real.sqrt 3 : ℂ) * cis (5 * Real.pi / 6) =
          (u : ℂ) * cis (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by
      rw [← rootPoint_eq_cis, ← rootPoint_three_one_sub_zero, rootPoint_three_zero]
      constructor <;> intro h <;> linear_combination h
    rw [heq, cis_pos_smul_eq_iff hsqrt3 hu]
    constructor
    · rintro ⟨rfl, k, hk⟩
      refine ⟨rfl, ?_⟩
      have hk' : (12 * (j.val : ℝ) - 5 * (n : ℝ)) = 12 * (n : ℝ) * (k : ℝ) := by
        have h2 : (12 * (j.val : ℝ) - 5 * (n : ℝ)) * Real.pi =
            12 * (n : ℝ) * (k : ℝ) * Real.pi := by
          have h1 : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) * (6 * (n : ℝ)) =
              12 * (j.val : ℝ) * Real.pi := by
            rw [div_mul_eq_mul_div, div_eq_iff hn_pos.ne']; ring
          have hm := congrArg (· * (6 * (n : ℝ))) hk
          rw [sub_mul, h1] at hm
          linarith
        exact mul_right_cancel₀ hpi.ne' h2
      have hkZ : (12 * (j.val : ℤ) - 5 * (n : ℤ)) = 12 * (n : ℤ) * k := by exact_mod_cast hk'
      have hjlt : j.val < n := j.isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega
    · rintro ⟨rfl, h5⟩
      refine ⟨rfl, 0, ?_⟩
      have h5r : 12 * (j.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast h5
      rw [Int.cast_zero, mul_zero, sub_eq_zero,
        div_eq_div_iff hn_pos.ne' (by norm_num : (6 : ℝ) ≠ 0)]
      linear_combination Real.pi * h5r
  have hhit2 : ∀ u : ℝ, 0 ≤ u →
      rootPoint 3 2 ≠ 1 + (u : ℂ) * rootPoint n j.val := by
    intro u hu h
    have heq : (Real.sqrt 3 : ℂ) * cis (7 * Real.pi / 6) =
        (u : ℂ) * cis (2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by
      rw [← rootPoint_eq_cis, ← rootPoint_three_two_sub_zero, rootPoint_three_zero]
      linear_combination h
    obtain ⟨_, k, hk⟩ := (cis_pos_smul_eq_iff hsqrt3 hu _ _).mp heq
    have hk' : (12 * (j.val : ℝ) - 7 * (n : ℝ)) = 12 * (n : ℝ) * (k : ℝ) := by
      have h2 : (12 * (j.val : ℝ) - 7 * (n : ℝ)) * Real.pi =
          12 * (n : ℝ) * (k : ℝ) * Real.pi := by
        have h1 : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) * (6 * (n : ℝ)) =
            12 * (j.val : ℝ) * Real.pi := by
          rw [div_mul_eq_mul_div, div_eq_iff hn_pos.ne']; ring
        have hm := congrArg (· * (6 * (n : ℝ))) hk
        rw [sub_mul, h1] at hm
        linarith
      exact mul_right_cancel₀ hpi.ne' h2
    have hkZ : (12 * (j.val : ℤ) - 7 * (n : ℤ)) = 12 * (n : ℤ) * k := by exact_mod_cast hk'
    have hjlt : j.val < n := j.isLt
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega
  unfold onOpenClippedRay
  simp only [Fin.val_zero, rootPoint_three_zero, one_mul]
  constructor
  · rintro ⟨t, ht, hz, hclip⟩
    refine ⟨t, ht, hz, ?_⟩
    intro h5
    exact hclip 1 (by decide) (Real.sqrt 3) hsqrt3.le ((hhit1 _ hsqrt3.le).mpr ⟨rfl, h5⟩)
  · rintro ⟨t, ht, hz, hclip⟩
    refine ⟨t, ht, hz, ?_⟩
    intro k hk u hu heq
    fin_cases k
    · exact absurd rfl hk
    · obtain ⟨rfl, h5⟩ := (hhit1 u hu).mp heq
      exact hclip h5
    · exact absurd heq (hhit2 u hu)

lemma onOpenClippedRay_one_iff {n : ℕ} (hn : 1 ≤ n) {j : Fin n} (h7 : 12 * j.val ≠ 7 * n)
    (z : ℂ) :
    onOpenClippedRay n 1 j z ↔
      ∃ t : ℝ, 0 < t ∧
        z = rootPoint 3 1 + (t : ℂ) * (rootPoint 3 1 * rootPoint n j.val) ∧
        (12 * j.val = 5 * n → t < Real.sqrt 3) := by
  have hω : rootPoint 3 1 ≠ 0 := cis_ne_zero _
  have hrot : onOpenClippedRay n 1 j z ↔ onOpenClippedRay n 0 j ((rootPoint 3 1)⁻¹ * z) := by
    have := onOpenClippedRay_rot3 n 0 j ((rootPoint 3 1)⁻¹ * z)
    rw [mul_inv_cancel_left₀ hω] at this
    exact this
  rw [hrot, onOpenClippedRay_zero_iff hn h7]
  constructor <;> rintro ⟨t, ht, hz, hclip⟩ <;> refine ⟨t, ht, ?_, hclip⟩
  · have := congrArg (fun w => rootPoint 3 1 * w) hz
    rw [mul_inv_cancel_left₀ hω] at this
    rw [this]; ring
  · apply mul_left_cancel₀ hω
    rw [mul_inv_cancel_left₀ hω, hz]; ring

lemma sin_angle_sign {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (hlo : -6 * (n : ℤ) < k) (hhi : k < 6 * (n : ℤ)) :
    (0 < Real.sin (2 * Real.pi * (k : ℝ) / (12 * (n : ℝ))) ↔ 0 < k) ∧
    (Real.sin (2 * Real.pi * (k : ℝ) / (12 * (n : ℝ))) < 0 ↔ k < 0) ∧
    (Real.sin (2 * Real.pi * (k : ℝ) / (12 * (n : ℝ))) = 0 ↔ k = 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ := 2 * Real.pi * (k : ℝ) / (12 * (n : ℝ))
  have hpos : 0 < k → 0 < Real.sin θ := by
    intro hk
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      dsimp only [θ]; positivity
    · have : (k : ℝ) < 6 * (n : ℝ) := by exact_mod_cast hhi
      dsimp only [θ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 12 * (n : ℝ))]
      nlinarith
  have hneg : k < 0 → Real.sin θ < 0 := by
    intro hk
    apply Real.sin_neg_of_neg_of_neg_pi_lt
    · have : (k : ℝ) < 0 := by exact_mod_cast hk
      dsimp only [θ]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) this) (by positivity)
    · have : -6 * (n : ℝ) < (k : ℝ) := by exact_mod_cast hlo
      dsimp only [θ]
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * (n : ℝ))]
      nlinarith
  have hzero : k = 0 → Real.sin θ = 0 := by
    intro hk; subst hk; simp [θ]
  refine ⟨⟨?_, hpos⟩, ⟨?_, hneg⟩, ⟨?_, hzero⟩⟩
  · intro h
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
    · linarith [hneg hlt]
    · linarith [hzero rfl]
  · intro h
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
    · linarith [hpos hgt]
    · linarith [hzero heq.symm]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hneg hlt]
    · linarith [hpos hgt]

lemma sin_angle_shift {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Real.sin (2 * Real.pi * ((k - 12 * (n : ℤ) : ℤ) : ℝ) / (12 * (n : ℝ))) =
      Real.sin (2 * Real.pi * (k : ℝ) / (12 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have heq : 2 * Real.pi * ((k - 12 * (n : ℤ) : ℤ) : ℝ) / (12 * (n : ℝ)) =
      2 * Real.pi * (k : ℝ) / (12 * (n : ℝ)) - 2 * Real.pi := by
    push_cast; field_simp [hn_pos.ne']
  rw [heq, Real.sin_sub_two_pi]

lemma sin_angle_eq_of_mod {n : ℕ} (hn : 1 ≤ n) {k1 k2 : ℤ}
    (h : k1 = k2 ∨ k1 = k2 + 12 * (n : ℤ) ∨ k1 = k2 - 12 * (n : ℤ)) :
    Real.sin (2 * Real.pi * (k1 : ℝ) / (12 * (n : ℝ))) =
      Real.sin (2 * Real.pi * (k2 : ℝ) / (12 * (n : ℝ))) := by
  rcases h with rfl | rfl | rfl
  · rfl
  · have := sin_angle_shift hn (k2 + 12 * (n : ℤ))
    simpa only [add_sub_cancel_right] using this.symm
  · exact sin_angle_shift hn k2

lemma sin_angle_eq_zero_iff_dvd {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    Real.sin (2 * Real.pi * (k : ℝ) / (12 * (n : ℝ))) = 0 ↔ (6 * (n : ℤ)) ∣ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (k : ℝ) * Real.pi = (6 * (n : ℝ) * (m : ℝ)) * Real.pi := by
      rw [eq_div_iff (by positivity : (12 : ℝ) * (n : ℝ) ≠ 0)] at hm
      linarith
    have h2 : (k : ℝ) = 6 * (n : ℝ) * (m : ℝ) := mul_right_cancel₀ hpi.ne' h1
    exact ⟨m, by exact_mod_cast h2⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    rw [eq_div_iff (by positivity : (12 : ℝ) * (n : ℝ) ≠ 0)]
    ring

lemma sin_clip_identity (α : ℝ) :
    Real.sin (3 * Real.pi / 2 - α) - Real.sin (α - 5 * Real.pi / 6) =
      Real.sin (7 * Real.pi / 6 - α) := by
  have h1 : 3 * Real.pi / 2 - α = (Real.pi / 2 - α) + Real.pi := by ring
  have h2 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  have h3 : 7 * Real.pi / 6 - α = (Real.pi / 6 - α) + Real.pi := by ring
  simp only [h1, h2, h3, Real.sin_add_pi, Real.sin_sub, Real.cos_sub,
    Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring

def isCross01 (n : ℕ) (p : Fin n × Fin n) : Prop :=
  let j0 := p.1.val
  let j1 := p.2.val
  12 * j0 ≠ 7 * n ∧ 12 * j1 ≠ 7 * n ∧
  ((5 * n < 12 * j0 ∧ 12 * j0 < 11 * n ∧ n < 12 * j1 ∧ 12 * j1 < 7 * n ∧
      12 * j0 < 12 * j1 + 4 * n ∧ (12 * j1 = 5 * n → 12 * j0 < 7 * n)) ∨
   ((12 * j0 < 5 * n ∨ 11 * n < 12 * j0) ∧ (12 * j1 < n ∨ 7 * n < 12 * j1) ∧
      4 * n + (if 7 * n < 12 * j1 then 12 * j1 else 12 * j1 + 12 * n) <
        (if 11 * n < 12 * j0 then 12 * j0 else 12 * j0 + 12 * n)))

lemma crosses_zero_one_iff {n : ℕ} (hn : 3 ≤ n) (p : Fin n × Fin n) :
    crosses n 0 1 p.1 p.2 ↔ isCross01 n p := by
  rcases p with ⟨j0, j1⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold crosses isCross01
  dsimp only
  constructor
  · rintro ⟨h70, h71, z, hz0, hz1⟩
    refine ⟨h70, h71, ?_⟩
    rw [onOpenClippedRay_zero_iff hn1 h70] at hz0
    rw [onOpenClippedRay_one_iff hn1 h71] at hz1
    obtain ⟨t0, ht0, hz0_eq, hclip0⟩ := hz0
    obtain ⟨t1, ht1, hz1_eq, hclip1⟩ := hz1
    set α0 : ℝ := 2 * Real.pi * (j0.val : ℝ) / (n : ℝ)
    set α1 : ℝ := 2 * Real.pi / 3 + 2 * Real.pi * (j1.val : ℝ) / (n : ℝ)
    set γ : ℝ := 5 * Real.pi / 6
    have hd0 : rootPoint n j0.val = cis α0 := rfl
    have hd1 : rootPoint 3 1 * rootPoint n j1.val = cis α1 := by
      rw [rootPoint_eq_cis, rootPoint_eq_cis, ← cis_add]
      congr 1; dsimp only [α1]; push_cast; ring
    have heq_vec : (t0 : ℂ) * cis α0 - (t1 : ℂ) * cis α1 = (Real.sqrt 3 : ℂ) * cis γ := by
      rw [← hd0, ← hd1, ← rootPoint_three_one_sub_zero, rootPoint_three_zero]
      linear_combination hz1_eq - hz0_eq
    have hD : cross (cis α0) (cis α1) ≠ 0 := by
      intro hD0
      have hcr1 := congrArg (fun w => cross w (cis α1)) heq_vec
      rw [cross_sub_left, cross_smul_left, cross_smul_left, hD0, cross_self,
        mul_zero, mul_zero, sub_zero, cross_smul_left, cross_cis] at hcr1
      have hsin1 : Real.sin (α1 - γ) = 0 := by nlinarith
      have hcr0 := congrArg (fun w => cross w (cis α0)) heq_vec
      rw [cross_sub_left, cross_smul_left, cross_smul_left, cross_self, cross_antisymm (cis α1),
        hD0, neg_zero, mul_zero, mul_zero, sub_zero, cross_smul_left, cross_cis] at hcr0
      have hsin0 : Real.sin (α0 - γ) = 0 := by nlinarith
      have ha1_eq : α1 - γ = 2 * Real.pi * (((12 * (j1.val : ℤ) - (n : ℤ)) : ℤ) : ℝ) /
          (12 * (n : ℝ)) := by
        dsimp only [α1, γ]; push_cast; field_simp [hn_pos.ne']; ring
      have ha0_eq : α0 - γ = 2 * Real.pi * (((12 * (j0.val : ℤ) - 5 * (n : ℤ)) : ℤ) : ℝ) /
          (12 * (n : ℝ)) := by
        dsimp only [α0, γ]; push_cast; field_simp [hn_pos.ne']; ring
      rw [ha1_eq, sin_angle_eq_zero_iff_dvd hn1] at hsin1
      rw [ha0_eq, sin_angle_eq_zero_iff_dvd hn1] at hsin0
      obtain ⟨m1, hm1⟩ := hsin1
      obtain ⟨m0, hm0⟩ := hsin0
      have hj0lt := j0.isLt
      have hj1lt := j1.isLt
      have hm1_val : m1 = 0 ∨ m1 = 1 := by
        have : -1 < m1 ∧ m1 < 2 := by constructor <;> nlinarith
        omega
      have hj1_eq : 12 * j1.val = n := by
        rcases hm1_val with rfl | rfl <;> omega
      have hm0_val : m0 = 0 ∨ m0 = 1 := by
        have : -1 < m0 ∧ m0 < 2 := by constructor <;> nlinarith
        omega
      have hcis1 : cis α1 = cis γ := by
        rw [cis_eq_iff]; refine ⟨0, ?_⟩; rw [ha1_eq]; push_cast
        have : (12 * (j1.val : ℝ) - (n : ℝ)) = 0 := by exact_mod_cast (by omega : 12 * (j1.val : ℤ) - n = 0)
        rw [this]; ring
      rcases hm0_val with rfl | rfl
      · have hj0_5 : 12 * j0.val = 5 * n := by omega
        have hcis0 : cis α0 = cis γ := by
          rw [cis_eq_iff]; refine ⟨0, ?_⟩; rw [ha0_eq]; push_cast
          have : (12 * (j0.val : ℝ) - 5 * (n : ℝ)) = 0 := by exact_mod_cast (by omega : 12 * (j0.val : ℤ) - 5 * n = 0)
          rw [this]; ring
        rw [hcis0, hcis1] at heq_vec
        have hsub : ((t0 - t1 : ℝ) : ℂ) * cis γ = (Real.sqrt 3 : ℂ) * cis γ := by
          push_cast; linear_combination heq_vec
        have htr : t0 - t1 = Real.sqrt 3 :=
          Complex.ofReal_injective (mul_right_cancel₀ (cis_ne_zero γ) hsub)
        linarith [hclip0 hj0_5]
      · have hj0_11 : 12 * j0.val = 11 * n := by omega
        have hcis0 : cis α0 = -cis γ := by
          have hadd : α0 = γ + Real.pi := by
            have h1 : α0 - γ = Real.pi := by
              rw [ha0_eq]
              have : (12 * (j0.val : ℝ) - 5 * (n : ℝ)) = 6 * (n : ℝ) := by
                exact_mod_cast (by omega : 12 * (j0.val : ℤ) - 5 * n = 6 * n)
              push_cast; rw [this]; field_simp [hn_pos.ne']; ring
            linarith
          rw [hadd, cis_add]
          have hpi_cis : cis Real.pi = -1 := by
            apply Complex.ext <;> simp [cis_re, cis_im]
          rw [hpi_cis]; ring
        rw [hcis0, hcis1] at heq_vec
        have hsub : ((-(t0 + t1) : ℝ) : ℂ) * cis γ = (Real.sqrt 3 : ℂ) * cis γ := by
          push_cast; linear_combination heq_vec
        have htr : -(t0 + t1) = Real.sqrt 3 :=
          Complex.ofReal_injective (mul_right_cancel₀ (cis_ne_zero γ) hsub)
        linarith
    obtain ⟨ht0_eq, ht1_eq⟩ := (solve_2d hD t0 t1).mp heq_vec
    rw [cross_smul_left, cross_cis, cross_cis] at ht0_eq ht1_eq
    set S0 := Real.sin (α0 - γ)
    set S1 := Real.sin (α1 - γ)
    set S01 := Real.sin (α1 - α0)
    have hS01_ne : S01 ≠ 0 := by rwa [cross_cis] at hD
    have hsigns : (0 < S0 ∧ 0 < S1 ∧ 0 < S01) ∨ (S0 < 0 ∧ S1 < 0 ∧ S01 < 0) := by
      rcases lt_or_gt_of_ne hS01_ne with hneg | hpos
      · right
        have h1 : Real.sqrt 3 * S1 < 0 := by
          rcases div_pos_iff.mp (ht0_eq ▸ ht0) with ⟨_, hp⟩ | ⟨hn0, _⟩
          · linarith
          · exact hn0
        have h0 : Real.sqrt 3 * S0 < 0 := by
          rcases div_pos_iff.mp (ht1_eq ▸ ht1) with ⟨_, hp⟩ | ⟨hn0, _⟩
          · linarith
          · exact hn0
        exact ⟨by nlinarith, by nlinarith, hneg⟩
      · left
        have h1 : 0 < Real.sqrt 3 * S1 := (div_pos_iff_of_pos_right hpos).mp (ht0_eq ▸ ht0)
        have h0 : 0 < Real.sqrt 3 * S0 := (div_pos_iff_of_pos_right hpos).mp (ht1_eq ▸ ht1)
        exact ⟨by nlinarith, by nlinarith, hpos⟩
    have ha0_eq : α0 - γ = 2 * Real.pi * (((12 * (j0.val : ℤ) - 5 * (n : ℤ)) : ℤ) : ℝ) /
        (12 * (n : ℝ)) := by
      dsimp only [α0, γ]; push_cast; field_simp [hn_pos.ne']; ring
    have ha1_eq : α1 - γ = 2 * Real.pi * (((12 * (j1.val : ℤ) - (n : ℤ)) : ℤ) : ℝ) /
        (12 * (n : ℝ)) := by
      dsimp only [α1, γ]; push_cast; field_simp [hn_pos.ne']; ring
    have ha01_eq : α1 - α0 = 2 * Real.pi * (((4 * (n : ℤ) + 12 * (j1.val : ℤ) - 12 * (j0.val : ℤ)) : ℤ) : ℝ) /
        (12 * (n : ℝ)) := by
      dsimp only [α0, α1]; push_cast; field_simp [hn_pos.ne']; ring
    have hj0lt := j0.isLt
    have hj1lt := j1.isLt
    rcases hsigns with ⟨hS0, hS1, hS01⟩ | ⟨hS0, hS1, hS01⟩
    · left
      have hj0_rng : 5 * n < 12 * j0.val ∧ 12 * j0.val < 11 * n := by
        by_cases hhi : 12 * j0.val < 11 * n
        · have hpos := ((sin_angle_sign hn1 (12 * (j0.val : ℤ) - 5 * n) (by omega) (by omega)).1).mp
            (by rwa [← ha0_eq])
          omega
        · by_cases heq11 : 12 * j0.val = 11 * n
          · exfalso
            have hz : S0 = 0 := by
              dsimp only [S0]; rw [ha0_eq, sin_angle_eq_zero_iff_dvd hn1]
              exact ⟨1, by omega⟩
            linarith
          · exfalso
            have hneg := ((sin_angle_sign hn1 ((12 * (j0.val : ℤ) - 5 * n) - 12 * n) (by omega) (by omega)).2.1).mpr
              (by omega)
            rw [sin_angle_shift hn1, ← ha0_eq] at hneg
            linarith
      have hj1_rng : n < 12 * j1.val ∧ 12 * j1.val < 7 * n := by
        by_cases hhi : 12 * j1.val < 7 * n
        · have hpos := ((sin_angle_sign hn1 (12 * (j1.val : ℤ) - n) (by omega) (by omega)).1).mp
            (by rwa [← ha1_eq])
          omega
        · exfalso
          have hneg := ((sin_angle_sign hn1 ((12 * (j1.val : ℤ) - n) - 12 * n) (by omega) (by omega)).2.1).mpr
            (by omega)
          rw [sin_angle_shift hn1, ← ha1_eq] at hneg
          linarith
      have hdiag : 12 * j0.val < 12 * j1.val + 4 * n := by
        have hpos := ((sin_angle_sign hn1 (4 * (n : ℤ) + 12 * j1.val - 12 * j0.val)
          (by omega) (by omega)).1).mp (by rwa [← ha01_eq])
        omega
      refine ⟨hj0_rng.1, hj0_rng.2, hj1_rng.1, hj1_rng.2, hdiag, ?_⟩
      intro h51
      have hlt_sqrt : t1 < Real.sqrt 3 := hclip1 h51
      rw [ht1_eq] at hlt_sqrt
      have hS0_lt : S0 < S01 := by
        have h1 : Real.sqrt 3 * S0 < Real.sqrt 3 * S01 := by
          have := (div_lt_iff₀ hS01).mp hlt_sqrt
          linarith
        nlinarith
      have ha1_val : α1 = 3 * Real.pi / 2 := by
        have h51r : 12 * (j1.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast h51
        dsimp only [α1]; field_simp [hn_pos.ne']; linarith
      have hdiff_pos : 0 < Real.sin (7 * Real.pi / 6 - α0) := by
        have := sin_clip_identity α0
        rw [← ha1_val] at this
        dsimp only [S0, S01, γ] at hS0_lt
        linarith
      have h7_eq : 7 * Real.pi / 6 - α0 =
          2 * Real.pi * (((7 * (n : ℤ) - 12 * (j0.val : ℤ)) : ℤ) : ℝ) / (12 * (n : ℝ)) := by
        dsimp only [α0]; push_cast; field_simp [hn_pos.ne']; ring
      have hpos7 := ((sin_angle_sign hn1 (7 * (n : ℤ) - 12 * j0.val) (by omega) (by omega)).1).mp
        (by rwa [← h7_eq])
      omega
    · right
      have hj0_rng : 12 * j0.val < 5 * n ∨ 11 * n < 12 * j0.val := by
        by_cases hhi : 12 * j0.val < 11 * n
        · left
          have hneg := ((sin_angle_sign hn1 (12 * (j0.val : ℤ) - 5 * n) (by omega) (by omega)).2.1).mp
            (by rwa [← ha0_eq])
          omega
        · by_cases heq11 : 12 * j0.val = 11 * n
          · exfalso
            have hz : S0 = 0 := by
              dsimp only [S0]; rw [ha0_eq, sin_angle_eq_zero_iff_dvd hn1]
              exact ⟨1, by omega⟩
            linarith
          · right; omega
      have hj1_rng : 12 * j1.val < n ∨ 7 * n < 12 * j1.val := by
        by_cases hhi : 12 * j1.val < 7 * n
        · left
          have hneg := ((sin_angle_sign hn1 (12 * (j1.val : ℤ) - n) (by omega) (by omega)).2.1).mp
            (by rwa [← ha1_eq])
          omega
        · right; omega
      refine ⟨hj0_rng, hj1_rng, ?_⟩
      let u : ℤ := if 11 * n < 12 * j0.val then 12 * (j0.val : ℤ) else 12 * (j0.val : ℤ) + 12 * n
      let v : ℤ := if 7 * n < 12 * j1.val then 12 * (j1.val : ℤ) else 12 * (j1.val : ℤ) + 12 * n
      have hu_rng : 11 * (n : ℤ) < u ∧ u < 17 * (n : ℤ) := by
        dsimp only [u]; split_ifs <;> omega
      have hv_rng : 7 * (n : ℤ) < v ∧ v < 13 * (n : ℤ) := by
        dsimp only [v]; split_ifs <;> omega
      have hsin_uv : Real.sin (2 * Real.pi * ((4 * (n : ℤ) + v - u : ℤ) : ℝ) / (12 * (n : ℝ))) = S01 := by
        dsimp only [S01]; rw [ha01_eq]
        apply sin_angle_eq_of_mod hn1
        dsimp only [u, v]; split_ifs <;> omega
      have hneg := ((sin_angle_sign hn1 (4 * (n : ℤ) + v - u) (by omega) (by omega)).2.1).mp
        (by rwa [hsin_uv])
      dsimp only [u, v] at hneg
      split_ifs at hneg ⊢ <;> omega
  · rintro ⟨h70, h71, hcond⟩
    refine ⟨h70, h71, ?_⟩
    set α0 : ℝ := 2 * Real.pi * (j0.val : ℝ) / (n : ℝ)
    set α1 : ℝ := 2 * Real.pi / 3 + 2 * Real.pi * (j1.val : ℝ) / (n : ℝ)
    set γ : ℝ := 5 * Real.pi / 6
    have hd0 : rootPoint n j0.val = cis α0 := rfl
    have hd1 : rootPoint 3 1 * rootPoint n j1.val = cis α1 := by
      rw [rootPoint_eq_cis, rootPoint_eq_cis, ← cis_add]
      congr 1; dsimp only [α1]; push_cast; ring
    have ha0_eq : α0 - γ = 2 * Real.pi * (((12 * (j0.val : ℤ) - 5 * (n : ℤ)) : ℤ) : ℝ) /
        (12 * (n : ℝ)) := by
      dsimp only [α0, γ]; push_cast; field_simp [hn_pos.ne']; ring
    have ha1_eq : α1 - γ = 2 * Real.pi * (((12 * (j1.val : ℤ) - (n : ℤ)) : ℤ) : ℝ) /
        (12 * (n : ℝ)) := by
      dsimp only [α1, γ]; push_cast; field_simp [hn_pos.ne']; ring
    have ha01_eq : α1 - α0 = 2 * Real.pi * (((4 * (n : ℤ) + 12 * (j1.val : ℤ) - 12 * (j0.val : ℤ)) : ℤ) : ℝ) /
        (12 * (n : ℝ)) := by
      dsimp only [α0, α1]; push_cast; field_simp [hn_pos.ne']; ring
    have hj0lt := j0.isLt
    have hj1lt := j1.isLt
    set S0 := Real.sin (α0 - γ)
    set S1 := Real.sin (α1 - γ)
    set S01 := Real.sin (α1 - α0)
    rcases hcond with ⟨h0lo, h0hi, h1lo, h1hi, hdiag, hclip5⟩ | ⟨h0rng, h1rng, hdiag⟩
    · have hS0 : 0 < S0 := by
        dsimp only [S0]; rw [ha0_eq]
        exact ((sin_angle_sign hn1 (12 * (j0.val : ℤ) - 5 * n) (by omega) (by omega)).1).mpr (by omega)
      have hS1 : 0 < S1 := by
        dsimp only [S1]; rw [ha1_eq]
        exact ((sin_angle_sign hn1 (12 * (j1.val : ℤ) - n) (by omega) (by omega)).1).mpr (by omega)
      have hS01 : 0 < S01 := by
        dsimp only [S01]; rw [ha01_eq]
        exact ((sin_angle_sign hn1 (4 * (n : ℤ) + 12 * j1.val - 12 * j0.val)
          (by omega) (by omega)).1).mpr (by omega)
      have hD : cross (cis α0) (cis α1) ≠ 0 := by rw [cross_cis]; exact hS01.ne'
      let t0 := Real.sqrt 3 * S1 / S01
      let t1 := Real.sqrt 3 * S0 / S01
      have hvec : (t0 : ℂ) * cis α0 - (t1 : ℂ) * cis α1 = (Real.sqrt 3 : ℂ) * cis γ := by
        rw [solve_2d hD t0 t1, cross_smul_left, cross_smul_left, cross_cis, cross_cis, cross_cis]
        exact ⟨rfl, rfl⟩
      refine ⟨1 + (t0 : ℂ) * rootPoint n j0.val, ?_, ?_⟩
      · rw [onOpenClippedRay_zero_iff hn1 h70]
        refine ⟨t0, by dsimp only [t0]; positivity, rfl, fun h5 => by omega⟩
      · rw [onOpenClippedRay_one_iff hn1 h71]
        refine ⟨t1, by dsimp only [t1]; positivity, ?_, ?_⟩
        · rw [hd0, hd1]
          have hsub := rootPoint_three_one_sub_zero
          rw [rootPoint_three_zero] at hsub
          linear_combination hvec - hsub
        · intro h51
          have h07 : 12 * j0.val < 7 * n := hclip5 h51
          have ha1_val : α1 = 3 * Real.pi / 2 := by
            have h51r : 12 * (j1.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast h51
            dsimp only [α1]; field_simp [hn_pos.ne']; linarith
          have h7_eq : 7 * Real.pi / 6 - α0 =
              2 * Real.pi * (((7 * (n : ℤ) - 12 * (j0.val : ℤ)) : ℤ) : ℝ) / (12 * (n : ℝ)) := by
            dsimp only [α0]; push_cast; field_simp [hn_pos.ne']; ring
          have hdiff_pos : 0 < Real.sin (7 * Real.pi / 6 - α0) := by
            rw [h7_eq]
            exact ((sin_angle_sign hn1 (7 * (n : ℤ) - 12 * j0.val) (by omega) (by omega)).1).mpr (by omega)
          have hS0_lt : S0 < S01 := by
            have := sin_clip_identity α0
            rw [← ha1_val] at this
            dsimp only [S0, S01, γ]
            linarith
          dsimp only [t1]
          rw [div_lt_iff₀ hS01]
          nlinarith
    · have hS0 : S0 < 0 := by
        dsimp only [S0]; rw [ha0_eq]
        rcases h0rng with hlt | hgt
        · exact ((sin_angle_sign hn1 (12 * (j0.val : ℤ) - 5 * n) (by omega) (by omega)).2.1).mpr (by omega)
        · rw [← sin_angle_shift hn1]
          exact ((sin_angle_sign hn1 (12 * (j0.val : ℤ) - 5 * n - 12 * n) (by omega) (by omega)).2.1).mpr (by omega)
      have hS1 : S1 < 0 := by
        dsimp only [S1]; rw [ha1_eq]
        rcases h1rng with hlt | hgt
        · exact ((sin_angle_sign hn1 (12 * (j1.val : ℤ) - n) (by omega) (by omega)).2.1).mpr (by omega)
        · rw [← sin_angle_shift hn1]
          exact ((sin_angle_sign hn1 (12 * (j1.val : ℤ) - n - 12 * n) (by omega) (by omega)).2.1).mpr (by omega)
      let u : ℤ := if 11 * n < 12 * j0.val then 12 * (j0.val : ℤ) else 12 * (j0.val : ℤ) + 12 * n
      let v : ℤ := if 7 * n < 12 * j1.val then 12 * (j1.val : ℤ) else 12 * (j1.val : ℤ) + 12 * n
      have hS01 : S01 < 0 := by
        have hsin_uv : Real.sin (2 * Real.pi * ((4 * (n : ℤ) + v - u : ℤ) : ℝ) / (12 * (n : ℝ))) = S01 := by
          dsimp only [S01]; rw [ha01_eq]
          apply sin_angle_eq_of_mod hn1
          dsimp only [u, v]; split_ifs <;> omega
        rw [← hsin_uv]
        have hu_rng : 11 * (n : ℤ) < u ∧ u < 17 * (n : ℤ) := by dsimp only [u]; split_ifs <;> omega
        have hv_rng : 7 * (n : ℤ) < v ∧ v < 13 * (n : ℤ) := by dsimp only [v]; split_ifs <;> omega
        have hlt_uv : 4 * (n : ℤ) + v - u < 0 := by
          dsimp only [u, v]; split_ifs at hdiag ⊢ <;> omega
        exact ((sin_angle_sign hn1 (4 * (n : ℤ) + v - u) (by omega) (by omega)).2.1).mpr hlt_uv
      have hD : cross (cis α0) (cis α1) ≠ 0 := by rw [cross_cis]; exact hS01.ne
      let t0 := Real.sqrt 3 * S1 / S01
      let t1 := Real.sqrt 3 * S0 / S01
      have hvec : (t0 : ℂ) * cis α0 - (t1 : ℂ) * cis α1 = (Real.sqrt 3 : ℂ) * cis γ := by
        rw [solve_2d hD t0 t1, cross_smul_left, cross_smul_left, cross_cis, cross_cis, cross_cis]
        exact ⟨rfl, rfl⟩
      refine ⟨1 + (t0 : ℂ) * rootPoint n j0.val, ?_, ?_⟩
      · rw [onOpenClippedRay_zero_iff hn1 h70]
        refine ⟨t0, div_pos_of_neg_of_neg (by nlinarith) hS01, rfl, fun h5 => by omega⟩
      · rw [onOpenClippedRay_one_iff hn1 h71]
        refine ⟨t1, div_pos_of_neg_of_neg (by nlinarith) hS01, ?_, fun h5 => by omega⟩
        rw [hd0, hd1]
        have hsub := rootPoint_three_one_sub_zero
        rw [rootPoint_three_zero] at hsub
        linear_combination hvec - hsub

/-! ## Part 4: Exact closed-form lattice-triangle counting and +120 shift -/

lemma two_mul_sum_Ico_id (a b : ℕ) (h : a ≤ b) :
    2 * ∑ k ∈ Finset.Ico a b, k = (b - a) * (a + b - 1) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.sum_Ico_succ_top hab, mul_add, ih hab]
      have h1 : b + 1 - a = (b - a) + 1 := by omega
      by_cases h0 : a = b
      · subst h0; simp; ring
      · have h2 : a + b ≥ 1 := by omega
        zify [hab, h2, (by omega : a ≤ b + 1), (by omega : 1 ≤ a + (b + 1))]
        ring
    · have : a = b + 1 := by omega
      subst this; simp

lemma two_mul_sum_Ico_add (a b c : ℕ) (h : a ≤ b) :
    2 * ∑ k ∈ Finset.Ico a b, (k + c) = (b - a) * (a + b + 2 * c - 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_add,
    two_mul_sum_Ico_id a b h]
  by_cases hab : a = b
  · subst hab; simp
  · zify [h, (by omega : 1 ≤ a + b), (by omega : 1 ≤ a + b + 2 * c)]
    ring

lemma two_mul_sum_Ico_sub (a b c : ℕ) (h : a ≤ b) (hc : ∀ k ∈ Finset.Ico a b, k ≤ c) :
    2 * ∑ k ∈ Finset.Ico a b, (c - k) = (b - a) * (2 * c + 1 - a - b) := by
  have hsum : ∑ k ∈ Finset.Ico a b, (c - k) + ∑ k ∈ Finset.Ico a b, k =
      (b - a) * c := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ k ∈ Finset.Ico a b, (c - k) + k = c := fun k hk => Nat.sub_add_cancel (hc k hk)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have h2 := two_mul_sum_Ico_id a b h
  by_cases hab : a = b
  · subst hab; simp
  · have hb1 : b - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcb : b - 1 ≤ c := hc (b - 1) hb1
    zify [h, (by omega : 1 ≤ a + b), (by omega : a ≤ 2 * c + 1),
      (by omega : b ≤ 2 * c + 1 - a)] at hsum h2 ⊢
    nlinarith

def posSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p =>
    5 * n < 12 * p.1 ∧ 12 * p.1 < 11 * n ∧
    n < 12 * p.2 ∧ 12 * p.2 < 7 * n ∧
    12 * p.1 < 12 * p.2 + 4 * n ∧
    12 * p.1 ≠ 7 * n ∧
    (12 * p.2 = 5 * n → 12 * p.1 < 7 * n)

def negSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p =>
    (12 * p.1 < 5 * n ∨ 11 * n < 12 * p.1) ∧
    (12 * p.2 < n ∨ 7 * n < 12 * p.2) ∧
    4 * n + (if 7 * n < 12 * p.2 then 12 * p.2 else 12 * p.2 + 12 * n) <
      (if 11 * n < 12 * p.1 then 12 * p.1 else 12 * p.1 + 12 * n)

lemma card_cross01_eq_pos_add_neg {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {q : Fin n × Fin n // crosses n 0 1 q.1 q.2} =
      (posSet n).card + (negSet n).card := by
  classical
  have hcard : Nat.card {q : Fin n × Fin n // crosses n 0 1 q.1 q.2} =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (isCross01 n)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext q; simp only [mem_filter, mem_univ, true_and]; exact crosses_zero_one_iff hn q
  rw [hcard]
  have hdisj : Disjoint (posSet n) (negSet n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [posSet, negSet, mem_filter] at hp1 hp2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  apply Finset.card_bij (fun q _ => (q.1.val, q.2.val))
  · intro q hq
    simp only [mem_filter, mem_univ, true_and, isCross01] at hq
    simp only [mem_union, posSet, negSet, mem_filter, mem_product, mem_range]
    rcases hq with ⟨h70, h71, hpos | hneg⟩
    · left; exact ⟨⟨q.1.isLt, q.2.isLt⟩, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1,
        hpos.2.2.2.2.1, h70, hpos.2.2.2.2.2⟩
    · right; exact ⟨⟨q.1.isLt, q.2.isLt⟩, hneg⟩
  · intro q1 _ q2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro p hp
    simp only [mem_union, posSet, negSet, mem_filter, mem_product, mem_range] at hp
    rcases hp with ⟨⟨h1, h2⟩, hpos⟩ | ⟨⟨h1, h2⟩, hneg⟩
    · refine ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, isCross01]
      refine ⟨hpos.2.2.2.2.2.1, by omega, Or.inl ⟨hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1,
        hpos.2.2.2.2.1, hpos.2.2.2.2.2.2⟩⟩
    · refine ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, isCross01]
      refine ⟨by omega, by omega, Or.inr hneg⟩

lemma card_posSet {n : ℕ} (hn : 3 ≤ n) :
    let L1 := n / 12 + 1
    let U1 := (7 * n + 11) / 12
    let A := 5 * n / 12 + 1
    let s := (n - 1) / 3
    (posSet n).card + (if 12 ∣ n then 6 * (n / 12) - 2 else 0) =
      ∑ j1 ∈ Finset.Ico L1 U1, (j1 + s + 1 - A) := by
  intro L1 U1 A s
  let raw : Finset (ℕ × ℕ) :=
    (Finset.Ico L1 U1).biUnion fun j1 =>
      (Finset.Ico A (j1 + s + 1)).image fun j0 => (j0, j1)
  have hraw_card : raw.card = ∑ j1 ∈ Finset.Ico L1 U1, (j1 + s + 1 - A) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j1 _
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Nat.card_Ico]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      simp only [mem_image] at hpa hpb
      obtain ⟨_, _, rfl⟩ := hpa
      obtain ⟨_, _, h⟩ := hpb
      exact hab (Prod.mk.inj h).2.symm
  let bad : Finset (ℕ × ℕ) :=
    raw.filter fun p => 12 * p.1 = 7 * n ∨ (12 * p.2 = 5 * n ∧ 7 * n < 12 * p.1)
  have hpos_eq : posSet n = raw \ bad := by
    ext ⟨j0, j1⟩
    simp only [posSet, bad, raw, mem_sdiff, mem_filter, mem_biUnion, mem_image,
      mem_Ico, mem_product, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hj0, hj1⟩, h5, h11, hn1, h71, hdiag, h70, hclip⟩
      have hmem : ∃ a, (L1 ≤ a ∧ a < U1) ∧ ∃ x, (A ≤ x ∧ x < a + s + 1) ∧ x = j0 ∧ a = j1 := by
        refine ⟨j1, ⟨by dsimp only [L1]; omega, by dsimp only [U1]; omega⟩, j0,
          ⟨by dsimp only [A]; omega, by dsimp only [s]; omega⟩, rfl, rfl⟩
      refine ⟨hmem, ?_⟩
      rintro ⟨_, hbad⟩
      rcases hbad with h | ⟨h1, h2⟩
      · exact h70 h
      · have := hclip h1; omega
    · rintro ⟨⟨a, ⟨ha1, ha2⟩, x, ⟨hx1, hx2⟩, rfl, rfl⟩, hnot⟩
      have hbad : ¬ (12 * x = 7 * n ∨ (12 * a = 5 * n ∧ 7 * n < 12 * x)) := fun h =>
        hnot ⟨⟨a, ⟨ha1, ha2⟩, x, ⟨hx1, hx2⟩, rfl, rfl⟩, h⟩
      dsimp only [L1, U1, A, s] at ha1 ha2 hx1 hx2
      refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega,
        fun h => hbad (Or.inl h), fun h => by
          by_contra hge
          rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
          · exact hbad (Or.inr ⟨h, hgt⟩)
          · exact hbad (Or.inl heq.symm)⟩
  have hbad_sub : bad ⊆ raw := Finset.filter_subset _ _
  have hbad_card : bad.card = if 12 ∣ n then 6 * (n / 12) - 2 else 0 := by
    by_cases h12 : 12 ∣ n
    · rw [if_pos h12]
      obtain ⟨q, rfl⟩ := h12
      have hq1 : 1 ≤ q := by omega
      have hq_div : 12 * q / 12 = q := by omega
      rw [hq_div]
      let b1 : Finset (ℕ × ℕ) := (Finset.Ico (3 * q + 1) (7 * q)).image fun j1 => (7 * q, j1)
      let b2 : Finset (ℕ × ℕ) := (Finset.Ico (7 * q + 1) (9 * q)).image fun j0 => (j0, 5 * q)
      have hbad_eq : bad = b1 ∪ b2 := by
        ext ⟨j0, j1⟩
        simp only [bad, raw, b1, b2, mem_filter, mem_biUnion, mem_image, mem_Ico,
          mem_union, Prod.mk.injEq]
        dsimp only [L1, U1, A, s]
        constructor
        · rintro ⟨⟨a, ⟨ha1, ha2⟩, x, ⟨hx1, hx2⟩, rfl, rfl⟩, h7 | ⟨h5, h7⟩⟩
          · left; exact ⟨a, ⟨by omega, by omega⟩, by omega, rfl⟩
          · right; exact ⟨x, ⟨by omega, by omega⟩, rfl, by omega⟩
        · rintro (⟨a, ⟨ha1, ha2⟩, rfl, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩)
          · exact ⟨⟨a, ⟨by omega, by omega⟩, 7 * q, ⟨by omega, by omega⟩, rfl, rfl⟩, Or.inl (by omega)⟩
          · exact ⟨⟨5 * q, ⟨by omega, by omega⟩, x, ⟨by omega, by omega⟩, rfl, rfl⟩, Or.inr ⟨by omega, by omega⟩⟩
      have hdisj : Disjoint b1 b2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [b1, b2, mem_image] at hp1 hp2
        obtain ⟨a, _, rfl⟩ := hp1
        obtain ⟨x, hx, heq⟩ := hp2
        have hx_eq := (Prod.mk.inj heq).1
        rw [mem_Ico] at hx
        omega
      rw [hbad_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Nat.card_Ico, Nat.card_Ico]
      omega
    · rw [if_neg h12]
      apply Finset.card_eq_zero.mpr
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [bad, mem_filter] at hp
      rcases hp.2 with h7 | ⟨h5, _⟩
      · apply h12
        have : 12 ∣ 7 * n := ⟨p.1, by omega⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 12 7) this
      · apply h12
        have : 12 ∣ 5 * n := ⟨p.2, by omega⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 12 5) this
  rw [hpos_eq, ← hbad_card, Finset.card_sdiff_add_card_eq_card hbad_sub, hraw_card]

lemma card_negSet {n : ℕ} (hn : 3 ≤ n) :
    let L2 := 7 * n / 12 + 1
    let U2 := (13 * n + 11) / 12
    let U3 := (17 * n + 11) / 12
    let t := n / 3
    (negSet n).card = ∑ k1 ∈ Finset.Ico L2 U2, (U3 - (k1 + t + 1)) := by
  intro L2 U2 U3 t
  let tri : Finset (ℕ × ℕ) :=
    (Finset.Ico L2 U2).biUnion fun k1 =>
      (Finset.Ico (k1 + t + 1) U3).image fun k0 => (k0, k1)
  have htri_card : tri.card = ∑ k1 ∈ Finset.Ico L2 U2, (U3 - (k1 + t + 1)) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro k1 _
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Nat.card_Ico]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      simp only [mem_image] at hpa hpb
      obtain ⟨_, _, rfl⟩ := hpa
      obtain ⟨_, _, h⟩ := hpb
      exact hab (Prod.mk.inj h).2.symm
  rw [← htri_card]
  apply Finset.card_bij (fun p _ =>
    (if 11 * n < 12 * p.1 then p.1 else p.1 + n,
     if 7 * n < 12 * p.2 then p.2 else p.2 + n))
  · intro p hp
    simp only [negSet, mem_filter, mem_product, mem_range] at hp
    simp only [tri, mem_biUnion, mem_image, mem_Ico, Prod.mk.injEq]
    dsimp only [L2, U2, U3, t]
    rcases hp with ⟨⟨hp1, hp2⟩, h0, h1, hdiag⟩
    refine ⟨if 7 * n < 12 * p.2 then p.2 else p.2 + n, ?_,
      if 11 * n < 12 * p.1 then p.1 else p.1 + n, ?_, rfl, rfl⟩
    · split_ifs <;> omega
    · split_ifs at hdiag ⊢ <;> omega
  · intro p1 hp1 p2 hp2 heq
    simp only [negSet, mem_filter, mem_product, mem_range] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨heq1, heq2⟩
    have h1 : p1.1 = p2.1 := by split_ifs at heq1 <;> omega
    have h2 : p1.2 = p2.2 := by split_ifs at heq2 <;> omega
    exact Prod.ext h1 h2
  · intro k hk
    simp only [tri, mem_biUnion, mem_image, mem_Ico] at hk
    obtain ⟨k1, ⟨hk1_lo, hk1_hi⟩, k0, ⟨hk0_lo, hk0_hi⟩, rfl⟩ := hk
    dsimp only [L2, U2, U3, t] at hk1_lo hk1_hi hk0_lo hk0_hi
    let j0 := if k0 < n then k0 else k0 - n
    let j1 := if k1 < n then k1 else k1 - n
    refine ⟨(j0, j1), ?_, ?_⟩
    · simp only [negSet, mem_filter, mem_product, mem_range]
      dsimp only [j0, j1]
      refine ⟨⟨by split_ifs <;> omega, by split_ifs <;> omega⟩,
        by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
      split_ifs <;> omega
    · simp only [Prod.mk.injEq]
      dsimp only [j0, j1]
      constructor <;> split_ifs <;> omega

lemma two_mul_posSet_plus_corr {n : ℕ} (hn : 3 ≤ n) :
    let L1 := n / 12 + 1
    let U1 := (7 * n + 11) / 12
    let A := 5 * n / 12 + 1
    let s := (n - 1) / 3
    2 * ((posSet n).card + (if 12 ∣ n then 6 * (n / 12) - 2 else 0)) + 2 * (U1 - L1) * A =
      (U1 - L1) * (L1 + U1 + 2 * (s + 1) - 1) := by
  intro L1 U1 A s
  rw [card_posSet hn]
  have hle : L1 ≤ U1 := by dsimp only [L1, U1]; omega
  have hsub : ∑ j1 ∈ Finset.Ico L1 U1, (j1 + s + 1 - A) +
      (U1 - L1) * A = ∑ j1 ∈ Finset.Ico L1 U1, (j1 + (s + 1)) := by
    have hconst : (U1 - L1) * A = ∑ _j1 ∈ Finset.Ico L1 U1, A := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j1 hj1
    rw [Finset.mem_Ico] at hj1
    dsimp only [L1, U1, A, s] at hj1 ⊢
    omega
  have h2 := two_mul_sum_Ico_add L1 U1 (s + 1) hle
  have := congrArg (2 * ·) hsub
  rw [mul_add] at this
  linarith

lemma two_mul_negSet {n : ℕ} (hn : 3 ≤ n) :
    let L2 := 7 * n / 12 + 1
    let U2 := (13 * n + 11) / 12
    let U3 := (17 * n + 11) / 12
    let t := n / 3
    2 * (negSet n).card =
      (U2 - L2) * (2 * (U3 - (t + 1)) + 1 - L2 - U2) := by
  intro L2 U2 U3 t
  rw [card_negSet hn]
  have hle : L2 ≤ U2 := by dsimp only [L2, U2]; omega
  have hcongr : ∑ k1 ∈ Finset.Ico L2 U2, (U3 - (k1 + t + 1)) =
      ∑ k1 ∈ Finset.Ico L2 U2, ((U3 - (t + 1)) - k1) := by
    apply Finset.sum_congr rfl
    intro k1 _; omega
  rw [hcongr]
  apply two_mul_sum_Ico_sub L2 U2 (U3 - (t + 1)) hle
  intro k1 hk1
  rw [Finset.mem_Ico] at hk1
  dsimp only [L2, U2, U3, t] at hk1 ⊢
  omega

lemma two_mul_card_cross01_int {n : ℕ} (hn : 3 ≤ n) :
    let L1 : ℤ := ((n / 12 + 1 : ℕ) : ℤ)
    let U1 : ℤ := (((7 * n + 11) / 12 : ℕ) : ℤ)
    let A : ℤ := ((5 * n / 12 + 1 : ℕ) : ℤ)
    let s : ℤ := (((n - 1) / 3 : ℕ) : ℤ)
    let corr : ℤ := if 12 ∣ n then 6 * ((n / 12 : ℕ) : ℤ) - 2 else 0
    let L2 : ℤ := ((7 * n / 12 + 1 : ℕ) : ℤ)
    let U2 : ℤ := (((13 * n + 11) / 12 : ℕ) : ℤ)
    let U3 : ℤ := (((17 * n + 11) / 12 : ℕ) : ℤ)
    let t : ℤ := ((n / 3 : ℕ) : ℤ)
    2 * (Nat.card {p : Fin n × Fin n // crosses n 0 1 p.1 p.2} : ℤ) =
      (U1 - L1) * (L1 + U1 + 2 * (s + 1) - 1 - 2 * A) - 2 * corr +
      (U2 - L2) * (2 * (U3 - (t + 1)) + 1 - L2 - U2) := by
  intro L1 U1 A s corr L2 U2 U3 t
  rw [card_cross01_eq_pos_add_neg hn]
  have hp := two_mul_posSet_plus_corr hn
  have hm := two_mul_negSet hn
  dsimp only at hp hm
  have hL1U1 : n / 12 + 1 ≤ (7 * n + 11) / 12 := by omega
  have hpos1 : 1 ≤ n / 12 + 1 + (7 * n + 11) / 12 + 2 * ((n - 1) / 3 + 1) := by omega
  have hL2U2 : 7 * n / 12 + 1 ≤ (13 * n + 11) / 12 := by omega
  have htU3 : n / 3 + 1 ≤ (17 * n + 11) / 12 := by omega
  have hneg1 : 7 * n / 12 + 1 ≤ 2 * ((17 * n + 11) / 12 - (n / 3 + 1)) + 1 := by omega
  have hneg2 : (13 * n + 11) / 12 ≤ 2 * ((17 * n + 11) / 12 - (n / 3 + 1)) + 1 - (7 * n / 12 + 1) := by
    by_cases h7 : n < 7
    · interval_cases n <;> decide
    · omega
  have hcorr_cast : ((if 12 ∣ n then 6 * (n / 12) - 2 else 0 : ℕ) : ℤ) = corr := by
    dsimp only [corr]
    split_ifs with h12
    · obtain ⟨q, rfl⟩ := h12
      have hq1 : 1 ≤ q := by omega
      have hq_div : 12 * q / 12 = q := by omega
      rw [hq_div]
      omega
    · simp
  have hpZ : 2 * (((posSet n).card : ℤ) + corr) + 2 * (U1 - L1) * A =
      (U1 - L1) * (L1 + U1 + 2 * (s + 1) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) hp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub hL1U1, Nat.cast_sub hpos1, hcorr_cast] at this
    simpa only [L1, U1, A, s, Nat.cast_add, Nat.cast_one] using this
  have hmZ : 2 * ((negSet n).card : ℤ) =
      (U2 - L2) * (2 * (U3 - (t + 1)) + 1 - L2 - U2) := by
    have := congrArg (Nat.cast (R := ℤ)) hm
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub hL2U2, Nat.cast_sub htU3, Nat.cast_sub hneg1, Nat.cast_sub hneg2] at this
    simpa only [L2, U2, U3, t, Nat.cast_add, Nat.cast_one] using this
  push_cast
  linear_combination hpZ + hmZ

def c01LinearCoeff (r : ℕ) : ℤ :=
  match r with
  | 0 => -24
  | 1 => 6
  | 2 => 12
  | 3 => 12
  | 4 => 24
  | 5 => 30
  | 6 => 30
  | 7 => 42
  | 8 => 48
  | 9 => 48
  | 10 => 60
  | _ => 66

def c01ConstCoeff (r : ℕ) : ℤ :=
  match r with
  | 0 => 4
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 4
  | 5 => 7
  | 6 => 6
  | 7 => 13
  | 8 => 16
  | 9 => 16
  | 10 => 25
  | _ => 30

lemma card_cross01_closed_form (q r : ℕ) (hr : r < 12) (hn : 3 ≤ 12 * q + r) :
    (Nat.card {p : Fin (12 * q + r) × Fin (12 * q + r) //
      crosses (12 * q + r) 0 1 p.1 p.2} : ℤ) =
      36 * (q : ℤ) ^ 2 + c01LinearCoeff r * (q : ℤ) + c01ConstCoeff r := by
  have h2 := two_mul_card_cross01_int hn
  dsimp only at h2
  interval_cases r
  · have hq1 : 1 ≤ q := by omega
    have h12 : 12 ∣ 12 * q + 0 := ⟨q, by omega⟩
    rw [if_pos h12] at h2
    have e1 : (((12 * q + 0) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 0) + 11) / 12 : ℕ) : ℤ) = 7 * q := by omega
    have e3 : ((5 * (12 * q + 0) / 12 + 1 : ℕ) : ℤ) = 5 * q + 1 := by omega
    have e4 : (((12 * q + 0 - 1) / 3 : ℕ) : ℤ) = 4 * q - 1 := by omega
    have e5 : (((12 * q + 0) / 12 : ℕ) : ℤ) = q := by omega
    have e6 : ((7 * (12 * q + 0) / 12 + 1 : ℕ) : ℤ) = 7 * q + 1 := by omega
    have e7 : (((13 * (12 * q + 0) + 11) / 12 : ℕ) : ℤ) = 13 * q := by omega
    have e8 : (((17 * (12 * q + 0) + 11) / 12 : ℕ) : ℤ) = 17 * q := by omega
    have e9 : (((12 * q + 0) / 3 : ℕ) : ℤ) = 4 * q := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have hq1 : 1 ≤ q := by omega
    have h12 : ¬ 12 ∣ 12 * q + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 1) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 1) + 11) / 12 : ℕ) : ℤ) = 7 * q + 1 := by omega
    have e3 : ((5 * (12 * q + 1) / 12 + 1 : ℕ) : ℤ) = 5 * q + 1 := by omega
    have e4 : (((12 * q + 1 - 1) / 3 : ℕ) : ℤ) = 4 * q := by omega
    have e6 : ((7 * (12 * q + 1) / 12 + 1 : ℕ) : ℤ) = 7 * q + 1 := by omega
    have e7 : (((13 * (12 * q + 1) + 11) / 12 : ℕ) : ℤ) = 13 * q + 2 := by omega
    have e8 : (((17 * (12 * q + 1) + 11) / 12 : ℕ) : ℤ) = 17 * q + 2 := by omega
    have e9 : (((12 * q + 1) / 3 : ℕ) : ℤ) = 4 * q := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have hq1 : 1 ≤ q := by omega
    have h12 : ¬ 12 ∣ 12 * q + 2 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 2) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 2) + 11) / 12 : ℕ) : ℤ) = 7 * q + 2 := by omega
    have e3 : ((5 * (12 * q + 2) / 12 + 1 : ℕ) : ℤ) = 5 * q + 1 := by omega
    have e4 : (((12 * q + 2 - 1) / 3 : ℕ) : ℤ) = 4 * q := by omega
    have e6 : ((7 * (12 * q + 2) / 12 + 1 : ℕ) : ℤ) = 7 * q + 2 := by omega
    have e7 : (((13 * (12 * q + 2) + 11) / 12 : ℕ) : ℤ) = 13 * q + 3 := by omega
    have e8 : (((17 * (12 * q + 2) + 11) / 12 : ℕ) : ℤ) = 17 * q + 3 := by omega
    have e9 : (((12 * q + 2) / 3 : ℕ) : ℤ) = 4 * q := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 3 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 3) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 3) + 11) / 12 : ℕ) : ℤ) = 7 * q + 2 := by omega
    have e3 : ((5 * (12 * q + 3) / 12 + 1 : ℕ) : ℤ) = 5 * q + 2 := by omega
    have e4 : (((12 * q + 3 - 1) / 3 : ℕ) : ℤ) = 4 * q := by omega
    have e6 : ((7 * (12 * q + 3) / 12 + 1 : ℕ) : ℤ) = 7 * q + 2 := by omega
    have e7 : (((13 * (12 * q + 3) + 11) / 12 : ℕ) : ℤ) = 13 * q + 4 := by omega
    have e8 : (((17 * (12 * q + 3) + 11) / 12 : ℕ) : ℤ) = 17 * q + 5 := by omega
    have e9 : (((12 * q + 3) / 3 : ℕ) : ℤ) = 4 * q + 1 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 4 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 4) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 4) + 11) / 12 : ℕ) : ℤ) = 7 * q + 3 := by omega
    have e3 : ((5 * (12 * q + 4) / 12 + 1 : ℕ) : ℤ) = 5 * q + 2 := by omega
    have e4 : (((12 * q + 4 - 1) / 3 : ℕ) : ℤ) = 4 * q + 1 := by omega
    have e6 : ((7 * (12 * q + 4) / 12 + 1 : ℕ) : ℤ) = 7 * q + 3 := by omega
    have e7 : (((13 * (12 * q + 4) + 11) / 12 : ℕ) : ℤ) = 13 * q + 5 := by omega
    have e8 : (((17 * (12 * q + 4) + 11) / 12 : ℕ) : ℤ) = 17 * q + 6 := by omega
    have e9 : (((12 * q + 4) / 3 : ℕ) : ℤ) = 4 * q + 1 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 5 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 5) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 5) + 11) / 12 : ℕ) : ℤ) = 7 * q + 3 := by omega
    have e3 : ((5 * (12 * q + 5) / 12 + 1 : ℕ) : ℤ) = 5 * q + 3 := by omega
    have e4 : (((12 * q + 5 - 1) / 3 : ℕ) : ℤ) = 4 * q + 1 := by omega
    have e6 : ((7 * (12 * q + 5) / 12 + 1 : ℕ) : ℤ) = 7 * q + 3 := by omega
    have e7 : (((13 * (12 * q + 5) + 11) / 12 : ℕ) : ℤ) = 13 * q + 6 := by omega
    have e8 : (((17 * (12 * q + 5) + 11) / 12 : ℕ) : ℤ) = 17 * q + 8 := by omega
    have e9 : (((12 * q + 5) / 3 : ℕ) : ℤ) = 4 * q + 1 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 6 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 6) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 6) + 11) / 12 : ℕ) : ℤ) = 7 * q + 4 := by omega
    have e3 : ((5 * (12 * q + 6) / 12 + 1 : ℕ) : ℤ) = 5 * q + 3 := by omega
    have e4 : (((12 * q + 6 - 1) / 3 : ℕ) : ℤ) = 4 * q + 1 := by omega
    have e6 : ((7 * (12 * q + 6) / 12 + 1 : ℕ) : ℤ) = 7 * q + 4 := by omega
    have e7 : (((13 * (12 * q + 6) + 11) / 12 : ℕ) : ℤ) = 13 * q + 7 := by omega
    have e8 : (((17 * (12 * q + 6) + 11) / 12 : ℕ) : ℤ) = 17 * q + 9 := by omega
    have e9 : (((12 * q + 6) / 3 : ℕ) : ℤ) = 4 * q + 2 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 7 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 7) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 7) + 11) / 12 : ℕ) : ℤ) = 7 * q + 5 := by omega
    have e3 : ((5 * (12 * q + 7) / 12 + 1 : ℕ) : ℤ) = 5 * q + 3 := by omega
    have e4 : (((12 * q + 7 - 1) / 3 : ℕ) : ℤ) = 4 * q + 2 := by omega
    have e6 : ((7 * (12 * q + 7) / 12 + 1 : ℕ) : ℤ) = 7 * q + 5 := by omega
    have e7 : (((13 * (12 * q + 7) + 11) / 12 : ℕ) : ℤ) = 13 * q + 8 := by omega
    have e8 : (((17 * (12 * q + 7) + 11) / 12 : ℕ) : ℤ) = 17 * q + 10 := by omega
    have e9 : (((12 * q + 7) / 3 : ℕ) : ℤ) = 4 * q + 2 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 8 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 8) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 8) + 11) / 12 : ℕ) : ℤ) = 7 * q + 5 := by omega
    have e3 : ((5 * (12 * q + 8) / 12 + 1 : ℕ) : ℤ) = 5 * q + 4 := by omega
    have e4 : (((12 * q + 8 - 1) / 3 : ℕ) : ℤ) = 4 * q + 2 := by omega
    have e6 : ((7 * (12 * q + 8) / 12 + 1 : ℕ) : ℤ) = 7 * q + 5 := by omega
    have e7 : (((13 * (12 * q + 8) + 11) / 12 : ℕ) : ℤ) = 13 * q + 9 := by omega
    have e8 : (((17 * (12 * q + 8) + 11) / 12 : ℕ) : ℤ) = 17 * q + 12 := by omega
    have e9 : (((12 * q + 8) / 3 : ℕ) : ℤ) = 4 * q + 2 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 9 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 9) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 9) + 11) / 12 : ℕ) : ℤ) = 7 * q + 6 := by omega
    have e3 : ((5 * (12 * q + 9) / 12 + 1 : ℕ) : ℤ) = 5 * q + 4 := by omega
    have e4 : (((12 * q + 9 - 1) / 3 : ℕ) : ℤ) = 4 * q + 2 := by omega
    have e6 : ((7 * (12 * q + 9) / 12 + 1 : ℕ) : ℤ) = 7 * q + 6 := by omega
    have e7 : (((13 * (12 * q + 9) + 11) / 12 : ℕ) : ℤ) = 13 * q + 10 := by omega
    have e8 : (((17 * (12 * q + 9) + 11) / 12 : ℕ) : ℤ) = 17 * q + 13 := by omega
    have e9 : (((12 * q + 9) / 3 : ℕ) : ℤ) = 4 * q + 3 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 10 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 10) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 10) + 11) / 12 : ℕ) : ℤ) = 7 * q + 6 := by omega
    have e3 : ((5 * (12 * q + 10) / 12 + 1 : ℕ) : ℤ) = 5 * q + 5 := by omega
    have e4 : (((12 * q + 10 - 1) / 3 : ℕ) : ℤ) = 4 * q + 3 := by omega
    have e6 : ((7 * (12 * q + 10) / 12 + 1 : ℕ) : ℤ) = 7 * q + 6 := by omega
    have e7 : (((13 * (12 * q + 10) + 11) / 12 : ℕ) : ℤ) = 13 * q + 11 := by omega
    have e8 : (((17 * (12 * q + 10) + 11) / 12 : ℕ) : ℤ) = 17 * q + 15 := by omega
    have e9 : (((12 * q + 10) / 3 : ℕ) : ℤ) = 4 * q + 3 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring
  · have h12 : ¬ 12 ∣ 12 * q + 11 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [if_neg h12] at h2
    have e1 : (((12 * q + 11) / 12 + 1 : ℕ) : ℤ) = q + 1 := by omega
    have e2 : (((7 * (12 * q + 11) + 11) / 12 : ℕ) : ℤ) = 7 * q + 7 := by omega
    have e3 : ((5 * (12 * q + 11) / 12 + 1 : ℕ) : ℤ) = 5 * q + 5 := by omega
    have e4 : (((12 * q + 11 - 1) / 3 : ℕ) : ℤ) = 4 * q + 3 := by omega
    have e6 : ((7 * (12 * q + 11) / 12 + 1 : ℕ) : ℤ) = 7 * q + 7 := by omega
    have e7 : (((13 * (12 * q + 11) + 11) / 12 : ℕ) : ℤ) = 13 * q + 12 := by omega
    have e8 : (((17 * (12 * q + 11) + 11) / 12 : ℕ) : ℤ) = 17 * q + 16 := by omega
    have e9 : (((12 * q + 11) / 3 : ℕ) : ℤ) = 4 * q + 3 := by omega
    rw [e1, e2, e3, e4, e6, e7, e8, e9] at h2
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    rw [h2]; simp only [c01LinearCoeff, c01ConstCoeff]; ring

end OMA.Proof_oeis_a338122_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a338122_R1_H2_R1.H2 := by
  open OMA.S_oeis_a338122 OMA.Proof_oeis_a338122_R1_H2_R1_H2 in
  intro n hn
  change (Nat.card {p : (Fin 3 × Fin (n + 120)) × (Fin 3 × Fin (n + 120)) //
      p.1.1 < p.2.1 ∧ crosses (n + 120) p.1.1 p.2.1 p.1.2 p.2.2} : ℤ) -
    (Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
      p.1.1 < p.2.1 ∧ crosses n p.1.1 p.2.1 p.1.2 p.2.2} : ℤ) =
    180 * (n : ℤ) + 10440 +
      30 * (if (n % 12) % 12 = 0 then -12 else if (n % 12) % 3 = 0 then 6 else 12)
  rw [pairCrossings_eq_three_mul (n + 120), pairCrossings_eq_three_mul n]
  push_cast
  let q := n / 12
  let r := n % 12
  have hr : r < 12 := Nat.mod_lt n (by decide)
  have hn_eq : n = 12 * q + r := by omega
  have hn120_eq : n + 120 = 12 * (q + 10) + r := by omega
  have hc1 := card_cross01_closed_form q r hr (by omega)
  have hc2 := card_cross01_closed_form (q + 10) r hr (by omega)
  rw [← hn_eq] at hc1
  rw [← hn120_eq] at hc2
  rw [hc1, hc2]
  have hcast : (n : ℤ) = 12 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
  rw [hcast]
  have hmod : n % 12 = r := rfl
  rw [hmod]
  push_cast
  interval_cases r <;>
    (simp only [c01LinearCoeff, c01ConstCoeff]; norm_num; ring)
