/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Paul Holden (@hulkholden), statement commit 985783aec2fad638417369053bec074ff574c194, based on Stephen Crowley and OEIS A172470, A172468, and A167389.
Proof adapted from @cdev9, lefttosolve2/open-math-agents PR #226794.
Source: https://github.com/cdev9/open-math-agents/blob/10d0c917d6112387afcf048038a8e00c958f93ec/proofs/oeis-a172470.lean
Source commit: 10d0c917d6112387afcf048038a8e00c958f93ec
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a172470
import Mathlib

namespace OMA.Aux172470

open Real

noncomputable def cc : ℝ := Real.log 2 / 2

lemma log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma cc_pos : 0 < cc := by unfold cc; linarith [log2_pos]

lemma cc_lt_one : cc < 1 := by
  unfold cc
  have := Real.log_two_lt_d9
  linarith

lemma sin_pos_of_mem (n : ℕ) (v : ℝ) (h1 : 2 * π * n < v) (h2 : v < 2 * π * n + π) :
    0 < sin v := by
  have h : sin v = sin (v - 2 * π * n) := by
    rw [show v = (v - 2 * π * n) + n * (2 * π) by ring, sin_add_nat_mul_two_pi]
    ring_nf
  rw [h]
  apply Real.sin_pos_of_pos_of_lt_pi <;> linarith

lemma calc_z (u v : ℝ) : ((u : ℂ) + (v : ℂ) * Complex.I) * Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
    ((exp u * (u * cos v - v * sin v) : ℝ) : ℂ) +
      ((exp u * (u * sin v + v * cos v) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  · simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring

lemma rhs_eq : (-(Real.log 2) / 2 : ℂ) = ((-(Real.log 2) / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

lemma ofReal_pair_eq (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I = (c : ℂ) + (d : ℂ) * Complex.I) ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma mem_set_iff (n : ℕ) (v : ℝ) (h1 : 2 * π * n < v) (h2 : v < 2 * π * n + π / 2) :
    (∃ u : ℝ, ((u : ℂ) + (v : ℂ) * Complex.I) * Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
        (-(Real.log 2) / 2 : ℂ)) ↔
      v * exp (-(v * cos v / sin v)) = cc * sin v := by
  have hs : 0 < sin v := sin_pos_of_mem n v h1 (by linarith [pi_pos])
  have hs' : sin v ≠ 0 := hs.ne'
  have hsc := sin_sq_add_cos_sq v
  simp only [calc_z, rhs_eq, ofReal_pair_eq]
  constructor
  · rintro ⟨u, hre, him⟩
    have hu' : u = -(v * cos v / sin v) := by
      rcases mul_eq_zero.mp him with h | h
      · exact absurd h (exp_pos u).ne'
      · field_simp
        linarith
    rw [← hu']
    have h3 : u * cos v - v * sin v = -(v / sin v) := by
      rw [hu']
      field_simp
      linear_combination (-v) * hsc
    rw [h3] at hre
    unfold cc
    field_simp at hre
    linarith
  · intro h
    refine ⟨-(v * cos v / sin v), ?_, ?_⟩
    · have h3 : -(v * cos v / sin v) * cos v - v * sin v = -(v / sin v) := by
        field_simp
        linear_combination (-v) * hsc
      rw [h3]
      unfold cc at h
      have : exp (-(v * cos v / sin v)) * -(v / sin v) = -(v * exp (-(v * cos v / sin v))) / sin v := by
        field_simp
      rw [this, h]
      field_simp
    · have : -(v * cos v / sin v) * sin v + v * cos v = 0 := by
        field_simp
        ring
      rw [this, mul_zero]


lemma key_ineq (v θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < π / 2) (hv : 1 < v)
    (h : cc * sin θ ≤ v * exp (-(v * (cos θ / sin θ)))) :
    cos θ / sin θ ≤ Real.log (v / cc) / (v - 1) := by
  have hs : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hc : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  set C := cos θ / sin θ with hC
  have hC0 : 0 ≤ C := div_nonneg hc.le hs.le
  -- s (1 + C) ≥ 1
  have hsc := sin_sq_add_cos_sq θ
  have h1 : 1 ≤ sin θ * (1 + C) := by
    rw [hC, mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
    have hs1 : sin θ ≤ 1 := sin_le_one θ
    have hc1 : cos θ ≤ 1 := cos_le_one θ
    nlinarith
  have h2 : -Real.log (sin θ) ≤ C := by
    have h3 : 0 < 1 + C := by linarith
    have h4 : Real.log (1 / sin θ) ≤ Real.log (1 + C) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hs]
      linarith
    have h5 : Real.log (1 + C) ≤ C := by
      have := Real.log_le_sub_one_of_pos h3
      linarith
    rw [one_div, Real.log_inv] at h4
    linarith
  -- take logs of h
  have h6 : Real.log (cc * sin θ) ≤ Real.log (v * exp (-(v * C))) :=
    Real.log_le_log (mul_pos cc_pos hs) h
  rw [Real.log_mul cc_pos.ne' hs.ne', Real.log_mul (by linarith) (exp_pos _).ne',
    Real.log_exp] at h6
  have h7 : Real.log (v / cc) = Real.log v - Real.log cc :=
    Real.log_div (by linarith) cc_pos.ne'
  rw [le_div_iff₀ (by linarith), h7]
  nlinarith

noncomputable def M (n : ℕ) : ℝ :=
  Real.log ((2 * π * n + π / 2) / cc) / (2 * π * n - 1)

lemma two_pi_n_gt (n : ℕ) (hn : 1 ≤ n) : 6 < 2 * π * n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := pi_gt_three
  nlinarith

lemma M_pos (n : ℕ) (hn : 1 ≤ n) : 0 < M n := by
  have h6 := two_pi_n_gt n hn
  unfold M
  apply div_pos
  · apply Real.log_pos
    rw [one_lt_div cc_pos]
    have := cc_lt_one
    linarith [pi_pos]
  · linarith

lemma bound_of_sol (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (h1 : 2 * π * n < v) (h2 : v ≤ 2 * π * n + π / 2)
    (h : cc * sin v ≤ v * exp (-(v * cos v / sin v))) :
    cos v / sin v ≤ M n := by
  have h6 := two_pi_n_gt n hn
  set θ := v - 2 * π * n with hθ
  have hsv : sin v = sin θ := by
    rw [show v = θ + n * (2 * π) by rw [hθ]; ring, sin_add_nat_mul_two_pi]
  have hcv : cos v = cos θ := by
    rw [show v = θ + n * (2 * π) by rw [hθ]; ring, cos_add_nat_mul_two_pi]
  rw [hsv, hcv] at h ⊢
  rcases eq_or_lt_of_le h2 with h2 | h2
  · have : θ = π / 2 := by rw [hθ]; linarith
    rw [this, cos_pi_div_two, zero_div]
    exact (M_pos n hn).le
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < π / 2 := by rw [hθ]; linarith
  have hk := key_ineq v θ hθ0 hθ1 (by linarith) (by rw [mul_div_assoc] at h; exact h)
  refine hk.trans ?_
  unfold M
  have hvc : 1 ≤ v / cc := by
    rw [le_div_iff₀ cc_pos]; have := cc_lt_one; linarith
  have hlog0 : 0 ≤ Real.log (v / cc) := Real.log_nonneg hvc
  calc Real.log (v / cc) / (v - 1) ≤ Real.log ((2 * π * n + π / 2) / cc) / (v - 1) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        apply Real.log_le_log (by linarith)
        exact div_le_div_of_nonneg_right h2.le cc_pos.le
    _ ≤ Real.log ((2 * π * n + π / 2) / cc) / (2 * π * n - 1) := by
        apply div_le_div_of_nonneg_left _ (by linarith) (by linarith)
        exact hlog0.trans (Real.log_le_log (by linarith) (div_le_div_of_nonneg_right h2.le cc_pos.le))


lemma sol_lower (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (h1 : 2 * π * n < v) (h2 : v < 2 * π * n + π / 2)
    (h : v * exp (-(v * cos v / sin v)) = cc * sin v) :
    2 * π * n + π / 2 - M n < v := by
  have hb := bound_of_sol n hn v h1 h2.le h.symm.le
  set θ := v - 2 * π * n with hθ
  have hsv : sin v = sin θ := by
    rw [show v = θ + n * (2 * π) by rw [hθ]; ring, sin_add_nat_mul_two_pi]
  have hcv : cos v = cos θ := by
    rw [show v = θ + n * (2 * π) by rw [hθ]; ring, cos_add_nat_mul_two_pi]
  rw [hsv, hcv] at hb
  set δ := π / 2 - θ with hδ
  have hδ0 : 0 < δ := by rw [hδ, hθ]; linarith
  have hδ1 : δ < π / 2 := by
    have : 0 < θ := by rw [hθ]; linarith
    rw [hδ]; linarith
  have htan : tan δ = cos θ / sin θ := by
    rw [hδ, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have := Real.lt_tan hδ0 hδ1
  rw [htan] at this
  have : δ < M n := lt_of_lt_of_le this hb
  rw [hδ, hθ] at this
  linarith

noncomputable def hfun (v : ℝ) : ℝ := v * exp (-(v * cos v / sin v)) - cc * sin v

lemma exists_sol (n : ℕ) (hn : 1 ≤ n) :
    ∃ v, 2 * π * n < v ∧ v < 2 * π * n + π / 2 ∧ v * exp (-(v * cos v / sin v)) = cc * sin v := by
  have hM := M_pos n hn
  have h6 := two_pi_n_gt n hn
  set θa := Real.arctan (1 / (2 * M n)) with hθa
  have hθa0 : 0 < θa := Real.arctan_pos.mpr (by positivity)
  have hθa1 : θa < π / 2 := Real.arctan_lt_pi_div_two _
  set a := 2 * π * n + θa with ha
  set b := 2 * π * n + π / 2 with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hsin_pos : ∀ v ∈ Set.Icc a b, 0 < sin v := by
    intro v hv
    exact sin_pos_of_mem n v (by rw [ha] at hv; linarith [hv.1]) (by rw [hb] at hv; linarith [hv.2, pi_pos])
  have hcont : ContinuousOn hfun (Set.Icc a b) := by
    unfold hfun
    apply ContinuousOn.sub
    · apply ContinuousOn.mul continuousOn_id
      apply Real.continuous_exp.comp_continuousOn
      apply ContinuousOn.neg
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro v hv
      exact (hsin_pos v hv).ne'
    · fun_prop
  have hfa : hfun a < 0 := by
    by_contra hcon
    push Not at hcon
    unfold hfun at hcon
    have hbd := bound_of_sol n hn a (by rw [ha]; linarith) (by rw [ha]; linarith) (by linarith)
    have hsa : sin a = sin θa := by
      rw [ha, show 2 * π * n + θa = θa + n * (2 * π) by ring, sin_add_nat_mul_two_pi]
    have hca : cos a = cos θa := by
      rw [ha, show 2 * π * n + θa = θa + n * (2 * π) by ring, cos_add_nat_mul_two_pi]
    rw [hsa, hca] at hbd
    have htan : tan θa = 1 / (2 * M n) := by rw [hθa, Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos] at htan
    have hcot : cos θa / sin θa = 2 * M n := by
      rw [← inv_div, htan]; field_simp
    rw [hcot] at hbd
    linarith
  have hfb : 0 < hfun b := by
    unfold hfun
    have hsb : sin b = 1 := by
      rw [hb, show 2 * π * n + π / 2 = π / 2 + n * (2 * π) by ring, sin_add_nat_mul_two_pi,
        sin_pi_div_two]
    have hcb : cos b = 0 := by
      rw [hb, show 2 * π * n + π / 2 = π / 2 + n * (2 * π) by ring, cos_add_nat_mul_two_pi,
        cos_pi_div_two]
    rw [hsb, hcb]
    simp
    have := cc_lt_one
    linarith
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hab hcont ⟨hfa.le, hfb.le⟩
  have hvb : v ≠ b := by
    rintro rfl
    linarith
  refine ⟨v, by rw [ha] at hv; linarith [hv.1], lt_of_le_of_ne hv.2 hvb, ?_⟩
  unfold hfun at hv0
  linarith

lemma bI_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 * π * n + π / 2 - M n ≤ OMA.S_oeis_a172470.branchImag n ∧
      OMA.S_oeis_a172470.branchImag n < 2 * π * n + π / 2 := by
  obtain ⟨v, hv1, hv2, hv3⟩ := exists_sol n hn
  have hmem : v ∈ {v : ℝ | 2 * Real.pi * (n : ℝ) < v ∧
      v < 2 * Real.pi * (n : ℝ) + Real.pi / 2 ∧
      ∃ u : ℝ, ((u : ℂ) + (v : ℂ) * Complex.I) * Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
        (-(Real.log 2) / 2 : ℂ)} := ⟨hv1, hv2, (mem_set_iff n v hv1 hv2).mpr hv3⟩
  have hbdd : BddBelow {v : ℝ | 2 * Real.pi * (n : ℝ) < v ∧
      v < 2 * Real.pi * (n : ℝ) + Real.pi / 2 ∧
      ∃ u : ℝ, ((u : ℂ) + (v : ℂ) * Complex.I) * Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
        (-(Real.log 2) / 2 : ℂ)} := ⟨2 * π * n, fun w hw => hw.1.le⟩
  unfold OMA.S_oeis_a172470.branchImag
  constructor
  · apply le_csInf ⟨v, hmem⟩
    intro w hw
    exact (sol_lower n hn w hw.1 hw.2.1 ((mem_set_iff n w hw.1 hw.2.1).mp hw.2.2)).le
  · exact lt_of_le_of_lt (csInf_le hbdd hmem) hv2


noncomputable def α : ℝ := (Real.log 2)⁻¹
noncomputable def L : ℝ := 7 * α / 4 - 5 / 2
noncomputable def x (n : ℕ) : ℝ := n * α + α / 4 + 1 / 2
noncomputable def η (n : ℕ) : ℝ :=
  x n - (OMA.S_oeis_a172470.branchImag n / (2 * π * Real.log 2) + 1 / 2)

lemma α_lo : (14426950403 / 10000000000 : ℝ) ≤ α := by
  unfold α
  rw [le_inv_comm₀ (by norm_num) log2_pos]
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

lemma α_hi : α ≤ 14426950415 / 10000000000 := by
  unfold α
  rw [inv_le_comm₀ log2_pos (by norm_num)]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

lemma L_lo : (247163 / 10000000 : ℝ) ≤ L := by
  have := α_lo
  unfold L
  linarith

lemma L_hi : L ≤ 2471633 / 100000000 := by
  have := α_hi
  unfold L
  linarith

lemma η_pos (n : ℕ) (hn : 1 ≤ n) : 0 < η n := by
  have h := (bI_bounds n hn).2
  have hl := log2_pos
  have hp := pi_pos
  have hd : 0 < 2 * π * Real.log 2 := by positivity
  have h1 : OMA.S_oeis_a172470.branchImag n / (2 * π * Real.log 2) <
      (2 * π * n + π / 2) / (2 * π * Real.log 2) := div_lt_div_of_pos_right h hd
  have e : (2 * π * n + π / 2) / (2 * π * Real.log 2) = n * (Real.log 2)⁻¹ + (Real.log 2)⁻¹ / 4 := by
    field_simp
    ring
  unfold η x α
  linarith

lemma η_le_M (n : ℕ) (hn : 1 ≤ n) : η n ≤ M n / (2 * π * Real.log 2) := by
  have h := (bI_bounds n hn).1
  have hl := log2_pos
  have hp := pi_pos
  have hd : 0 < 2 * π * Real.log 2 := by positivity
  have h1 : (2 * π * n + π / 2 - M n) / (2 * π * Real.log 2) ≤
      OMA.S_oeis_a172470.branchImag n / (2 * π * Real.log 2) := div_le_div_of_nonneg_right h hd.le
  have e : (2 * π * n + π / 2 - M n) / (2 * π * Real.log 2) =
      n * (Real.log 2)⁻¹ + (Real.log 2)⁻¹ / 4 - M n / (2 * π * Real.log 2) := by
    field_simp
    ring
  unfold η x α
  linarith

lemma log_le_aux (z : ℝ) (hz : 0 < z) (j : ℝ) : Real.log z ≤ z / exp j + j - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz (exp_pos j))
  rw [Real.log_div hz.ne' (exp_pos j).ne', Real.log_exp] at h
  linarith

lemma exp_nat_ge (j : ℕ) : (27182818283 / 10000000000 : ℝ) ^ j ≤ exp j := by
  have h : exp (j : ℝ) = exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
  rw [h]
  apply pow_le_pow_left₀ (by norm_num)
  have := Real.exp_one_gt_d9
  norm_num at this ⊢
  linarith

lemma η_tail (a : ℕ) (ha : 1 ≤ a) (j : ℕ) (c Kb Rb : ℝ)
    (hK : 2 / (6931471803 / 10000000000 * (27182818283 / 10000000000) ^ j) ≤ Kb)
    (hR : Rb ≤ c * 2 * (3141592 / 1000000) * (6931471803 / 10000000000))
    (hKR : Kb ≤ Rb)
    (hnum : Kb * (2 * (3141593 / 1000000) * a + 3141593 / 1000000 / 2) + j - 1 ≤
      Rb * (2 * (3141592 / 1000000) * a - 1))
    (n : ℕ) (hn : a ≤ n) : η n ≤ c := by
  have hn1 : 1 ≤ n := le_trans ha hn
  have hl1 := Real.log_two_gt_d9
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hl := log2_pos
  have hp := pi_pos
  have hη := η_le_M n hn1
  have h6 := two_pi_n_gt n hn1
  have hd : 0 < 2 * π * Real.log 2 := by positivity
  have hEpos : 0 < (27182818283 / 10000000000 : ℝ) ^ j := by positivity
  have hKpos : 0 < Kb := lt_of_lt_of_le (by positivity) hK
  have hRpos : 0 < Rb := lt_of_lt_of_le hKpos hKR
  have hc : 0 < c := by
    by_contra hc
    push Not at hc
    have : c * 2 * (3141592 / 1000000) * (6931471803 / 10000000000) ≤ 0 := by
      have : c * 2 ≤ 0 := by linarith
      have h2 : 0 ≤ (3141592 / 1000000 : ℝ) * (6931471803 / 10000000000) := by norm_num
      nlinarith
    linarith
  refine hη.trans ?_
  rw [div_le_iff₀ hd]
  unfold M
  rw [div_le_iff₀ (by linarith)]
  have hz : 0 < (2 * π * n + π / 2) / cc := div_pos (by positivity) cc_pos
  have h1 := log_le_aux _ hz j
  have hE := exp_nat_ge j
  have hK' : 2 / (Real.log 2 * exp j) ≤ Kb := by
    refine le_trans ?_ hK
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul (by norm_num at hl1 ⊢; linarith) hE hEpos.le hl.le
  have hz' : (2 * π * n + π / 2) / cc / exp j = (2 * π * n + π / 2) * (2 / (Real.log 2 * exp j)) := by
    unfold cc
    field_simp
  rw [hz'] at h1
  have hy : 0 < 2 * π * n + π / 2 := by positivity
  have h2 : (2 * π * n + π / 2) * (2 / (Real.log 2 * exp j)) ≤ (2 * π * n + π / 2) * Kb :=
    mul_le_mul_of_nonneg_left hK' hy.le
  have hR' : Rb ≤ c * (2 * π * Real.log 2) := by
    refine hR.trans ?_
    have h3 : (3141592 / 1000000 : ℝ) * (6931471803 / 10000000000) ≤ π * Real.log 2 := by
      apply mul_le_mul (by norm_num at hp1 ⊢; linarith) (by norm_num at hl1 ⊢; linarith)
        (by norm_num) hp.le
    nlinarith
  have hn' : (a : ℝ) ≤ n := by exact_mod_cast hn
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have p1 : 2 * (3141592 / 1000000) * a * (Rb - Kb) ≤ 2 * π * n * (Rb - Kb) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have : (3141592 / 1000000 : ℝ) * a ≤ π * n := by
      apply mul_le_mul (by norm_num at hp1 ⊢; linarith) hn' (by positivity) hp.le
    linarith
  have p2 : π / 2 * Kb ≤ 3141593 / 1000000 / 2 * Kb := by
    apply mul_le_mul_of_nonneg_right _ hKpos.le
    norm_num at hp2 ⊢
    linarith
  have p3 : 2 * (3141592 / 1000000) * a * Kb ≤ 2 * (3141593 / 1000000) * a * Kb := by
    apply mul_le_mul_of_nonneg_right _ hKpos.le
    nlinarith
  have p4 : Rb * (2 * π * n - 1) ≤ c * (2 * π * Real.log 2) * (2 * π * n - 1) :=
    mul_le_mul_of_nonneg_right hR' (by linarith)
  nlinarith

lemma η_le_fifth (n : ℕ) (hn : 1 ≤ n) : η n ≤ 2 / 10 :=
  η_tail 1 le_rfl 3 (2 / 10) (1437 / 10000) (871 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) n hn

lemma η_small (n : ℕ) (hn : 50 ≤ n) : η n ≤ 59 / 10000 :=
  η_tail 50 (by norm_num) 6 (59 / 10000) (716 / 100000) (256 / 10000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) n hn


lemma floor_iff (y l e : ℝ) (_hl : 0 < l) (_he : 0 < e) (hle : l + e < 1) :
    ⌊y + l⌋ - ⌊y - e⌋ = 1 ↔ ∃ m : ℤ, (m : ℝ) - l ≤ y ∧ y < m + e := by
  constructor
  · intro h
    refine ⟨⌊y + l⌋, ?_, ?_⟩
    · have := Int.floor_le (y + l)
      linarith
    · have h2 : ⌊y - e⌋ = ⌊y + l⌋ - 1 := by omega
      have := Int.lt_floor_add_one (y - e)
      rw [h2] at this
      push_cast at this
      linarith
  · rintro ⟨m, h1, h2⟩
    have e1 : ⌊y + l⌋ = m := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have e2 : ⌊y - e⌋ = m - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, e2]
    ring

lemma Q_iff (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a172470.qualifyingIndex n ↔ ∃ m : ℤ, (m : ℝ) - L ≤ x n ∧ x n < m + η n := by
  have hl0 := log2_pos.ne'
  have e1 : ((n : ℝ) + 2) / Real.log 2 = (x n + L) + ((2 : ℤ) : ℝ) := by
    unfold x L α
    push_cast
    field_simp
    ring
  have e2 : OMA.S_oeis_a172470.branchImag n / (2 * π * Real.log 2) + 1 / 2 = x n - η n := by
    unfold η
    ring
  have hL := L_lo
  have hL2 := L_hi
  have hp := η_pos n hn
  have hq := η_le_fifth n hn
  unfold OMA.S_oeis_a172470.qualifyingIndex
  rw [e1, e2, Int.floor_add_intCast]
  rw [← floor_iff (x n) L (η n) (by linarith) hp (by linarith)]
  constructor
  · rintro ⟨_, h⟩
    omega
  · intro h
    exact ⟨hn, by omega⟩

lemma x_add (n k : ℕ) : x (n + k) = x n + k * α := by
  unfold x
  push_cast
  ring

lemma no_gap (n k : ℕ) (hn : 50 ≤ n) (p : ℤ)
    (hr1 : (307164 / 10000000 : ℝ) ≤ k * α - p) (hr2 : k * α - p ≤ 9692836 / 10000000)
    (hQ : OMA.S_oeis_a172470.qualifyingIndex n) :
    ¬ OMA.S_oeis_a172470.qualifyingIndex (n + k) := by
  intro hQk
  have hn1 : 1 ≤ n := by omega
  have hnk1 : 1 ≤ n + k := by omega
  have hη1 := η_small n hn
  have hη2 := η_small (n + k) (by omega)
  obtain ⟨m, h1, h2⟩ := (Q_iff n hn1).mp hQ
  obtain ⟨m', h3, h4⟩ := (Q_iff (n + k) hnk1).mp hQk
  rw [x_add] at h3 h4
  have hL1 := L_lo
  have hL2 := L_hi
  have hp1 := η_pos n hn1
  have hp2 := η_pos (n + k) hnk1
  have c1 : (m' : ℝ) < m + p + 1 := by linarith
  have c2 : (m + p : ℝ) < m' := by linarith
  have c1' : m' < m + p + 1 := by exact_mod_cast c1
  have c2' : m + p < m' := by exact_mod_cast c2
  omega

lemma cert_k : ∀ k < 61, k ≠ 0 → k ≠ 9 → k ≠ 52 →
    (k * 14426950403 / 10000000000) * 10000000000 + 307164000 ≤ k * 14426950403 ∧
    k * 14426950415 ≤ (k * 14426950403 / 10000000000) * 10000000000 + 9692836000 := by
  decide

lemma no_gap' (n k : ℕ) (hn : 50 ≤ n) (hQ : OMA.S_oeis_a172470.qualifyingIndex n)
    (hk0 : 0 < k) (hk : k < 61) (hk9 : k ≠ 9) (hk52 : k ≠ 52) :
    ¬ OMA.S_oeis_a172470.qualifyingIndex (n + k) := by
  obtain ⟨c1, c2⟩ := cert_k k hk (by omega) hk9 hk52
  generalize hq : k * 14426950403 / 10000000000 = q at c1 c2
  have c1' : (q : ℝ) * 10000000000 + 307164000 ≤ k * 14426950403 := by exact_mod_cast c1
  have c2' : (k : ℝ) * 14426950415 ≤ q * 10000000000 + 9692836000 := by exact_mod_cast c2
  have ha1 := α_lo
  have ha2 := α_hi
  have hk' : (0 : ℝ) ≤ k := by positivity
  have m1 : (k : ℝ) * (14426950403 / 10000000000) ≤ k * α := mul_le_mul_of_nonneg_left ha1 hk'
  have m2 : (k : ℝ) * α ≤ k * (14426950415 / 10000000000) := mul_le_mul_of_nonneg_left ha2 hk'
  apply no_gap n k hn (q : ℤ) _ _ hQ
  · push_cast
    linarith
  · push_cast
    linarith


lemma gap_61 (n : ℕ) (hn : 50 ≤ n) (hQ : OMA.S_oeis_a172470.qualifyingIndex n)
    (h9 : ¬ OMA.S_oeis_a172470.qualifyingIndex (n + 9))
    (h52 : ¬ OMA.S_oeis_a172470.qualifyingIndex (n + 52)) :
    OMA.S_oeis_a172470.qualifyingIndex (n + 61) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, h1, h2⟩ := (Q_iff n hn1).mp hQ
  have hη1 := η_small n hn
  have hL1 := L_lo
  have hL2 := L_hi
  have ha1 := α_lo
  have ha2 := α_hi
  have hp9 := η_pos (n + 9) (by omega)
  have hp52 := η_pos (n + 52) (by omega)
  have hp61 := η_pos (n + 61) (by omega)
  have s1 : x n < m - L + (13 - 9 * α) := by
    by_contra h
    push Not at h
    apply h9
    rw [Q_iff (n + 9) (by omega), x_add]
    refine ⟨m + 13, ?_, ?_⟩ <;> push_cast <;> linarith
  have s2 : (m : ℝ) + η (n + 52) ≤ x n + 52 * α - 75 := by
    by_contra h
    push Not at h
    apply h52
    rw [Q_iff (n + 52) (by omega), x_add]
    refine ⟨m + 75, ?_, ?_⟩ <;> push_cast <;> linarith
  rw [Q_iff (n + 61) (by omega), x_add]
  refine ⟨m + 88, ?_, ?_⟩ <;> push_cast <;> linarith

lemma not_small (n : ℕ) (hn : 1 ≤ n) (m0 : ℤ) (c : ℝ) (hη : η n ≤ c) (h1 : (m0 : ℝ) + c ≤ x n)
    (h2 : x n ≤ m0 + 9752836 / 10000000) : ¬ OMA.S_oeis_a172470.qualifyingIndex n := by
  intro hQ
  obtain ⟨m, h3, h4⟩ := (Q_iff n hn).mp hQ
  have hL1 := L_lo
  have hL2 := L_hi
  have c1 : (m : ℝ) < m0 + 1 := by linarith
  have c2 : (m0 : ℝ) < m := by linarith
  have c1' : m < m0 + 1 := by exact_mod_cast c1
  have c2' : m0 < m := by exact_mod_cast c2
  omega

def cS (n : ℕ) : ℕ :=
  if n < 3 then 2000 else if n < 5 then 1000 else if n < 8 then 600 else
    if n < 32 then 400 else if n < 41 then 200 else 100

lemma cert_small : ∀ n < 50, 1 ≤ n →
    ((4 * n + 1) * 14426950403 + 20000000000) / 40000000000 * 40000000000 + cS n * 4000000 ≤
      (4 * n + 1) * 14426950403 + 20000000000 ∧
    (4 * n + 1) * 14426950415 + 20000000000 ≤
      ((4 * n + 1) * 14426950403 + 20000000000) / 40000000000 * 40000000000 + 39011344000 := by
  decide

lemma η_le_cS (n : ℕ) (hn : 1 ≤ n) : η n ≤ (cS n : ℝ) / 10000 := by
  unfold cS
  split_ifs with h1 h2 h3 h4 h5
  · push_cast
    exact (η_le_fifth n hn).trans (by norm_num)
  · push_cast
    exact η_tail 3 (by norm_num) 4 (1 / 10) (529 / 10000) (4355 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) n (by omega) |>.trans (by norm_num)
  · push_cast
    exact η_tail 5 (by norm_num) 4 (6 / 100) (529 / 10000) (2613 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) n (by omega) |>.trans (by norm_num)
  · push_cast
    exact η_tail 8 (by norm_num) 5 (4 / 100) (1945 / 100000) (1742 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) n (by omega) |>.trans (by norm_num)
  · push_cast
    exact η_tail 32 (by norm_num) 6 (2 / 100) (716 / 100000) (871 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) n (by omega) |>.trans (by norm_num)
  · push_cast
    exact η_tail 41 (by norm_num) 6 (1 / 100) (716 / 100000) (4355 / 100000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) n (by omega) |>.trans (by norm_num)

lemma small_none (n : ℕ) (hn : 1 ≤ n) (hn50 : n < 50) : ¬ OMA.S_oeis_a172470.qualifyingIndex n := by
  obtain ⟨c1, c2⟩ := cert_small n hn50 hn
  generalize hq : ((4 * n + 1) * 14426950403 + 20000000000) / 40000000000 = q at c1 c2
  have c1' : (q : ℝ) * 40000000000 + (cS n : ℝ) * 4000000 ≤ (4 * n + 1) * 14426950403 + 20000000000 := by
    exact_mod_cast c1
  have c2' : ((4 * n + 1 : ℕ) : ℝ) * 14426950415 + 20000000000 ≤ q * 40000000000 + 39011344000 := by
    exact_mod_cast c2
  push_cast at c2'
  have ha1 := α_lo
  have ha2 := α_hi
  have hk' : (0 : ℝ) ≤ 4 * n + 1 := by positivity
  have m1 : ((4 : ℝ) * n + 1) * (14426950403 / 10000000000) ≤ (4 * n + 1) * α :=
    mul_le_mul_of_nonneg_left ha1 hk'
  have m2 : ((4 : ℝ) * n + 1) * α ≤ (4 * n + 1) * (14426950415 / 10000000000) :=
    mul_le_mul_of_nonneg_left ha2 hk'
  have hx : x n = ((4 * n + 1) * α + 2) / 4 := by
    unfold x
    ring
  apply not_small n hn (q : ℤ) ((cS n : ℝ) / 10000) (η_le_cS n hn)
  · rw [hx]
    push_cast
    linarith
  · rw [hx]
    push_cast
    linarith

lemma Q50 : OMA.S_oeis_a172470.qualifyingIndex 50 := by
  rw [Q_iff 50 (by norm_num)]
  have hL1 := L_lo
  have ha1 := α_lo
  have ha2 := α_hi
  have hp := η_pos 50 (by norm_num)
  refine ⟨73, ?_, ?_⟩ <;> unfold x <;> push_cast <;> linarith

lemma ge_50 (b : ℕ) (hb : OMA.S_oeis_a172470.qualifyingIndex b) : 50 ≤ b := by
  by_contra h
  push Not at h
  exact small_none b hb.1 h hb

lemma step (b : ℕ) (hb : OMA.S_oeis_a172470.qualifyingIndex b) :
    ∃ g, (g = 9 ∨ g = 52 ∨ g = 61) ∧ OMA.S_oeis_a172470.qualifyingIndex (b + g) ∧
      ∀ k, 0 < k → k < g → ¬ OMA.S_oeis_a172470.qualifyingIndex (b + k) := by
  have hb50 := ge_50 b hb
  by_cases h9 : OMA.S_oeis_a172470.qualifyingIndex (b + 9)
  · exact ⟨9, Or.inl rfl, h9, fun k hk1 hk2 =>
      no_gap' b k hb50 hb hk1 (by omega) (by omega) (by omega)⟩
  by_cases h52 : OMA.S_oeis_a172470.qualifyingIndex (b + 52)
  · refine ⟨52, Or.inr (Or.inl rfl), h52, fun k hk1 hk2 => ?_⟩
    by_cases hk9 : k = 9
    · subst hk9
      exact h9
    · exact no_gap' b k hb50 hb hk1 (by omega) hk9 (by omega)
  · refine ⟨61, Or.inr (Or.inr rfl), gap_61 b hb50 hb h9 h52, fun k hk1 hk2 => ?_⟩
    by_cases hk9 : k = 9
    · subst hk9
      exact h9
    by_cases hk52 : k = 52
    · subst hk52
      exact h52
    exact no_gap' b k hb50 hb hk1 hk2 hk9 hk52

lemma exists_gt (a : ℕ) : ∃ b, OMA.S_oeis_a172470.qualifyingIndex b ∧ a < b := by
  induction a with
  | zero => exact ⟨50, Q50, by norm_num⟩
  | succ a ih =>
    obtain ⟨b, hb, hab⟩ := ih
    by_cases h : a + 1 < b
    · exact ⟨b, hb, h⟩
    · obtain ⟨g, hg, hbg, -⟩ := step b hb
      exact ⟨b + g, hbg, by omega⟩

lemma inf : (Set.ofPred OMA.S_oeis_a172470.qualifyingIndex).Infinite :=
  Set.infinite_of_forall_exists_gt (fun a => by
    obtain ⟨b, hb, h⟩ := exists_gt a
    exact ⟨b, hb, h⟩)

end OMA.Aux172470

theorem OMA.solution : type_of% @OMA.S_oeis_a172470.main := by
  intro n hn
  unfold OMA.S_oeis_a172470.a172468
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hinf := OMA.Aux172470.inf
  have hb := Nat.nth_mem_of_infinite hinf k
  have hc := Nat.nth_mem_of_infinite hinf (k + 1)
  have hlt := Nat.nth_strictMono hinf (Nat.lt_add_one k)
  obtain ⟨g, hg, hbg, hnone⟩ := OMA.Aux172470.step _ hb
  have h1 : Nat.nth OMA.S_oeis_a172470.qualifyingIndex (k + 1) =
      Nat.nth OMA.S_oeis_a172470.qualifyingIndex k + g := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hnone (Nat.nth OMA.S_oeis_a172470.qualifyingIndex (k + 1) -
        Nat.nth OMA.S_oeis_a172470.qualifyingIndex k) (by omega) (by omega)
      rw [Nat.add_sub_cancel' hlt.le] at this
      exact this hc
    · have := Nat.le_nth_of_lt_nth_succ h hbg
      omega
  rw [h1]
  omega
