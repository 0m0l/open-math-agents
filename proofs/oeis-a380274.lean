/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0

This file is licensed under the Apache License, Version 2.0.
A copy is available at https://www.apache.org/licenses/LICENSE-2.0.

Original Lean proof by @Pez721 in lefttosolve2/open-math-agents PR #111482,
commit 2c4a7ee850f06eb2a034baba617d8d6f5b3b12dc.
Formal statement by @max-otc in statements/oeis-a380274.lean.
Mathematical result by Xinjun Wang, https://doi.org/10.5281/zenodo.20548010.
Local changes add attribution and rename the helper namespace.
-/

import OMAStatements.S_oeis_a380274

-- Problem: A380274: Sum of cubes of coefficients of q in the q-factorials.
-- Upstream: formal-conjectures statements/oeis-a380274.lean:0 (declaration OMA.S_oeis_a380274.main)
-- Credit: @Pez721 (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a380274_H1

open Filter Asymptotics Topology MeasureTheory Real
open scoped BigOperators Classical

/-! ### Part 1: Normalized Dirichlet kernel, q-factorial Fourier polynomial, and 2D Parseval -/

noncomputable def ratio (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 1
  else (∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t)) / (k : ℝ)

noncomputable def Fn (n : ℕ) (θ : ℝ) : ℝ :=
  ∏ m ∈ Finset.range n, ratio (m + 1) (θ / 2)

lemma ratio_zero_arg (k : ℕ) : ratio k 0 = 1 := by
  unfold ratio
  split_ifs with hk
  · rfl
  · simp [hk]

lemma ratio_even (k : ℕ) (t : ℝ) : ratio k (-t) = ratio k t := by
  unfold ratio
  split_ifs with hk
  · rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_neg, Real.cos_neg]

lemma Fn_even (n : ℕ) (θ : ℝ) : Fn n (-θ) = Fn n θ := by
  unfold Fn
  apply Finset.prod_congr rfl
  intro m _
  rw [neg_div, ratio_even]

lemma abs_ratio_le_one (k : ℕ) (t : ℝ) : |ratio k t| ≤ 1 := by
  unfold ratio
  split_ifs with hk
  · simp
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [abs_div, abs_of_pos hkpos, div_le_one hkpos]
    calc
      |∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t)|
        ≤ ∑ j ∈ Finset.range k, |Real.cos ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact Real.abs_cos_le_one _
      _ = (k : ℝ) := by simp

lemma abs_Fn_le_one (n : ℕ) (θ : ℝ) : |Fn n θ| ≤ 1 := by
  unfold Fn
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun m _ => abs_nonneg _) (fun m _ => abs_ratio_le_one _ _)

lemma ratio_continuous (k : ℕ) : Continuous (ratio k) := by
  unfold ratio
  split_ifs
  · exact continuous_const
  · fun_prop

lemma Fn_continuous (n : ℕ) : Continuous (Fn n) := by
  unfold Fn
  exact continuous_finsetProd _ (fun m _ => (ratio_continuous (m + 1)).comp (continuous_id.div_const 2))

lemma ratio_eq_sin_div (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : Real.sin t ≠ 0) :
    ratio k t = Real.sin ((k : ℝ) * t) / ((k : ℝ) * Real.sin t) := by
  unfold ratio
  rw [if_neg (Nat.ne_of_gt hk)]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have htele : 2 * Real.sin t * ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) =
      2 * Real.sin ((k : ℝ) * t) := by
    rw [Finset.mul_sum]
    have hstep : ∀ j : ℕ,
        2 * Real.sin t * Real.cos ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) =
        Real.sin ((2 * ((j + 1 : ℕ) : ℝ) - (k : ℝ)) * t) -
          Real.sin ((2 * (j : ℝ) - (k : ℝ)) * t) := by
      intro j
      have h1 : (2 * ((j + 1 : ℕ) : ℝ) - (k : ℝ)) * t =
          (2 * (j : ℝ) - ((k : ℝ) - 1)) * t + t := by push_cast; ring
      have h2 : (2 * (j : ℝ) - (k : ℝ)) * t =
          (2 * (j : ℝ) - ((k : ℝ) - 1)) * t - t := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun j => Real.sin ((2 * (j : ℝ) - (k : ℝ)) * t)) k]
    have ha : (2 * (k : ℝ) - (k : ℝ)) * t = (k : ℝ) * t := by ring
    have hb : (2 * ((0 : ℕ) : ℝ) - (k : ℝ)) * t = -((k : ℝ) * t) := by push_cast; ring
    rw [ha, hb, Real.sin_neg]
    ring
  rw [div_eq_div_iff hk0 (mul_ne_zero hk0 ht)]
  nlinarith

lemma sum_sin_symm_zero (k : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range k, Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) = 0 := by
  have h1 : ∑ j ∈ Finset.range k, Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) =
      ∑ j ∈ Finset.range k, Real.sin ((2 * ((k - 1 - j : ℕ) : ℝ) - ((k : ℝ) - 1)) * t) := by
    symm
    exact Finset.sum_range_reflect (fun j => Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t)) k
  have h2 : ∀ j ∈ Finset.range k,
      Real.sin ((2 * ((k - 1 - j : ℕ) : ℝ) - ((k : ℝ) - 1)) * t) =
        -Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hcast : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [hcast]
    have : (2 * ((k : ℝ) - 1 - (j : ℝ)) - ((k : ℝ) - 1)) * t =
        -((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) := by ring
    rw [this, Real.sin_neg]
  have h3 : ∑ j ∈ Finset.range k, Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) =
      -(∑ j ∈ Finset.range k, Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t)) := by
    calc
      ∑ j ∈ Finset.range k, Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t)
        = ∑ j ∈ Finset.range k, Real.sin ((2 * ((k - 1 - j : ℕ) : ℝ) - ((k : ℝ) - 1)) * t) := h1
      _ = ∑ j ∈ Finset.range k, -Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t) :=
          Finset.sum_congr rfl h2
      _ = -(∑ j ∈ Finset.range k, Real.sin ((2 * (j : ℝ) - ((k : ℝ) - 1)) * t)) := by
          rw [Finset.sum_neg_distrib]
  linarith

lemma sum_exp_eq_ratio (k : ℕ) (hk : 0 < k) (θ : ℝ) :
    ∑ j ∈ Finset.range k, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
      (k : ℂ) * Complex.exp (Complex.I * (((k : ℂ) - 1) / 2) * (θ : ℂ)) * (ratio k (θ / 2) : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hfac : ∀ j : ℕ,
      Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (((k : ℂ) - 1) / 2) * (θ : ℂ)) *
        Complex.exp ((((2 * (j : ℝ) - ((k : ℝ) - 1)) * (θ / 2)) : ℝ) * Complex.I) := by
    intro j
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfac, ← Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range k,
      Complex.exp ((((2 * (j : ℝ) - ((k : ℝ) - 1)) * (θ / 2)) : ℝ) * Complex.I) =
      (∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) - ((k : ℝ) - 1)) * (θ / 2)) : ℝ) := by
    simp_rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, sum_sin_symm_zero k (θ / 2)]
    simp
  rw [hsum]
  unfold ratio
  rw [if_neg (Nat.ne_of_gt hk)]
  push_cast
  field_simp [hk0]

lemma qlist_length_pos (n : ℕ) : 0 < (OMA.S_oeis_a380274.qlist n).length := by
  induction n with
  | zero => simp [OMA.S_oeis_a380274.qlist]
  | succ m ih =>
    change 0 < (OMA.S_oeis_a380274.step (OMA.S_oeis_a380274.qlist m) (m + 1)).length
    unfold OMA.S_oeis_a380274.step
    simp only [List.length_map, List.length_range]
    omega

noncomputable def listPoly (l : List ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range l.length, (l.getD k 0 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

lemma listPoly_step (l : List ℕ) (hl : 0 < l.length) (i : ℕ) (hi : 0 < i) (θ : ℝ) :
    listPoly (OMA.S_oeis_a380274.step l i) θ =
      listPoly l θ * ∑ j ∈ Finset.range i, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
  unfold listPoly OMA.S_oeis_a380274.step
  simp only [List.length_map, List.length_range]
  have hget : ∀ k ∈ Finset.range (l.length + i - 1),
      (((List.range (l.length + i - 1)).map fun k =>
          ∑ j ∈ Finset.range i, if j ≤ k then l.getD (k - j) 0 else 0).getD k 0 : ℂ) =
      ∑ j ∈ Finset.range i, if j ≤ k then (l.getD (k - j) 0 : ℂ) else 0 := by
    intro k hk
    have hklt : k < l.length + i - 1 := Finset.mem_range.mp hk
    rw [List.getD_eq_getElem _ _ (by simp [hklt])]
    simp
  calc
    ∑ k ∈ Finset.range (l.length + i - 1),
        (((List.range (l.length + i - 1)).map fun k =>
            ∑ j ∈ Finset.range i, if j ≤ k then l.getD (k - j) 0 else 0).getD k 0 : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
      = ∑ k ∈ Finset.range (l.length + i - 1),
          (∑ j ∈ Finset.range i, if j ≤ k then (l.getD (k - j) 0 : ℂ) else 0) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hget k hk]
    _ = ∑ k ∈ Finset.range (l.length + i - 1),
          ∑ j ∈ Finset.range i,
            if j ≤ k then (l.getD (k - j) 0 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
    _ = ∑ j ∈ Finset.range i,
          ∑ k ∈ Finset.range (l.length + i - 1),
            if j ≤ k then (l.getD (k - j) 0 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) else 0 :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range i,
          ∑ m ∈ Finset.range l.length,
            (l.getD m 0 : ℂ) * Complex.exp (Complex.I * ((m + j : ℕ) : ℂ) * (θ : ℂ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt : j < i := Finset.mem_range.mp hj
        have hsub : (Finset.range l.length).image (fun m => m + j) ⊆ Finset.range (l.length + i - 1) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          have hmlt : m < l.length := Finset.mem_range.mp hm
          exact Finset.mem_range.mpr (by omega)
        have hzero : ∀ k ∈ Finset.range (l.length + i - 1),
            k ∉ (Finset.range l.length).image (fun m => m + j) →
            (if j ≤ k then (l.getD (k - j) 0 : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) else 0) = 0 := by
          intro k _ hnot
          split_ifs with hjk
          · have hge : l.length ≤ k - j := by
              by_contra hlt
              push Not at hlt
              apply hnot
              exact Finset.mem_image.mpr ⟨k - j, Finset.mem_range.mpr hlt, by omega⟩
            rw [List.getD_eq_default _ _ hge]
            simp
          · rfl
        rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ hab => by omega)]
        apply Finset.sum_congr rfl
        intro m _
        simp
    _ = (∑ m ∈ Finset.range l.length, (l.getD m 0 : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) *
          ∑ j ∈ Finset.range i, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc (l.getD m 0 : ℂ), ← Complex.exp_add]
        congr 2
        push_cast
        ring

lemma listPoly_qlist (n : ℕ) (θ : ℝ) :
    listPoly (OMA.S_oeis_a380274.qlist n) θ =
      (n.factorial : ℂ) *
        Complex.exp (Complex.I * (((n : ℂ) * ((n : ℂ) - 1)) / 4) * (θ : ℂ)) *
        (Fn n θ : ℂ) := by
  induction n with
  | zero =>
    simp [OMA.S_oeis_a380274.qlist, listPoly, Fn]
  | succ m ih =>
    change listPoly (OMA.S_oeis_a380274.step (OMA.S_oeis_a380274.qlist m) (m + 1)) θ = _
    rw [listPoly_step (OMA.S_oeis_a380274.qlist m) (qlist_length_pos m) (m + 1) (Nat.succ_pos m) θ]
    rw [ih, sum_exp_eq_ratio (m + 1) (Nat.succ_pos m) θ]
    unfold Fn
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have hexp :
        Complex.exp (Complex.I * ((m : ℂ) * ((m : ℂ) - 1) / 4) * (θ : ℂ)) *
        Complex.exp (Complex.I * ((((m : ℂ) + 1) - 1) / 2) * (θ : ℂ)) =
        Complex.exp (Complex.I * (((m : ℂ) + 1) * ((m : ℂ) + 1 - 1) / 4) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      (m.factorial : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * ((m : ℂ) - 1) / 4) * (θ : ℂ)) *
          (∏ x ∈ Finset.range m, (ratio (x + 1) (θ / 2) : ℂ)) *
          (((m : ℂ) + 1) * Complex.exp (Complex.I * (((m : ℂ) + 1 - 1) / 2) * (θ : ℂ)) *
            (ratio (m + 1) (θ / 2) : ℂ))
        = (((m : ℂ) + 1) * (m.factorial : ℂ)) *
          (Complex.exp (Complex.I * ((m : ℂ) * ((m : ℂ) - 1) / 4) * (θ : ℂ)) *
            Complex.exp (Complex.I * (((m : ℂ) + 1 - 1) / 2) * (θ : ℂ))) *
          ((∏ x ∈ Finset.range m, (ratio (x + 1) (θ / 2) : ℂ)) * (ratio (m + 1) (θ / 2) : ℂ)) := by
          ring
      _ = (((m : ℂ) + 1) * (m.factorial : ℂ)) *
          Complex.exp (Complex.I * (((m : ℂ) + 1) * ((m : ℂ) + 1 - 1) / 4) * (θ : ℂ)) *
          ((∏ x ∈ Finset.range m, (ratio (x + 1) (θ / 2) : ℂ)) * (ratio (m + 1) (θ / 2) : ℂ)) := by
          rw [hexp]

lemma list_sum_map_cube_eq_sum_range (l : List ℕ) :
    (l.map fun c => c ^ 3).sum = ∑ k ∈ Finset.range l.length, (l.getD k 0) ^ 3 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    simp [ih, add_comm]

lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hm0 : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun θ : ℝ => Complex.I * (m : ℂ) * (θ : ℂ)) (Complex.I * (m : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      simpa [mul_div_cancel_right₀ _ hm0] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))).intervalIntegrable _ _)]
    have heq : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self]

lemma a_div_factorial_cube_eq_integral (n : ℕ) :
    (OMA.S_oeis_a380274.a n : ℝ) / ((n.factorial : ℝ) ^ 3) =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          Fn n θ * Fn n φ * Fn n (θ + φ) := by
  let l := OMA.S_oeis_a380274.qlist n
  have hprod : ∀ θ φ : ℝ,
      listPoly l θ * listPoly l φ * listPoly l (-(θ + φ)) =
        (((n.factorial : ℝ) ^ 3 * (Fn n θ * Fn n φ * Fn n (θ + φ)) : ℝ) : ℂ) := by
    intro θ φ
    rw [listPoly_qlist n θ, listPoly_qlist n φ, listPoly_qlist n (-(θ + φ)), Fn_even n (θ + φ)]
    have hexp :
        Complex.exp (Complex.I * (((n : ℂ) * ((n : ℂ) - 1)) / 4) * (θ : ℂ)) *
        Complex.exp (Complex.I * (((n : ℂ) * ((n : ℂ) - 1)) / 4) * (φ : ℂ)) *
        Complex.exp (Complex.I * (((n : ℂ) * ((n : ℂ) - 1)) / 4) * ((-(θ + φ) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have : Complex.I * (((n : ℂ) * ((n : ℂ) - 1)) / 4) * (θ : ℂ) +
          Complex.I * (((n : ℂ) * ((n : ℂ) - 1)) / 4) * (φ : ℂ) +
          Complex.I * (((n : ℂ) * ((n : ℂ) - 1)) / 4) * ((-(θ + φ) : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    push_cast
    calc
      (n.factorial : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * ((n : ℂ) - 1) / 4) * (θ : ℂ)) * (Fn n θ : ℂ) *
          ((n.factorial : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * ((n : ℂ) - 1) / 4) * (φ : ℂ)) * (Fn n φ : ℂ)) *
          ((n.factorial : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * ((n : ℂ) - 1) / 4) * (-(θ + φ) : ℂ)) * (Fn n (θ + φ) : ℂ))
        = (n.factorial : ℂ) ^ 3 * (Fn n θ : ℂ) * (Fn n φ : ℂ) * (Fn n (θ + φ) : ℂ) *
          (Complex.exp (Complex.I * ((n : ℂ) * ((n : ℂ) - 1) / 4) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((n : ℂ) * ((n : ℂ) - 1) / 4) * (φ : ℂ)) *
            Complex.exp (Complex.I * ((n : ℂ) * ((n : ℂ) - 1) / 4) * ((-(θ + φ) : ℝ) : ℂ))) := by
          push_cast; ring
      _ = (n.factorial : ℂ) ^ 3 * ((Fn n θ : ℂ) * (Fn n φ : ℂ) * (Fn n (θ + φ) : ℂ)) := by
          rw [hexp]; ring
  have hint_expand :
      ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          listPoly l θ * listPoly l φ * listPoly l (-(θ + φ)) =
        (4 * Real.pi ^ 2 : ℂ) * (OMA.S_oeis_a380274.a n : ℂ) := by
    have hinner : ∀ θ : ℝ,
        ∫ φ in (-Real.pi)..Real.pi, listPoly l θ * listPoly l φ * listPoly l (-(θ + φ)) =
          ∑ k1 ∈ Finset.range l.length, ∑ k2 ∈ Finset.range l.length, ∑ k3 ∈ Finset.range l.length,
            (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
              Complex.exp (Complex.I * (((k1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
              (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro θ
      have hterm : ∀ φ : ℝ,
          listPoly l θ * listPoly l φ * listPoly l (-(θ + φ)) =
            ∑ k1 ∈ Finset.range l.length, ∑ k2 ∈ Finset.range l.length, ∑ k3 ∈ Finset.range l.length,
              ((l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
                Complex.exp (Complex.I * (((k1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
                Complex.exp (Complex.I * (((k2 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
        intro φ
        unfold listPoly
        have h12 :
            (∑ k1 ∈ Finset.range l.length, (l.getD k1 0 : ℂ) * Complex.exp (Complex.I * (k1 : ℂ) * (θ : ℂ))) *
            (∑ k2 ∈ Finset.range l.length, (l.getD k2 0 : ℂ) * Complex.exp (Complex.I * (k2 : ℂ) * (φ : ℂ))) =
            ∑ k1 ∈ Finset.range l.length, ∑ k2 ∈ Finset.range l.length,
              ((l.getD k1 0 : ℂ) * Complex.exp (Complex.I * (k1 : ℂ) * (θ : ℂ))) *
              ((l.getD k2 0 : ℂ) * Complex.exp (Complex.I * (k2 : ℂ) * (φ : ℂ))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k1 _
          rw [Finset.mul_sum]
        rw [h12, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k1 _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k2 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k3 _
        have hex :
            Complex.exp (Complex.I * (k1 : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (k2 : ℂ) * (φ : ℂ)) *
            Complex.exp (Complex.I * (k3 : ℂ) * ((-(θ + φ) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (((k1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (((k2 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          (l.getD k1 0 : ℂ) * Complex.exp (Complex.I * (k1 : ℂ) * (θ : ℂ)) *
              ((l.getD k2 0 : ℂ) * Complex.exp (Complex.I * (k2 : ℂ) * (φ : ℂ))) *
              ((l.getD k3 0 : ℂ) * Complex.exp (Complex.I * (k3 : ℂ) * ((-(θ + φ) : ℝ) : ℂ)))
            = (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
              (Complex.exp (Complex.I * (k1 : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * (k2 : ℂ) * (φ : ℂ)) *
                Complex.exp (Complex.I * (k3 : ℂ) * ((-(θ + φ) : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hex]; ring
      simp_rw [hterm]
      rw [intervalIntegral.integral_finsetSum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl; intro k1 _
      rw [intervalIntegral.integral_finsetSum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl; intro k2 _
      rw [intervalIntegral.integral_finsetSum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl; intro k3 _
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    have houter :
        ∑ k1 ∈ Finset.range l.length,
          ∫ θ in (-Real.pi)..Real.pi,
            ∑ k2 ∈ Finset.range l.length, ∑ k3 ∈ Finset.range l.length,
              (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
                Complex.exp (Complex.I * (((k1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
                (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
        ∑ k1 ∈ Finset.range l.length, ∑ k2 ∈ Finset.range l.length, ∑ k3 ∈ Finset.range l.length,
          (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
            (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) *
            (if (k1 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
      apply Finset.sum_congr rfl; intro k1 _
      rw [intervalIntegral.integral_finsetSum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl; intro k2 _
      rw [intervalIntegral.integral_finsetSum (fun _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl; intro k3 _
      have hrw : ∀ θ : ℝ,
          (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
            Complex.exp (Complex.I * (((k1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          ((l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
            (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) *
            Complex.exp (Complex.I * (((k1 : ℤ) - (k3 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        intro θ; ring
      simp_rw [hrw]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    rw [houter]
    have hdiag :
        ∑ k1 ∈ Finset.range l.length, ∑ k2 ∈ Finset.range l.length, ∑ k3 ∈ Finset.range l.length,
          (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
            (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) *
            (if (k1 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
        ∑ k3 ∈ Finset.range l.length, (4 * Real.pi ^ 2 : ℂ) * ((l.getD k3 0 : ℂ) ^ 3) := by
      rw [Finset.sum_comm]
      calc
        ∑ k2 ∈ Finset.range l.length, ∑ k1 ∈ Finset.range l.length, ∑ k3 ∈ Finset.range l.length,
            (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
              (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) *
              (if (k1 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)
          = ∑ k2 ∈ Finset.range l.length, ∑ k3 ∈ Finset.range l.length, ∑ k1 ∈ Finset.range l.length,
              (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
                (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) *
                (if (k1 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
            apply Finset.sum_congr rfl; intro k2 _; exact Finset.sum_comm
        _ = ∑ k3 ∈ Finset.range l.length, ∑ k2 ∈ Finset.range l.length, ∑ k1 ∈ Finset.range l.length,
              (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
                (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) *
                (if (k1 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) :=
            Finset.sum_comm
        _ = ∑ k3 ∈ Finset.range l.length, (4 * Real.pi ^ 2 : ℂ) * ((l.getD k3 0 : ℂ) ^ 3) := by
            apply Finset.sum_congr rfl; intro k3 hk3
            have h1 : ∀ k2 ∈ Finset.range l.length,
                ∑ k1 ∈ Finset.range l.length,
                  (l.getD k1 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
                    (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) *
                    (if (k1 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
                (l.getD k3 0 : ℂ) * (l.getD k2 0 : ℂ) * (l.getD k3 0 : ℂ) *
                  (if (k2 : ℤ) - (k3 : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) * (2 * Real.pi : ℂ) := by
              intro k2 _
              rw [Finset.sum_eq_single k3]
              · simp
              · intro k1 _ hne
                have : (k1 : ℤ) - (k3 : ℤ) ≠ 0 := by omega
                simp [this]
              · intro h; exact absurd hk3 h
            rw [Finset.sum_congr rfl h1, Finset.sum_eq_single k3]
            · simp; ring
            · intro k2 _ hne
              have : (k2 : ℤ) - (k3 : ℤ) ≠ 0 := by omega
              simp [this]
            · intro h; exact absurd hk3 h
    rw [hdiag, ← Finset.mul_sum]
    congr 1
    unfold OMA.S_oeis_a380274.a
    symm
    change (((l.map fun c => c ^ 3).sum : ℕ) : ℂ) = _
    rw [list_sum_map_cube_eq_sum_range l]
    push_cast
    rfl
  have hreal :
      ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          listPoly l θ * listPoly l φ * listPoly l (-(θ + φ)) =
        (((n.factorial : ℝ) ^ 3 *
          ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
            Fn n θ * Fn n φ * Fn n (θ + φ) : ℝ) : ℂ) := by
    simp_rw [hprod]
    have hinner : ∀ θ : ℝ,
        ∫ φ in (-Real.pi)..Real.pi,
          (((n.factorial : ℝ) ^ 3 * (Fn n θ * Fn n φ * Fn n (θ + φ)) : ℝ) : ℂ) =
        (((n.factorial : ℝ) ^ 3 * ∫ φ in (-Real.pi)..Real.pi, Fn n θ * Fn n φ * Fn n (θ + φ) : ℝ) : ℂ) := by
      intro θ
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hcmplx :
      (((n.factorial : ℝ) ^ 3 *
        ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          Fn n θ * Fn n φ * Fn n (θ + φ) : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2 * (OMA.S_oeis_a380274.a n : ℝ) : ℝ) : ℂ) := by
    rw [← hreal, hint_expand]
    push_cast; rfl
  have hreq : (n.factorial : ℝ) ^ 3 *
      ∫ θ in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        Fn n θ * Fn n φ * Fn n (θ + φ) =
      4 * Real.pi ^ 2 * (OMA.S_oeis_a380274.a n : ℝ) :=
    Complex.ofReal_injective hcmplx
  have hfac0 : (n.factorial : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hpi0 : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [hfac0, hpi0]
  linarith

/-! ### Exact Faulhaber Power Sums S2, S4, S6, S8 -/

lemma sum_sq_sub_one (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 2 - 1) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 5) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_pow4_sub_one (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 4 - 1) =
      (n : ℝ) ^ 5 / 5 + (n : ℝ) ^ 4 / 2 + (n : ℝ) ^ 3 / 3 - 31 * (n : ℝ) / 30 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_pow6_sub_one (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 6 - 1) =
      (n : ℝ) ^ 7 / 7 + (n : ℝ) ^ 6 / 2 + (n : ℝ) ^ 5 / 2 - (n : ℝ) ^ 3 / 6 - 41 * (n : ℝ) / 42 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_pow8_sub_one (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 8 - 1) =
      (n : ℝ) ^ 9 / 9 + (n : ℝ) ^ 8 / 2 + 2 * (n : ℝ) ^ 7 / 3 -
        7 * (n : ℝ) ^ 5 / 15 + 2 * (n : ℝ) ^ 3 / 9 - 31 * (n : ℝ) / 30 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_pow10_le (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 10) ≤ (n : ℝ) ^ 11 := by
  calc
    ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 10)
      ≤ ∑ _m ∈ Finset.range n, ((n : ℝ) ^ 10) := by
        apply Finset.sum_le_sum
        intro m hm
        have hle : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
        exact pow_le_pow_left₀ (by positivity) hle 10
    _ = (n : ℝ) ^ 11 := by simp [pow_succ']

/-! ### Part 2: Elementary sin / log / Fn bounds and global tail decay -/

lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (h' : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        exact (hf y (le_of_lt hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        rw [(hf y (le_of_lt hy)).deriv]
        exact h' y (le_of_lt hy))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

lemma nonneg_of_hasDerivAt_nonneg_Icc {b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (h' : ∀ x ∈ Set.Ioo 0 b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ f x := by
  intro x hx
  have hb : 0 ≤ b := le_trans hx.1 hx.2
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        exact (hf y (Set.Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hf y (Set.Ioo_subset_Icc_self hy)).deriv]
        exact h' y hy)
  exact h0.trans (hmono ⟨le_rfl, hb⟩ hx hx.1)

lemma sin_sub_mul_cos_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    0 ≤ Real.sin u - u * Real.cos u := by
  have h := nonneg_of_hasDerivAt_nonneg_Icc (b := Real.pi)
    (f := fun x => Real.sin x - x * Real.cos x)
    (f' := fun x => x * Real.sin x)
    (fun x _ => ((Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x))).congr_deriv (by simp only [id]; ring))
    (by simp)
    (fun x hx => mul_nonneg (le_of_lt hx.1) (Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
  exact h u ⟨hu0, hupi⟩

lemma cot_bound_aux {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    0 ≤ (1 - u ^ 2 / 3) * Real.sin u - u * Real.cos u := by
  have h := nonneg_of_hasDerivAt_nonneg_Icc (b := Real.pi)
    (f := fun x => (1 - x ^ 2 / 3) * Real.sin x - x * Real.cos x)
    (f' := fun x => (x / 3) * (Real.sin x - x * Real.cos x))
    (fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 3) (-(2 * x / 3)) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 3)).congr_deriv (by ring)
      exact ((h1.fun_mul (Real.hasDerivAt_sin x)).fun_sub
        ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x))).congr_deriv (by simp only [id]; ring))
    (by simp)
    (fun x hx => mul_nonneg (by linarith [hx.1]) (sin_sub_mul_cos_nonneg (le_of_lt hx.1) (le_of_lt hx.2)))
  exact h u ⟨hu0, hupi⟩

lemma log_sin_div_add_sq_antitone :
    AntitoneOn (fun u : ℝ => Real.log (Real.sin u / u) + u ^ 2 / 6) (Set.Ioo 0 Real.pi) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 Real.pi)
  · intro u hu
    have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hdiv : Real.sin u / u ≠ 0 := div_ne_zero (ne_of_gt hs) (ne_of_gt hu.1)
    have h1 : ContinuousAt (fun x : ℝ => Real.sin x / x) u :=
      Real.continuous_sin.continuousAt.div continuousAt_id (ne_of_gt hu.1)
    exact ((h1.log hdiv).add ((continuousAt_id.pow 2).div_const 6)).continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hdiv : Real.sin u / u ≠ 0 := div_ne_zero (ne_of_gt hs) (ne_of_gt hu.1)
    have h1 : DifferentiableAt ℝ (fun x : ℝ => Real.sin x / x) u :=
      Real.differentiableAt_sin.div differentiableAt_id (ne_of_gt hu.1)
    exact ((h1.log hdiv).add ((differentiableAt_id.pow 2).div_const 6)).differentiableWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have hu0 : 0 < u := hu.1
    have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hdiv : Real.sin u / u ≠ 0 := div_ne_zero (ne_of_gt hs) (ne_of_gt hu0)
    have hq : HasDerivAt (fun x : ℝ => Real.sin x / x) ((Real.cos u * u - Real.sin u) / u ^ 2) u :=
      ((Real.hasDerivAt_sin u).fun_div (hasDerivAt_id u) (ne_of_gt hu0)).congr_deriv (by simp only [id]; ring)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (Real.sin x / x) + x ^ 2 / 6)
        (((Real.cos u * u - Real.sin u) / u ^ 2) / (Real.sin u / u) + u / 3) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 6) (u / 3) u :=
        ((hasDerivAt_pow 2 u).div_const 6).congr_deriv (by ring)
      exact (hq.log hdiv).fun_add hsq
    rw [hlog.deriv]
    have hsimp : ((Real.cos u * u - Real.sin u) / u ^ 2) / (Real.sin u / u) + u / 3 =
        -(((1 - u ^ 2 / 3) * Real.sin u - u * Real.cos u) / (u * Real.sin u)) := by
      field_simp [ne_of_gt hu0, ne_of_gt hs]
      ring
    rw [hsimp]
    exact neg_nonpos.mpr (div_nonneg (cot_bound_aux (le_of_lt hu.1) (le_of_lt hu.2)) (mul_nonneg (le_of_lt hu0) (le_of_lt hs)))

lemma ratio_pos_and_le_exp (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht0 : 0 < t) (hkt : (k : ℝ) * t < Real.pi) :
    0 < ratio k t ∧ ratio k t ≤ Real.exp (-(((k : ℝ) ^ 2 - 1) / 6) * t ^ 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htpi : t < Real.pi := by nlinarith
  have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hskt : 0 < Real.sin ((k : ℝ) * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hkt
  rw [ratio_eq_sin_div k (by omega) t (ne_of_gt hst)]
  have hpos : 0 < Real.sin ((k : ℝ) * t) / ((k : ℝ) * Real.sin t) := by positivity
  refine ⟨hpos, ?_⟩
  have hle : t ≤ (k : ℝ) * t := by nlinarith
  have hant := log_sin_div_add_sq_antitone ⟨ht0, htpi⟩ ⟨by positivity, hkt⟩ hle
  have hlogeq : Real.log (Real.sin ((k : ℝ) * t) / ((k : ℝ) * Real.sin t)) =
      Real.log (Real.sin ((k : ℝ) * t) / ((k : ℝ) * t)) - Real.log (Real.sin t / t) := by
    rw [← Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
    congr 1
    field_simp [ne_of_gt ht0, ne_of_gt hst, (show (k : ℝ) ≠ 0 by linarith)]
  have hlogle : Real.log (Real.sin ((k : ℝ) * t) / ((k : ℝ) * Real.sin t)) ≤
      -(((k : ℝ) ^ 2 - 1) / 6) * t ^ 2 := by
    rw [hlogeq]
    nlinarith
  calc
    Real.sin ((k : ℝ) * t) / ((k : ℝ) * Real.sin t)
      = Real.exp (Real.log (Real.sin ((k : ℝ) * t) / ((k : ℝ) * Real.sin t))) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (-(((k : ℝ) ^ 2 - 1) / 6) * t ^ 2) := Real.exp_le_exp.mpr hlogle

noncomputable def Vn (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 5) / 144

lemma Fn_pos_and_le_exp (n : ℕ) (θ : ℝ) (hθ : (n : ℝ) * |θ| < 2 * Real.pi) :
    0 < Fn n θ ∧ Fn n θ ≤ Real.exp (-Vn n * θ ^ 2) := by
  by_cases h0 : θ = 0
  · subst h0
    unfold Fn
    simp [ratio_zero_arg]
  · have htabs : 0 < |θ| / 2 := by positivity
    have hFn_abs : Fn n θ = Fn n |θ| := by
      rcases le_or_gt 0 θ with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, Fn_even]
    rw [hFn_abs]
    unfold Fn
    have hterm : ∀ m ∈ Finset.range n,
        0 < ratio (m + 1) (|θ| / 2) ∧
        ratio (m + 1) (|θ| / 2) ≤ Real.exp (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * (|θ| / 2) ^ 2) := by
      intro m hm
      have hmlt : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      have hkt : ((m + 1 : ℕ) : ℝ) * (|θ| / 2) < Real.pi := by nlinarith
      exact ratio_pos_and_le_exp (m + 1) (Nat.succ_pos m) (|θ| / 2) htabs hkt
    refine ⟨Finset.prod_pos (fun m hm => (hterm m hm).1), ?_⟩
    calc
      ∏ m ∈ Finset.range n, ratio (m + 1) (|θ| / 2)
        ≤ ∏ m ∈ Finset.range n, Real.exp (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * (|θ| / 2) ^ 2) :=
          Finset.prod_le_prod (fun m hm => le_of_lt (hterm m hm).1) (fun m hm => (hterm m hm).2)
      _ = Real.exp (∑ m ∈ Finset.range n, (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * (|θ| / 2) ^ 2)) := by
          rw [Real.exp_sum]
      _ = Real.exp (-Vn n * θ ^ 2) := by
          congr 1
          have hsum : ∑ m ∈ Finset.range n, (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * (|θ| / 2) ^ 2) =
              (-(θ ^ 2 / 24)) * ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            rw [div_pow, sq_abs]
            ring
          rw [hsum, sum_sq_sub_one n]
          unfold Vn
          ring

lemma abs_Fn_tail_large (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθpi : |θ| ≤ Real.pi)
    (hθlo : 4 * Real.pi / (n : ℝ) ≤ |θ|) :
    |Fn n θ| ≤ (1 / 2 : ℝ) ^ (n / 2) := by
  have hFn_abs : Fn n θ = Fn n |θ| := by
    rcases le_or_gt 0 θ with hge | hlt
    · rw [abs_of_nonneg hge]
    · rw [abs_of_neg hlt, Fn_even]
  rw [hFn_abs]
  let t := |θ| / 2
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have ht0 : 0 < t := by
    have : 0 < 4 * Real.pi / (n : ℝ) := by positivity
    dsimp only [t]; linarith
  have htpi : t ≤ Real.pi / 2 := by dsimp only [t]; linarith
  have hsin_ge : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin (le_of_lt ht0) htpi
  have hsin_pos : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hsin_ge
  let S := (Finset.range n).filter (fun m => n - n / 2 ≤ m)
  have hScard : S.card = n / 2 := by
    have hS : S = Finset.Ico (n - n / 2) n := by
      ext m; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hS, Nat.card_Ico]; omega
  unfold Fn
  rw [Finset.abs_prod]
  calc
    ∏ m ∈ Finset.range n, |ratio (m + 1) t|
      ≤ ∏ m ∈ S, |ratio (m + 1) t| := by
        rw [← Finset.prod_sdiff (Finset.filter_subset (fun m => n - n / 2 ≤ m) (Finset.range n))]
        calc
          (∏ m ∈ Finset.range n \ S, |ratio (m + 1) t|) * ∏ m ∈ S, |ratio (m + 1) t|
            ≤ 1 * ∏ m ∈ S, |ratio (m + 1) t| := by
              apply mul_le_mul_of_nonneg_right
              · exact Finset.prod_le_one (fun m _ => abs_nonneg _) (fun m _ => abs_ratio_le_one _ _)
              · exact Finset.prod_nonneg (fun m _ => abs_nonneg _)
          _ = ∏ m ∈ S, |ratio (m + 1) t| := one_mul _
    _ ≤ ∏ _m ∈ S, (1 / 2 : ℝ) := by
        apply Finset.prod_le_prod (fun m _ => abs_nonneg _)
        intro m hm
        have hmge : n - n / 2 ≤ m := (Finset.mem_filter.mp hm).2
        rw [ratio_eq_sin_div (m + 1) (Nat.succ_pos m) t (ne_of_gt hsin_pos)]
        rw [abs_div, abs_of_pos (mul_pos (by positivity) hsin_pos)]
        have hmreal : (n : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
          have : n ≤ 2 * (m + 1) := by omega
          have hcast : (n : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hdenom : 2 ≤ ((m + 1 : ℕ) : ℝ) * Real.sin t := by
          have h1 : 2 * Real.pi / (n : ℝ) ≤ t := by
            dsimp only [t]
            have h4 : 4 * Real.pi / (n : ℝ) = 2 * (2 * Real.pi / (n : ℝ)) := by ring
            linarith
          have h2 : 4 / (n : ℝ) ≤ 2 / Real.pi * t := by
            have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
            have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / Real.pi by positivity)
            calc
              4 / (n : ℝ) = (2 / Real.pi) * (2 * Real.pi / (n : ℝ)) := by field_simp [ne_of_gt hpi0]; ring
              _ ≤ (2 / Real.pi) * t := this
          have h3 : 4 / (n : ℝ) ≤ Real.sin t := h2.trans hsin_ge
          calc
            (2 : ℝ) = ((n : ℝ) / 2) * (4 / (n : ℝ)) := by field_simp [ne_of_gt hn0]; ring
            _ ≤ ((m + 1 : ℕ) : ℝ) * Real.sin t :=
              mul_le_mul hmreal h3 (by positivity) (by positivity)
        calc
          |Real.sin (((m + 1 : ℕ) : ℝ) * t)| / (((m + 1 : ℕ) : ℝ) * Real.sin t)
            ≤ 1 / (((m + 1 : ℕ) : ℝ) * Real.sin t) :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
          _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdenom
    _ = (1 / 2 : ℝ) ^ (n / 2) := by rw [Finset.prod_const, hScard]

lemma abs_Fn_tail_medium (n : ℕ) (hn : 100 ≤ n) (θ : ℝ) (_hθ0 : 0 < |θ|)
    (hθhi : |θ| ≤ 4 * Real.pi / (n : ℝ)) :
    |Fn n θ| ≤ Real.exp (-((n : ℝ) ^ 3 * θ ^ 2 / 3000)) := by
  have hFn_abs : Fn n θ = Fn n |θ| := by
    rcases le_or_gt 0 θ with hge | hlt
    · rw [abs_of_nonneg hge]
    · rw [abs_of_neg hlt, Fn_even]
  rw [hFn_abs]
  let M := (n - 1) / 2
  have hMle : M ≤ n := by omega
  have hMge : (n : ℝ) / 3 ≤ (M : ℝ) := by
    have : n ≤ 3 * M := by omega
    have hcast : (n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast this
    linarith
  have hMθ : (M : ℝ) * |θ| < 2 * Real.pi := by
    have h1 : 2 * M < n := by omega
    have h2 : 2 * (M : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    calc
      (M : ℝ) * |θ| ≤ (M : ℝ) * (4 * Real.pi / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hθhi (by positivity)
      _ = (2 * (M : ℝ)) * (2 * Real.pi) / (n : ℝ) := by ring
      _ < (n : ℝ) * (2 * Real.pi) / (n : ℝ) := by
        apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h2 (by positivity)) hn0
      _ = 2 * Real.pi := by field_simp [ne_of_gt hn0]
  have hFnM := Fn_pos_and_le_exp M θ hMθ
  have hsplit : |Fn n (|θ|)| ≤ |Fn M (|θ|)| := by
    unfold Fn
    rw [Finset.abs_prod, Finset.abs_prod]
    rw [← Finset.prod_sdiff (Finset.range_mono hMle)]
    calc
      (∏ m ∈ Finset.range n \ Finset.range M, |ratio (m + 1) (|θ| / 2)|) *
          ∏ m ∈ Finset.range M, |ratio (m + 1) (|θ| / 2)|
        ≤ 1 * ∏ m ∈ Finset.range M, |ratio (m + 1) (|θ| / 2)| := by
          apply mul_le_mul_of_nonneg_right
          · exact Finset.prod_le_one (fun m _ => abs_nonneg _) (fun m _ => abs_ratio_le_one _ _)
          · exact Finset.prod_nonneg (fun m _ => abs_nonneg _)
      _ = ∏ m ∈ Finset.range M, |ratio (m + 1) (|θ| / 2)| := one_mul _
  have hFnM_abs : |Fn M (|θ|)| = Fn M θ := by
    have : Fn M (|θ|) = Fn M θ := by
      rcases le_or_gt 0 θ with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, Fn_even]
    rw [this, abs_of_pos hFnM.1]
  have hVnM : (n : ℝ) ^ 3 / 3000 ≤ Vn M := by
    unfold Vn
    have hM30 : (30 : ℝ) ≤ (M : ℝ) := by
      have : 30 ≤ M := by omega
      exact_mod_cast this
    have h1 : (M : ℝ) - 1 ≥ (29 / 30 : ℝ) * (M : ℝ) := by linarith
    have h2 : 2 * (M : ℝ) + 5 ≥ 2 * (M : ℝ) := by linarith
    have h3 : (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) + 5) ≥ (29 / 15 : ℝ) * (M : ℝ) ^ 3 := by
      nlinarith [sq_nonneg (M : ℝ)]
    have h4 : (M : ℝ) ^ 3 ≥ ((n : ℝ) / 3) ^ 3 := pow_le_pow_left₀ (by positivity) hMge 3
    have h4' : (n : ℝ) ^ 3 / 27 ≤ (M : ℝ) ^ 3 := by
      linarith [h4, show ((n : ℝ) / 3) ^ 3 = (n : ℝ) ^ 3 / 27 by ring]
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity]
  calc
    |Fn n (|θ|)| ≤ |Fn M (|θ|)| := hsplit
    _ = Fn M θ := hFnM_abs
    _ ≤ Real.exp (-Vn M * θ ^ 2) := hFnM.2
    _ ≤ Real.exp (-((n : ℝ) ^ 3 * θ ^ 2 / 3000)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg θ]

/-! ### Sin Taylor bounds to degree 11 and log(sin u / u) Taylor bound to degree 8 -/

lemma sin_taylor_chain (u : ℝ) (hu : 0 ≤ u) :
    (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800 ≤ Real.sin u) ∧
    (Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) ∧
    (u - u ^ 3 / 6 ≤ Real.sin u) ∧ (Real.sin u ≤ u) := by
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => 1 - Real.cos x)
    (fun x _ => ((hasDerivAt_id x).fun_sub (Real.hasDerivAt_sin x)).congr_deriv (by ring))
    (by simp) (fun x _ => sub_nonneg.mpr (Real.cos_le_one x))
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => x - Real.sin x)
    (fun x _ => ((Real.hasDerivAt_cos x).fun_sub
      ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring))
    (by simp) h1
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2))
    (fun x _ => ((Real.hasDerivAt_sin x).fun_sub
      ((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring))
    (by simp) h2
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6))
    (fun x _ => ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
      ((hasDerivAt_pow 4 x).div_const 24)).fun_sub (Real.hasDerivAt_cos x)).congr_deriv (by ring))
    (by simp) h3
  have h5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
    (fun x _ => ((((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
      ((hasDerivAt_pow 5 x).div_const 120)).fun_sub (Real.hasDerivAt_sin x)).congr_deriv (by ring))
    (by simp) h4
  have h6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
    (fun x _ => ((Real.hasDerivAt_cos x).fun_sub
      ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
        ((hasDerivAt_pow 4 x).div_const 24)).fun_sub ((hasDerivAt_pow 6 x).div_const 720))).congr_deriv (by ring))
    (by simp) h5
  have h7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (fun x _ => ((Real.hasDerivAt_sin x).fun_sub
      ((((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
        ((hasDerivAt_pow 5 x).div_const 120)).fun_sub ((hasDerivAt_pow 7 x).div_const 5040))).congr_deriv (by ring))
    (by simp) h6
  have h8 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
    nonneg_of_hasDerivAt_nonneg
      (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (fun x _ => ((((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
        ((hasDerivAt_pow 4 x).div_const 24)).fun_sub ((hasDerivAt_pow 6 x).div_const 720)).fun_add
        ((hasDerivAt_pow 8 x).div_const 40320)).fun_sub (Real.hasDerivAt_cos x)).congr_deriv (by ring))
      (by simp) h7
  have h9 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x :=
    nonneg_of_hasDerivAt_nonneg
      (f' := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (fun x _ => ((((((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
        ((hasDerivAt_pow 5 x).div_const 120)).fun_sub ((hasDerivAt_pow 7 x).div_const 5040)).fun_add
        ((hasDerivAt_pow 9 x).div_const 362880)).fun_sub (Real.hasDerivAt_sin x)).congr_deriv (by ring))
      (by simp) h8
  have h10 : ∀ x ≥ 0,
      0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) :=
    nonneg_of_hasDerivAt_nonneg
      (f' := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x)
      (fun x _ => ((Real.hasDerivAt_cos x).fun_sub
        ((((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
          ((hasDerivAt_pow 4 x).div_const 24)).fun_sub ((hasDerivAt_pow 6 x).div_const 720)).fun_add
          ((hasDerivAt_pow 8 x).div_const 40320)).fun_sub ((hasDerivAt_pow 10 x).div_const 3628800))).congr_deriv (by ring))
      (by simp) h9
  have h11 : ∀ x ≥ 0,
      0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800) :=
    nonneg_of_hasDerivAt_nonneg
      (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
      (fun x _ => ((Real.hasDerivAt_sin x).fun_sub
        ((((((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
          ((hasDerivAt_pow 5 x).div_const 120)).fun_sub ((hasDerivAt_pow 7 x).div_const 5040)).fun_add
          ((hasDerivAt_pow 9 x).div_const 362880)).fun_sub ((hasDerivAt_pow 11 x).div_const 39916800))).congr_deriv (by ring))
      (by simp) h10
  exact ⟨sub_nonneg.mp (h11 u hu), sub_nonneg.mp (h9 u hu), sub_nonneg.mp (h3 u hu), sub_nonneg.mp (h1 u hu)⟩

lemma neg_log_one_sub_bounds (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    0 ≤ -Real.log (1 - y) - (y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) ∧
    -Real.log (1 - y) - (y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) ≤ (2 / 5) * y ^ 5 := by
  have hderiv1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ => -Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4))
        (x ^ 4 / (1 - x)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (1 / (1 - x)) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (hsub.log h1x).fun_neg.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun t : ℝ => t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4)
        (1 + x + x ^ 2 + x ^ 3) x :=
      ((((hasDerivAt_id x).fun_add ((hasDerivAt_pow 2 x).div_const 2)).fun_add
        ((hasDerivAt_pow 3 x).div_const 3)).fun_add ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by ring)
    exact (hlog.fun_sub hpoly).congr_deriv (by field_simp [h1x]; ring)
  have hlo := nonneg_of_hasDerivAt_nonneg_Icc (b := 1 / 2) hderiv1 (by simp)
    (fun x hx => div_nonneg (pow_nonneg (le_of_lt hx.1) 4) (by linarith [hx.2]))
  have hhi := nonneg_of_hasDerivAt_nonneg_Icc (b := 1 / 2)
    (f := fun t => (2 / 5) * t ^ 5 - (-Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4)))
    (f' := fun x => 2 * x ^ 4 - x ^ 4 / (1 - x))
    (fun x hx => by
      have h5 : HasDerivAt (fun t : ℝ => (2 / 5 : ℝ) * t ^ 5) (2 * x ^ 4) x :=
        ((hasDerivAt_pow 5 x).const_mul (2 / 5 : ℝ)).congr_deriv (by ring)
      exact h5.fun_sub (hderiv1 x hx))
    (by simp)
    (fun x hx => by
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hsimp : 2 * x ^ 4 - x ^ 4 / (1 - x) = x ^ 4 * (1 - 2 * x) / (1 - x) := by
        field_simp [ne_of_gt h1x]; ring
      rw [hsimp]
      exact div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx.1) 4) (by linarith [hx.2])) (le_of_lt h1x))
  exact ⟨hlo y ⟨hy0, hy1⟩, sub_nonneg.mp (hhi y ⟨hy0, hy1⟩)⟩

lemma poly_log_sin_rem_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let y0 := t / 6 - t ^ 2 / 120 + t ^ 3 / 5040 - t ^ 4 / 362880
    |(y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4) -
      (t / 6 + t ^ 2 / 180 + t ^ 3 / 2835 + t ^ 4 / 37800)| ≤ (1 / 2 : ℝ) * t ^ 5 := by
  intro y0
  have hid :
      (y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4) -
        (t / 6 + t ^ 2 / 180 + t ^ 3 / 2835 + t ^ 4 / 37800) =
      t ^ 5 * (-257 / 10886400 + 13873 / 4572288000 * t - 6023 / 27433728000 * t ^ 2 +
        72103 / 6584094720000 * t ^ 3 - 56291 / 138265989120000 * t ^ 4 +
        647 / 55306395648000 * t ^ 5 - 437 / 1659191869440000 * t ^ 6 +
        11633 / 2508698106593280000 * t ^ 7 - 629 / 10034792426373120000 * t ^ 8 +
        1 / 1605566788219699200 * t ^ 9 - 1 / 240835018232954880000 * t ^ 10 +
        1 / 69360485251091005440000 * t ^ 11) := by
    dsimp only [y0]; ring
  rw [hid, abs_mul, abs_of_nonneg (pow_nonneg ht0 5)]
  have hpow : ∀ k : ℕ, 0 ≤ t ^ k ∧ t ^ k ≤ 1 := fun k => ⟨pow_nonneg ht0 k, pow_le_one₀ ht0 ht1⟩
  have h1 := hpow 1; have h2 := hpow 2; have h3 := hpow 3; have h4 := hpow 4
  have h5 := hpow 5; have h6 := hpow 6; have h7 := hpow 7; have h8 := hpow 8
  have h9 := hpow 9; have h10 := hpow 10; have h11 := hpow 11
  have habs : |-257 / 10886400 + 13873 / 4572288000 * t - 6023 / 27433728000 * t ^ 2 +
      72103 / 6584094720000 * t ^ 3 - 56291 / 138265989120000 * t ^ 4 +
      647 / 55306395648000 * t ^ 5 - 437 / 1659191869440000 * t ^ 6 +
      11633 / 2508698106593280000 * t ^ 7 - 629 / 10034792426373120000 * t ^ 8 +
      1 / 1605566788219699200 * t ^ 9 - 1 / 240835018232954880000 * t ^ 10 +
      1 / 69360485251091005440000 * t ^ 11| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith [pow_nonneg ht0 5]

lemma log4_poly_lipschitz (y y0 d : ℝ) (hy0 : 0 ≤ y0) (hy : y0 ≤ y) (hyhalf : y ≤ 1 / 2)
    (hd : y - y0 ≤ d) :
    |(y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) - (y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4)| ≤
      2 * d := by
  have hfac : (y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) - (y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4) =
      (y - y0) * (1 + (y + y0) / 2 + (y ^ 2 + y * y0 + y0 ^ 2) / 3 +
        (y ^ 3 + y ^ 2 * y0 + y * y0 ^ 2 + y0 ^ 3) / 4) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr hy)]
  have hy0half : y0 ≤ 1 / 2 := le_trans hy hyhalf
  have hyn : 0 ≤ y := le_trans hy0 hy
  have hcoeff_pos : 0 ≤ 1 + (y + y0) / 2 + (y ^ 2 + y * y0 + y0 ^ 2) / 3 +
      (y ^ 3 + y ^ 2 * y0 + y * y0 ^ 2 + y0 ^ 3) / 4 := by positivity
  have h1 : y ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : y0 ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : y * y0 ≤ 1 / 4 := by nlinarith
  have h4 : y ^ 3 ≤ 1 / 8 := by nlinarith
  have h5 : y0 ^ 3 ≤ 1 / 8 := by nlinarith
  have h6 : y ^ 2 * y0 ≤ 1 / 8 := by nlinarith
  have h7 : y * y0 ^ 2 ≤ 1 / 8 := by nlinarith
  have hcoeff_le : 1 + (y + y0) / 2 + (y ^ 2 + y * y0 + y0 ^ 2) / 3 +
      (y ^ 3 + y ^ 2 * y0 + y * y0 ^ 2 + y0 ^ 3) / 4 ≤ 2 := by linarith
  rw [abs_of_nonneg hcoeff_pos]
  nlinarith [sub_nonneg.mpr hy]

lemma log_sin_div_taylor (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |Real.log (Real.sin u / u) -
      (-(u ^ 2 / 6) - u ^ 4 / 180 - u ^ 6 / 2835 - u ^ 8 / 37800)| ≤ u ^ 10 := by
  have hsin := sin_taylor_chain u (le_of_lt hu0)
  set t := u ^ 2 with ht_def
  have ht0 : 0 ≤ t := sq_nonneg u
  have ht1 : t ≤ 1 := by rw [ht_def]; nlinarith
  set y := 1 - Real.sin u / u with hy_def
  set y0 := t / 6 - t ^ 2 / 120 + t ^ 3 / 5040 - t ^ 4 / 362880 with hy0_def
  have hy_nonneg : 0 ≤ y := by
    rw [hy_def, sub_nonneg, div_le_one hu0]
    exact hsin.2.2.2
  have hy_le_t6 : y ≤ t / 6 := by
    rw [hy_def, ht_def]
    have : 1 - u ^ 2 / 6 ≤ Real.sin u / u := by
      rw [le_div_iff₀ hu0]
      nlinarith [hsin.2.2.1]
    linarith
  have hy_le_half : y ≤ 1 / 2 := by linarith
  have hy0_le_y : y0 ≤ y := by
    rw [hy_def, hy0_def, ht_def]
    have h1 : Real.sin u / u ≤ 1 - (u ^ 2 / 6 - (u ^ 2) ^ 2 / 120 + (u ^ 2) ^ 3 / 5040 - (u ^ 2) ^ 4 / 362880) := by
      rw [div_le_iff₀ hu0]
      have hring : (1 - (u ^ 2 / 6 - (u ^ 2) ^ 2 / 120 + (u ^ 2) ^ 3 / 5040 - (u ^ 2) ^ 4 / 362880)) * u =
          u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 := by ring
      rw [hring]
      exact hsin.2.1
    linarith
  have hy_sub_y0 : y - y0 ≤ t ^ 5 / 39916800 := by
    rw [hy_def, hy0_def, ht_def]
    have h1 : 1 - (u ^ 2 / 6 - (u ^ 2) ^ 2 / 120 + (u ^ 2) ^ 3 / 5040 - (u ^ 2) ^ 4 / 362880) -
        (u ^ 2) ^ 5 / 39916800 ≤ Real.sin u / u := by
      rw [le_div_iff₀ hu0]
      have hring : (1 - (u ^ 2 / 6 - (u ^ 2) ^ 2 / 120 + (u ^ 2) ^ 3 / 5040 - (u ^ 2) ^ 4 / 362880) -
          (u ^ 2) ^ 5 / 39916800) * u =
          u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800 := by ring
      rw [hring]
      exact hsin.1
    linarith
  have hy0_nonneg : 0 ≤ y0 := by
    rw [hy0_def]
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    have ht4 : t ^ 4 ≤ t ^ 3 := by nlinarith
    linarith [pow_nonneg ht0 2]
  have hlog := neg_log_one_sub_bounds y hy_nonneg hy_le_half
  have h1my : 1 - y = Real.sin u / u := by rw [hy_def]; ring
  rw [h1my] at hlog
  have hdiff_y :
      |(y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) - (y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4)| ≤
        2 * (t ^ 5 / 39916800) :=
    log4_poly_lipschitz y y0 (t ^ 5 / 39916800) hy0_nonneg hy0_le_y hy_le_half hy_sub_y0
  have hpoly : |(y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4) -
      (t / 6 + t ^ 2 / 180 + t ^ 3 / 2835 + t ^ 4 / 37800)| ≤ (1 / 2 : ℝ) * t ^ 5 :=
    poly_log_sin_rem_bound t ht0 ht1
  have hy5 : (2 / 5 : ℝ) * y ^ 5 ≤ (1 / 4 : ℝ) * t ^ 5 := by
    have h1 : y ^ 5 ≤ (t / 6) ^ 5 := pow_le_pow_left₀ hy_nonneg hy_le_t6 5
    have h2 : (t / 6) ^ 5 = t ^ 5 / 7776 := by ring
    linarith [pow_nonneg ht0 5]
  have hu10 : t ^ 5 = u ^ 10 := by rw [ht_def]; ring
  have hlog_abs : |-Real.log (Real.sin u / u) - (y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4)| ≤ (1 / 4 : ℝ) * t ^ 5 := by
    rw [abs_of_nonneg hlog.1]
    exact hlog.2.trans hy5
  have hneg : Real.log (Real.sin u / u) -
      (-(u ^ 2 / 6) - u ^ 4 / 180 - u ^ 6 / 2835 - u ^ 8 / 37800) =
      -((-Real.log (Real.sin u / u) - (y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4)) +
        ((y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) - (y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4)) +
        ((y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4) - (t / 6 + t ^ 2 / 180 + t ^ 3 / 2835 + t ^ 4 / 37800))) := by
    have ht2 : u ^ 4 = t ^ 2 := by rw [ht_def]; ring
    have ht3 : u ^ 6 = t ^ 3 := by rw [ht_def]; ring
    have ht4 : u ^ 8 = t ^ 4 := by rw [ht_def]; ring
    rw [← ht_def, ht2, ht3, ht4]; ring
  rw [hneg, abs_neg, ← hu10]
  calc
    |(-Real.log (Real.sin u / u) - (y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4)) +
        ((y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) - (y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4)) +
        ((y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4) - (t / 6 + t ^ 2 / 180 + t ^ 3 / 2835 + t ^ 4 / 37800))|
      ≤ |-Real.log (Real.sin u / u) - (y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4)| +
        |(y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) - (y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4)| +
        |(y0 + y0 ^ 2 / 2 + y0 ^ 3 / 3 + y0 ^ 4 / 4) - (t / 6 + t ^ 2 / 180 + t ^ 3 / 2835 + t ^ 4 / 37800)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 / 4 : ℝ) * t ^ 5 + 2 * (t ^ 5 / 39916800) + (1 / 2 : ℝ) * t ^ 5 :=
        add_le_add (add_le_add hlog_abs hdiff_y) hpoly
    _ ≤ t ^ 5 := by linarith [pow_nonneg ht0 5]

noncomputable def S4 (n : ℕ) : ℝ :=
  (n : ℝ) ^ 5 / 5 + (n : ℝ) ^ 4 / 2 + (n : ℝ) ^ 3 / 3 - 31 * (n : ℝ) / 30

noncomputable def S6 (n : ℕ) : ℝ :=
  (n : ℝ) ^ 7 / 7 + (n : ℝ) ^ 6 / 2 + (n : ℝ) ^ 5 / 2 - (n : ℝ) ^ 3 / 6 - 41 * (n : ℝ) / 42

noncomputable def S8 (n : ℕ) : ℝ :=
  (n : ℝ) ^ 9 / 9 + (n : ℝ) ^ 8 / 2 + 2 * (n : ℝ) ^ 7 / 3 -
    7 * (n : ℝ) ^ 5 / 15 + 2 * (n : ℝ) ^ 3 / 9 - 31 * (n : ℝ) / 30

lemma log_Fn_taylor (n : ℕ) (θ : ℝ) (hθ : (n : ℝ) * |θ| ≤ 2) :
    |Real.log (Fn n θ) -
      (-Vn n * θ ^ 2 - S4 n / 2880 * θ ^ 4 - S6 n / 181440 * θ ^ 6 - S8 n / 9676800 * θ ^ 8)| ≤
      2 * (n : ℝ) ^ 11 * θ ^ 10 := by
  by_cases h0 : θ = 0
  · subst h0
    unfold Fn
    simp [ratio_zero_arg]
  · have hFn_abs : Fn n θ = Fn n |θ| := by
      rcases le_or_gt 0 θ with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, Fn_even]
    rw [hFn_abs]
    let t := |θ| / 2
    have ht0 : 0 < t := by positivity
    have hlog_prod : Real.log (Fn n |θ|) = ∑ m ∈ Finset.range n, Real.log (ratio (m + 1) t) := by
      unfold Fn
      rw [Real.log_prod]
      intro m hm
      have hmlt : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      have hkt : ((m + 1 : ℕ) : ℝ) * t < Real.pi := by
        have h1 : ((m + 1 : ℕ) : ℝ) * t ≤ 1 := by dsimp only [t]; nlinarith [abs_nonneg θ]
        linarith [Real.pi_gt_three]
      exact ne_of_gt (ratio_pos_and_le_exp (m + 1) (Nat.succ_pos m) t ht0 hkt).1
    have hsum_poly :
        -Vn n * θ ^ 2 - S4 n / 2880 * θ ^ 4 - S6 n / 181440 * θ ^ 6 - S8 n / 9676800 * θ ^ 8 =
        ∑ m ∈ Finset.range n,
          (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * t ^ 2
            - ((((m + 1 : ℕ) : ℝ) ^ 4 - 1) / 180) * t ^ 4
            - ((((m + 1 : ℕ) : ℝ) ^ 6 - 1) / 2835) * t ^ 6
            - ((((m + 1 : ℕ) : ℝ) ^ 8 - 1) / 37800) * t ^ 8) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ m ∈ Finset.range n, (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * t ^ 2) =
          -(∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) / 6 * t ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
      have hs2 : ∑ m ∈ Finset.range n, ((((m + 1 : ℕ) : ℝ) ^ 4 - 1) / 180 * t ^ 4) =
          (∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 4 - 1)) / 180 * t ^ 4 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
      have hs3 : ∑ m ∈ Finset.range n, ((((m + 1 : ℕ) : ℝ) ^ 6 - 1) / 2835 * t ^ 6) =
          (∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 6 - 1)) / 2835 * t ^ 6 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
      have hs4 : ∑ m ∈ Finset.range n, ((((m + 1 : ℕ) : ℝ) ^ 8 - 1) / 37800 * t ^ 8) =
          (∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 8 - 1)) / 37800 * t ^ 8 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
      rw [hs1, hs2, hs3, hs4, sum_sq_sub_one n, sum_pow4_sub_one n, sum_pow6_sub_one n, sum_pow8_sub_one n]
      unfold Vn S4 S6 S8
      have ht2 : t ^ 2 = θ ^ 2 / 4 := by dsimp only [t]; rw [div_pow, sq_abs]; ring
      have ht4 : t ^ 4 = θ ^ 4 / 16 := by dsimp only [t]; rw [div_pow, show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring
      have ht6 : t ^ 6 = θ ^ 6 / 64 := by dsimp only [t]; rw [div_pow, show |θ| ^ 6 = (|θ| ^ 2) ^ 3 by ring, sq_abs]; ring
      have ht8 : t ^ 8 = θ ^ 8 / 256 := by dsimp only [t]; rw [div_pow, show |θ| ^ 8 = (|θ| ^ 2) ^ 4 by ring, sq_abs]; ring
      rw [ht2, ht4, ht6, ht8]
      ring
    rw [hlog_prod, hsum_poly, ← Finset.sum_sub_distrib]
    have hterm : ∀ m ∈ Finset.range n,
        |Real.log (ratio (m + 1) t) -
          (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * t ^ 2
            - ((((m + 1 : ℕ) : ℝ) ^ 4 - 1) / 180) * t ^ 4
            - ((((m + 1 : ℕ) : ℝ) ^ 6 - 1) / 2835) * t ^ 6
            - ((((m + 1 : ℕ) : ℝ) ^ 8 - 1) / 37800) * t ^ 8)| ≤
        2 * (((m + 1 : ℕ) : ℝ) ^ 10) * t ^ 10 := by
      intro m hm
      have hmlt : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hkt1 : ((m + 1 : ℕ) : ℝ) * t ≤ 1 := by dsimp only [t]; nlinarith
      have ht1 : t ≤ 1 := by nlinarith
      have hktpi : ((m + 1 : ℕ) : ℝ) * t < Real.pi := by linarith [Real.pi_gt_three]
      have htpi : t < Real.pi := by linarith [Real.pi_gt_three]
      have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
      have hskt : 0 < Real.sin (((m + 1 : ℕ) : ℝ) * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hktpi
      rw [ratio_eq_sin_div (m + 1) (Nat.succ_pos m) t (ne_of_gt hst)]
      have hlogeq : Real.log (Real.sin (((m + 1 : ℕ) : ℝ) * t) / (((m + 1 : ℕ) : ℝ) * Real.sin t)) =
          Real.log (Real.sin (((m + 1 : ℕ) : ℝ) * t) / (((m + 1 : ℕ) : ℝ) * t)) - Real.log (Real.sin t / t) := by
        rw [← Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
        congr 1; field_simp [ne_of_gt ht0, ne_of_gt hst, (show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
      rw [hlogeq]
      have hb1 := log_sin_div_taylor (((m + 1 : ℕ) : ℝ) * t) (by positivity) hkt1
      have hb2 := log_sin_div_taylor t ht0 ht1
      have hre :
          (Real.log (Real.sin (((m + 1 : ℕ) : ℝ) * t) / (((m + 1 : ℕ) : ℝ) * t)) - Real.log (Real.sin t / t)) -
            (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * t ^ 2
              - ((((m + 1 : ℕ) : ℝ) ^ 4 - 1) / 180) * t ^ 4
              - ((((m + 1 : ℕ) : ℝ) ^ 6 - 1) / 2835) * t ^ 6
              - ((((m + 1 : ℕ) : ℝ) ^ 8 - 1) / 37800) * t ^ 8) =
          (Real.log (Real.sin (((m + 1 : ℕ) : ℝ) * t) / (((m + 1 : ℕ) : ℝ) * t)) -
            (-((((m + 1 : ℕ) : ℝ) * t) ^ 2 / 6) - (((m + 1 : ℕ) : ℝ) * t) ^ 4 / 180 -
              (((m + 1 : ℕ) : ℝ) * t) ^ 6 / 2835 - (((m + 1 : ℕ) : ℝ) * t) ^ 8 / 37800)) -
          (Real.log (Real.sin t / t) -
            (-(t ^ 2 / 6) - t ^ 4 / 180 - t ^ 6 / 2835 - t ^ 8 / 37800)) := by ring
      rw [hre]
      have hm10 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 10 := one_le_pow₀ hm1
      calc
        |_ - _| ≤ (((m + 1 : ℕ) : ℝ) * t) ^ 10 + t ^ 10 := (abs_sub _ _).trans (add_le_add hb1 hb2)
        _ = (((m + 1 : ℕ) : ℝ) ^ 10 + 1) * t ^ 10 := by ring
        _ ≤ (2 * ((m + 1 : ℕ) : ℝ) ^ 10) * t ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt ht0) 10)
        _ = 2 * ((m + 1 : ℕ) : ℝ) ^ 10 * t ^ 10 := by ring
    have ht10 : t ^ 10 ≤ θ ^ 10 := by
      dsimp only [t]
      have hpow : (|θ| / 2) ^ 10 = θ ^ 10 / 1024 := by
        rw [div_pow, show |θ| ^ 10 = (|θ| ^ 2) ^ 5 by ring, sq_abs]; ring
      rw [hpow]
      have hθ10 : 0 ≤ θ ^ 10 := by positivity
      linarith
    calc
      |∑ m ∈ Finset.range n, _|
        ≤ ∑ m ∈ Finset.range n, |Real.log (ratio (m + 1) t) -
            (-((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / 6) * t ^ 2
              - ((((m + 1 : ℕ) : ℝ) ^ 4 - 1) / 180) * t ^ 4
              - ((((m + 1 : ℕ) : ℝ) ^ 6 - 1) / 2835) * t ^ 6
              - ((((m + 1 : ℕ) : ℝ) ^ 8 - 1) / 37800) * t ^ 8)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range n, (2 * (((m + 1 : ℕ) : ℝ) ^ 10) * t ^ 10) :=
          Finset.sum_le_sum hterm
      _ = 2 * (∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 10)) * t ^ 10 := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 2 * (n : ℝ) ^ 11 * t ^ 10 := by
          have := sum_pow10_le n
          nlinarith [pow_nonneg (le_of_lt ht0) 10]
      _ ≤ 2 * (n : ℝ) ^ 11 * θ ^ 10 := by
          exact mul_le_mul_of_nonneg_left ht10 (by positivity)

/-! ### Part 3: Exponential bounds, 1D Gaussian moments, Gaussian tails, and 2D change of variables -/

lemma exp_nonpos_taylor (w : ℝ) (hw : w ≤ 0) :
    0 ≤ Real.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6) ∧
    Real.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6) ≤ w ^ 4 / 24 := by
  have hd_exp : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := fun x => by
    have := (hasDerivAt_id x).fun_neg.exp
    exact this.congr_deriv (by simp only [id]; ring)
  have h0 : ∀ u ≥ 0, 0 ≤ 1 - Real.exp (-u) := fun u hu =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  have h1 : ∀ u ≥ 0, 0 ≤ Real.exp (-u) - (1 - u) := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => 1 - Real.exp (-x))
    (fun x _ => ((hd_exp x).fun_sub ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x))).congr_deriv (by ring))
    (by simp) h0
  have h2 : ∀ u ≥ 0, 0 ≤ (1 - u + u ^ 2 / 2) - Real.exp (-u) := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => Real.exp (-x) - (1 - x))
    (fun x _ => ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_add
      ((hasDerivAt_pow 2 x).div_const 2)).fun_sub (hd_exp x)).congr_deriv (by ring))
    (by simp) h1
  have h3 : ∀ u ≥ 0, 0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := nonneg_of_hasDerivAt_nonneg
    (f' := fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x))
    (fun x _ => ((hd_exp x).fun_sub
      ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_add
        ((hasDerivAt_pow 2 x).div_const 2)).fun_sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring))
    (by simp) h2
  have h4 : ∀ u ≥ 0, 0 ≤ (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u) :=
    nonneg_of_hasDerivAt_nonneg
      (f' := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
      (fun x _ => (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_add
        ((hasDerivAt_pow 2 x).div_const 2)).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
        ((hasDerivAt_pow 4 x).div_const 24)).fun_sub (hd_exp x) |>.congr_deriv (by ring))
      (by simp) h3
  have ha := h3 (-w) (neg_nonneg.mpr hw)
  have hb := h4 (-w) (neg_nonneg.mpr hw)
  rw [neg_neg] at ha hb
  constructor <;> linarith

lemma pow_div_factorial_le_exp_nonneg (k : ℕ) : ∀ x ≥ 0, x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  induction k with
  | zero =>
    intro x hx
    simpa using Real.one_le_exp hx
  | succ m ih =>
    intro x hx
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => Real.exp t - t ^ (m + 1) / ((m + 1).factorial : ℝ))
      (f' := fun t => Real.exp t - t ^ m / (m.factorial : ℝ))
      (fun t _ => by
        have hd := (Real.hasDerivAt_exp t).fun_sub ((hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ))
        refine hd.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hm0])
      (by simp)
      (fun t ht => sub_nonneg.mpr (ih t ht))
    exact sub_nonneg.mp (h x hx)

lemma abs_pow_le_const_mul_exp_half_sq (m : ℕ) (x : ℝ) :
    |x| ^ m ≤ (1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (x ^ 2 / 2) := by
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have hexp : 1 ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp (by positivity)
    have hc : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ m * (m.factorial : ℝ) := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) by positivity]
    nlinarith
  · push Not at hx
    have h1 : |x| ^ m ≤ (x ^ 2) ^ m := by
      have : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
      exact pow_le_pow_left₀ (abs_nonneg x) this m
    have h2 : (x ^ 2 / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) :=
      pow_div_factorial_le_exp_nonneg m (x ^ 2 / 2) (by positivity)
    have hfacpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h3 : (x ^ 2) ^ m ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
      have hdiv : (x ^ 2 / 2) ^ m = (x ^ 2) ^ m / (2 : ℝ) ^ m := div_pow _ _ _
      rw [hdiv] at h2
      have h2' : (x ^ 2) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤ Real.exp (x ^ 2 / 2) := by
        simpa [div_div] using h2
      have h3' := (div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ m * (m.factorial : ℝ) by positivity)).mp h2'
      linarith
    have hexp0 : 0 ≤ Real.exp (x ^ 2 / 2) := (Real.exp_pos _).le
    nlinarith

lemma abs_pow_mul_exp_neg_sq_le (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-x ^ 2) ≤
      (1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  have h1 := abs_pow_le_const_mul_exp_half_sq m x
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x ^ 2)).le
  calc
    |x| ^ m * Real.exp (-x ^ 2)
      ≤ (1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2) := h2
    _ = (1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) * (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2)) := by ring
    _ = (1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]; congr 2; ring

lemma integrable_pow_mul_gauss (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m * Real.exp (-x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ => (1 + (2 : ℝ) ^ m * (m.factorial : ℝ)) *
      Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact abs_pow_mul_exp_neg_sq_le m x

lemma integral_gauss_zero : ∫ x : ℝ, Real.exp (-x ^ 2) = √Real.pi := by
  have h := integral_gaussian (1 : ℝ)
  simpa using h

lemma integral_pow_mul_gauss_succ (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * (k + 1)) * Real.exp (-x ^ 2) =
      ((2 * (k : ℝ) + 1) / 2) * ∫ x : ℝ, x ^ (2 * k) * Real.exp (-x ^ 2) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) * Real.exp (-t ^ 2))
        (((2 * (k : ℝ) + 1) * x ^ (2 * k) * Real.exp (-x ^ 2)) -
          2 * (x ^ (2 * (k + 1)) * Real.exp (-x ^ 2))) x := by
    intro x
    have h1 := hasDerivAt_pow (2 * k + 1) x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x :=
      ((hasDerivAt_pow 2 x).fun_neg.exp).congr_deriv (by ring)
    refine (h1.fun_mul h2).congr_deriv ?_
    push_cast
    have hpow : x ^ (2 * (k + 1)) = x ^ (2 * k + 1) * x := by ring
    rw [hpow]
    ring
  have hf : Integrable (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-x ^ 2)) :=
    integrable_pow_mul_gauss (2 * k + 1)
  have ha : Integrable (fun x : ℝ => (2 * (k : ℝ) + 1) * (x ^ (2 * k) * Real.exp (-x ^ 2))) :=
    (integrable_pow_mul_gauss (2 * k)).const_mul _
  have hb : Integrable (fun x : ℝ => 2 * (x ^ (2 * (k + 1)) * Real.exp (-x ^ 2))) :=
    (integrable_pow_mul_gauss (2 * (k + 1))).const_mul _
  have hf' : Integrable (fun x : ℝ => ((2 * (k : ℝ) + 1) * x ^ (2 * k) * Real.exp (-x ^ 2)) -
      2 * (x ^ (2 * (k + 1)) * Real.exp (-x ^ 2))) := by
    convert ha.sub hb using 1
    ext x; dsimp only [Pi.sub_apply]; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  have hsub : ∫ x : ℝ, (((2 * (k : ℝ) + 1) * x ^ (2 * k) * Real.exp (-x ^ 2)) -
      2 * (x ^ (2 * (k + 1)) * Real.exp (-x ^ 2))) =
      (2 * (k : ℝ) + 1) * (∫ x : ℝ, x ^ (2 * k) * Real.exp (-x ^ 2)) -
      2 * (∫ x : ℝ, x ^ (2 * (k + 1)) * Real.exp (-x ^ 2)) := by
    have heq : (fun x : ℝ => ((2 * (k : ℝ) + 1) * x ^ (2 * k) * Real.exp (-x ^ 2)) -
        2 * (x ^ (2 * (k + 1)) * Real.exp (-x ^ 2))) =
        fun x => (2 * (k : ℝ) + 1) * (x ^ (2 * k) * Real.exp (-x ^ 2)) -
          2 * (x ^ (2 * (k + 1)) * Real.exp (-x ^ 2)) := by ext x; ring
    rw [heq, integral_sub ha hb, integral_const_mul, integral_const_mul]
  linarith

lemma gauss_mom_0 : ∫ x : ℝ, x ^ 0 * Real.exp (-x ^ 2) = √Real.pi := by
  simpa using integral_gauss_zero

lemma gauss_mom_2 : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = (1 / 2 : ℝ) * √Real.pi := by
  have := integral_pow_mul_gauss_succ 0
  simpa [integral_gauss_zero] using this

lemma gauss_mom_4 : ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2) = (3 / 4 : ℝ) * √Real.pi := by
  have := integral_pow_mul_gauss_succ 1
  simp only [Nat.cast_one] at this
  rw [this, gauss_mom_2]; ring

lemma gauss_mom_6 : ∫ x : ℝ, x ^ 6 * Real.exp (-x ^ 2) = (15 / 8 : ℝ) * √Real.pi := by
  have := integral_pow_mul_gauss_succ 2
  simp only [Nat.cast_ofNat] at this
  rw [this, gauss_mom_4]; ring

lemma gauss_mom_8 : ∫ x : ℝ, x ^ 8 * Real.exp (-x ^ 2) = (105 / 16 : ℝ) * √Real.pi := by
  have := integral_pow_mul_gauss_succ 3
  simp only [Nat.cast_ofNat] at this
  rw [this, gauss_mom_6]; ring

lemma gauss_mom_10 : ∫ x : ℝ, x ^ 10 * Real.exp (-x ^ 2) = (945 / 32 : ℝ) * √Real.pi := by
  have := integral_pow_mul_gauss_succ 4
  simp only [Nat.cast_ofNat] at this
  rw [this, gauss_mom_8]; ring

lemma gauss_mom_12 : ∫ x : ℝ, x ^ 12 * Real.exp (-x ^ 2) = (10395 / 64 : ℝ) * √Real.pi := by
  have := integral_pow_mul_gauss_succ 5
  simp only [Nat.cast_ofNat] at this
  rw [this, gauss_mom_10]; ring

lemma integrable_abs_pow_mul_gauss_half_fixed (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ => (1 + (4 : ℝ) ^ m * (m.factorial : ℝ)) *
      Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : |x| ^ m ≤ (1 + (4 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (x ^ 2 / 4) := by
    by_cases hx : |x| ≤ 1
    · have hp : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have he : 1 ≤ Real.exp (x ^ 2 / 4) := Real.one_le_exp (by positivity)
      have hc : (1 : ℝ) ≤ 1 + (4 : ℝ) ^ m * (m.factorial : ℝ) := by
        linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) by positivity]
      nlinarith
    · push Not at hx
      have hpow : |x| ^ m ≤ (x ^ 2) ^ m := by
        have : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
        exact pow_le_pow_left₀ (abs_nonneg x) this m
      have hexp := pow_div_factorial_le_exp_nonneg m (x ^ 2 / 4) (by positivity)
      have hdiv : (x ^ 2 / 4) ^ m = (x ^ 2) ^ m / (4 : ℝ) ^ m := div_pow _ _ _
      rw [hdiv] at hexp
      have h2' : (x ^ 2) ^ m / ((4 : ℝ) ^ m * (m.factorial : ℝ)) ≤ Real.exp (x ^ 2 / 4) := by
        simpa [div_div] using hexp
      have h3 : (x ^ 2) ^ m ≤ (4 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
        have h3' := (div_le_iff₀ (show (0 : ℝ) < (4 : ℝ) ^ m * (m.factorial : ℝ) by positivity)).mp h2'
        linarith
      nlinarith [Real.exp_pos (x ^ 2 / 4)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(1 / 2 : ℝ) * x ^ 2)).le
  calc
    |x| ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
      ≤ (1 + (4 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (x ^ 2 / 4) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := h2
    _ = (1 + (4 : ℝ) ^ m * (m.factorial : ℝ)) * (Real.exp (x ^ 2 / 4) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
    _ = (1 + (4 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]; congr 2; ring

lemma gauss_1d_tail_bound (m : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    |(∫ x in Set.Icc (-L) L, x ^ (2 * m) * Real.exp (-x ^ 2)) -
      (∫ x : ℝ, x ^ (2 * m) * Real.exp (-x ^ 2))| ≤
      Real.exp (-(L ^ 2 / 2)) * ∫ x : ℝ, |x| ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  have hint := integrable_pow_mul_gauss (2 * m)
  have hadd := integral_add_compl (s := Set.Icc (-L) L) measurableSet_Icc hint
  have hsub : (∫ x in Set.Icc (-L) L, x ^ (2 * m) * Real.exp (-x ^ 2)) -
      (∫ x : ℝ, x ^ (2 * m) * Real.exp (-x ^ 2)) =
      -(∫ x in (Set.Icc (-L) L)ᶜ, x ^ (2 * m) * Real.exp (-x ^ 2)) := by linarith
  rw [hsub, abs_neg]
  have hnonneg : ∀ x : ℝ, 0 ≤ x ^ (2 * m) * Real.exp (-x ^ 2) := fun x =>
    mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m) (Real.exp_pos _).le
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl (fun x _ => hnonneg x))]
  have hdom : Integrable (fun x : ℝ => Real.exp (-(L ^ 2 / 2)) * (|x| ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) :=
    (integrable_abs_pow_mul_gauss_half_fixed (2 * m)).const_mul _
  calc
    ∫ x in (Set.Icc (-L) L)ᶜ, x ^ (2 * m) * Real.exp (-x ^ 2)
      ≤ ∫ x in (Set.Icc (-L) L)ᶜ,
          Real.exp (-(L ^ 2 / 2)) * (|x| ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        apply setIntegral_mono_on hint.integrableOn hdom.integrableOn measurableSet_Icc.compl
        intro x hx
        have hgt : L < |x| := by
          simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
          rcases hx with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hsq : L ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]
          exact pow_le_pow_left₀ hL hgt.le 2
        have hpow_eq : x ^ (2 * m) = |x| ^ (2 * m) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [hpow_eq]
        have hexp : Real.exp (-x ^ 2) ≤ Real.exp (-(L ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have := mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg x) (2 * m))
        linarith
    _ ≤ ∫ x : ℝ, Real.exp (-(L ^ 2 / 2)) * (|x| ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
        setIntegral_le_integral hdom (ae_of_all _ (fun x => by positivity))
    _ = Real.exp (-(L ^ 2 / 2)) * ∫ x : ℝ, |x| ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
        integral_const_mul _ _

/-! ### 2D Linear Change of Variables via 1D Shifts, Fubini, and 1D Scalings -/

def inCore (V L θ φ : ℝ) : Prop :=
  |√(3 * V / 2) * (θ + φ)| ≤ L ∧ |√(V / 2) * (θ - φ)| ≤ L

lemma core_change_of_variables (V L : ℝ) (hV : 0 < V) (_hL : 0 < L)
    (g : ℝ → ℝ → ℝ) (hg_cont : Continuous (Function.uncurry g))
    (hcore_sub : ∀ θ φ, inCore V L θ φ → θ ∈ Set.Icc (-Real.pi) Real.pi ∧ φ ∈ Set.Icc (-Real.pi) Real.pi) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        (if inCore V L θ φ then g θ φ else 0) =
      (1 / (√3 * V)) *
        ∫ x in Set.Icc (-L) L, ∫ y in Set.Icc (-L) L,
          g ((x / √3 + y) / √(2 * V)) ((x / √3 - y) / √(2 * V)) := by
  classical
  let H : ℝ → ℝ → ℝ := fun θ φ => if inCore V L θ φ then g θ φ else 0
  have hcore_meas : MeasurableSet {p : ℝ × ℝ | inCore V L p.1 p.2} := by
    have h1 : Continuous (fun p : ℝ × ℝ => |√(3 * V / 2) * (p.1 + p.2)|) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => |√(V / 2) * (p.1 - p.2)|) := by fun_prop
    exact (isClosed_le h1 continuous_const).measurableSet.inter
      (isClosed_le h2 continuous_const).measurableSet
  -- Rewrite set integrals on Icc (-π) π to full ℝ integrals
  have hfull1 : ∀ θ : ℝ,
      ∫ φ in Set.Icc (-Real.pi) Real.pi, H θ φ = ∫ φ : ℝ, H θ φ := by
    intro θ
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro φ hφ
    dsimp only [H]
    rw [if_neg]
    intro hc
    exact hφ (hcore_sub θ φ hc).2
  have hfull2 : ∫ θ in Set.Icc (-Real.pi) Real.pi, (∫ φ : ℝ, H θ φ) =
      ∫ θ : ℝ, ∫ φ : ℝ, H θ φ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro θ hθ
    have hzero : ∀ φ : ℝ, H θ φ = 0 := by
      intro φ
      dsimp only [H]
      rw [if_neg]
      intro hc
      exact hθ (hcore_sub θ φ hc).1
    simp [hzero]
  change (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi, H θ φ) = _
  simp_rw [hfull1]
  rw [hfull2]
  -- Step A: shift φ = s - θ
  have hshift1 : ∫ θ : ℝ, ∫ φ : ℝ, H θ φ = ∫ θ : ℝ, ∫ s : ℝ, H θ (s - θ) := by
    congr 1; ext θ
    exact (integral_sub_right_eq_self (fun φ => H θ φ) θ).symm
  rw [hshift1]
  -- Step B: Fubini swap (θ, s) -> (s, θ)
  have hint_swap : Integrable (Function.uncurry fun θ s => H θ (s - θ)) (volume.prod volume) := by
    have hcomp : Continuous (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) := by fun_prop
    have hK : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
    let Q := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-(2 * Real.pi)) (2 * Real.pi)
    have hQmeas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have hQfin : (volume.prod volume) Q < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have hdom' : Integrable (Q.indicator (fun _ : ℝ × ℝ => max B 0)) (volume.prod volume) :=
      (integrableOn_const (hs := hQfin.ne)).integrable_indicator hQmeas
    refine hdom'.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hmeas_ind : Measurable (fun p : ℝ × ℝ => H p.1 (p.2 - p.1)) := by
        change Measurable (fun p : ℝ × ℝ => if inCore V L p.1 (p.2 - p.1) then g p.1 (p.2 - p.1) else 0)
        exact Measurable.ite (hcomp.measurable hcore_meas)
          (hg_cont.comp hcomp).measurable measurable_const
      exact hmeas_ind.aestronglyMeasurable
    · change ‖H p.1 (p.2 - p.1)‖ ≤ Q.indicator (fun _ => max B 0) p
      dsimp only [H]
      split_ifs with hc
      · have hsub := hcore_sub p.1 (p.2 - p.1) hc
        have hpQ : p ∈ Q := by
          refine ⟨hsub.1, ?_⟩
          constructor <;> linarith [hsub.1.1, hsub.1.2, hsub.2.1, hsub.2.2]
        rw [Set.indicator_of_mem hpQ]
        exact (hB (p.1, p.2 - p.1) ⟨hsub.1, hsub.2⟩).trans (le_max_left B 0)
      · rw [norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right B 0) p
  rw [integral_integral_swap hint_swap]
  -- Step C: affine θ = (s + d) / 2
  have hstepC : ∀ s : ℝ, ∫ θ : ℝ, H θ (s - θ) = (1 / 2 : ℝ) * ∫ d : ℝ, H ((s + d) / 2) ((s - d) / 2) := by
    intro s
    have h1 : ∫ d : ℝ, H ((s + d) / 2) ((s - d) / 2) =
        ∫ u : ℝ, H (u / 2) (s - u / 2) := by
      have heq : (fun d : ℝ => H ((s + d) / 2) ((s - d) / 2)) =
          (fun d : ℝ => H ((s + d) / 2) (s - (s + d) / 2)) := by
        ext d; congr 1; ring
      rw [heq]
      exact integral_add_left_eq_self (fun u => H (u / 2) (s - u / 2)) s
    have h2 : ∫ u : ℝ, H (u / 2) (s - u / 2) = (2 : ℝ) * ∫ θ : ℝ, H θ (s - θ) := by
      have := Measure.integral_comp_div (fun θ : ℝ => H θ (s - θ)) (2 : ℝ)
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using this
    rw [h1, h2]; ring
  simp_rw [hstepC]
  rw [integral_const_mul]
  -- Step D: 1D scalings s = √(2/(3V)) * x and d = √(2/V) * y
  let a := √(2 / (3 * V))
  let b := √(2 / V)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hscale_d : ∀ s : ℝ, ∫ d : ℝ, H ((s + d) / 2) ((s - d) / 2) =
      b * ∫ y : ℝ, H ((s + b * y) / 2) ((s - b * y) / 2) := by
    intro s
    have := Measure.integral_comp_mul_left (fun d : ℝ => H ((s + d) / 2) ((s - d) / 2)) b
    simp only [smul_eq_mul, abs_inv, abs_of_pos hb0] at this
    rw [this]
    field_simp [ne_of_gt hb0]
  simp_rw [hscale_d]
  rw [integral_const_mul]
  have hscale_s : ∫ s : ℝ, (∫ y : ℝ, H ((s + b * y) / 2) ((s - b * y) / 2)) =
      a * ∫ x : ℝ, ∫ y : ℝ, H ((a * x + b * y) / 2) ((a * x - b * y) / 2) := by
    have := Measure.integral_comp_mul_left
      (fun s : ℝ => ∫ y : ℝ, H ((s + b * y) / 2) ((s - b * y) / 2)) a
    simp only [smul_eq_mul, abs_inv, abs_of_pos ha0] at this
    rw [this]
    field_simp [ne_of_gt ha0]
  rw [hscale_s]
  have hjac : (1 / 2 : ℝ) * (b * a) = 1 / (√3 * V) := by
    dsimp only [a, b]
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (2 / V) * (2 / (3 * V)) = 4 / (3 * V ^ 2) := by ring
    rw [hmul, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hV.le]
    field_simp [ne_of_gt hV, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  have hcoord1 : ∀ x y : ℝ, (a * x + b * y) / 2 = (x / √3 + y) / √(2 * V) := by
    intro x y
    dsimp only [a, b]
    have h1 : √(2 / (3 * V)) / 2 = 1 / (√3 * √(2 * V)) := by
      have hsq : (√(2 / (3 * V)) / 2) ^ 2 = (1 / (√3 * √(2 * V))) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hV]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √(2 / (3 * V)) / 2), hsq,
        Real.sqrt_sq (by positivity)]
    have h2 : √(2 / V) / 2 = 1 / √(2 * V) := by
      have hsq : (√(2 / V) / 2) ^ 2 = (1 / √(2 * V)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hV]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √(2 / V) / 2), hsq,
        Real.sqrt_sq (by positivity)]
    calc
      (√(2 / (3 * V)) * x + √(2 / V) * y) / 2
        = (√(2 / (3 * V)) / 2) * x + (√(2 / V) / 2) * y := by ring
      _ = (1 / (√3 * √(2 * V))) * x + (1 / √(2 * V)) * y := by rw [h1, h2]
      _ = (x / √3 + y) / √(2 * V) := by ring
  have hcoord2 : ∀ x y : ℝ, (a * x - b * y) / 2 = (x / √3 - y) / √(2 * V) := by
    intro x y
    have := hcoord1 x (-y)
    simpa [mul_neg, sub_eq_add_neg] using this
  have hcore_iff : ∀ x y : ℝ,
      inCore V L ((a * x + b * y) / 2) ((a * x - b * y) / 2) ↔
        x ∈ Set.Icc (-L) L ∧ y ∈ Set.Icc (-L) L := by
    intro x y
    unfold inCore
    have hsum : (a * x + b * y) / 2 + (a * x - b * y) / 2 = a * x := by ring
    have hdiff : (a * x + b * y) / 2 - (a * x - b * y) / 2 = b * y := by ring
    rw [hsum, hdiff]
    have ha_inv : √(3 * V / 2) * a = 1 := by
      dsimp only [a]
      rw [← Real.sqrt_mul (by positivity)]
      have : (3 * V / 2) * (2 / (3 * V)) = 1 := by field_simp [ne_of_gt hV]
      rw [this, Real.sqrt_one]
    have hb_inv : √(V / 2) * b = 1 := by
      dsimp only [b]
      rw [← Real.sqrt_mul (by positivity)]
      have : (V / 2) * (2 / V) = 1 := by field_simp [ne_of_gt hV]
      rw [this, Real.sqrt_one]
    rw [← mul_assoc, ha_inv, one_mul, ← mul_assoc, hb_inv, one_mul]
    simp [abs_le]
  have hbox :
      ∫ x : ℝ, ∫ y : ℝ, H ((a * x + b * y) / 2) ((a * x - b * y) / 2) =
      ∫ x in Set.Icc (-L) L, ∫ y in Set.Icc (-L) L,
        g ((x / √3 + y) / √(2 * V)) ((x / √3 - y) / √(2 * V)) := by
    have hinner : ∀ x : ℝ,
        ∫ y : ℝ, H ((a * x + b * y) / 2) ((a * x - b * y) / 2) =
        if x ∈ Set.Icc (-L) L then
          ∫ y in Set.Icc (-L) L, g ((x / √3 + y) / √(2 * V)) ((x / √3 - y) / √(2 * V))
        else 0 := by
      intro x
      split_ifs with hx
      · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-L) L)]
        · apply setIntegral_congr_fun measurableSet_Icc
          intro y hy
          dsimp only [H]
          rw [if_pos ((hcore_iff x y).mpr ⟨hx, hy⟩), hcoord1, hcoord2]
        · intro y hy
          dsimp only [H]
          rw [if_neg (fun hc => hy ((hcore_iff x y).mp hc).2)]
      · have hzero : ∀ y : ℝ, H ((a * x + b * y) / 2) ((a * x - b * y) / 2) = 0 := by
          intro y
          dsimp only [H]
          rw [if_neg (fun hc => hx ((hcore_iff x y).mp hc).1)]
        simp [hzero]
    simp_rw [hinner]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-L) L)]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [if_pos hx]
    · intro x hx
      rw [if_neg hx]
  rw [hbox]
  calc
    (1 / 2 : ℝ) * (b * (a * ∫ x in Set.Icc (-L) L, ∫ y in Set.Icc (-L) L,
        g ((x / √3 + y) / √(2 * V)) ((x / √3 - y) / √(2 * V))))
      = ((1 / 2 : ℝ) * (b * a)) * ∫ x in Set.Icc (-L) L, ∫ y in Set.Icc (-L) L,
        g ((x / √3 + y) / √(2 * V)) ((x / √3 - y) / √(2 * V)) := by ring
    _ = _ := by rw [hjac]

/-! ### Part 4: 2D Gaussian moments, core approximation, rational expansion, and main theorem -/

def P4 (x y : ℝ) : ℝ := 2 * x ^ 4 + 4 * x ^ 2 * y ^ 2 + 2 * y ^ 4

noncomputable def P6 (x y : ℝ) : ℝ :=
  22 / 9 * x ^ 6 + 10 / 3 * x ^ 4 * y ^ 2 + 10 * x ^ 2 * y ^ 4 + 2 * y ^ 6

noncomputable def P8 (x y : ℝ) : ℝ :=
  86 / 27 * x ^ 8 + 56 / 27 * x ^ 6 * y ^ 2 + 140 / 9 * x ^ 4 * y ^ 4 +
    56 / 3 * x ^ 2 * y ^ 6 + 2 * y ^ 8

lemma P4_eq (x y : ℝ) :
    (x / √3 + y) ^ 4 + (x / √3 - y) ^ 4 + (2 * x / √3) ^ 4 = P4 x y := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold P4
  field_simp [hne]
  ring_nf
  rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, hs]
  ring

lemma P6_eq (x y : ℝ) :
    (x / √3 + y) ^ 6 + (x / √3 - y) ^ 6 + (2 * x / √3) ^ 6 = P6 x y := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold P6
  field_simp [hne]
  ring_nf
  rw [show √3 ^ 6 = (√3 ^ 2) ^ 3 by ring, show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, hs]
  ring

lemma P8_eq (x y : ℝ) :
    (x / √3 + y) ^ 8 + (x / √3 - y) ^ 8 + (2 * x / √3) ^ 8 = P8 x y := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold P8
  field_simp [hne]
  ring_nf
  rw [show √3 ^ 8 = (√3 ^ 2) ^ 4 by ring, show √3 ^ 6 = (√3 ^ 2) ^ 3 by ring,
    show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, hs]
  ring

lemma P4_nonneg_and_le (x y : ℝ) : 0 ≤ P4 x y ∧ P4 x y ≤ 2 * (x ^ 2 + y ^ 2) ^ 2 := by
  unfold P4
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x ^ 2), sq_nonneg (y ^ 2)]

lemma P6_nonneg_and_le (x y : ℝ) : 0 ≤ P6 x y ∧ P6 x y ≤ 10 * (x ^ 2 + y ^ 2) ^ 3 := by
  unfold P6
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  constructor
  · positivity
  · have h1 : (x ^ 2 + y ^ 2) ^ 3 = x ^ 6 + 3 * x ^ 4 * y ^ 2 + 3 * x ^ 2 * y ^ 4 + y ^ 6 := by ring
    rw [h1]
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hy4 : 0 ≤ y ^ 4 := by positivity
    have hx6 : 0 ≤ x ^ 6 := by positivity
    have hy6 : 0 ≤ y ^ 6 := by positivity
    nlinarith

lemma P8_nonneg_and_le (x y : ℝ) : 0 ≤ P8 x y ∧ P8 x y ≤ 20 * (x ^ 2 + y ^ 2) ^ 4 := by
  unfold P8
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  constructor
  · positivity
  · have h1 : (x ^ 2 + y ^ 2) ^ 4 =
        x ^ 8 + 4 * x ^ 6 * y ^ 2 + 6 * x ^ 4 * y ^ 4 + 4 * x ^ 2 * y ^ 6 + y ^ 8 := by ring
    rw [h1]
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hy4 : 0 ≤ y ^ 4 := by positivity
    have hx6 : 0 ≤ x ^ 6 := by positivity
    have hy6 : 0 ≤ y ^ 6 := by positivity
    have hx8 : 0 ≤ x ^ 8 := by positivity
    have hy8 : 0 ≤ y ^ 8 := by positivity
    nlinarith

noncomputable def monom2d (a b : ℕ) (x y : ℝ) : ℝ :=
  x ^ (2 * a) * y ^ (2 * b) * Real.exp (-(x ^ 2 + y ^ 2))

noncomputable def I1 (a : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ (2 * a) * Real.exp (-x ^ 2)

noncomputable def I1Box (a : ℕ) (L : ℝ) : ℝ :=
  ∫ x in Set.Icc (-L) L, x ^ (2 * a) * Real.exp (-x ^ 2)

noncomputable def I1Half (a : ℕ) : ℝ :=
  ∫ x : ℝ, |x| ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)

noncomputable def intBox (L : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Set.Icc (-L) L, ∫ y in Set.Icc (-L) L, f x y

lemma I1_nonneg (a : ℕ) : 0 ≤ I1 a := by
  unfold I1
  apply integral_nonneg
  intro x
  exact mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) a) (Real.exp_pos _).le

lemma I1Box_nonneg_and_le (a : ℕ) (L : ℝ) : 0 ≤ I1Box a L ∧ I1Box a L ≤ I1 a := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x ^ (2 * a) * Real.exp (-x ^ 2) := fun x =>
    mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) a) (Real.exp_pos _).le
  exact ⟨setIntegral_nonneg measurableSet_Icc (fun x _ => hnonneg x),
    setIntegral_le_integral (integrable_pow_mul_gauss (2 * a)) (ae_of_all _ hnonneg)⟩

lemma intBox_monom2d (a b : ℕ) (L : ℝ) : intBox L (monom2d a b) = I1Box a L * I1Box b L := by
  unfold intBox monom2d I1Box
  have hfact : ∀ x y : ℝ, x ^ (2 * a) * y ^ (2 * b) * Real.exp (-(x ^ 2 + y ^ 2)) =
      (x ^ (2 * a) * Real.exp (-x ^ 2)) * (y ^ (2 * b) * Real.exp (-y ^ 2)) := by
    intro x y
    rw [neg_add, Real.exp_add]
    ring
  simp_rw [hfact, integral_const_mul, integral_mul_const]

lemma intBox_monom2d_sub_le (a b : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    |intBox L (monom2d a b) - I1 a * I1 b| ≤
      (I1Half a * I1 b + I1 a * I1Half b) * Real.exp (-(L ^ 2 / 2)) := by
  rw [intBox_monom2d]
  have hsplit : I1Box a L * I1Box b L - I1 a * I1 b =
      (I1Box a L - I1 a) * I1Box b L + I1 a * (I1Box b L - I1 b) := by ring
  rw [hsplit]
  have ha := gauss_1d_tail_bound a L hL
  have hb := gauss_1d_tail_bound b L hL
  have hb_box := I1Box_nonneg_and_le b L
  have ha_nn := I1_nonneg a
  have h1 : |(I1Box a L - I1 a) * I1Box b L| ≤ Real.exp (-(L ^ 2 / 2)) * I1Half a * I1 b := by
    have hIh : 0 ≤ I1Half a := integral_nonneg (fun _ => by positivity)
    rw [abs_mul, abs_of_nonneg hb_box.1]
    exact mul_le_mul ha hb_box.2 hb_box.1 (by positivity)
  have h2 : |I1 a * (I1Box b L - I1 b)| ≤ I1 a * (Real.exp (-(L ^ 2 / 2)) * I1Half b) := by
    rw [abs_mul, abs_of_nonneg ha_nn]
    exact mul_le_mul_of_nonneg_left hb ha_nn
  calc
    |(I1Box a L - I1 a) * I1Box b L + I1 a * (I1Box b L - I1 b)|
      ≤ |(I1Box a L - I1 a) * I1Box b L| + |I1 a * (I1Box b L - I1 b)| := abs_add_le _ _
    _ ≤ Real.exp (-(L ^ 2 / 2)) * I1Half a * I1 b + I1 a * (Real.exp (-(L ^ 2 / 2)) * I1Half b) :=
        add_le_add h1 h2
    _ = (I1Half a * I1 b + I1 a * I1Half b) * Real.exp (-(L ^ 2 / 2)) := by ring

lemma intBox_add (L : ℝ) (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    intBox L (fun x y => f x y + g x y) = intBox L f + intBox L g := by
  unfold intBox
  have hinner : ∀ x : ℝ,
      ∫ y in Set.Icc (-L) L, (f x y + g x y) =
      (∫ y in Set.Icc (-L) L, f x y) + (∫ y in Set.Icc (-L) L, g x y) := by
    intro x
    have hf1 : Continuous (fun y => f x y) := hf.comp (continuous_const.prodMk continuous_id)
    have hg1 : Continuous (fun y => g x y) := hg.comp (continuous_const.prodMk continuous_id)
    exact integral_add hf1.continuousOn.integrableOn_Icc hg1.continuousOn.integrableOn_Icc
  simp_rw [hinner]
  have hint_outer : ∀ h : ℝ → ℝ → ℝ, Continuous (Function.uncurry h) →
      IntegrableOn (fun x => ∫ y in Set.Icc (-L) L, h x y) (Set.Icc (-L) L) := by
    intro h hh
    have hK : IsCompact (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
    have hmeas : AEStronglyMeasurable (fun x => ∫ y in Set.Icc (-L) L, h x y) (volume.restrict (Set.Icc (-L) L)) := by
      have hprod : AEStronglyMeasurable (Function.uncurry h) ((volume.restrict (Set.Icc (-L) L)).prod (volume.restrict (Set.Icc (-L) L))) :=
        hh.aestronglyMeasurable
      exact hprod.integral_prod_right'
    have hfin : volume (Set.Icc (-L) L) < ⊤ := by simp
    refine (integrableOn_const (C := max B 0 * (volume (Set.Icc (-L) L)).toReal) (hs := hfin.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    calc
      ‖∫ y in Set.Icc (-L) L, h x y‖
        ≤ ∫ y in Set.Icc (-L) L, ‖h x y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y in Set.Icc (-L) L, max B 0 := by
          apply setIntegral_mono_on
          · exact (hh.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_Icc
          · exact integrableOn_const (hs := hfin.ne)
          · exact measurableSet_Icc
          · intro y hy
            exact (hB (x, y) ⟨hx, hy⟩).trans (le_max_left B 0)
      _ = (volume (Set.Icc (-L) L)).toReal * max B 0 := by simp [Measure.real]
      _ = max B 0 * (volume (Set.Icc (-L) L)).toReal := mul_comm _ _
  exact integral_add (hint_outer f hf) (hint_outer g hg)

lemma intBox_const_mul (L c : ℝ) (f : ℝ → ℝ → ℝ) :
    intBox L (fun x y => c * f x y) = c * intBox L f := by
  unfold intBox
  simp_rw [integral_const_mul]

lemma I1_mul_I1_values :
    I1 0 * I1 0 = Real.pi ∧
    I1 2 * I1 0 = (3 / 4 : ℝ) * Real.pi ∧
    I1 1 * I1 1 = (1 / 4 : ℝ) * Real.pi ∧
    I1 0 * I1 2 = (3 / 4 : ℝ) * Real.pi ∧
    I1 3 * I1 0 = (15 / 8 : ℝ) * Real.pi ∧
    I1 2 * I1 1 = (3 / 8 : ℝ) * Real.pi ∧
    I1 1 * I1 2 = (3 / 8 : ℝ) * Real.pi ∧
    I1 0 * I1 3 = (15 / 8 : ℝ) * Real.pi ∧
    I1 4 * I1 0 = (105 / 16 : ℝ) * Real.pi ∧
    I1 3 * I1 1 = (15 / 16 : ℝ) * Real.pi ∧
    I1 2 * I1 2 = (9 / 16 : ℝ) * Real.pi ∧
    I1 1 * I1 3 = (15 / 16 : ℝ) * Real.pi ∧
    I1 0 * I1 4 = (105 / 16 : ℝ) * Real.pi ∧
    I1 5 * I1 0 = (945 / 32 : ℝ) * Real.pi ∧
    I1 4 * I1 1 = (105 / 32 : ℝ) * Real.pi ∧
    I1 3 * I1 2 = (45 / 32 : ℝ) * Real.pi ∧
    I1 2 * I1 3 = (45 / 32 : ℝ) * Real.pi ∧
    I1 1 * I1 4 = (105 / 32 : ℝ) * Real.pi ∧
    I1 0 * I1 5 = (945 / 32 : ℝ) * Real.pi ∧
    I1 6 * I1 0 = (10395 / 64 : ℝ) * Real.pi ∧
    I1 5 * I1 1 = (945 / 64 : ℝ) * Real.pi ∧
    I1 4 * I1 2 = (315 / 64 : ℝ) * Real.pi ∧
    I1 3 * I1 3 = (225 / 64 : ℝ) * Real.pi ∧
    I1 2 * I1 4 = (315 / 64 : ℝ) * Real.pi ∧
    I1 1 * I1 5 = (945 / 64 : ℝ) * Real.pi ∧
    I1 0 * I1 6 = (10395 / 64 : ℝ) * Real.pi := by
  have h0 : I1 0 = √Real.pi := gauss_mom_0
  have h1 : I1 1 = (1 / 2 : ℝ) * √Real.pi := gauss_mom_2
  have h2 : I1 2 = (3 / 4 : ℝ) * √Real.pi := gauss_mom_4
  have h3 : I1 3 = (15 / 8 : ℝ) * √Real.pi := gauss_mom_6
  have h4 : I1 4 = (105 / 16 : ℝ) * √Real.pi := gauss_mom_8
  have h5 : I1 5 = (945 / 32 : ℝ) * √Real.pi := gauss_mom_10
  have h6 : I1 6 = (10395 / 64 : ℝ) * √Real.pi := gauss_mom_12
  have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [h0, h1, h2, h3, h4, h5, h6]
    ring_nf
    rw [Real.sq_sqrt Real.pi_pos.le]

lemma box_poly_approx_helper (L : ℝ) (hL : 0 ≤ L)
    (terms : List (ℝ × ℕ × ℕ)) (T : ℝ)
    (hsum : (terms.map fun p => p.1 * (I1 p.2.1 * I1 p.2.2)).sum = T) :
    |intBox L (fun x y => (terms.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum) - T| ≤
      (terms.map fun p => |p.1| * (I1Half p.2.1 * I1 p.2.2 + I1 p.2.1 * I1Half p.2.2)).sum *
        Real.exp (-(L ^ 2 / 2)) := by
  rw [← hsum]
  clear hsum T
  induction terms with
  | nil =>
    simp [intBox]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hcont_hd : Continuous (Function.uncurry fun x y => hd.1 * monom2d hd.2.1 hd.2.2 x y) := by
      unfold monom2d; fun_prop
    have hcont_tl : Continuous (Function.uncurry fun x y =>
        (tl.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum) := by
      clear ih
      induction tl with
      | nil => simp; exact continuous_const
      | cons a bs ihb =>
        simp only [List.map_cons, List.sum_cons]
        have ha : Continuous (Function.uncurry fun x y => a.1 * monom2d a.2.1 a.2.2 x y) := by
          unfold monom2d; fun_prop
        exact ha.add ihb
    rw [intBox_add L _ _ hcont_hd hcont_tl, intBox_const_mul]
    have hsplit :
        (hd.1 * intBox L (monom2d hd.2.1 hd.2.2) +
          intBox L (fun x y => (tl.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum)) -
        (hd.1 * (I1 hd.2.1 * I1 hd.2.2) + (tl.map fun p => p.1 * (I1 p.2.1 * I1 p.2.2)).sum) =
        hd.1 * (intBox L (monom2d hd.2.1 hd.2.2) - I1 hd.2.1 * I1 hd.2.2) +
          (intBox L (fun x y => (tl.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum) -
            (tl.map fun p => p.1 * (I1 p.2.1 * I1 p.2.2)).sum) := by ring
    rw [hsplit]
    have h1 : |hd.1 * (intBox L (monom2d hd.2.1 hd.2.2) - I1 hd.2.1 * I1 hd.2.2)| ≤
        |hd.1| * (I1Half hd.2.1 * I1 hd.2.2 + I1 hd.2.1 * I1Half hd.2.2) * Real.exp (-(L ^ 2 / 2)) := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (intBox_monom2d_sub_le hd.2.1 hd.2.2 L hL) (abs_nonneg _)
    calc
      |_ + _| ≤ |hd.1 * (intBox L (monom2d hd.2.1 hd.2.2) - I1 hd.2.1 * I1 hd.2.2)| +
          |intBox L (fun x y => (tl.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum) -
            (tl.map fun p => p.1 * (I1 p.2.1 * I1 p.2.2)).sum| := abs_add_le _ _
      _ ≤ |hd.1| * (I1Half hd.2.1 * I1 hd.2.2 + I1 hd.2.1 * I1Half hd.2.2) * Real.exp (-(L ^ 2 / 2)) +
          (tl.map fun p => |p.1| * (I1Half p.2.1 * I1 p.2.2 + I1 p.2.1 * I1Half p.2.2)).sum *
            Real.exp (-(L ^ 2 / 2)) := add_le_add h1 ih
      _ = _ := by ring

noncomputable def Qpoly (c2 c3 c4 x y : ℝ) : ℝ :=
  1 + c2 * P4 x y + c3 * P6 x y + c4 * P8 x y +
    (1 / 2) * c2 ^ 2 * (P4 x y) ^ 2 + c2 * c3 * P4 x y * P6 x y + (1 / 6) * c2 ^ 3 * (P4 x y) ^ 3

lemma box_poly_approx_nonneg (ts : List (ℝ × ℕ × ℕ)) :
    0 ≤ (ts.map fun p => |p.1| * (I1Half p.2.1 * I1 p.2.2 + I1 p.2.1 * I1Half p.2.2)).sum := by
  apply List.sum_nonneg
  intro r hr
  rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
  have := I1_nonneg p.2.1; have := I1_nonneg p.2.2
  have : 0 ≤ I1Half p.2.1 := integral_nonneg (fun _ => by positivity)
  have : 0 ≤ I1Half p.2.2 := integral_nonneg (fun _ => by positivity)
  positivity

lemma Qpoly_terms_box_bounds :
    (∃ C ≥ 0, ∀ L ≥ 0, |intBox L (fun x y => Real.exp (-(x ^ 2 + y ^ 2))) - Real.pi| ≤ C * Real.exp (-(L ^ 2 / 2))) ∧
    (∃ C ≥ 0, ∀ L ≥ 0, |intBox L (fun x y => P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) - 4 * Real.pi| ≤ C * Real.exp (-(L ^ 2 / 2))) ∧
    (∃ C ≥ 0, ∀ L ≥ 0, |intBox L (fun x y => P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) - (40 / 3 : ℝ) * Real.pi| ≤ C * Real.exp (-(L ^ 2 / 2))) ∧
    (∃ C ≥ 0, ∀ L ≥ 0, |intBox L (fun x y => P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) - (560 / 9 : ℝ) * Real.pi| ≤ C * Real.exp (-(L ^ 2 / 2))) ∧
    (∃ C ≥ 0, ∀ L ≥ 0, |intBox L (fun x y => (P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) - 96 * Real.pi| ≤ C * Real.exp (-(L ^ 2 / 2))) ∧
    (∃ C ≥ 0, ∀ L ≥ 0, |intBox L (fun x y => (P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) - (1600 / 3 : ℝ) * Real.pi| ≤ C * Real.exp (-(L ^ 2 / 2))) ∧
    (∃ C ≥ 0, ∀ L ≥ 0, |intBox L (fun x y => (P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2))) - 5760 * Real.pi| ≤ C * Real.exp (-(L ^ 2 / 2))) := by
  have hm := I1_mul_I1_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨|1| * (I1Half 0 * I1 0 + I1 0 * I1Half 0), ?_, fun L hL => ?_⟩
    · have := I1_nonneg 0
      have : 0 ≤ I1Half 0 := integral_nonneg (fun _ => by positivity)
      positivity
    · have h := box_poly_approx_helper L hL [(1, 0, 0)] Real.pi (by simp [hm.1])
      simpa [monom2d] using h
  · let ts : List (ℝ × ℕ × ℕ) := [(2, 2, 0), (4, 1, 1), (2, 0, 2)]
    refine ⟨_, box_poly_approx_nonneg ts, fun L hL => ?_⟩
    have h := box_poly_approx_helper L hL ts (4 * Real.pi)
      (by simp [ts, hm.2.1, hm.2.2.1, hm.2.2.2.1]; ring)
    have heq : (fun x y : ℝ => P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) =
        fun x y => (ts.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum := by
      ext x y; simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, P4, monom2d]; ring
    rw [heq]; exact h
  · let ts : List (ℝ × ℕ × ℕ) := [(22 / 9, 3, 0), (10 / 3, 2, 1), (10, 1, 2), (2, 0, 3)]
    refine ⟨_, box_poly_approx_nonneg ts, fun L hL => ?_⟩
    have h := box_poly_approx_helper L hL ts ((40 / 3 : ℝ) * Real.pi)
      (by simp [ts, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]; ring)
    have heq : (fun x y : ℝ => P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) =
        fun x y => (ts.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum := by
      ext x y; simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, P6, monom2d]; ring
    rw [heq]; exact h
  · let ts : List (ℝ × ℕ × ℕ) := [(86 / 27, 4, 0), (56 / 27, 3, 1), (140 / 9, 2, 2), (56 / 3, 1, 3), (2, 0, 4)]
    refine ⟨_, box_poly_approx_nonneg ts, fun L hL => ?_⟩
    have h := box_poly_approx_helper L hL ts ((560 / 9 : ℝ) * Real.pi)
      (by simp [ts, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring)
    have heq : (fun x y : ℝ => P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) =
        fun x y => (ts.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum := by
      ext x y; simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, P8, monom2d]; ring
    rw [heq]; exact h
  · let ts : List (ℝ × ℕ × ℕ) := [(4, 4, 0), (16, 3, 1), (24, 2, 2), (16, 1, 3), (4, 0, 4)]
    refine ⟨_, box_poly_approx_nonneg ts, fun L hL => ?_⟩
    have h := box_poly_approx_helper L hL ts (96 * Real.pi)
      (by simp [ts, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring)
    have heq : (fun x y : ℝ => (P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) =
        fun x y => (ts.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum := by
      ext x y; simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, P4, monom2d]; ring
    rw [heq]; exact h
  · let ts : List (ℝ × ℕ × ℕ) :=
      [(44 / 9, 5, 0), (148 / 9, 4, 1), (344 / 9, 3, 2), (152 / 3, 2, 3), (28, 1, 4), (4, 0, 5)]
    refine ⟨_, box_poly_approx_nonneg ts, fun L hL => ?_⟩
    have h := box_poly_approx_helper L hL ts ((1600 / 3 : ℝ) * Real.pi)
      (by simp [ts, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring)
    have heq : (fun x y : ℝ => (P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) =
        fun x y => (ts.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum := by
      ext x y; simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, P4, P6, monom2d]; ring
    rw [heq]; exact h
  · let ts : List (ℝ × ℕ × ℕ) :=
      [(8, 6, 0), (48, 5, 1), (120, 4, 2), (160, 3, 3), (120, 2, 4), (48, 1, 5), (8, 0, 6)]
    refine ⟨_, box_poly_approx_nonneg ts, fun L hL => ?_⟩
    have h := box_poly_approx_helper L hL ts (5760 * Real.pi)
      (by simp [ts, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring)
    have heq : (fun x y : ℝ => (P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2))) =
        fun x y => (ts.map fun p => p.1 * monom2d p.2.1 p.2.2 x y).sum := by
      ext x y; simp only [ts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, P4, monom2d]; ring
    rw [heq]; exact h

lemma Qpoly_box_integral_approx :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c2 c3 c4 L : ℝ), |c2| ≤ 1 → |c3| ≤ 1 → |c4| ≤ 1 → 0 ≤ L →
      |intBox L (fun x y => Qpoly c2 c3 c4 x y * Real.exp (-(x ^ 2 + y ^ 2))) -
        Real.pi * (1 + 4 * c2 + (40 / 3) * c3 + (560 / 9) * c4 +
          48 * c2 ^ 2 + (1600 / 3) * c2 * c3 + 960 * c2 ^ 3)| ≤
        C * Real.exp (-(L ^ 2 / 2)) := by
  rcases Qpoly_terms_box_bounds with ⟨⟨C0, hC0, hb0⟩, ⟨C1, hC1, hb1⟩, ⟨C2, hC2, hb2⟩,
    ⟨C3, hC3, hb3⟩, ⟨C4, hC4, hb4⟩, ⟨C5, hC5, hb5⟩, ⟨C6, hC6, hb6⟩⟩
  refine ⟨C0 + C1 + C2 + C3 + C4 + C5 + C6, by linarith, fun c2 c3 c4 L hc2 hc3 hc4 hL => ?_⟩
  have hQ_eq : (fun x y : ℝ => Qpoly c2 c3 c4 x y * Real.exp (-(x ^ 2 + y ^ 2))) =
      fun x y =>
        Real.exp (-(x ^ 2 + y ^ 2)) +
        c2 * (P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        c3 * (P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        c4 * (P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        ((1 / 2) * c2 ^ 2) * ((P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) +
        (c2 * c3) * ((P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) +
        ((1 / 6) * c2 ^ 3) * ((P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2))) := by
    ext x y; unfold Qpoly; ring
  rw [hQ_eq]
  have hlin :
      intBox L (fun x y =>
        Real.exp (-(x ^ 2 + y ^ 2)) +
        c2 * (P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        c3 * (P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        c4 * (P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        ((1 / 2) * c2 ^ 2) * ((P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) +
        (c2 * c3) * ((P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) +
        ((1 / 6) * c2 ^ 3) * ((P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2)))) =
      intBox L (fun x y => Real.exp (-(x ^ 2 + y ^ 2))) +
      c2 * intBox L (fun x y => P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
      c3 * intBox L (fun x y => P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
      c4 * intBox L (fun x y => P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
      ((1 / 2) * c2 ^ 2) * intBox L (fun x y => (P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) +
      (c2 * c3) * intBox L (fun x y => (P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) +
      ((1 / 6) * c2 ^ 3) * intBox L (fun x y => (P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2))) := by
    rw [intBox_add L _ _ (by unfold P4 P6 P8; fun_prop) (by unfold P4; fun_prop)]
    rw [intBox_add L _ _ (by unfold P4 P6 P8; fun_prop) (by unfold P4 P6; fun_prop)]
    rw [intBox_add L _ _ (by unfold P4 P6 P8; fun_prop) (by unfold P4; fun_prop)]
    rw [intBox_add L _ _ (by unfold P4 P6; fun_prop) (by unfold P8; fun_prop)]
    rw [intBox_add L _ _ (by unfold P4; fun_prop) (by unfold P6; fun_prop)]
    rw [intBox_add L _ _ (by fun_prop) (by unfold P4; fun_prop)]
    simp only [intBox_const_mul]
  rw [hlin]
  have hre :
      (intBox L (fun x y => Real.exp (-(x ^ 2 + y ^ 2))) +
        c2 * intBox L (fun x y => P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        c3 * intBox L (fun x y => P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        c4 * intBox L (fun x y => P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) +
        ((1 / 2) * c2 ^ 2) * intBox L (fun x y => (P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) +
        (c2 * c3) * intBox L (fun x y => (P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) +
        ((1 / 6) * c2 ^ 3) * intBox L (fun x y => (P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2)))) -
      Real.pi * (1 + 4 * c2 + (40 / 3) * c3 + (560 / 9) * c4 +
        48 * c2 ^ 2 + (1600 / 3) * c2 * c3 + 960 * c2 ^ 3) =
      (intBox L (fun x y => Real.exp (-(x ^ 2 + y ^ 2))) - Real.pi) +
      c2 * (intBox L (fun x y => P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) - 4 * Real.pi) +
      c3 * (intBox L (fun x y => P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) - (40 / 3) * Real.pi) +
      c4 * (intBox L (fun x y => P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) - (560 / 9) * Real.pi) +
      ((1 / 2) * c2 ^ 2) * (intBox L (fun x y => (P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) - 96 * Real.pi) +
      (c2 * c3) * (intBox L (fun x y => (P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) - (1600 / 3) * Real.pi) +
      ((1 / 6) * c2 ^ 3) * (intBox L (fun x y => (P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2))) - 5760 * Real.pi) := by
    ring
  rw [hre]
  have hc2sq : |(1 / 2 : ℝ) * c2 ^ 2| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : |c2| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hc2
    linarith
  have hc2c3 : |c2 * c3| ≤ 1 := by
    rw [abs_mul]
    calc |c2| * |c3| ≤ 1 * 1 := mul_le_mul hc2 hc3 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hc2cu : |(1 / 6 : ℝ) * c2 ^ 3| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have : |c2| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hc2
    linarith
  have hexp0 : 0 ≤ Real.exp (-(L ^ 2 / 2)) := (Real.exp_pos _).le
  have ht0 := hb0 L hL
  have ht1 : |c2 * (intBox L (fun x y => P4 x y * Real.exp (-(x ^ 2 + y ^ 2))) - 4 * Real.pi)| ≤
      C1 * Real.exp (-(L ^ 2 / 2)) := by
    rw [abs_mul]
    calc
      |c2| * |_| ≤ 1 * (C1 * Real.exp (-(L ^ 2 / 2))) :=
        mul_le_mul hc2 (hb1 L hL) (abs_nonneg _) zero_le_one
      _ = C1 * Real.exp (-(L ^ 2 / 2)) := one_mul _
  have ht2 : |c3 * (intBox L (fun x y => P6 x y * Real.exp (-(x ^ 2 + y ^ 2))) - (40 / 3) * Real.pi)| ≤
      C2 * Real.exp (-(L ^ 2 / 2)) := by
    rw [abs_mul]
    calc
      |c3| * |_| ≤ 1 * (C2 * Real.exp (-(L ^ 2 / 2))) :=
        mul_le_mul hc3 (hb2 L hL) (abs_nonneg _) zero_le_one
      _ = C2 * Real.exp (-(L ^ 2 / 2)) := one_mul _
  have ht3 : |c4 * (intBox L (fun x y => P8 x y * Real.exp (-(x ^ 2 + y ^ 2))) - (560 / 9) * Real.pi)| ≤
      C3 * Real.exp (-(L ^ 2 / 2)) := by
    rw [abs_mul]
    calc
      |c4| * |_| ≤ 1 * (C3 * Real.exp (-(L ^ 2 / 2))) :=
        mul_le_mul hc4 (hb3 L hL) (abs_nonneg _) zero_le_one
      _ = C3 * Real.exp (-(L ^ 2 / 2)) := one_mul _
  have ht4 : |((1 / 2) * c2 ^ 2) * (intBox L (fun x y => (P4 x y) ^ 2 * Real.exp (-(x ^ 2 + y ^ 2))) - 96 * Real.pi)| ≤
      C4 * Real.exp (-(L ^ 2 / 2)) := by
    rw [abs_mul]
    calc
      |_ * _| * |_| ≤ 1 * (C4 * Real.exp (-(L ^ 2 / 2))) :=
        mul_le_mul hc2sq (hb4 L hL) (abs_nonneg _) zero_le_one
      _ = C4 * Real.exp (-(L ^ 2 / 2)) := one_mul _
  have ht5 : |(c2 * c3) * (intBox L (fun x y => (P4 x y * P6 x y) * Real.exp (-(x ^ 2 + y ^ 2))) - (1600 / 3) * Real.pi)| ≤
      C5 * Real.exp (-(L ^ 2 / 2)) := by
    rw [abs_mul]
    calc
      |_ * _| * |_| ≤ 1 * (C5 * Real.exp (-(L ^ 2 / 2))) :=
        mul_le_mul hc2c3 (hb5 L hL) (abs_nonneg _) zero_le_one
      _ = C5 * Real.exp (-(L ^ 2 / 2)) := one_mul _
  have ht6 : |((1 / 6) * c2 ^ 3) * (intBox L (fun x y => (P4 x y) ^ 3 * Real.exp (-(x ^ 2 + y ^ 2))) - 5760 * Real.pi)| ≤
      C6 * Real.exp (-(L ^ 2 / 2)) := by
    rw [abs_mul]
    calc
      |_ * _| * |_| ≤ 1 * (C6 * Real.exp (-(L ^ 2 / 2))) :=
        mul_le_mul hc2cu (hb6 L hL) (abs_nonneg _) zero_le_one
      _ = C6 * Real.exp (-(L ^ 2 / 2)) := one_mul _
  have htri : ∀ a b c d e f g : ℝ,
      |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g => by
    have h1 := abs_add_le (a + b + c + d + e + f) g
    have h2 := abs_add_le (a + b + c + d + e) f
    have h3 := abs_add_le (a + b + c + d) e
    have h4 := abs_add_le (a + b + c) d
    have h5 := abs_add_le (a + b) c
    have h6 := abs_add_le a b
    linarith
  calc
    |_ + _ + _ + _ + _ + _ + _|
      ≤ |_| + |_| + |_| + |_| + |_| + |_| + |_| := htri _ _ _ _ _ _ _
    _ ≤ C0 * Real.exp (-(L ^ 2 / 2)) + C1 * Real.exp (-(L ^ 2 / 2)) +
        C2 * Real.exp (-(L ^ 2 / 2)) + C3 * Real.exp (-(L ^ 2 / 2)) +
        C4 * Real.exp (-(L ^ 2 / 2)) + C5 * Real.exp (-(L ^ 2 / 2)) +
        C6 * Real.exp (-(L ^ 2 / 2)) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3) ht4) ht5) ht6
    _ = (C0 + C1 + C2 + C3 + C4 + C5 + C6) * Real.exp (-(L ^ 2 / 2)) := by ring

noncomputable def c2n (n : ℕ) : ℝ := -S4 n / (2880 * (2 * Vn n) ^ 2)
noncomputable def c3n (n : ℕ) : ℝ := -S6 n / (181440 * (2 * Vn n) ^ 3)
noncomputable def c4n (n : ℕ) : ℝ := -S8 n / (9676800 * (2 * Vn n) ^ 4)

lemma rational_expansion_error (n : ℕ) (hn : 1000 ≤ n) :
    |((n : ℝ) ^ 3 / (72 * Vn n)) *
        (1 + 4 * c2n n + (40 / 3) * c3n n + (560 / 9) * c4n n +
          48 * (c2n n) ^ 2 + (1600 / 3) * c2n n * c3n n + 960 * (c2n n) ^ 3) -
      (1 - 93 / (50 * (n : ℝ)) + 657703 / (122500 * (n : ℝ) ^ 2) -
        18214629 / (1225000 * (n : ℝ) ^ 3))| ≤
      (10 ^ 8 : ℝ) / (n : ℝ) ^ 4 := by
  have hx0' : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ)
  have hx : 1000 ≤ x := hx0'
  have hx0 : 0 < x := by linarith
  set D : ℝ := 2 * x ^ 2 + 3 * x - 5
  have hDge : x ^ 2 ≤ D := by dsimp only [D]; nlinarith
  have hDpos : 0 < D := by nlinarith
  have hV : Vn n = x * D / 144 := by
    unfold Vn; dsimp only [x, D]; ring
  have hVne : Vn n ≠ 0 := by rw [hV]; positivity
  have h2Vne : 2 * Vn n ≠ 0 := mul_ne_zero two_ne_zero hVne
  have hid :
      (x ^ 3 / (72 * Vn n)) *
        (1 + 4 * c2n n + (40 / 3) * c3n n + (560 / 9) * c4n n +
          48 * (c2n n) ^ 2 + (1600 / 3) * c2n n * c3n n + 960 * (c2n n) ^ 3) -
      (1 - 93 / (50 * x) + 657703 / (122500 * x ^ 2) - 18214629 / (1225000 * x ^ 3)) =
      ((-455365725 / 392 : ℝ) * x ^ 3 + (2076961795 / 392 : ℝ) * x ^ 4 +
        (-9107992559313 / 1225000 : ℝ) * x ^ 5 + (-2346777053 / 9800 : ℝ) * x ^ 6 +
        (2066213373453 / 245000 : ℝ) * x ^ 7 + (-170193767999 / 49000 : ℝ) * x ^ 8 +
        (-5146372519851 / 1225000 : ℝ) * x ^ 9 + (2698412136173 / 1225000 : ℝ) * x ^ 10 +
        (422047254771 / 306250 : ℝ) * x ^ 11 + (-173651231483 / 306250 : ℝ) * x ^ 12 +
        (-49602205818 / 153125 : ℝ) * x ^ 13 + (1332512294 / 30625 : ℝ) * x ^ 14 +
        (6145989384 / 153125 : ℝ) * x ^ 15 + (794354392 / 153125 : ℝ) * x ^ 16) /
      (x ^ 6 * D ^ 7) := by
    unfold c2n c3n c4n S4 S6 S8
    rw [hV]
    have hxne : x ≠ 0 := ne_of_gt hx0
    have hDne : D ≠ 0 := ne_of_gt hDpos
    field_simp [hxne, hDne]
    dsimp only [D]
    ring
  rw [hid, abs_div, abs_of_pos (a := x ^ 6 * D ^ 7) (by positivity)]
  have hpow_le : ∀ k : ℕ, k ≤ 16 → x ^ k ≤ x ^ 16 := fun k hk =>
    pow_le_pow_right₀ (by linarith) hk
  have hx16 : 0 ≤ x ^ 16 := by positivity
  have hnum : |(-455365725 / 392 : ℝ) * x ^ 3 + (2076961795 / 392 : ℝ) * x ^ 4 +
      (-9107992559313 / 1225000 : ℝ) * x ^ 5 + (-2346777053 / 9800 : ℝ) * x ^ 6 +
      (2066213373453 / 245000 : ℝ) * x ^ 7 + (-170193767999 / 49000 : ℝ) * x ^ 8 +
      (-5146372519851 / 1225000 : ℝ) * x ^ 9 + (2698412136173 / 1225000 : ℝ) * x ^ 10 +
      (422047254771 / 306250 : ℝ) * x ^ 11 + (-173651231483 / 306250 : ℝ) * x ^ 12 +
      (-49602205818 / 153125 : ℝ) * x ^ 13 + (1332512294 / 30625 : ℝ) * x ^ 14 +
      (6145989384 / 153125 : ℝ) * x ^ 15 + (794354392 / 153125 : ℝ) * x ^ 16| ≤
      (10 ^ 8 : ℝ) * x ^ 16 := by
    have h3 := hpow_le 3 (by omega); have h4 := hpow_le 4 (by omega)
    have h5 := hpow_le 5 (by omega); have h6 := hpow_le 6 (by omega)
    have h7 := hpow_le 7 (by omega); have h8 := hpow_le 8 (by omega)
    have h9 := hpow_le 9 (by omega); have h10 := hpow_le 10 (by omega)
    have h11 := hpow_le 11 (by omega); have h12 := hpow_le 12 (by omega)
    have h13 := hpow_le 13 (by omega); have h14 := hpow_le 14 (by omega)
    have h15 := hpow_le 15 (by omega)
    have p3 : 0 ≤ x ^ 3 := by positivity
    have p4 : 0 ≤ x ^ 4 := by positivity
    have p5 : 0 ≤ x ^ 5 := by positivity
    have p6 : 0 ≤ x ^ 6 := by positivity
    have p7 : 0 ≤ x ^ 7 := by positivity
    have p8 : 0 ≤ x ^ 8 := by positivity
    have p9 : 0 ≤ x ^ 9 := by positivity
    have p10 : 0 ≤ x ^ 10 := by positivity
    have p11 : 0 ≤ x ^ 11 := by positivity
    have p12 : 0 ≤ x ^ 12 := by positivity
    have p13 : 0 ≤ x ^ 13 := by positivity
    have p14 : 0 ≤ x ^ 14 := by positivity
    have p15 : 0 ≤ x ^ 15 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hden : x ^ 20 ≤ x ^ 6 * D ^ 7 := by
    have hD7 : (x ^ 2) ^ 7 ≤ D ^ 7 := pow_le_pow_left₀ (by positivity) hDge 7
    have h20 : x ^ 20 = x ^ 6 * (x ^ 2) ^ 7 := by ring
    rw [h20]
    exact mul_le_mul_of_nonneg_left hD7 (by positivity)
  calc
    |_| / (x ^ 6 * D ^ 7) ≤ ((10 ^ 8 : ℝ) * x ^ 16) / (x ^ 6 * D ^ 7) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((10 ^ 8 : ℝ) * x ^ 16) / x ^ 20 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (10 ^ 8 : ℝ) / x ^ 4 := by field_simp [ne_of_gt hx0]

lemma Vn_bounds (n : ℕ) (hn : 1000 ≤ n) :
    (n : ℝ) ^ 3 / 100 ≤ Vn n ∧ Vn n ≤ (n : ℝ) ^ 3 / 50 := by
  have hx : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold Vn
  have hx2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  constructor <;> nlinarith

lemma cn_bounds (n : ℕ) (hn : 1000 ≤ n) :
    |c2n n| ≤ 1 / (n : ℝ) ∧ |c3n n| ≤ 1 / (n : ℝ) ^ 2 ∧ |c4n n| ≤ 1 / (n : ℝ) ^ 3 := by
  have hx : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hV := Vn_bounds n hn
  have h2V_lo : (n : ℝ) ^ 3 / 50 ≤ 2 * Vn n := by linarith [hV.1]
  have h2V_pos : 0 < 2 * Vn n := by linarith [show (0 : ℝ) < (n : ℝ) ^ 3 / 50 by positivity]
  have hS4 : |S4 n| ≤ (n : ℝ) ^ 5 := by
    unfold S4
    have h4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 / 1000 := by
      have : 1000 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
        rw [show (n : ℝ) ^ 5 = (n : ℝ) * (n : ℝ) ^ 4 by ring]
        exact mul_le_mul_of_nonneg_right hx (by positivity)
      linarith
    have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have := pow_le_pow_right₀ (a := (n : ℝ)) (by linarith) (show 1 ≤ 4 by omega)
      simpa using this
    rw [abs_le]; constructor <;> linarith [pow_nonneg hx0.le 5, pow_nonneg hx0.le 4, pow_nonneg hx0.le 3]
  have hS6 : |S6 n| ≤ (n : ℝ) ^ 7 := by
    unfold S6
    have p6 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 7 / 1000 := by
      have : 1000 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 7 := by
        rw [show (n : ℝ) ^ 7 = (n : ℝ) * (n : ℝ) ^ 6 by ring]
        exact mul_le_mul_of_nonneg_right hx (by positivity)
      linarith
    have p5 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
    have p3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
    have p1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
      have := pow_le_pow_right₀ (a := (n : ℝ)) (by linarith) (show 1 ≤ 6 by omega)
      simpa using this
    rw [abs_le]; constructor <;> linarith [pow_nonneg hx0.le 3, pow_nonneg hx0.le 5, pow_nonneg hx0.le 6, pow_nonneg hx0.le 7]
  have hS8 : |S8 n| ≤ (n : ℝ) ^ 9 := by
    unfold S8
    have p8 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 9 / 1000 := by
      have : 1000 * (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 9 := by
        rw [show (n : ℝ) ^ 9 = (n : ℝ) * (n : ℝ) ^ 8 by ring]
        exact mul_le_mul_of_nonneg_right hx (by positivity)
      linarith
    have p7 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
    have p5 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
    have p3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
    have p1 : (n : ℝ) ≤ (n : ℝ) ^ 8 := by
      have := pow_le_pow_right₀ (a := (n : ℝ)) (by linarith) (show 1 ≤ 8 by omega)
      simpa using this
    rw [abs_le]; constructor <;> linarith [pow_nonneg hx0.le 3, pow_nonneg hx0.le 5, pow_nonneg hx0.le 7, pow_nonneg hx0.le 8, pow_nonneg hx0.le 9]
  refine ⟨?_, ?_, ?_⟩
  · unfold c2n
    rw [abs_div, abs_neg, abs_of_pos (a := 2880 * (2 * Vn n) ^ 2) (by positivity)]
    have hd : (n : ℝ) ^ 6 ≤ 2880 * (2 * Vn n) ^ 2 := by
      have hsq : ((n : ℝ) ^ 3 / 50) ^ 2 ≤ (2 * Vn n) ^ 2 := pow_le_pow_left₀ (by positivity) h2V_lo 2
      have hring : 2880 * ((n : ℝ) ^ 3 / 50) ^ 2 = (2880 / 2500 : ℝ) * (n : ℝ) ^ 6 := by ring
      linarith [pow_nonneg hx0.le 6]
    calc
      |S4 n| / (2880 * (2 * Vn n) ^ 2) ≤ (n : ℝ) ^ 5 / (2880 * (2 * Vn n) ^ 2) :=
        div_le_div_of_nonneg_right hS4 (by positivity)
      _ ≤ (n : ℝ) ^ 5 / (n : ℝ) ^ 6 := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = 1 / (n : ℝ) := by field_simp [ne_of_gt hx0]
  · unfold c3n
    rw [abs_div, abs_neg, abs_of_pos (a := 181440 * (2 * Vn n) ^ 3) (by positivity)]
    have hd : (n : ℝ) ^ 9 ≤ 181440 * (2 * Vn n) ^ 3 := by
      have hcu : ((n : ℝ) ^ 3 / 50) ^ 3 ≤ (2 * Vn n) ^ 3 := pow_le_pow_left₀ (by positivity) h2V_lo 3
      have hring : 181440 * ((n : ℝ) ^ 3 / 50) ^ 3 = (181440 / 125000 : ℝ) * (n : ℝ) ^ 9 := by ring
      linarith [pow_nonneg hx0.le 9]
    calc
      |S6 n| / (181440 * (2 * Vn n) ^ 3) ≤ (n : ℝ) ^ 7 / (181440 * (2 * Vn n) ^ 3) :=
        div_le_div_of_nonneg_right hS6 (by positivity)
      _ ≤ (n : ℝ) ^ 7 / (n : ℝ) ^ 9 := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = 1 / (n : ℝ) ^ 2 := by field_simp [ne_of_gt hx0]
  · unfold c4n
    rw [abs_div, abs_neg, abs_of_pos (a := 9676800 * (2 * Vn n) ^ 4) (by positivity)]
    have hd : (n : ℝ) ^ 12 ≤ 9676800 * (2 * Vn n) ^ 4 := by
      have h4 : ((n : ℝ) ^ 3 / 50) ^ 4 ≤ (2 * Vn n) ^ 4 := pow_le_pow_left₀ (by positivity) h2V_lo 4
      have hring : 9676800 * ((n : ℝ) ^ 3 / 50) ^ 4 = (9676800 / 6250000 : ℝ) * (n : ℝ) ^ 12 := by ring
      linarith [pow_nonneg hx0.le 12]
    calc
      |S8 n| / (9676800 * (2 * Vn n) ^ 4) ≤ (n : ℝ) ^ 9 / (9676800 * (2 * Vn n) ^ 4) :=
        div_le_div_of_nonneg_right hS8 (by positivity)
      _ ≤ (n : ℝ) ^ 9 / (n : ℝ) ^ 12 := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = 1 / (n : ℝ) ^ 3 := by field_simp [ne_of_gt hx0]

lemma core_exp_perturbation_bound (W W0 U Vrem c4P8 Q r x_n : ℝ)
    (hn : (10 ^ 6 : ℝ) ≤ x_n) (hr0 : 0 ≤ r) (hr_div : r / x_n ≤ 1 / 50) (hr2_div : r ^ 2 / x_n ≤ 1)
    (hr3_div : r ^ 3 / x_n ^ 3 ≤ 8 / (10 ^ 12 : ℝ))
    (hW_nonpos : W ≤ 0)
    (hW_sub_W0 : |W - W0| ≤ (2 * 32 * 50 ^ 5 : ℝ) / x_n ^ 4 * r ^ 5)
    (hW0_uv : W0 = U + Vrem)
    (hU_abs : |U| ≤ 2 * r ^ 2 / x_n)
    (hVrem_abs : |Vrem| ≤ 12 * r ^ 3 / x_n ^ 2)
    (hc4P8_abs : |c4P8| ≤ 20 * r ^ 4 / x_n ^ 3)
    (hQ_diff : (1 + W0 + W0 ^ 2 / 2 + W0 ^ 3 / 6) - Q =
      U * c4P8 + Vrem ^ 2 / 2 + Vrem * (U ^ 2 + U * W0 + W0 ^ 2) / 6) :
    |Real.exp W - Q| ≤ (10 ^ 13 : ℝ) / x_n ^ 4 * (1 + r ^ 8) := by
  have hn0 : 0 < x_n := by linarith
  have hW0_abs : |W0| ≤ 3 * r ^ 2 / x_n := by
    rw [hW0_uv]
    have hVr : 12 * r ^ 3 / x_n ^ 2 ≤ r ^ 2 / x_n := by
      have h1 : 12 * r ^ 3 / x_n ^ 2 = (12 * (r / x_n)) * (r ^ 2 / x_n) := by ring
      rw [h1]
      have h2 : 12 * (r / x_n) ≤ 1 := by linarith
      calc
        (12 * (r / x_n)) * (r ^ 2 / x_n) ≤ 1 * (r ^ 2 / x_n) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = r ^ 2 / x_n := one_mul _
    exact (abs_add_le _ _).trans
      (by linarith [show 2 * r ^ 2 / x_n + r ^ 2 / x_n = 3 * r ^ 2 / x_n by ring])
  have hW_sub_W0_coarse : |W - W0| ≤ r ^ 2 / x_n := by
    have hsplit : (2 * 32 * 50 ^ 5 : ℝ) / x_n ^ 4 * r ^ 5 =
        (2 * 32 * 50 ^ 5 : ℝ) * (r ^ 3 / x_n ^ 3) * (r ^ 2 / x_n) := by ring
    have hcoeff : (2 * 32 * 50 ^ 5 : ℝ) * (8 / (10 ^ 12 : ℝ)) ≤ 1 := by norm_num
    have hnn : 0 ≤ r ^ 2 / x_n := by positivity
    calc
      |W - W0| ≤ (2 * 32 * 50 ^ 5 : ℝ) / x_n ^ 4 * r ^ 5 := hW_sub_W0
      _ = (2 * 32 * 50 ^ 5 : ℝ) * (r ^ 3 / x_n ^ 3) * (r ^ 2 / x_n) := hsplit
      _ ≤ ((2 * 32 * 50 ^ 5 : ℝ) * (8 / (10 ^ 12 : ℝ))) * (r ^ 2 / x_n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3_div (by positivity)) hnn
      _ ≤ 1 * (r ^ 2 / x_n) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = r ^ 2 / x_n := one_mul _
  have hW_abs : |W| ≤ 4 * r ^ 2 / x_n := by
    have h := abs_add_le (W - W0) W0
    rw [sub_add_cancel] at h
    linarith [show r ^ 2 / x_n + 3 * r ^ 2 / x_n = 4 * r ^ 2 / x_n by ring]
  have hW_le4 : |W| ≤ 4 := by
    have : 4 * r ^ 2 / x_n = 4 * (r ^ 2 / x_n) := by ring
    linarith
  have hW0_le3 : |W0| ≤ 3 := by
    have : 3 * r ^ 2 / x_n = 3 * (r ^ 2 / x_n) := by ring
    linarith
  have hr_pow_le : ∀ k : ℕ, k ≤ 8 → r ^ k ≤ 1 + r ^ 8 := by
    intro k hk
    by_cases h1 : r ≤ 1
    · have : r ^ k ≤ 1 := pow_le_one₀ hr0 h1
      linarith [pow_nonneg hr0 8]
    · push Not at h1
      have : r ^ k ≤ r ^ 8 := pow_le_pow_right₀ h1.le hk
      linarith
  have hP1 : |Real.exp W - (1 + W + W ^ 2 / 2 + W ^ 3 / 6)| ≤ 11 / x_n ^ 4 * (1 + r ^ 8) := by
    have hexp := exp_nonpos_taylor W hW_nonpos
    rw [abs_of_nonneg hexp.1]
    have hW4 : W ^ 4 ≤ (4 * r ^ 2 / x_n) ^ 4 := by
      rw [show W ^ 4 = |W| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg W) hW_abs 4
    calc
      Real.exp W - (1 + W + W ^ 2 / 2 + W ^ 3 / 6) ≤ W ^ 4 / 24 := hexp.2
      _ ≤ (4 * r ^ 2 / x_n) ^ 4 / 24 := div_le_div_of_nonneg_right hW4 (by norm_num)
      _ = (256 / 24 : ℝ) / x_n ^ 4 * r ^ 8 := by ring
      _ ≤ 11 / x_n ^ 4 * (1 + r ^ 8) := by
          have hc : (256 / 24 : ℝ) / x_n ^ 4 ≤ 11 / x_n ^ 4 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          exact mul_le_mul hc (by linarith) (pow_nonneg hr0 8) (by positivity)
  have hP2 : |(1 + W + W ^ 2 / 2 + W ^ 3 / 6) - (1 + W0 + W0 ^ 2 / 2 + W0 ^ 3 / 6)| ≤
      (10 ^ 12 : ℝ) / x_n ^ 4 * (1 + r ^ 8) := by
    have hfac : (1 + W + W ^ 2 / 2 + W ^ 3 / 6) - (1 + W0 + W0 ^ 2 / 2 + W0 ^ 3 / 6) =
        (W - W0) * (1 + (W + W0) / 2 + (W ^ 2 + W * W0 + W0 ^ 2) / 6) := by ring
    rw [hfac, abs_mul]
    have hfac2 : |1 + (W + W0) / 2 + (W ^ 2 + W * W0 + W0 ^ 2) / 6| ≤ 11 := by
      have h1 : |W + W0| ≤ 7 := (abs_add_le W W0).trans (by linarith)
      have h2 : |W ^ 2| ≤ 16 := by rw [abs_pow]; nlinarith [abs_nonneg W]
      have h3 : |W * W0| ≤ 12 := by rw [abs_mul]; nlinarith [abs_nonneg W, abs_nonneg W0]
      have h4 : |W0 ^ 2| ≤ 9 := by rw [abs_pow]; nlinarith [abs_nonneg W0]
      have h5 : |W ^ 2 + W * W0 + W0 ^ 2| ≤ 37 := by
        have := (abs_add_le (W ^ 2 + W * W0) (W0 ^ 2)).trans (add_le_add (abs_add_le (W ^ 2) (W * W0)) le_rfl)
        linarith
      have h6 := (abs_add_le (1 + (W + W0) / 2) ((W ^ 2 + W * W0 + W0 ^ 2) / 6)).trans
        (add_le_add (abs_add_le 1 ((W + W0) / 2)) le_rfl)
      rw [abs_of_pos zero_lt_one, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h6
      linarith
    have hr5 := hr_pow_le 5 (by omega)
    calc
      |W - W0| * |_| ≤ ((2 * 32 * 50 ^ 5 : ℝ) / x_n ^ 4 * r ^ 5) * 11 :=
        mul_le_mul hW_sub_W0 hfac2 (abs_nonneg _) (by positivity)
      _ = (11 * 2 * 32 * 50 ^ 5 : ℝ) / x_n ^ 4 * r ^ 5 := by ring
      _ ≤ (10 ^ 12 : ℝ) / x_n ^ 4 * (1 + r ^ 8) := by
        have hc : (11 * 2 * 32 * 50 ^ 5 : ℝ) ≤ (10 ^ 12 : ℝ) := by norm_num
        have h1 : (11 * 2 * 32 * 50 ^ 5 : ℝ) / x_n ^ 4 ≤ (10 ^ 12 : ℝ) / x_n ^ 4 :=
          div_le_div_of_nonneg_right hc (by positivity)
        exact mul_le_mul h1 hr5 (pow_nonneg hr0 5) (by positivity)
  have hP3 : |(1 + W0 + W0 ^ 2 / 2 + W0 ^ 3 / 6) - Q| ≤ 200 / x_n ^ 4 * (1 + r ^ 8) := by
    rw [hQ_diff]
    have ht1 : |U * c4P8| ≤ 40 / x_n ^ 4 * (1 + r ^ 8) := by
      rw [abs_mul]
      have hr6 := hr_pow_le 6 (by omega)
      calc
        |U| * |c4P8| ≤ (2 * r ^ 2 / x_n) * (20 * r ^ 4 / x_n ^ 3) :=
          mul_le_mul hU_abs hc4P8_abs (abs_nonneg _) (by positivity)
        _ = 40 / x_n ^ 4 * r ^ 6 := by ring
        _ ≤ 40 / x_n ^ 4 * (1 + r ^ 8) := mul_le_mul_of_nonneg_left hr6 (by positivity)
    have ht2 : |Vrem ^ 2 / 2| ≤ 72 / x_n ^ 4 * (1 + r ^ 8) := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsq : |Vrem| ^ 2 ≤ (12 * r ^ 3 / x_n ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hVrem_abs 2
      have hr6 := hr_pow_le 6 (by omega)
      calc
        |Vrem| ^ 2 / 2 ≤ (12 * r ^ 3 / x_n ^ 2) ^ 2 / 2 :=
          div_le_div_of_nonneg_right hsq (by norm_num)
        _ = 72 / x_n ^ 4 * r ^ 6 := by ring
        _ ≤ 72 / x_n ^ 4 * (1 + r ^ 8) := mul_le_mul_of_nonneg_left hr6 (by positivity)
    have ht3 : |Vrem * (U ^ 2 + U * W0 + W0 ^ 2) / 6| ≤ 38 / x_n ^ 4 * (1 + r ^ 8) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hquad : |U ^ 2 + U * W0 + W0 ^ 2| ≤ 19 * r ^ 4 / x_n ^ 2 := by
        have h1 : |U ^ 2| ≤ 4 * r ^ 4 / x_n ^ 2 := by
          rw [abs_pow]
          have := pow_le_pow_left₀ (abs_nonneg U) hU_abs 2
          linarith [show (2 * r ^ 2 / x_n) ^ 2 = 4 * r ^ 4 / x_n ^ 2 by ring]
        have h2 : |U * W0| ≤ 6 * r ^ 4 / x_n ^ 2 := by
          rw [abs_mul]
          have := mul_le_mul hU_abs hW0_abs (abs_nonneg _) (by positivity)
          linarith [show (2 * r ^ 2 / x_n) * (3 * r ^ 2 / x_n) = 6 * r ^ 4 / x_n ^ 2 by ring]
        have h3 : |W0 ^ 2| ≤ 9 * r ^ 4 / x_n ^ 2 := by
          rw [abs_pow]
          have := pow_le_pow_left₀ (abs_nonneg W0) hW0_abs 2
          linarith [show (3 * r ^ 2 / x_n) ^ 2 = 9 * r ^ 4 / x_n ^ 2 by ring]
        have h4 := (abs_add_le (U ^ 2 + U * W0) (W0 ^ 2)).trans (add_le_add (abs_add_le (U ^ 2) (U * W0)) le_rfl)
        linarith [show 4 * r ^ 4 / x_n ^ 2 + 6 * r ^ 4 / x_n ^ 2 + 9 * r ^ 4 / x_n ^ 2 = 19 * r ^ 4 / x_n ^ 2 by ring]
      have hr7 := hr_pow_le 7 (by omega)
      calc
        |Vrem| * |U ^ 2 + U * W0 + W0 ^ 2| / 6
          ≤ (12 * r ^ 3 / x_n ^ 2) * (19 * r ^ 4 / x_n ^ 2) / 6 :=
            div_le_div_of_nonneg_right (mul_le_mul hVrem_abs hquad (abs_nonneg _) (by positivity)) (by norm_num)
        _ = 38 / x_n ^ 4 * r ^ 7 := by ring
        _ ≤ 38 / x_n ^ 4 * (1 + r ^ 8) := mul_le_mul_of_nonneg_left hr7 (by positivity)
    have htri := (abs_add_le (U * c4P8 + Vrem ^ 2 / 2)
      (Vrem * (U ^ 2 + U * W0 + W0 ^ 2) / 6)).trans
      (add_le_add (abs_add_le (U * c4P8) (Vrem ^ 2 / 2)) le_rfl)
    calc
      |_ + _ + _| ≤ |_| + |_| + |_| := htri
      _ ≤ 40 / x_n ^ 4 * (1 + r ^ 8) + 72 / x_n ^ 4 * (1 + r ^ 8) + 38 / x_n ^ 4 * (1 + r ^ 8) :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = 150 / x_n ^ 4 * (1 + r ^ 8) := by ring
      _ ≤ 200 / x_n ^ 4 * (1 + r ^ 8) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have htot : Real.exp W - Q =
      (Real.exp W - (1 + W + W ^ 2 / 2 + W ^ 3 / 6)) +
      ((1 + W + W ^ 2 / 2 + W ^ 3 / 6) - (1 + W0 + W0 ^ 2 / 2 + W0 ^ 3 / 6)) +
      ((1 + W0 + W0 ^ 2 / 2 + W0 ^ 3 / 6) - Q) := by ring
  rw [htot]
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  calc
    |_ + _ + _| ≤ |_| + |_| + |_| := htri3 _ _ _
    _ ≤ 11 / x_n ^ 4 * (1 + r ^ 8) + (10 ^ 12 : ℝ) / x_n ^ 4 * (1 + r ^ 8) +
        200 / x_n ^ 4 * (1 + r ^ 8) := add_le_add (add_le_add hP1 hP2) hP3
    _ = (11 + 10 ^ 12 + 200 : ℝ) / x_n ^ 4 * (1 + r ^ 8) := by ring
    _ ≤ (10 ^ 13 : ℝ) / x_n ^ 4 * (1 + r ^ 8) := by
      have h1 : (11 + 10 ^ 12 + 200 : ℝ) / x_n ^ 4 ≤ (10 ^ 13 : ℝ) / x_n ^ 4 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma core_integrand_error_bound (n : ℕ) (hn : 10 ^ 6 ≤ n) (L : ℝ) (hLpos : 0 < L)
    (hL6 : L ^ 6 = (n : ℝ)) (x y : ℝ) (hx : x ∈ Set.Icc (-L) L) (hy : y ∈ Set.Icc (-L) L) :
    let V := Vn n
    let θ := (x / √3 + y) / √(2 * V)
    let φ := (x / √3 - y) / √(2 * V)
    |Fn n θ * Fn n φ * Fn n (θ + φ) -
      Qpoly (c2n n) (c3n n) (c4n n) x y * Real.exp (-(x ^ 2 + y ^ 2))| ≤
      (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2)) := by
  intro V θ φ
  have hn1000 : 1000 ≤ n := by omega
  have hnR : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hV := Vn_bounds n hn1000
  have hVpos : 0 < V := by dsimp only [V]; linarith [hV.1, show (0 : ℝ) < (n : ℝ) ^ 3 / 100 by positivity]
  have h2V_lo : (n : ℝ) ^ 3 / 50 ≤ 2 * V := by dsimp only [V]; linarith [hV.1]
  have hL2_ge : (100 : ℝ) ≤ L ^ 2 := by
    by_contra hlt
    push Not at hlt
    have : (L ^ 2) ^ 3 < (100 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by omega)
    have hcube : (L ^ 2) ^ 3 = (n : ℝ) := by rw [← hL6]; ring
    linarith
  have hs2V_ge : L ^ 9 / 8 ≤ √(2 * V) := by
    have hsq : (L ^ 9 / 8) ^ 2 ≤ 2 * V := by
      have h18 : (L ^ 9 / 8) ^ 2 = (n : ℝ) ^ 3 / 64 := by
        rw [div_pow, show (L ^ 9) ^ 2 = (L ^ 6) ^ 3 by ring, hL6]; norm_num
      linarith
    calc
      L ^ 9 / 8 = √((L ^ 9 / 8) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(2 * V) := Real.sqrt_le_sqrt hsq
  have hsr3_ge : (1 : ℝ) ≤ √3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr3_pos : (0 : ℝ) < √3 := by linarith
  have hxabs : |x| ≤ L := abs_le.mpr hx
  have hyabs : |y| ≤ L := abs_le.mpr hy
  have hθ_abs : |θ| ≤ 2 * L / √(2 * V) := by
    dsimp only [θ]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr (by positivity)).le
    have h1 : |x / √3| ≤ L := by
      rw [abs_div, abs_of_pos hsr3_pos]
      exact (div_le_self (abs_nonneg x) hsr3_ge).trans hxabs
    calc
      |x / √3 + y| ≤ |x / √3| + |y| := abs_add_le _ _
      _ ≤ L + L := add_le_add h1 hyabs
      _ = 2 * L := by ring
  have hφ_abs : |φ| ≤ 2 * L / √(2 * V) := by
    dsimp only [φ]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr (by positivity)).le
    have h1 : |x / √3| ≤ L := by
      rw [abs_div, abs_of_pos hsr3_pos]
      exact (div_le_self (abs_nonneg x) hsr3_ge).trans hxabs
    calc
      |x / √3 - y| ≤ |x / √3| + |y| := abs_sub _ _
      _ ≤ L + L := add_le_add h1 hyabs
      _ = 2 * L := by ring
  have hψ_eq : θ + φ = (2 * x / √3) / √(2 * V) := by dsimp only [θ, φ]; ring
  have hψ_abs : |θ + φ| ≤ 2 * L / √(2 * V) := by
    rw [hψ_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr (by positivity)).le
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsr3_pos]
    exact (div_le_self (by positivity) hsr3_ge).trans (by linarith)
  have hn_mul_bound : (n : ℝ) * (2 * L / √(2 * V)) ≤ 2 := by
    have h1 : 2 * L / √(2 * V) ≤ 2 * L / (L ^ 9 / 8) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs2V_ge
    have h2 : (n : ℝ) * (2 * L / (L ^ 9 / 8)) = 16 / L ^ 2 := by
      rw [← hL6]; field_simp [ne_of_gt hLpos]; ring
    have h3 : 16 / L ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left h1 hn0.le).trans (h2.le.trans h3)
  have hnθ : (n : ℝ) * |θ| ≤ 2 := (mul_le_mul_of_nonneg_left hθ_abs hn0.le).trans hn_mul_bound
  have hnφ : (n : ℝ) * |φ| ≤ 2 := (mul_le_mul_of_nonneg_left hφ_abs hn0.le).trans hn_mul_bound
  have hnψ : (n : ℝ) * |θ + φ| ≤ 2 := (mul_le_mul_of_nonneg_left hψ_abs hn0.le).trans hn_mul_bound
  have hFθ := Fn_pos_and_le_exp n θ (by linarith [Real.pi_gt_three])
  have hFφ := Fn_pos_and_le_exp n φ (by linarith [Real.pi_gt_three])
  have hFψ := Fn_pos_and_le_exp n (θ + φ) (by linarith [Real.pi_gt_three])
  have hsq_sum : V * (θ ^ 2 + φ ^ 2 + (θ + φ) ^ 2) = x ^ 2 + y ^ 2 := by
    rw [hψ_eq]
    dsimp only [θ, φ]
    simp only [div_pow, Real.sq_sqrt (show 0 ≤ 2 * V by positivity)]
    have hV0 : V ≠ 0 := ne_of_gt hVpos
    have hsr30 : √3 ≠ 0 := ne_of_gt hsr3_pos
    field_simp [hV0, hsr30]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  set W := (Real.log (Fn n θ) + V * θ ^ 2) + (Real.log (Fn n φ) + V * φ ^ 2) +
      (Real.log (Fn n (θ + φ)) + V * (θ + φ) ^ 2) with hW_def
  have hW_nonpos : W ≤ 0 := by
    have h1 : Real.log (Fn n θ) ≤ -V * θ ^ 2 := by
      have := Real.log_le_log hFθ.1 hFθ.2; rwa [Real.log_exp] at this
    have h2 : Real.log (Fn n φ) ≤ -V * φ ^ 2 := by
      have := Real.log_le_log hFφ.1 hFφ.2; rwa [Real.log_exp] at this
    have h3 : Real.log (Fn n (θ + φ)) ≤ -V * (θ + φ) ^ 2 := by
      have := Real.log_le_log hFψ.1 hFψ.2; rwa [Real.log_exp] at this
    rw [hW_def]; linarith
  have hFprod : Fn n θ * Fn n φ * Fn n (θ + φ) = Real.exp W * Real.exp (-(x ^ 2 + y ^ 2)) := by
    rw [← Real.exp_add, hW_def, ← hsq_sum]
    have hex :
        (Real.log (Fn n θ) + V * θ ^ 2) + (Real.log (Fn n φ) + V * φ ^ 2) +
          (Real.log (Fn n (θ + φ)) + V * (θ + φ) ^ 2) + -(V * (θ ^ 2 + φ ^ 2 + (θ + φ) ^ 2)) =
        Real.log (Fn n θ) + Real.log (Fn n φ) + Real.log (Fn n (θ + φ)) := by ring
    rw [hex, Real.exp_add, Real.exp_add, Real.exp_log hFθ.1, Real.exp_log hFφ.1, Real.exp_log hFψ.1]
  rw [hFprod, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  set r := x ^ 2 + y ^ 2 with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 2 * L ^ 2 := by
    have : x ^ 2 ≤ L ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxabs 2
    have : y ^ 2 ≤ L ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hyabs 2
    linarith
  have hU_ident : ∀ k : ℕ, 1 ≤ k →
      θ ^ (2 * k) + φ ^ (2 * k) + (θ + φ) ^ (2 * k) =
      ((x / √3 + y) ^ (2 * k) + (x / √3 - y) ^ (2 * k) + (2 * x / √3) ^ (2 * k)) / (2 * V) ^ k := by
    intro k _
    rw [hψ_eq]
    dsimp only [θ, φ]
    simp only [div_pow, show √(2 * V) ^ (2 * k) = (√(2 * V) ^ 2) ^ k by rw [pow_mul],
      Real.sq_sqrt (show 0 ≤ 2 * V by positivity)]
    ring
  set W0 := c2n n * P4 x y + c3n n * P6 x y + c4n n * P8 x y with hW0_def
  have hW0_eq :
      W0 = (-S4 n / 2880 * θ ^ 4 - S6 n / 181440 * θ ^ 6 - S8 n / 9676800 * θ ^ 8) +
        (-S4 n / 2880 * φ ^ 4 - S6 n / 181440 * φ ^ 6 - S8 n / 9676800 * φ ^ 8) +
        (-S4 n / 2880 * (θ + φ) ^ 4 - S6 n / 181440 * (θ + φ) ^ 6 - S8 n / 9676800 * (θ + φ) ^ 8) := by
    rw [hW0_def, ← P4_eq, ← P6_eq, ← P8_eq]
    unfold c2n c3n c4n
    have h2V0 : 2 * Vn n ≠ 0 := by positivity
    have hdiv_cancel : ∀ a b c d : ℝ, d ≠ 0 → a / (b * d) * (c * d) = a / b * c := by
      intro a b c d hd
      rw [← div_div, mul_comm c d, ← mul_assoc, div_mul_cancel₀ _ hd]
    have h4' : (x / √3 + y) ^ 4 + (x / √3 - y) ^ 4 + (2 * x / √3) ^ 4 =
        (θ ^ 4 + φ ^ 4 + (θ + φ) ^ 4) * (2 * Vn n) ^ 2 := by
      have := hU_ident 2 (by omega); norm_num at this; dsimp only [V] at this
      rw [this, div_mul_cancel₀ _ (pow_ne_zero 2 h2V0)]
    have h6' : (x / √3 + y) ^ 6 + (x / √3 - y) ^ 6 + (2 * x / √3) ^ 6 =
        (θ ^ 6 + φ ^ 6 + (θ + φ) ^ 6) * (2 * Vn n) ^ 3 := by
      have := hU_ident 3 (by omega); norm_num at this; dsimp only [V] at this
      rw [this, div_mul_cancel₀ _ (pow_ne_zero 3 h2V0)]
    have h8' : (x / √3 + y) ^ 8 + (x / √3 - y) ^ 8 + (2 * x / √3) ^ 8 =
        (θ ^ 8 + φ ^ 8 + (θ + φ) ^ 8) * (2 * Vn n) ^ 4 := by
      have := hU_ident 4 (by omega); norm_num at this; dsimp only [V] at this
      rw [this, div_mul_cancel₀ _ (pow_ne_zero 4 h2V0)]
    rw [h4', h6', h8',
      hdiv_cancel _ _ _ _ (pow_ne_zero 2 h2V0),
      hdiv_cancel _ _ _ _ (pow_ne_zero 3 h2V0),
      hdiv_cancel _ _ _ _ (pow_ne_zero 4 h2V0)]
    ring
  have htθ := log_Fn_taylor n θ hnθ
  have htφ := log_Fn_taylor n φ hnφ
  have htψ := log_Fn_taylor n (θ + φ) hnψ
  have h10_sum : θ ^ 10 + φ ^ 10 + (θ + φ) ^ 10 ≤ (2 * r) ^ 5 / (2 * V) ^ 5 := by
    have hsq_le : θ ^ 2 + φ ^ 2 + (θ + φ) ^ 2 = 2 * r / (2 * V) := by
      have h2V0 : 2 * V ≠ 0 := by positivity
      field_simp [h2V0]; linarith [hsq_sum]
    have hpow5 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 5 + b ^ 5 + c ^ 5 ≤ (a + b + c) ^ 5 := by
      intro a b c ha hb hc
      have h1 : a ^ 5 + b ^ 5 ≤ (a + b) ^ 5 := by
        have hdiff : (a + b) ^ 5 - (a ^ 5 + b ^ 5) =
            5 * a ^ 4 * b + 10 * a ^ 3 * b ^ 2 + 10 * a ^ 2 * b ^ 3 + 5 * a * b ^ 4 := by ring
        have hnn : 0 ≤ 5 * a ^ 4 * b + 10 * a ^ 3 * b ^ 2 + 10 * a ^ 2 * b ^ 3 + 5 * a * b ^ 4 := by positivity
        linarith
      have h2 : (a + b) ^ 5 + c ^ 5 ≤ ((a + b) + c) ^ 5 := by
        have hab : 0 ≤ a + b := add_nonneg ha hb
        have hdiff : ((a + b) + c) ^ 5 - ((a + b) ^ 5 + c ^ 5) =
            5 * (a + b) ^ 4 * c + 10 * (a + b) ^ 3 * c ^ 2 + 10 * (a + b) ^ 2 * c ^ 3 + 5 * (a + b) * c ^ 4 := by ring
        have hnn : 0 ≤ 5 * (a + b) ^ 4 * c + 10 * (a + b) ^ 3 * c ^ 2 + 10 * (a + b) ^ 2 * c ^ 3 + 5 * (a + b) * c ^ 4 := by positivity
        linarith
      linarith
    have h5 := hpow5 (θ ^ 2) (φ ^ 2) ((θ + φ) ^ 2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    rw [hsq_le] at h5
    rw [show (2 * r / (2 * V)) ^ 5 = (2 * r) ^ 5 / (2 * V) ^ 5 from div_pow _ _ _] at h5
    linarith [show θ ^ 10 = (θ ^ 2) ^ 5 by ring, show φ ^ 10 = (φ ^ 2) ^ 5 by ring,
      show (θ + φ) ^ 10 = ((θ + φ) ^ 2) ^ 5 by ring]
  have hW_sub_W0 : |W - W0| ≤ (2 * 32 * 50 ^ 5 : ℝ) / (n : ℝ) ^ 4 * r ^ 5 := by
    have hre : W - W0 =
        (Real.log (Fn n θ) - (-Vn n * θ ^ 2 - S4 n / 2880 * θ ^ 4 - S6 n / 181440 * θ ^ 6 - S8 n / 9676800 * θ ^ 8)) +
        (Real.log (Fn n φ) - (-Vn n * φ ^ 2 - S4 n / 2880 * φ ^ 4 - S6 n / 181440 * φ ^ 6 - S8 n / 9676800 * φ ^ 8)) +
        (Real.log (Fn n (θ + φ)) - (-Vn n * (θ + φ) ^ 2 - S4 n / 2880 * (θ + φ) ^ 4 - S6 n / 181440 * (θ + φ) ^ 6 - S8 n / 9676800 * (θ + φ) ^ 8)) := by
      rw [hW_def, hW0_eq]; dsimp only [V]; ring
    rw [hre]
    have h2V5 : ((n : ℝ) ^ 3 / 50) ^ 5 ≤ (2 * V) ^ 5 := pow_le_pow_left₀ (by positivity) h2V_lo 5
    have hfrac : 2 * (n : ℝ) ^ 11 * ((2 * r) ^ 5 / (2 * V) ^ 5) ≤ (2 * 32 * 50 ^ 5 : ℝ) / (n : ℝ) ^ 4 * r ^ 5 := by
      have hdiv : (2 * r) ^ 5 / (2 * V) ^ 5 ≤ (2 * r) ^ 5 / ((n : ℝ) ^ 3 / 50) ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2V5
      calc
        2 * (n : ℝ) ^ 11 * ((2 * r) ^ 5 / (2 * V) ^ 5)
          ≤ 2 * (n : ℝ) ^ 11 * ((2 * r) ^ 5 / ((n : ℝ) ^ 3 / 50) ^ 5) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (2 * 32 * 50 ^ 5 : ℝ) / (n : ℝ) ^ 4 * r ^ 5 := by
            field_simp [ne_of_gt hn0]; ring
    calc
      |_ + _ + _| ≤ |_| + |_| + |_| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * (n : ℝ) ^ 11 * θ ^ 10 + 2 * (n : ℝ) ^ 11 * φ ^ 10 + 2 * (n : ℝ) ^ 11 * (θ + φ) ^ 10 :=
          add_le_add (add_le_add htθ htφ) htψ
      _ = 2 * (n : ℝ) ^ 11 * (θ ^ 10 + φ ^ 10 + (θ + φ) ^ 10) := by ring
      _ ≤ 2 * (n : ℝ) ^ 11 * ((2 * r) ^ 5 / (2 * V) ^ 5) :=
          mul_le_mul_of_nonneg_left h10_sum (by positivity)
      _ ≤ (2 * 32 * 50 ^ 5 : ℝ) / (n : ℝ) ^ 4 * r ^ 5 := hfrac
  clear htθ htφ htψ h10_sum hW0_eq hU_ident hFprod hsq_sum hFθ hFφ hFψ hnθ hnφ hnψ
    hn_mul_bound hψ_abs hψ_eq hφ_abs hθ_abs hxabs hyabs hsr3_pos hsr3_ge hs2V_ge h2V_lo hVpos hV
  have hcn := cn_bounds n hn1000
  have hr_div_n : r / (n : ℝ) ≤ 1 / 50 := by
    rw [div_le_iff₀ hn0]
    have hL4 : (100 : ℝ) ≤ L ^ 4 := by
      have : (100 : ℝ) ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hL2_ge 2
      linarith only [this, show (L ^ 2) ^ 2 = L ^ 4 by ring]
    have hL6' : 100 * L ^ 2 ≤ (n : ℝ) := by
      rw [← hL6, show L ^ 6 = L ^ 4 * L ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hL4 (sq_nonneg L)
    linarith only [hr_le, hL6']
  have hr2_div_n : r ^ 2 / (n : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hn0]
    have h1 : r ^ 2 ≤ (2 * L ^ 2) ^ 2 := pow_le_pow_left₀ hr0 hr_le 2
    have h2 : (2 * L ^ 2) ^ 2 = 4 * L ^ 4 := by ring
    have h3 : 4 * L ^ 4 ≤ (n : ℝ) := by
      rw [← hL6, show L ^ 6 = L ^ 2 * L ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL2_ge]) (pow_nonneg hLpos.le 4)
    linarith only [h1, h2, h3]
  have hr3_n3 : r ^ 3 / (n : ℝ) ^ 3 ≤ 8 / (10 ^ 12 : ℝ) := by
    have h1 : r ^ 3 ≤ (2 * L ^ 2) ^ 3 := pow_le_pow_left₀ hr0 hr_le 3
    have h2 : (2 * L ^ 2) ^ 3 = 8 * (n : ℝ) := by rw [← hL6]; ring
    have h3 : 8 * (n : ℝ) / (n : ℝ) ^ 3 = 8 / (n : ℝ) ^ 2 := by field_simp [ne_of_gt hn0]
    have h4 : (10 ^ 12 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 6) hnR 2
      linarith only [this, show ((10 ^ 6 : ℝ) ^ 2) = 10 ^ 12 by norm_num]
    calc
      r ^ 3 / (n : ℝ) ^ 3 ≤ (8 * (n : ℝ)) / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (by linarith only [h1, h2]) (by positivity)
      _ = 8 / (n : ℝ) ^ 2 := h3
      _ ≤ 8 / (10 ^ 12 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
  have hU_abs : |c2n n * P4 x y| ≤ 2 * r ^ 2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (P4_nonneg_and_le x y).1]
    calc
      |c2n n| * P4 x y ≤ (1 / (n : ℝ)) * (2 * r ^ 2) :=
        mul_le_mul hcn.1 (P4_nonneg_and_le x y).2 (P4_nonneg_and_le x y).1 (by positivity)
      _ = 2 * r ^ 2 / (n : ℝ) := by ring
  have hc4P8_abs : |c4n n * P8 x y| ≤ 20 * r ^ 4 / (n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (P8_nonneg_and_le x y).1]
    calc
      |c4n n| * P8 x y ≤ (1 / (n : ℝ) ^ 3) * (20 * r ^ 4) :=
        mul_le_mul hcn.2.2 (P8_nonneg_and_le x y).2 (P8_nonneg_and_le x y).1 (by positivity)
      _ = 20 * r ^ 4 / (n : ℝ) ^ 3 := by ring
  have hVrem_abs : |c3n n * P6 x y + c4n n * P8 x y| ≤ 12 * r ^ 3 / (n : ℝ) ^ 2 := by
    have h1 : |c3n n * P6 x y| ≤ 10 * r ^ 3 / (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (P6_nonneg_and_le x y).1]
      calc
        |c3n n| * P6 x y ≤ (1 / (n : ℝ) ^ 2) * (10 * r ^ 3) :=
          mul_le_mul hcn.2.1 (P6_nonneg_and_le x y).2 (P6_nonneg_and_le x y).1 (by positivity)
        _ = 10 * r ^ 3 / (n : ℝ) ^ 2 := by ring
    have h2 : |c4n n * P8 x y| ≤ 2 * r ^ 3 / (n : ℝ) ^ 2 := by
      have h20 : 20 * r ^ 4 / (n : ℝ) ^ 3 = (20 * (r / (n : ℝ))) * (r ^ 3 / (n : ℝ) ^ 2) := by ring
      have h20le : 20 * (r / (n : ℝ)) ≤ 2 := by linarith only [hr_div_n]
      calc
        |c4n n * P8 x y| ≤ 20 * r ^ 4 / (n : ℝ) ^ 3 := hc4P8_abs
        _ = (20 * (r / (n : ℝ))) * (r ^ 3 / (n : ℝ) ^ 2) := h20
        _ ≤ 2 * (r ^ 3 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h20le (by positivity)
        _ = 2 * r ^ 3 / (n : ℝ) ^ 2 := by ring
    exact (abs_add_le _ _).trans
      (by linarith only [h1, h2, show 10 * r ^ 3 / (n : ℝ) ^ 2 + 2 * r ^ 3 / (n : ℝ) ^ 2 = 12 * r ^ 3 / (n : ℝ) ^ 2 by ring])
  have hQ_diff : (1 + W0 + W0 ^ 2 / 2 + W0 ^ 3 / 6) - Qpoly (c2n n) (c3n n) (c4n n) x y =
      (c2n n * P4 x y) * (c4n n * P8 x y) + (c3n n * P6 x y + c4n n * P8 x y) ^ 2 / 2 +
      (c3n n * P6 x y + c4n n * P8 x y) * ((c2n n * P4 x y) ^ 2 + (c2n n * P4 x y) * W0 + W0 ^ 2) / 6 := by
    unfold Qpoly; rw [hW0_def]; ring
  exact core_exp_perturbation_bound W W0 (c2n n * P4 x y) (c3n n * P6 x y + c4n n * P8 x y)
    (c4n n * P8 x y) (Qpoly (c2n n) (c3n n) (c4n n) x y) r (n : ℝ)
    hnR hr0 hr_div_n hr2_div_n hr3_n3 hW_nonpos hW_sub_W0 (by rw [hW0_def]; ring)
    hU_abs hVrem_abs hc4P8_abs hQ_diff

lemma exp_neg_le_factorial_div (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Real.exp (-t) ≤ (k.factorial : ℝ) / t ^ k := by
  have h := pow_div_factorial_le_exp_nonneg k t ht.le
  rw [Real.exp_neg]
  have he : 0 < Real.exp t := Real.exp_pos t
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have htk : 0 < t ^ k := pow_pos ht k
  rw [inv_eq_one_div, div_le_div_iff₀ he htk, one_mul]
  have h' := (div_le_iff₀ hfac).mp h
  linarith

lemma tail_pointwise_bound (n : ℕ) (hn : 10 ^ 6 ≤ n) (L : ℝ) (hLpos : 0 < L)
    (hL6 : L ^ 6 = (n : ℝ)) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hφ : φ ∈ Set.Icc (-Real.pi) Real.pi)
    (hnot : ¬inCore (Vn n) L θ φ) :
    |Fn n θ * Fn n φ * Fn n (θ + φ)| ≤
      ((21).factorial * (750 : ℝ) ^ 21 + (7).factorial * (4 : ℝ) ^ 7) / (n : ℝ) ^ 7 := by
  have hn1000 : 1000 ≤ n := by omega
  have hn100 : 100 ≤ n := by omega
  have hnR : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hV := Vn_bounds n hn1000
  have hVpos : 0 < Vn n := by linarith [hV.1, show (0 : ℝ) < (n : ℝ) ^ 3 / 100 by positivity]
  have hs3V : √(3 * Vn n / 2) ≤ L ^ 9 / 5 := by
    have hsq : 3 * Vn n / 2 ≤ (L ^ 9 / 5) ^ 2 := by
      have h18 : (L ^ 9 / 5) ^ 2 = (n : ℝ) ^ 3 / 25 := by
        rw [div_pow, show (L ^ 9) ^ 2 = (L ^ 6) ^ 3 by ring, hL6]; norm_num
      linarith [hV.2]
    calc
      √(3 * Vn n / 2) ≤ √((L ^ 9 / 5) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = L ^ 9 / 5 := Real.sqrt_sq (by positivity)
  have hsV : √(Vn n / 2) ≤ L ^ 9 / 5 := by
    have hle : Vn n / 2 ≤ 3 * Vn n / 2 := by linarith
    exact (Real.sqrt_le_sqrt hle).trans hs3V
  have hmax : ∃ α : ℝ, |α| ≤ Real.pi ∧ 2 / L ^ 8 ≤ |α| ∧
      |Fn n θ * Fn n φ * Fn n (θ + φ)| ≤ |Fn n α| := by
    have hcases : L < |√(3 * Vn n / 2) * (θ + φ)| ∨ L < |√(Vn n / 2) * (θ - φ)| := by
      unfold inCore at hnot
      push Not at hnot
      by_cases h1 : L < |√(3 * Vn n / 2) * (θ + φ)|
      · exact Or.inl h1
      · push Not at h1; exact Or.inr (hnot h1)
    have hsum_or_diff : 4 / L ^ 8 ≤ |θ| + |φ| := by
      rcases hcases with h1 | h2
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        have hlt : L < (L ^ 9 / 5) * |θ + φ| :=
          h1.trans_le (mul_le_mul_of_nonneg_right hs3V (abs_nonneg _))
        have hge : 5 / L ^ 8 < |θ + φ| := by
          rw [div_lt_iff₀ (by positivity)]
          have : L ^ 9 / 5 * |θ + φ| = L * (L ^ 8 * |θ + φ|) / 5 := by ring
          nlinarith
        have htri : |θ + φ| ≤ |θ| + |φ| := abs_add_le θ φ
        have : 4 / L ^ 8 ≤ 5 / L ^ 8 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
        have hlt : L < (L ^ 9 / 5) * |θ - φ| :=
          h2.trans_le (mul_le_mul_of_nonneg_right hsV (abs_nonneg _))
        have hge : 5 / L ^ 8 < |θ - φ| := by
          rw [div_lt_iff₀ (by positivity)]
          have : L ^ 9 / 5 * |θ - φ| = L * (L ^ 8 * |θ - φ|) / 5 := by ring
          nlinarith
        have htri : |θ - φ| ≤ |θ| + |φ| := abs_sub θ φ
        have : 4 / L ^ 8 ≤ 5 / L ^ 8 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
    rcases le_or_gt |φ| |θ| with hle | hlt
    · refine ⟨θ, abs_le.mpr hθ, by linarith [show 4 / L ^ 8 = 2 * (2 / L ^ 8) by ring], ?_⟩
      rw [abs_mul, abs_mul]
      calc
        |Fn n θ| * |Fn n φ| * |Fn n (θ + φ)| ≤ |Fn n θ| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_Fn_le_one n φ) (abs_nonneg _))
            (abs_Fn_le_one n (θ + φ)) (abs_nonneg _) (by positivity)
        _ = |Fn n θ| := by ring
    · refine ⟨φ, abs_le.mpr hφ, by linarith [show 4 / L ^ 8 = 2 * (2 / L ^ 8) by ring], ?_⟩
      rw [abs_mul, abs_mul]
      calc
        |Fn n θ| * |Fn n φ| * |Fn n (θ + φ)| ≤ 1 * |Fn n φ| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (abs_Fn_le_one n θ) (abs_nonneg _))
            (abs_Fn_le_one n (θ + φ)) (abs_nonneg _) (by positivity)
        _ = |Fn n φ| := by ring
  rcases hmax with ⟨α, hαpi, hαlo, hFα⟩
  refine hFα.trans ?_
  by_cases hbig : 4 * Real.pi / (n : ℝ) ≤ |α|
  · have h1 := abs_Fn_tail_large n (by omega) α hαpi hbig
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(69 / 100 : ℝ)) := by
      have : Real.exp (69 / 100 : ℝ) ≤ 2 := by
        have hlog2 := Real.log_two_gt_d9
        have : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith
        calc
          Real.exp (69 / 100 : ℝ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr this
          _ = 2 := Real.exp_log (by norm_num)
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) this
    have h2 : (1 / 2 : ℝ) ^ (n / 2) ≤ Real.exp (-((n : ℝ) / 4)) := by
      have hpow : (1 / 2 : ℝ) ^ (n / 2) ≤ (Real.exp (-(69 / 100 : ℝ))) ^ (n / 2) :=
        pow_le_pow_left₀ (by norm_num) hhalf (n / 2)
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have hdiv : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have : n - 1 ≤ 2 * (n / 2) := by omega
        have hc : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
        linarith
      linarith
    have h3 := exp_neg_le_factorial_div 7 ((n : ℝ) / 4) (by positivity)
    have hpow7 : ((n : ℝ) / 4) ^ 7 = (n : ℝ) ^ 7 / (4 : ℝ) ^ 7 := div_pow _ _ _
    rw [hpow7, div_div_eq_mul_div] at h3
    have h4 : ((7).factorial : ℝ) * (4 : ℝ) ^ 7 / (n : ℝ) ^ 7 ≤
        ((21).factorial * (750 : ℝ) ^ 21 + (7).factorial * (4 : ℝ) ^ 7) / (n : ℝ) ^ 7 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [show (0 : ℝ) ≤ (21).factorial * (750 : ℝ) ^ 21 by positivity]
    exact h1.trans (h2.trans (h3.trans h4))
  · push Not at hbig
    have hαpos : 0 < |α| := lt_of_lt_of_le (by positivity) hαlo
    have h1 := abs_Fn_tail_medium n hn100 α hαpos hbig.le
    have harg : L ^ 2 / 750 ≤ (n : ℝ) ^ 3 * α ^ 2 / 3000 := by
      have hα2 : (2 / L ^ 8) ^ 2 ≤ α ^ 2 := by
        rw [← sq_abs α]; exact pow_le_pow_left₀ (by positivity) hαlo 2
      have hmul : (n : ℝ) ^ 3 * (2 / L ^ 8) ^ 2 / 3000 = L ^ 2 / 750 := by
        rw [← hL6]; field_simp [ne_of_gt hLpos]; ring
      rw [← hmul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα2 (by positivity)) (by norm_num)
    have h2 : Real.exp (-((n : ℝ) ^ 3 * α ^ 2 / 3000)) ≤ Real.exp (-(L ^ 2 / 750)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 := exp_neg_le_factorial_div 21 (L ^ 2 / 750) (by positivity)
    have hpow21 : (L ^ 2 / 750) ^ 21 = (n : ℝ) ^ 7 / (750 : ℝ) ^ 21 := by
      rw [div_pow, show (L ^ 2) ^ 21 = (L ^ 6) ^ 7 by ring, hL6]
    rw [hpow21, div_div_eq_mul_div] at h3
    have h4 : ((21).factorial : ℝ) * (750 : ℝ) ^ 21 / (n : ℝ) ^ 7 ≤
        ((21).factorial * (750 : ℝ) ^ 21 + (7).factorial * (4 : ℝ) ^ 7) / (n : ℝ) ^ 7 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [show (0 : ℝ) ≤ (7).factorial * (4 : ℝ) ^ 7 by positivity]
    exact h1.trans (h2.trans (h3.trans h4))

lemma inCore_subset_pi (n : ℕ) (hn : 10 ^ 6 ≤ n) (L : ℝ) (hLpos : 0 < L) (hL6 : L ^ 6 = (n : ℝ)) :
    ∀ θ φ : ℝ, inCore (Vn n) L θ φ → θ ∈ Set.Icc (-Real.pi) Real.pi ∧ φ ∈ Set.Icc (-Real.pi) Real.pi := by
  intro θ φ hc
  have hn1000 : 1000 ≤ n := by omega
  have hnR : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hV := Vn_bounds n hn1000
  have hVpos : 0 < Vn n := by linarith [hV.1, show (0 : ℝ) < (n : ℝ) ^ 3 / 100 by positivity]
  have hL2_ge : (100 : ℝ) ≤ L ^ 2 := by
    by_contra hlt
    push Not at hlt
    have : (L ^ 2) ^ 3 < (100 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by omega)
    have hcube : (L ^ 2) ^ 3 = (n : ℝ) := by rw [← hL6]; ring
    linarith
  have hsV_ge : L ^ 9 / 16 ≤ √(Vn n / 2) := by
    have hsq : (L ^ 9 / 16) ^ 2 ≤ Vn n / 2 := by
      have h18 : (L ^ 9 / 16) ^ 2 = (n : ℝ) ^ 3 / 256 := by
        rw [div_pow, show (L ^ 9) ^ 2 = (L ^ 6) ^ 3 by ring, hL6]; norm_num
      linarith [hV.1]
    calc
      L ^ 9 / 16 = √((L ^ 9 / 16) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(Vn n / 2) := Real.sqrt_le_sqrt hsq
  have hs3V_ge : L ^ 9 / 16 ≤ √(3 * Vn n / 2) :=
    hsV_ge.trans (Real.sqrt_le_sqrt (by linarith))
  have hsum : |θ + φ| ≤ 16 / L ^ 8 := by
    have h1 := hc.1
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    have h2 : (L ^ 9 / 16) * |θ + φ| ≤ L :=
      (mul_le_mul_of_nonneg_right hs3V_ge (abs_nonneg _)).trans h1
    rw [le_div_iff₀ (by positivity)]
    have : L ^ 9 / 16 * |θ + φ| = L * (|θ + φ| * L ^ 8) / 16 := by ring
    nlinarith
  have hdiff : |θ - φ| ≤ 16 / L ^ 8 := by
    have h1 := hc.2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    have h2 : (L ^ 9 / 16) * |θ - φ| ≤ L :=
      (mul_le_mul_of_nonneg_right hsV_ge (abs_nonneg _)).trans h1
    rw [le_div_iff₀ (by positivity)]
    have : L ^ 9 / 16 * |θ - φ| = L * (|θ - φ| * L ^ 8) / 16 := by ring
    nlinarith
  have h16 : 16 / L ^ 8 ≤ Real.pi := by
    have hL8 : 16 ≤ L ^ 8 := by
      have : (100 : ℝ) ^ 4 ≤ (L ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2_ge 4
      linarith [show (L ^ 2) ^ 4 = L ^ 8 by ring]
    have h1 : 16 / L ^ 8 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL8
    linarith [Real.pi_gt_three]
  have hθ_abs : |θ| ≤ Real.pi := by
    have h2θ : 2 * θ = (θ + φ) + (θ - φ) := by ring
    have h2a : 2 * |θ| ≤ |θ + φ| + |θ - φ| := by
      have := abs_add_le (θ + φ) (θ - φ)
      rw [← h2θ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      exact this
    linarith
  have hφ_abs : |φ| ≤ Real.pi := by
    have h2φ : 2 * φ = (θ + φ) - (θ - φ) := by ring
    have h2a : 2 * |φ| ≤ |θ + φ| + |θ - φ| := by
      have := abs_sub (θ + φ) (θ - φ)
      rw [← h2φ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      exact this
    linarith
  exact ⟨abs_le.mp hθ_abs, abs_le.mp hφ_abs⟩

lemma box_int_one_add_r8_le (L : ℝ) :
    intBox L (fun x y => (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) ≤
      I1 0 * I1 0 + 256 * (I1 8 * I1 0) + 256 * (I1 0 * I1 8) := by
  have hpt : ∀ x y : ℝ,
      (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2)) ≤
      monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y := by
    intro x y
    unfold monom2d
    have hr8 : (x ^ 2 + y ^ 2) ^ 8 ≤ 256 * x ^ 16 + 256 * y ^ 16 := by
      rcases le_or_gt (x ^ 2) (y ^ 2) with hle | hlt
      · have h1 : (x ^ 2 + y ^ 2) ^ 8 ≤ (2 * y ^ 2) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 8
        have h2 : (2 * y ^ 2) ^ 8 = 256 * y ^ 16 := by ring
        linarith [show 0 ≤ 256 * x ^ 16 by positivity]
      · have h1 : (x ^ 2 + y ^ 2) ^ 8 ≤ (2 * x ^ 2) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 8
        have h2 : (2 * x ^ 2) ^ 8 = 256 * x ^ 16 := by ring
        linarith [show 0 ≤ 256 * y ^ 16 by positivity]
    have hexp : 0 ≤ Real.exp (-(x ^ 2 + y ^ 2)) := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right (show 1 + (x ^ 2 + y ^ 2) ^ 8 ≤ 1 + 256 * x ^ 16 + 256 * y ^ 16 by linarith) hexp
    have hrhs : (1 + 256 * x ^ 16 + 256 * y ^ 16) * Real.exp (-(x ^ 2 + y ^ 2)) =
        x ^ (2 * 0) * y ^ (2 * 0) * Real.exp (-(x ^ 2 + y ^ 2)) +
        256 * (x ^ (2 * 8) * y ^ (2 * 0) * Real.exp (-(x ^ 2 + y ^ 2))) +
        256 * (x ^ (2 * 0) * y ^ (2 * 8) * Real.exp (-(x ^ 2 + y ^ 2))) := by ring
    linarith
  have hle : intBox L (fun x y => (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) ≤
      intBox L (fun x y => monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y) := by
    unfold intBox
    have hinner : ∀ x : ℝ,
        (∫ y in Set.Icc (-L) L, (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) ≤
        (∫ y in Set.Icc (-L) L, (monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y)) := by
      intro x
      apply setIntegral_mono_on
      · exact (by fun_prop : Continuous (fun y : ℝ => (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2)))).continuousOn.integrableOn_Icc
      · exact (by unfold monom2d; fun_prop : Continuous (fun y : ℝ => monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y)).continuousOn.integrableOn_Icc
      · exact measurableSet_Icc
      · intro y _; exact hpt x y
    apply setIntegral_mono_on
    · -- integrability of outer integral of continuous function on compact box
      have hh : Continuous (Function.uncurry fun x y : ℝ => (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) := by
        unfold Function.uncurry; fun_prop
      have hK : IsCompact (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
      have hfin : volume (Set.Icc (-L) L) < ⊤ := by simp
      refine (integrableOn_const (C := max B 0 * (volume (Set.Icc (-L) L)).toReal) (hs := hfin.ne)).mono'
        (hh.aestronglyMeasurable.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      calc
        ‖∫ y in Set.Icc (-L) L, (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))‖
          ≤ ∫ y in Set.Icc (-L) L, ‖(1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y in Set.Icc (-L) L, max B 0 := by
            apply setIntegral_mono_on
            · exact (by fun_prop : Continuous (fun y : ℝ => ‖(1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))‖)).continuousOn.integrableOn_Icc
            · exact integrableOn_const (hs := hfin.ne)
            · exact measurableSet_Icc
            · intro y hy; exact (hB (x, y) ⟨hx, hy⟩).trans (le_max_left B 0)
        _ = max B 0 * (volume (Set.Icc (-L) L)).toReal := by simp [Measure.real, mul_comm]
    · have hh : Continuous (Function.uncurry fun x y : ℝ =>
          monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y) := by
        unfold Function.uncurry monom2d; fun_prop
      have hK : IsCompact (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
      have hfin : volume (Set.Icc (-L) L) < ⊤ := by simp
      refine (integrableOn_const (C := max B 0 * (volume (Set.Icc (-L) L)).toReal) (hs := hfin.ne)).mono'
        (hh.aestronglyMeasurable.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      calc
        ‖∫ y in Set.Icc (-L) L, (monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y)‖
          ≤ ∫ y in Set.Icc (-L) L, ‖monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y in Set.Icc (-L) L, max B 0 := by
            apply setIntegral_mono_on
            · exact (by unfold monom2d; fun_prop : Continuous (fun y : ℝ => ‖monom2d 0 0 x y + 256 * monom2d 8 0 x y + 256 * monom2d 0 8 x y‖)).continuousOn.integrableOn_Icc
            · exact integrableOn_const (hs := hfin.ne)
            · exact measurableSet_Icc
            · intro y hy; exact (hB (x, y) ⟨hx, hy⟩).trans (le_max_left B 0)
        _ = max B 0 * (volume (Set.Icc (-L) L)).toReal := by simp [Measure.real, mul_comm]
    · exact measurableSet_Icc
    · intro x _; exact hinner x
  rw [intBox_add L _ _ (by unfold monom2d; fun_prop) (by unfold monom2d; fun_prop),
      intBox_add L _ _ (by unfold monom2d; fun_prop) (by unfold monom2d; fun_prop),
      intBox_const_mul, intBox_const_mul, intBox_monom2d, intBox_monom2d, intBox_monom2d] at hle
  have h00 := I1Box_nonneg_and_le 0 L
  have h80 := I1Box_nonneg_and_le 8 L
  have hm00 : I1Box 0 L * I1Box 0 L ≤ I1 0 * I1 0 := mul_le_mul h00.2 h00.2 h00.1 (I1_nonneg 0)
  have hm80 : I1Box 8 L * I1Box 0 L ≤ I1 8 * I1 0 := mul_le_mul h80.2 h00.2 h00.1 (I1_nonneg 8)
  have hm08 : I1Box 0 L * I1Box 8 L ≤ I1 0 * I1 8 := mul_le_mul h00.2 h80.2 h80.1 (I1_nonneg 0)
  linarith

lemma abs_Fn_triple_le_one (n : ℕ) (θ φ : ℝ) :
    |Fn n θ * Fn n φ * Fn n (θ + φ)| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have h1 : |Fn n θ| * |Fn n φ| ≤ 1 := by
    calc |Fn n θ| * |Fn n φ| ≤ 1 * 1 :=
          mul_le_mul (abs_Fn_le_one n θ) (abs_Fn_le_one n φ) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc |Fn n θ| * |Fn n φ| * |Fn n (θ + φ)| ≤ 1 * 1 :=
        mul_le_mul h1 (abs_Fn_le_one n (θ + φ)) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma Fn_triple_continuous (n : ℕ) :
    Continuous (Function.uncurry fun θ φ : ℝ => Fn n θ * Fn n φ * Fn n (θ + φ)) := by
  unfold Function.uncurry
  exact (((Fn_continuous n).comp continuous_fst).mul
    ((Fn_continuous n).comp continuous_snd)).mul
    ((Fn_continuous n).comp (continuous_fst.add continuous_snd))

lemma inCore_measurableSet (V L : ℝ) :
    MeasurableSet {p : ℝ × ℝ | inCore V L p.1 p.2} := by
  have h1 : Continuous (fun p : ℝ × ℝ => |√(3 * V / 2) * (p.1 + p.2)|) := by fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ => |√(V / 2) * (p.1 - p.2)|) := by fun_prop
  exact (isClosed_le h1 continuous_const).measurableSet.inter
    (isClosed_le h2 continuous_const).measurableSet

lemma integral_split_core_tail (n : ℕ) (L : ℝ) :
    (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
      Fn n θ * Fn n φ * Fn n (θ + φ)) =
    (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
      if inCore (Vn n) L θ φ then Fn n θ * Fn n φ * Fn n (θ + φ) else 0) +
    (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
      if inCore (Vn n) L θ φ then 0 else Fn n θ * Fn n φ * Fn n (θ + φ)) := by
  let g : ℝ → ℝ → ℝ := fun θ φ => Fn n θ * Fn n φ * Fn n (θ + φ)
  have hg_cont : Continuous (Function.uncurry g) := Fn_triple_continuous n
  have hcore_meas : MeasurableSet {p : ℝ × ℝ | inCore (Vn n) L p.1 p.2} := inCore_measurableSet (Vn n) L
  have hfin : volume (Set.Icc (-Real.pi) Real.pi) < ⊤ := by simp
  have hinner_int1 : ∀ θ : ℝ, IntegrableOn (fun φ => if inCore (Vn n) L θ φ then g θ φ else 0) (Set.Icc (-Real.pi) Real.pi) := by
    intro θ
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).mono' ?_ (ae_of_all _ fun φ => ?_)
    · have hmeas_p : MeasurableSet {φ : ℝ | inCore (Vn n) L θ φ} :=
        (continuous_const.prodMk continuous_id).measurable hcore_meas
      exact (Measurable.ite hmeas_p
        (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable measurable_const).aestronglyMeasurable
    · split_ifs
      · rw [Real.norm_eq_abs]; exact abs_Fn_triple_le_one n θ φ
      · simp
  have hinner_int2 : ∀ θ : ℝ, IntegrableOn (fun φ => if inCore (Vn n) L θ φ then 0 else g θ φ) (Set.Icc (-Real.pi) Real.pi) := by
    intro θ
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).mono' ?_ (ae_of_all _ fun φ => ?_)
    · have hmeas_p : MeasurableSet {φ : ℝ | inCore (Vn n) L θ φ} :=
        (continuous_const.prodMk continuous_id).measurable hcore_meas
      exact (Measurable.ite hmeas_p measurable_const
        (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
    · split_ifs
      · simp
      · rw [Real.norm_eq_abs]; exact abs_Fn_triple_le_one n θ φ
  have hinner : ∀ θ : ℝ,
      (∫ φ in Set.Icc (-Real.pi) Real.pi, g θ φ) =
      (∫ φ in Set.Icc (-Real.pi) Real.pi, if inCore (Vn n) L θ φ then g θ φ else 0) +
      (∫ φ in Set.Icc (-Real.pi) Real.pi, if inCore (Vn n) L θ φ then 0 else g θ φ) := by
    intro θ
    rw [← integral_add (hinner_int1 θ) (hinner_int2 θ)]
    congr 1; ext φ; split_ifs <;> ring
  change (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi, g θ φ) = _
  simp_rw [hinner]
  have houter1 : IntegrableOn (fun θ => ∫ φ in Set.Icc (-Real.pi) Real.pi,
      if inCore (Vn n) L θ φ then g θ φ else 0) (Set.Icc (-Real.pi) Real.pi) := by
    have hm1 : Measurable (Function.uncurry fun θ φ => if inCore (Vn n) L θ φ then g θ φ else 0) :=
      Measurable.ite hcore_meas hg_cont.measurable measurable_const
    refine (integrableOn_const (C := (volume (Set.Icc (-Real.pi) Real.pi)).toReal) (hs := hfin.ne)).mono'
      (hm1.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun θ => ?_)
    calc
      ‖∫ φ in Set.Icc (-Real.pi) Real.pi, if inCore (Vn n) L θ φ then g θ φ else 0‖
        ≤ ∫ φ in Set.Icc (-Real.pi) Real.pi, ‖if inCore (Vn n) L θ φ then g θ φ else 0‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _φ in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) := by
          apply setIntegral_mono_on (hinner_int1 θ).norm (integrableOn_const (hs := hfin.ne)) measurableSet_Icc
          intro φ _
          split_ifs
          · rw [Real.norm_eq_abs]; exact abs_Fn_triple_le_one n θ φ
          · simp
      _ = (volume (Set.Icc (-Real.pi) Real.pi)).toReal := by simp [Measure.real]
  have houter2 : IntegrableOn (fun θ => ∫ φ in Set.Icc (-Real.pi) Real.pi,
      if inCore (Vn n) L θ φ then 0 else g θ φ) (Set.Icc (-Real.pi) Real.pi) := by
    have hm2 : Measurable (Function.uncurry fun θ φ => if inCore (Vn n) L θ φ then 0 else g θ φ) :=
      Measurable.ite hcore_meas measurable_const hg_cont.measurable
    refine (integrableOn_const (C := (volume (Set.Icc (-Real.pi) Real.pi)).toReal) (hs := hfin.ne)).mono'
      (hm2.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun θ => ?_)
    calc
      ‖∫ φ in Set.Icc (-Real.pi) Real.pi, if inCore (Vn n) L θ φ then 0 else g θ φ‖
        ≤ ∫ φ in Set.Icc (-Real.pi) Real.pi, ‖if inCore (Vn n) L θ φ then 0 else g θ φ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _φ in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) := by
          apply setIntegral_mono_on (hinner_int2 θ).norm (integrableOn_const (hs := hfin.ne)) measurableSet_Icc
          intro φ _
          split_ifs
          · simp
          · rw [Real.norm_eq_abs]; exact abs_Fn_triple_le_one n θ φ
      _ = (volume (Set.Icc (-Real.pi) Real.pi)).toReal := by simp [Measure.real]
  exact integral_add houter1 houter2

lemma tail_integral_bound (n : ℕ) (hn : 10 ^ 6 ≤ n) (L : ℝ) (hLpos : 0 < L)
    (hL6 : L ^ 6 = (n : ℝ)) :
    |((n : ℝ) ^ 3 / (24 * Real.pi * √3)) *
      (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        if inCore (Vn n) L θ φ then 0 else Fn n θ * Fn n φ * Fn n (θ + φ))| ≤
    (1 / (6 * √3)) * Real.pi * ((21).factorial * (750 : ℝ) ^ 21 + (7).factorial * (4 : ℝ) ^ 7) / (n : ℝ) ^ 4 := by
  let g : ℝ → ℝ → ℝ := fun θ φ => Fn n θ * Fn n φ * Fn n (θ + φ)
  let Ctail : ℝ := (21).factorial * (750 : ℝ) ^ 21 + (7).factorial * (4 : ℝ) ^ 7
  have hg_cont : Continuous (Function.uncurry g) := Fn_triple_continuous n
  have hcore_meas : MeasurableSet {p : ℝ × ℝ | inCore (Vn n) L p.1 p.2} := inCore_measurableSet (Vn n) L
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [abs_mul, abs_of_pos (by positivity)]
  have hfin : volume (Set.Icc (-Real.pi) Real.pi) < ⊤ := by simp
  have hvol : (volume (Set.Icc (-Real.pi) Real.pi)).toReal = 2 * Real.pi := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  have hinner_tail_norm : ∀ θ : ℝ,
      IntegrableOn (fun φ => ‖if inCore (Vn n) L θ φ then 0 else g θ φ‖) (Set.Icc (-Real.pi) Real.pi) := by
    intro θ
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).mono' ?_ (ae_of_all _ fun φ => ?_)
    · have hmp : MeasurableSet {φ : ℝ | inCore (Vn n) L θ φ} :=
        (continuous_const.prodMk continuous_id).measurable hcore_meas
      exact (Measurable.ite hmp measurable_const
        (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable).norm.aestronglyMeasurable
    · rw [norm_norm]
      split_ifs
      · simp
      · rw [Real.norm_eq_abs]; exact abs_Fn_triple_le_one n θ φ
  have hint_le :
      |∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
        if inCore (Vn n) L θ φ then 0 else g θ φ| ≤
      (2 * Real.pi) ^ 2 * (Ctail / (n : ℝ) ^ 7) := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
          if inCore (Vn n) L θ φ then 0 else g θ φ‖
        ≤ ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖∫ φ in Set.Icc (-Real.pi) Real.pi,
            if inCore (Vn n) L θ φ then 0 else g θ φ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ in Set.Icc (-Real.pi) Real.pi, (2 * Real.pi) * (Ctail / (n : ℝ) ^ 7) := by
          apply setIntegral_mono_on
          · have hm2 : Measurable (Function.uncurry fun θ φ => if inCore (Vn n) L θ φ then 0 else g θ φ) :=
              Measurable.ite hcore_meas measurable_const hg_cont.measurable
            refine (integrableOn_const (C := (volume (Set.Icc (-Real.pi) Real.pi)).toReal) (hs := hfin.ne)).mono'
              (hm2.aestronglyMeasurable.integral_prod_right'.norm) (ae_of_all _ fun θ => ?_)
            rw [norm_norm]
            calc
              ‖∫ φ in Set.Icc (-Real.pi) Real.pi, if inCore (Vn n) L θ φ then 0 else g θ φ‖
                ≤ ∫ φ in Set.Icc (-Real.pi) Real.pi, ‖if inCore (Vn n) L θ φ then 0 else g θ φ‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _φ in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) := by
                  apply setIntegral_mono_on (hinner_tail_norm θ) (integrableOn_const (hs := hfin.ne)) measurableSet_Icc
                  intro φ _
                  split_ifs
                  · simp
                  · rw [Real.norm_eq_abs]; exact abs_Fn_triple_le_one n θ φ
              _ = (volume (Set.Icc (-Real.pi) Real.pi)).toReal := by simp [Measure.real]
          · exact integrableOn_const (hs := hfin.ne)
          · exact measurableSet_Icc
          · intro θ hθ
            calc
              ‖∫ φ in Set.Icc (-Real.pi) Real.pi, if inCore (Vn n) L θ φ then 0 else g θ φ‖
                ≤ ∫ φ in Set.Icc (-Real.pi) Real.pi, ‖if inCore (Vn n) L θ φ then 0 else g θ φ‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _φ in Set.Icc (-Real.pi) Real.pi, Ctail / (n : ℝ) ^ 7 := by
                  apply setIntegral_mono_on (hinner_tail_norm θ) (integrableOn_const (hs := hfin.ne)) measurableSet_Icc
                  intro φ hφ
                  split_ifs with hc
                  · simp only [norm_zero]; positivity
                  · rw [Real.norm_eq_abs]
                    exact tail_pointwise_bound n hn L hLpos hL6 θ φ hθ hφ hc
              _ = (2 * Real.pi) * (Ctail / (n : ℝ) ^ 7) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
      _ = (2 * Real.pi) ^ 2 * (Ctail / (n : ℝ) ^ 7) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]; ring
  calc
    ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) * |_|
      ≤ ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) * ((2 * Real.pi) ^ 2 * (Ctail / (n : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (1 / (6 * √3)) * Real.pi * Ctail / (n : ℝ) ^ 4 := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hsr30 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hpi0, hsr30, ne_of_gt hn0]; ring

lemma core_integral_diff_bound (n : ℕ) (hn : 10 ^ 6 ≤ n) (L : ℝ) (hLpos : 0 < L)
    (hL6 : L ^ 6 = (n : ℝ)) :
    let g : ℝ → ℝ → ℝ := fun θ φ => Fn n θ * Fn n φ * Fn n (θ + φ)
    |intBox L (fun x y => g ((x / √3 + y) / √(2 * Vn n)) ((x / √3 - y) / √(2 * Vn n))) -
      intBox L (fun x y => Qpoly (c2n n) (c3n n) (c4n n) x y * Real.exp (-(x ^ 2 + y ^ 2)))| ≤
    (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (I1 0 * I1 0 + 256 * (I1 8 * I1 0) + 256 * (I1 0 * I1 8)) := by
  intro g
  let fcore : ℝ → ℝ → ℝ := fun x y => g ((x / √3 + y) / √(2 * Vn n)) ((x / √3 - y) / √(2 * Vn n))
  let fQ : ℝ → ℝ → ℝ := fun x y => Qpoly (c2n n) (c3n n) (c4n n) x y * Real.exp (-(x ^ 2 + y ^ 2))
  have hg_cont : Continuous (Function.uncurry g) := Fn_triple_continuous n
  have hfcore_cont : Continuous (Function.uncurry fcore) := by
    have hmap : Continuous (fun p : ℝ × ℝ => ((p.1 / √3 + p.2) / √(2 * Vn n), (p.1 / √3 - p.2) / √(2 * Vn n))) :=
      (((continuous_fst.div_const √3).add continuous_snd).div_const √(2 * Vn n)).prodMk
        (((continuous_fst.div_const √3).sub continuous_snd).div_const √(2 * Vn n))
    convert hg_cont.comp hmap using 1
    ext ⟨x, y⟩
    rfl
  have hfQ_cont : Continuous (Function.uncurry fQ) := by
    have hP4c : Continuous (fun p : ℝ × ℝ => P4 p.1 p.2) := by unfold P4; fun_prop
    have hP6c : Continuous (fun p : ℝ × ℝ => P6 p.1 p.2) := by unfold P6; fun_prop
    have hP8c : Continuous (fun p : ℝ × ℝ => P8 p.1 p.2) := by unfold P8; fun_prop
    have hQc : Continuous (fun p : ℝ × ℝ => Qpoly (c2n n) (c3n n) (c4n n) p.1 p.2) := by
      unfold Qpoly
      exact (((((continuous_const.add (continuous_const.mul hP4c)).add (continuous_const.mul hP6c)).add
        (continuous_const.mul hP8c)).add (continuous_const.mul (hP4c.pow 2))).add
        ((continuous_const.mul hP4c).mul hP6c)).add (continuous_const.mul (hP4c.pow 3))
    convert hQc.mul (Real.continuous_exp.comp (((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg)) using 1
    ext ⟨x, y⟩
    rfl
  have hdiff_cont : Continuous (Function.uncurry fun x y => fcore x y - fQ x y) := by
    convert hfcore_cont.sub hfQ_cont using 1
    ext ⟨x, y⟩
    rfl
  have hsub : intBox L fcore - intBox L fQ = intBox L (fun x y => fcore x y - fQ x y) := by
    have h1 := intBox_add L (fun x y => fcore x y - fQ x y) fQ hdiff_cont hfQ_cont
    have h2 : (fun x y => fcore x y - fQ x y + fQ x y) = fcore := by ext x y; ring
    rw [h2] at h1
    linarith
  change |intBox L fcore - intBox L fQ| ≤ _
  rw [hsub]
  unfold intBox
  have hfin : volume (Set.Icc (-L) L) < ⊤ := by simp
  have hbound_cont : Continuous (Function.uncurry fun x y =>
      (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) := by
    unfold Function.uncurry; fun_prop
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ x in Set.Icc (-L) L, ∫ y in Set.Icc (-L) L, (fcore x y - fQ x y)‖
      ≤ ∫ x in Set.Icc (-L) L, ‖∫ y in Set.Icc (-L) L, (fcore x y - fQ x y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Icc (-L) L, ∫ y in Set.Icc (-L) L,
          (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2)) := by
        apply setIntegral_mono_on
        · have hK : IsCompact (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
          obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hdiff_cont.continuousOn
          refine (integrableOn_const (C := max B 0 * (volume (Set.Icc (-L) L)).toReal) (hs := hfin.ne)).mono'
            (hdiff_cont.aestronglyMeasurable.integral_prod_right'.norm) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [norm_norm]
          calc
            ‖∫ y in Set.Icc (-L) L, (fcore x y - fQ x y)‖
              ≤ ∫ y in Set.Icc (-L) L, ‖fcore x y - fQ x y‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ _y in Set.Icc (-L) L, max B 0 := by
                apply setIntegral_mono_on
                · exact (hdiff_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_Icc
                · exact integrableOn_const (hs := hfin.ne)
                · exact measurableSet_Icc
                · intro y hy; exact (hB (x, y) ⟨hx, hy⟩).trans (le_max_left B 0)
            _ = max B 0 * (volume (Set.Icc (-L) L)).toReal := by simp [Measure.real, mul_comm]
        · have hK : IsCompact (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
          obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hbound_cont.continuousOn
          refine (integrableOn_const (C := max B 0 * (volume (Set.Icc (-L) L)).toReal) (hs := hfin.ne)).mono'
            (hbound_cont.aestronglyMeasurable.integral_prod_right') ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          calc
            ‖∫ y in Set.Icc (-L) L, (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))‖
              ≤ ∫ y in Set.Icc (-L) L, ‖(10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _y in Set.Icc (-L) L, max B 0 := by
                apply setIntegral_mono_on
                · exact (hbound_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_Icc
                · exact integrableOn_const (hs := hfin.ne)
                · exact measurableSet_Icc
                · intro y hy; exact (hB (x, y) ⟨hx, hy⟩).trans (le_max_left B 0)
            _ = max B 0 * (volume (Set.Icc (-L) L)).toReal := by simp [Measure.real, mul_comm]
        · exact measurableSet_Icc
        · intro x hx
          calc
            ‖∫ y in Set.Icc (-L) L, (fcore x y - fQ x y)‖
              ≤ ∫ y in Set.Icc (-L) L, ‖fcore x y - fQ x y‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ y in Set.Icc (-L) L,
                  (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2)) := by
                apply setIntegral_mono_on
                · exact (hdiff_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_Icc
                · exact (hbound_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc
                · exact measurableSet_Icc
                · intro y hy
                  rw [Real.norm_eq_abs]
                  exact core_integrand_error_bound n hn L hLpos hL6 x y hx hy
    _ = (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 *
          intBox L (fun x y => (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) := by
        unfold intBox
        have : ∀ x : ℝ, (∫ y in Set.Icc (-L) L,
            (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) =
            (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (∫ y in Set.Icc (-L) L,
              (1 + (x ^ 2 + y ^ 2) ^ 8) * Real.exp (-(x ^ 2 + y ^ 2))) := by
          intro x
          rw [← integral_const_mul]
          congr 1; ext y; ring
        simp_rw [this, integral_const_mul]
    _ ≤ (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * (I1 0 * I1 0 + 256 * (I1 8 * I1 0) + 256 * (I1 0 * I1 8)) :=
        mul_le_mul_of_nonneg_left (box_int_one_add_r8_le L) (by positivity)

lemma ratio_sub_target_O_n4 :
    ∃ C : ℝ, ∀ n : ℕ, 10 ^ 6 ≤ n →
      |(OMA.S_oeis_a380274.a n : ℝ) /
          (6 * Real.sqrt 3 / Real.pi * ((n.factorial : ℝ) ^ 3) / (n : ℝ) ^ 3) -
        (1 - 93 / (50 * (n : ℝ)) + 657703 / (122500 * (n : ℝ) ^ 2) -
          18214629 / (1225000 * (n : ℝ) ^ 3))| ≤ C / (n : ℝ) ^ 4 := by
  rcases Qpoly_box_integral_approx with ⟨Cq, hCq, hQbox⟩
  let M8 := I1 0 * I1 0 + 256 * (I1 8 * I1 0) + 256 * (I1 0 * I1 8)
  have hM8 : 0 ≤ M8 := by
    have := I1_nonneg 0; have := I1_nonneg 8; positivity
  let Ctail := ((21).factorial * (750 : ℝ) ^ 21 + (7).factorial * (4 : ℝ) ^ 7)
  let Ctot := (1 / (6 * √3)) * Real.pi * Ctail +
      (2 / Real.pi) * (10 ^ 13 : ℝ) * M8 +
      (2 / Real.pi) * Cq * ((12).factorial * (2 : ℝ) ^ 12) +
      (10 ^ 8 : ℝ)
  refine ⟨Ctot, fun n hn => ?_⟩
  have hn1000 : 1000 ≤ n := by omega
  have hnR : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hV := Vn_bounds n hn1000
  have hVpos : 0 < Vn n := by linarith [hV.1, show (0 : ℝ) < (n : ℝ) ^ 3 / 100 by positivity]
  let L : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)
  have hLpos : 0 < L := Real.rpow_pos_of_pos hn0 (1 / 6 : ℝ)
  have hL6 : L ^ 6 = (n : ℝ) := by
    dsimp only [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  -- Rewrite LHS ratio using 2D Parseval formula
  have hparseval := a_div_factorial_cube_eq_integral n
  have hscale_lhs :
      (OMA.S_oeis_a380274.a n : ℝ) /
        (6 * Real.sqrt 3 / Real.pi * ((n.factorial : ℝ) ^ 3) / (n : ℝ) ^ 3) =
      ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) *
        ∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
          Fn n θ * Fn n φ * Fn n (θ + φ) := by
    have hfac0 : (n.factorial : ℝ) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsr30 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hrewrite :
        (OMA.S_oeis_a380274.a n : ℝ) /
          (6 * Real.sqrt 3 / Real.pi * ((n.factorial : ℝ) ^ 3) / (n : ℝ) ^ 3) =
        ((OMA.S_oeis_a380274.a n : ℝ) / ((n.factorial : ℝ) ^ 3)) *
          ((n : ℝ) ^ 3 * Real.pi / (6 * √3)) := by
      field_simp [hfac0, hpi0, hsr30, ne_of_gt hn0]
    rw [hrewrite, hparseval]
    have hi1 : ∀ θ : ℝ,
        ∫ φ in (-Real.pi)..Real.pi, Fn n θ * Fn n φ * Fn n (θ + φ) =
        ∫ φ in Set.Icc (-Real.pi) Real.pi, Fn n θ * Fn n φ * Fn n (θ + φ) := by
      intro θ
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Icc_eq_integral_Ioc.symm]
    simp_rw [hi1]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Icc_eq_integral_Ioc.symm]
    have hconst : (1 / (4 * Real.pi ^ 2)) * ((n : ℝ) ^ 3 * Real.pi / (6 * √3)) =
        (n : ℝ) ^ 3 / (24 * Real.pi * √3) := by
      field_simp [hpi0, hsr30]; ring
    calc
      (1 / (4 * Real.pi ^ 2) * ∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
          Fn n θ * Fn n φ * Fn n (θ + φ)) * ((n : ℝ) ^ 3 * Real.pi / (6 * √3))
        = ((1 / (4 * Real.pi ^ 2)) * ((n : ℝ) ^ 3 * Real.pi / (6 * √3))) *
          ∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
            Fn n θ * Fn n φ * Fn n (θ + φ) := by ring
      _ = ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) *
          ∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
            Fn n θ * Fn n φ * Fn n (θ + φ) := by rw [hconst]
  rw [hscale_lhs, integral_split_core_tail n L, mul_add]
  let g : ℝ → ℝ → ℝ := fun θ φ => Fn n θ * Fn n φ * Fn n (θ + φ)
  have hcov := core_change_of_variables (Vn n) L hVpos hLpos g (Fn_triple_continuous n) (inCore_subset_pi n hn L hLpos hL6)
  rw [hcov]
  have hpref : ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) * (1 / (√3 * Vn n)) =
      ((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi := by
    have hsr3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h1 : (24 * Real.pi * √3) * (√3 * Vn n) = 72 * Vn n * Real.pi := by
      calc (24 * Real.pi * √3) * (√3 * Vn n) = 24 * (√3 * √3) * Vn n * Real.pi := by ring
        _ = 24 * 3 * Vn n * Real.pi := by rw [hsr3]
        _ = 72 * Vn n * Real.pi := by ring
    rw [div_mul_div_comm, mul_one, h1, div_div]
  rw [← mul_assoc, hpref]
  have htail_term := tail_integral_bound n hn L hLpos hL6
  let fcore : ℝ → ℝ → ℝ := fun x y => g ((x / √3 + y) / √(2 * Vn n)) ((x / √3 - y) / √(2 * Vn n))
  let fQ : ℝ → ℝ → ℝ := fun x y => Qpoly (c2n n) (c3n n) (c4n n) x y * Real.exp (-(x ^ 2 + y ^ 2))
  have hcore_diff : |intBox L fcore - intBox L fQ| ≤ (10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * M8 :=
    core_integral_diff_bound n hn L hLpos hL6
  -- Combine core difference, Qbox approximation, rational error, and tail bound
  have hcn := cn_bounds n hn1000
  have hc2_1 : |c2n n| ≤ 1 := hcn.1.trans (by rw [div_le_one hn0]; linarith)
  have hc3_1 : |c3n n| ≤ 1 := hcn.2.1.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
  have hc4_1 : |c4n n| ≤ 1 := hcn.2.2.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
  have hQb := hQbox (c2n n) (c3n n) (c4n n) L hc2_1 hc3_1 hc4_1 hLpos.le
  have hexpL : Real.exp (-(L ^ 2 / 2)) ≤ ((12).factorial * (2 : ℝ) ^ 12) / (n : ℝ) ^ 4 := by
    have h1 := exp_neg_le_factorial_div 12 (L ^ 2 / 2) (by positivity)
    have hpow12 : (L ^ 2 / 2) ^ 12 = (n : ℝ) ^ 4 / (2 : ℝ) ^ 12 := by
      rw [div_pow, show (L ^ 2) ^ 12 = (L ^ 6) ^ 4 by ring, hL6]
    rw [hpow12, div_div_eq_mul_div] at h1
    exact h1
  have hpref_le : (n : ℝ) ^ 3 / (72 * Vn n) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hV.1]
  have hrat := rational_expansion_error n hn1000
  set Rpoly := 1 + 4 * c2n n + (40 / 3) * c3n n + (560 / 9) * c4n n +
      48 * (c2n n) ^ 2 + (1600 / 3) * c2n n * c3n n + 960 * (c2n n) ^ 3
  set Targ := 1 - 93 / (50 * (n : ℝ)) + 657703 / (122500 * (n : ℝ) ^ 2) -
      18214629 / (1225000 * (n : ℝ) ^ 3)
  have hrat' : |((n : ℝ) ^ 3 / (72 * Vn n)) * Rpoly - Targ| ≤ (10 ^ 8 : ℝ) / (n : ℝ) ^ 4 := hrat
  have hdecomp :
      (((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi * intBox L fcore +
        ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) *
          (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
            if inCore (Vn n) L θ φ then 0 else g θ φ)) - Targ =
      (((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi) * (intBox L fcore - intBox L fQ) +
      (((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi) * (intBox L fQ - Real.pi * Rpoly) +
      (((n : ℝ) ^ 3 / (72 * Vn n)) * Rpoly - Targ) +
      ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) *
        (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
          if inCore (Vn n) L θ φ then 0 else g θ φ) := by
    have hcancel : (((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi) * (Real.pi * Rpoly) =
        ((n : ℝ) ^ 3 / (72 * Vn n)) * Rpoly := by
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm _ Real.pi, mul_assoc,
        mul_div_cancel_left₀ _ (ne_of_gt Real.pi_pos)]
    rw [← hcancel]
    ring
  change |(((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi * intBox L fcore +
        ((n : ℝ) ^ 3 / (24 * Real.pi * √3)) *
          (∫ θ in Set.Icc (-Real.pi) Real.pi, ∫ φ in Set.Icc (-Real.pi) Real.pi,
            if inCore (Vn n) L θ φ then 0 else g θ φ)) - Targ| ≤ Ctot / (n : ℝ) ^ 4
  rw [hdecomp]
  have hfac_pos : 0 ≤ ((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi := by positivity
  have hfac_le : ((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi ≤ 2 / Real.pi :=
    div_le_div_of_nonneg_right hpref_le Real.pi_pos.le
  have he1 : |(((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi) * (intBox L fcore - intBox L fQ)| ≤
      (2 / Real.pi) * (10 ^ 13 : ℝ) * M8 / (n : ℝ) ^ 4 := by
    rw [abs_mul, abs_of_nonneg hfac_pos]
    calc
      (((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi) * |intBox L fcore - intBox L fQ|
        ≤ (2 / Real.pi) * ((10 ^ 13 : ℝ) / (n : ℝ) ^ 4 * M8) :=
          mul_le_mul hfac_le hcore_diff (abs_nonneg _) (by positivity)
      _ = (2 / Real.pi) * (10 ^ 13 : ℝ) * M8 / (n : ℝ) ^ 4 := by ring
  have he2 : |(((n : ℝ) ^ 3 / (72 * Vn n)) / Real.pi) * (intBox L fQ - Real.pi * Rpoly)| ≤
      (2 / Real.pi) * Cq * ((12).factorial * (2 : ℝ) ^ 12) / (n : ℝ) ^ 4 := by
    rw [abs_mul, abs_of_nonneg hfac_pos]
    have hQb' : |intBox L fQ - Real.pi * Rpoly| ≤ Cq * (((12).factorial * (2 : ℝ) ^ 12) / (n : ℝ) ^ 4) :=
      hQb.trans (mul_le_mul_of_nonneg_left hexpL hCq)
    exact (mul_le_mul hfac_le hQb' (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htri4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    have h1 := abs_add_le (a + b + c) d
    have h2 := abs_add_le (a + b) c
    have h3 := abs_add_le a b
    linarith
  calc
    |_ + _ + _ + _| ≤ |_| + |_| + |_| + |_| := htri4 _ _ _ _
    _ ≤ (2 / Real.pi) * (10 ^ 13 : ℝ) * M8 / (n : ℝ) ^ 4 +
        (2 / Real.pi) * Cq * ((12).factorial * (2 : ℝ) ^ 12) / (n : ℝ) ^ 4 +
        (10 ^ 8 : ℝ) / (n : ℝ) ^ 4 +
        (1 / (6 * √3)) * Real.pi * Ctail / (n : ℝ) ^ 4 := by
        linarith [he1, he2, hrat', htail_term]
    _ = Ctot / (n : ℝ) ^ 4 := by dsimp only [Ctot]; ring

end OMA.P_oeis_a380274_H1

theorem OMA.solution : type_of% @OMA.S_oeis_a380274.main := by
  rcases OMA.P_oeis_a380274_H1.ratio_sub_target_O_n4 with ⟨C, hC⟩
  have hsecond :
      (fun n : ℕ =>
        (OMA.S_oeis_a380274.a n : ℝ) /
          (6 * Real.sqrt 3 / Real.pi * ((n.factorial : ℝ) ^ 3) / (n : ℝ) ^ 3) -
        (1 - 93 / (50 * (n : ℝ)) + 657703 / (122500 * (n : ℝ) ^ 2) -
          18214629 / (1225000 * (n : ℝ) ^ 3)))
      =o[Filter.atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Filter.eventually_ge_atTop (max (10 ^ 6) (⌈|C| / c⌉₊ + 1))] with n hn
    have hn6 : 10 ^ 6 ≤ n := le_trans (le_max_left _ _) hn
    have hnc : ⌈|C| / c⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      linarith
    have hbound := hC n hn6
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / (n : ℝ) ^ 3 by positivity)]
    have hCn : C ≤ c * (n : ℝ) := by
      have hceil : |C| / c ≤ (⌈|C| / c⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈|C| / c⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnc
      have h1 : |C| / c ≤ (n : ℝ) := by linarith
      have h2 : |C| ≤ c * (n : ℝ) := by
        have := (div_le_iff₀ hc).mp h1
        linarith
      exact (le_abs_self C).trans h2
    calc
      |_| ≤ C / (n : ℝ) ^ 4 := hbound
      _ ≤ (c * (n : ℝ)) / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right hCn (by positivity)
      _ = c * (1 / (n : ℝ) ^ 3) := by field_simp [ne_of_gt hn0]
  refine ⟨?_, hsecond⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiff_tendsto :
        Filter.Tendsto (fun n : ℕ =>
          (OMA.S_oeis_a380274.a n : ℝ) /
            (6 * Real.sqrt 3 / Real.pi * ((n.factorial : ℝ) ^ 3) / (n : ℝ) ^ 3) -
          (1 - 93 / (50 * (n : ℝ)) + 657703 / (122500 * (n : ℝ) ^ 2) -
            18214629 / (1225000 * (n : ℝ) ^ 3))) Filter.atTop (nhds 0) := by
      have hinv4 : Filter.Tendsto (fun n : ℕ => |C| / (n : ℝ) ^ 4) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 4)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using h1.const_mul |C|
      refine squeeze_zero_norm' ?_ hinv4
      filter_upwards [Filter.eventually_ge_atTop (10 ^ 6)] with n hn
      rw [Real.norm_eq_abs]
      exact (hC n hn).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
    have htarg_tendsto :
        Filter.Tendsto (fun n : ℕ =>
          (1 : ℝ) - 93 / (50 * (n : ℝ)) + 657703 / (122500 * (n : ℝ) ^ 2) -
            18214629 / (1225000 * (n : ℝ) ^ 3)) Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h1 : Filter.Tendsto (fun n : ℕ => 93 / (50 * (n : ℝ))) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul (93 / 50 : ℝ)
      have h2 : Filter.Tendsto (fun n : ℕ => 657703 / (122500 * (n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsq.const_mul (657703 / 122500 : ℝ)
      have h3 : Filter.Tendsto (fun n : ℕ => 18214629 / (1225000 * (n : ℝ) ^ 3)) Filter.atTop (nhds 0) := by
        have hcu : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcu.const_mul (18214629 / 1225000 : ℝ)
      simpa using ((tendsto_const_nhds.sub h1).add h2).sub h3
    have hsum := hdiff_tendsto.add htarg_tendsto
    simp only [zero_add, sub_add_cancel] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [Pi.div_apply]
    have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : (n.factorial : ℝ) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hsr30 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hpi0, hn0, hfac0, hsr30]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    intro hzero
    have hpos : (0 : ℝ) < 6 * Real.sqrt 3 * ((n.factorial : ℝ) ^ 3) / (Real.pi * (n : ℝ) ^ 3) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      positivity
    linarith

