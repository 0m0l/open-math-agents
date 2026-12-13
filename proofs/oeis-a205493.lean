/-
Copyright (c) 2026 Open Math Agents contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Assembled from:
- reductions/oeis-a205493.R1.lean
- proofs/oeis-a205493.R1.H1.lean
- PR #190329 (proofs/oeis-a205493.R1.H2.lean by @PythonProgrammer77)
-/

import OMAStatements.S_oeis_a205493
import Mathlib

namespace OMA.R_oeis_a205493_R1

open OMA.S_oeis_a205493

open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- The padded walk matrix for weak alternating words over an alphabet of size `m`.
Complementing the ranks at the valley positions makes each step a sum inequality. -/
private def transfer (m : ℕ) : Mat :=
  fun i j => if 4-m ≤ i.val ∧ 4-m ≤ j.val ∧ 7-m ≤ i.val+j.val then 1 else 0

private def w : ℝ := 2 * Real.cos (Real.pi / 9)
private def growth : ℝ := w + 1

private lemma triple_angle : w ^ 3 - 3*w = 1 := by
  have ht := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at ht
  unfold w
  linarith

private lemma growth_gt : (5 : ℝ)/2 < growth := by
  unfold growth w
  have hc := Real.strictAntiOn_cos
    (show Real.pi / 9 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 9 < Real.pi / 6 by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at hc
  have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  nlinarith [Real.sqrt_nonneg (3 : ℝ), sq_nonneg (Real.sqrt 3 - 3/2)]

private lemma growth_poly : growth^3 - 3*growth^2 + 1 = 0 := by
  unfold growth
  linear_combination triple_angle

private def growthVector : Fin 4 → ℝ := ![growth^2, 2*growth^2-1, growth^3-growth, growth^3]

private lemma growthVector_pos (i : Fin 4) : 0 < growthVector i := by
  have h := growth_gt
  have h' : 1 < growth := by linarith
  fin_cases i <;> simp [growthVector] <;> nlinarith [sq_nonneg growth, mul_pos (sub_pos.mpr h') (sq_pos_of_pos (by linarith : 0 < growth))]

private lemma transfer_growthVector (i : Fin 4) : (∑ j, transfer 4 i j * growthVector j) = growth * growthVector i := by
  have h0 : growthVector 0 = growth^2 := rfl
  have h1 : growthVector 1 = 2*growth^2-1 := rfl
  have h2 : growthVector 2 = growth^3-growth := rfl
  have h3 : growthVector 3 = growth^3 := rfl
  fin_cases i <;>
    norm_num [transfer, Fin.sum_univ_four, h0, h1, h2, h3]
  · ring
  · change _ = growth * (2*growth^2-1); ring
  · change _ = growth * (growth^3-growth); linear_combination -(growth+1) * growth_poly
  · change _ = growth * growth^3; linear_combination -(growth+1) * growth_poly

private def vectorSq : ℝ := ∑ i, growthVector i ^ 2

private lemma vectorSq_pos : 0 < vectorSq :=
  Finset.sum_pos (fun i _ => sq_pos_of_pos (growthVector_pos i)) Finset.univ_nonempty

private def projection : Mat := Matrix.of fun i j => growthVector i * growthVector j / vectorSq

private lemma P_mul_P : projection*projection = projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 4, (growthVector i * growthVector k / vectorSq) * (growthVector k * growthVector j / vectorSq)) = growthVector i * growthVector j / vectorSq
  calc
    _ = ∑ k : Fin 4, (growthVector i * growthVector j / vectorSq ^ 2) * growthVector k ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.mul_sum]; change growthVector i * growthVector j / vectorSq ^ 2 * vectorSq = _; field_simp [vectorSq_pos.ne']

private lemma M_mul_P : transfer 4 * projection = growth • projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 4, transfer 4 i k * (growthVector k * growthVector j / vectorSq)) = growth * (growthVector i * growthVector j / vectorSq)
  calc
    _ = ∑ k : Fin 4, (transfer 4 i k * growthVector k) * (growthVector j / vectorSq) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.sum_mul, transfer_growthVector]; ring

private lemma P_mul_M : projection * transfer 4 = growth • projection := by
  have hs : (transfer 4)ᵀ = transfer 4 := by ext i j; simp [transfer, Matrix.transpose_apply, Nat.add_comm]
  have hp : projectionᵀ = projection := by ext i j; simp [projection, Matrix.transpose_apply, mul_comm]
  have h := congrArg Matrix.transpose M_mul_P
  simpa [Matrix.transpose_mul, hs, hp] using h

private def remainder : Mat := growth⁻¹ • transfer 4 - projection

private lemma B_mul_P : remainder * projection = 0 := by
  rw [remainder, sub_mul, smul_mul_assoc, M_mul_P, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma P_mul_B : projection * remainder = 0 := by
  rw [remainder, mul_sub, mul_smul_comm, P_mul_M, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma normalized_transfer_pow (n : ℕ) : (growth⁻¹ • transfer 4)^(n+1) = projection + remainder^(n+1) := by
  have h : growth⁻¹ • transfer 4 = projection+remainder := by simp [remainder]
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ (growth⁻¹ • transfer 4), ih, h, add_mul, mul_add, mul_add, P_mul_P, P_mul_B, pow_succ remainder (n := n), mul_assoc,
      B_mul_P, mul_zero, add_zero, zero_add, pow_succ remainder, pow_succ remainder n]

private lemma frob_sq (A : Mat) : ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · positivity

private lemma sum_M_sq : (∑ i : Fin 4, ∑ j : Fin 4, transfer 4 i j ^ 2) = 10 := by
  simp only [Fin.sum_univ_four]
  norm_num [transfer]

private lemma remainder_norm_sq : ‖remainder‖^2 = 10/growth^2 - 1 := by
  rw [frob_sq]
  have hcross (i : Fin 4) :
      (∑ j : Fin 4, (transfer 4 i j * growthVector j) * (growthVector i / (growth * vectorSq))) = growthVector i ^ 2 / vectorSq := by
    rw [← Finset.sum_mul, transfer_growthVector]
    field_simp [vectorSq_pos.ne', (show growth ≠ 0 by linarith [growth_gt])]
  have hsum (i : Fin 4) :
      (∑ j : Fin 4, (growthVector i^2 / vectorSq^2) * growthVector j^2) = growthVector i^2 / vectorSq := by
    rw [← Finset.mul_sum]
    change growthVector i^2 / vectorSq^2 * vectorSq = _
    field_simp [vectorSq_pos.ne']
  have hexp (i j : Fin 4) :
      remainder i j ^ 2 = growth⁻¹^2 * (transfer 4 i j)^2 -
          2 * ((transfer 4 i j * growthVector j) * (growthVector i / (growth * vectorSq))) + (growthVector i^2 / vectorSq^2)*growthVector j^2 := by
    change (growth⁻¹ * transfer 4 i j - growthVector i * growthVector j / vectorSq)^2 = _
    ring
  have row (i : Fin 4) : (∑ j, remainder i j ^ 2) =
      growth⁻¹^2 * (∑ j, transfer 4 i j ^ 2) - 2 * (growthVector i ^ 2 / vectorSq) + growthVector i ^ 2 / vectorSq := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcross, hsum]
  simp_rw [row, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_M_sq, ← Finset.sum_div]
  change growth⁻¹^2 * 10 - 2 * (vectorSq / vectorSq) + vectorSq / vectorSq = _
  rw [div_self vectorSq_pos.ne']
  ring

private lemma remainder_norm : ‖remainder‖ < 1 := by
  have hp : 0 < growth^2 := sq_pos_of_pos (by linarith [growth_gt] : 0 < growth)
  have h : 10 / growth^2 < 2 := (div_lt_iff₀ hp).2 (by nlinarith [growth_gt, sq_nonneg (growth-5/2)])
  nlinarith [remainder_norm_sq, norm_nonneg remainder, mul_nonneg (norm_nonneg remainder) (norm_nonneg remainder)]

/-- Sum of the entries, or the sum of walk counts over all endpoints. -/
private def mass (A : Mat) : ℝ := ∑ i, ∑ j, A i j

private lemma mass_cont : Continuous mass := by
  unfold mass
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => continuous_apply_apply i j))

private lemma mass_pos : 0 < mass projection := by
  exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ =>
    div_pos (mul_pos (growthVector_pos i) (growthVector_pos j)) vectorSq_pos) Finset.univ_nonempty) Finset.univ_nonempty

private lemma normalized (m k : ℕ) (q : ℝ) : mass ((q⁻¹ • transfer m)^k) = mass (transfer m ^ k) / q^k := by
  rw [smul_pow]
  simp [mass, ← Finset.mul_sum, inv_pow, div_eq_mul_inv, mul_comm]

private lemma main_mass : Tendsto (fun n : ℕ => mass (transfer 4 ^ (n+4)) / growth^(n+4)) atTop (𝓝 (mass projection)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one remainder_norm).comp (tendsto_add_atTop_nat 4)
  have h' : Tendsto (fun n : ℕ => projection + remainder^(n+4)) atTop (𝓝 projection) := by
    simpa using (tendsto_const_nhds (x := projection)).add h
  convert (mass_cont.tendsto projection).comp h' using 1
  ext n
  rw [← normalized]
  change mass ((growth⁻¹ • transfer 4)^(n+3+1)) = mass (projection+remainder^(n+3+1))
  rw [normalized_transfer_pow]

private lemma small_norm (m : ℕ) (hm : m ≤ 3) :
    ‖((5/2 : ℝ)⁻¹ • transfer m)‖ < 1 := by
  have hs : ‖((5/2 : ℝ)⁻¹ • transfer m)‖ ^ 2 ≤ 24/25 := by
    rw [frob_sq]
    interval_cases m <;> simp only [Fin.sum_univ_four] <;> norm_num [transfer, Pi.smul_apply]
  nlinarith [norm_nonneg (((5/2 : ℝ)⁻¹ • transfer m) : Mat)]

private lemma choose_small (j : ℕ) :
    Tendsto (fun n : ℕ => ((n+6).choose j : ℝ) * ((5/2 : ℝ)/growth)^(n+4)) atTop (𝓝 0) := by
  have hL : 0 < growth := by linarith [growth_gt]
  let r := (5/2 : ℝ)/growth
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : |r| < 1 := by
    rw [abs_of_nonneg hr, show r = (5/2 : ℝ)/growth from rfl, div_lt_iff₀ hL, one_mul]
    exact growth_gt
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j hr').comp (tendsto_add_atTop_nat 4)
  change Tendsto (fun n : ℕ => ((n+4 : ℕ) : ℝ)^j * r^(n+4)) atTop (𝓝 0) at h
  have h' : Tendsto (fun n : ℕ => 2^j * (((n+4 : ℕ) : ℝ)^j * r^(n+4))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ)^j)).mul h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)) (fun n => ?_)
  rw [← mul_assoc, ← mul_pow]
  gcongr
  calc
    ((n+6).choose j : ℝ) ≤ ((n+6 : ℕ) : ℝ)^j := by exact_mod_cast Nat.choose_le_pow (n+6) j
    _ ≤ (2 * ((n+4 : ℕ) : ℝ))^j := by gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma lower_mass (m j : ℕ) (hm : m ≤ 3) :
    Tendsto (fun n : ℕ => ((n+6).choose j : ℝ) * mass (transfer m ^ (n+4)) / growth^(n+4)) atTop (𝓝 0) := by
  have hmat := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small_norm m hm)).comp
     (tendsto_add_atTop_nat 4)
  have hm' : Tendsto (fun n : ℕ => mass (((5/2 : ℝ)⁻¹ • transfer m)^(n+4))) atTop (𝓝 0) := by
    have h := (mass_cont.tendsto 0).comp hmat
    have hz : mass 0 = 0 := by simp [mass]
    rw [hz] at h
    exact h
  have h := (choose_small j).mul hm'
  rw [zero_mul] at h
  convert h using 1
  ext n
  rw [normalized, div_pow]
  have hL : growth ≠ 0 := by linarith [growth_gt]
  field_simp [hL]

/-- The coefficient formula for the third big-return row, expressed as four walk counts.
In Petersen–Zhuang (arXiv:2403.07181), Equation (1) and Theorem 3.2 identify
the big-return polynomial via the order polynomial of the zig-zag poset.
The four terms here come from taking its third coefficient. -/
private def CountIdentity (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (a n : ℝ) =
    mass (transfer 4 ^ (n+4)) - ((n+6).choose 1 : ℝ) * mass (transfer 3 ^ (n+4)) +
      ((n+6).choose 2 : ℝ) * mass (transfer 2 ^ (n+4)) -
      ((n+6).choose 3 : ℝ) * mass (transfer 1 ^ (n+4))

private lemma limit_of_identity {a : ℕ → ℕ} (h : CountIdentity a) :
    Tendsto (fun n : ℕ => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 (w^3-2*w)) := by
  let b : ℕ → ℝ := fun n => (a n : ℝ) / growth^(n+4)
  have hb : Tendsto b atTop (𝓝 (mass projection)) := by
    have ht := ((main_mass.sub (lower_mass 3 1 (by decide))).add
      (lower_mass 2 2 (by decide))).sub (lower_mass 1 3 (by decide))
    rw [sub_zero, add_zero, sub_zero] at ht
    convert ht using 1
    ext n
    simp only [b, h n, sub_div, add_div]
  have hshift : Tendsto (fun n => b (n+1)) atTop (𝓝 (mass projection)) :=
    hb.comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_const_nhds (x := growth)).mul (hshift.div hb mass_pos.ne')
  rw [div_self mass_pos.ne', mul_one] at hr
  have he : growth = w^3-2*w := by unfold growth; linarith [triple_angle]
  rw [he] at hr
  apply hr.congr'
  filter_upwards [hb.eventually_ne mass_pos.ne'] with n hn
  rw [← he]
  change growth * (((a (n + 1) : ℝ) / growth^((n+1)+4)) / ((a n : ℝ) / growth^(n+4))) = _
  have hL : growth ≠ 0 := by linarith [growth_gt]
  have ha : (a n : ℝ) ≠ 0 := by
    intro hz
    apply hn
    simp [b, hz]
  rw [show n+1+4 = (n+4)+1 by omega, pow_succ]
  field_simp [hL, ha]


/-- The order polynomial of the zig-zag poset at `m`, with its alternating weak
inequalities written for zero-based ranks. -/
private def weakCount (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin m =>
    ∀ i j : Fin n, j.val = i.val + 1 →
      (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card

/-- Complementing each valley rank turns the order-preserving maps into walks
in the padded anti-triangular transfer matrix. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ m → m ≤ 4 →
    (weakCount (n+5) m : ℝ) = mass (transfer m ^ (n+4))

/-- The third coefficient in the big-return polynomial, obtained from
Petersen–Zhuang's order-polynomial identity. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n : ℝ) =
    (weakCount (n+5) 4 : ℝ) - ((n+6).choose 1 : ℝ) * weakCount (n+5) 3 +
      ((n+6).choose 2 : ℝ) * weakCount (n+5) 2 -
      ((n+6).choose 3 : ℝ) * weakCount (n+5) 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205493.main := by
  intro hwalk hcount
  apply limit_of_identity
  intro n
  rw [hcount n, hwalk n 4 (by decide) (by decide), hwalk n 3 (by decide) (by decide),
    hwalk n 2 (by decide) (by decide), hwalk n 1 (by decide) (by decide)]

end

end OMA.R_oeis_a205493_R1

namespace StepH1

open Matrix

private def myR (m : ℕ) (i j : Fin 4) : Prop :=
  4 - m ≤ i.val ∧ 4 - m ≤ j.val ∧ 7 - m ≤ i.val + j.val

private instance (m : ℕ) : DecidableRel (myR m) :=
  fun i j => inferInstanceAs (Decidable (4 - m ≤ i.val ∧ 4 - m ≤ j.val ∧ 7 - m ≤ i.val + j.val))

private def adjMat (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if R i j then 1 else 0

private lemma walks_eq_pow (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] :
    ∀ k : ℕ, ∀ i j : Fin 4,
      ((Finset.univ.filter fun g : Fin (k + 1) → Fin 4 =>
        g 0 = i ∧ g ⟨k, Nat.lt_succ_self k⟩ = j ∧ ∀ t : Fin k, R (g t.castSucc) (g t.succ)).card : ℝ) =
      (adjMat R ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    have hcard :
        (Finset.univ.filter fun g : Fin 1 → Fin 4 =>
          g 0 = i ∧ g ⟨0, Nat.lt_succ_self 0⟩ = j ∧ ∀ t : Fin 0, R (g t.castSucc) (g t.succ)).card =
        if i = j then 1 else 0 := by
      split_ifs with hij
      · subst hij
        rw [Finset.card_eq_one]
        refine ⟨fun _ => i, ?_⟩
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hg0, _, _⟩
          funext x
          fin_cases x
          exact hg0
        · rintro rfl
          refine ⟨rfl, rfl, fun t => Fin.elim0 t⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ hg
        exact hij (hg.1.symm.trans hg.2.1)
    rw [hcard]
    split_ifs <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [← ih]
    have hsum :
        ∑ c : Fin 4, adjMat R i c *
          ((Finset.univ.filter fun g' : Fin (k + 1) → Fin 4 =>
            g' 0 = c ∧ g' ⟨k, Nat.lt_succ_self k⟩ = j ∧ ∀ t : Fin k, R (g' t.castSucc) (g' t.succ)).card : ℝ) =
        ((∑ c : Fin 4, if R i c then
          (Finset.univ.filter fun g' : Fin (k + 1) → Fin 4 =>
            g' 0 = c ∧ g' ⟨k, Nat.lt_succ_self k⟩ = j ∧ ∀ t : Fin k, R (g' t.castSucc) (g' t.succ)).card
          else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [adjMat]
      split_ifs <;> ring
    rw [hsum]
    congr 1
    let P : Finset (Fin (k + 2) → Fin 4) :=
      Finset.univ.filter fun g : Fin (k + 2) → Fin 4 =>
        g 0 = i ∧ g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = j ∧ ∀ t : Fin (k + 1), R (g t.castSucc) (g t.succ)
    change P.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g (Fin.succ 0)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hric : R i c
    · rw [if_pos hric]
      refine Finset.card_bij (fun g _ => fun t : Fin (k + 1) => g t.succ) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hg ⊢
        rcases hg with ⟨⟨hg0, hgk, hR⟩, hgc⟩
        refine ⟨hgc, hgk, fun t => hR t.succ⟩
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hg₁ hg₂
        funext x
        induction x using Fin.cases with
        | zero => exact hg₁.1.1.trans hg₂.1.1.symm
        | succ t => exact congrFun heq t
      · intro g' hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
        rcases hg' with ⟨hg'0, hg'k, hg'R⟩
        let fcons : Fin (k + 2) → Fin 4 := fun x =>
          if hx : x.val = 0 then i else g' ⟨x.val - 1, by omega⟩
        have hf0 : fcons 0 = i := by simp [fcons]
        have hfs (s : Fin (k + 1)) : fcons s.succ = g' s := by simp [fcons]
        refine ⟨fcons, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          refine ⟨⟨hf0, ?_, ?_⟩, ?_⟩
          · change fcons (Fin.succ ⟨k, Nat.lt_succ_self k⟩) = j
            rw [hfs]
            exact hg'k
          · intro t
            induction t using Fin.cases with
            | zero =>
              change R (fcons 0) (fcons (Fin.succ 0))
              rw [hf0, hfs, hg'0]
              exact hric
            | succ s =>
              change R (fcons (Fin.succ s.castSucc)) (fcons (Fin.succ s.succ))
              rw [hfs, hfs]
              exact hg'R s
          · rw [hfs]
            exact hg'0
        · funext t
          exact hfs t
    · rw [if_neg hric]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hg
      intro hgc
      apply hric
      have h0 := hg.2.2 0
      rw [Fin.castSucc_zero, hg.1, hgc] at h0
      exact h0

private lemma sum_walks_eq_mass (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] (k : ℕ) :
    ((Finset.univ.filter fun g : Fin (k + 1) → Fin 4 =>
      ∀ t : Fin k, R (g t.castSucc) (g t.succ)).card : ℝ) =
    ∑ i : Fin 4, ∑ j : Fin 4, (adjMat R ^ k) i j := by
  let Q : Finset (Fin (k + 1) → Fin 4) :=
    Finset.univ.filter fun g : Fin (k + 1) → Fin 4 => ∀ t : Fin k, R (g t.castSucc) (g t.succ)
  change (Q.card : ℝ) = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g ⟨k, Nat.lt_succ_self k⟩) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← walks_eq_pow R k i j]
  congr 2
  ext g
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem h1 : OMA.R_oeis_a205493_R1.H1 := by
  change ∀ n m : ℕ, 1 ≤ m → m ≤ 4 →
    ((Finset.univ.filter fun f : Fin (n + 5) → Fin m =>
      ∀ i j : Fin (n + 5), j.val = i.val + 1 →
        (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card : ℝ) =
    ∑ i : Fin 4, ∑ j : Fin 4, (adjMat (myR m) ^ (n + 4)) i j
  intro n m hm1 hm4
  rw [← sum_walks_eq_mass (myR m) (n + 4)]
  congr 1
  refine Finset.card_bij
    (fun f _ => fun t : Fin (n + 5) =>
      if Even t.val then ⟨3 - (f t).val, by omega⟩ else ⟨(4 - m) + (f t).val, by omega⟩)
    ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro t
    have hstep := hf t.castSucc t.succ (by simp)
    have hf1 := (f t.castSucc).isLt
    have hf2 := (f t.succ).isLt
    dsimp only [myR]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> dsimp only <;> omega
    · split_ifs <;> dsimp only <;> omega
    · by_cases he : Even t.val
      · have ho : ¬ Even (t.succ).val := by
          rw [Fin.val_succ, Nat.even_add_one]
          exact not_not.mpr he
        have hle := hstep.1 he
        rw [Fin.le_def] at hle
        simp only [Fin.val_castSucc, he, ↓reduceIte, ho]
        omega
      · have ho : Odd t.val := Nat.not_even_iff_odd.mp he
        have he2 : Even (t.succ).val := by
          rw [Fin.val_succ, Nat.even_add_one]
          exact he
        have hle := hstep.2 ho
        rw [Fin.le_def] at hle
        simp only [Fin.val_castSucc, he, ↓reduceIte, he2]
        omega
  · intro f₁ _ f₂ _ heq
    ext t
    have ht := congrArg Fin.val (congrFun heq t)
    split_ifs at ht <;> dsimp only at ht <;> omega
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hbound : ∀ u : Fin (n + 5), 4 - m ≤ (g u).val := by
      intro u
      by_cases hu : u.val < n + 4
      · exact (hg ⟨u.val, hu⟩).1
      · have h := hg ⟨n + 3, by omega⟩
        have hsu : (⟨n + 3, by omega⟩ : Fin (n + 4)).succ = u := by
          ext
          simp only [Fin.val_succ]
          omega
        rw [hsu] at h
        exact h.2.1
    refine ⟨fun t =>
      if Even t.val then ⟨3 - (g t).val, by have := hbound t; omega⟩
      else ⟨(g t).val - (4 - m), by have := hbound t; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      have hi : i.val < n + 4 := by omega
      have h := hg ⟨i.val, hi⟩
      have hci : (⟨i.val, hi⟩ : Fin (n + 4)).castSucc = i := rfl
      have hsi : (⟨i.val, hi⟩ : Fin (n + 4)).succ = j := by
        ext
        simp only [Fin.val_succ, hij]
      rw [hci, hsi] at h
      dsimp only [myR] at h
      have hbi := hbound i
      have hbj := hbound j
      have hgi := (g i).isLt
      have hgj := (g j).isLt
      constructor
      · intro he
        have ho : ¬ Even j.val := by
          rw [hij, Nat.even_add_one]
          exact not_not.mpr he
        rw [Fin.le_def]
        simp only [he, ↓reduceIte, ho]
        omega
      · intro ho
        have he : ¬ Even i.val := Nat.not_even_iff_odd.mpr ho
        have hej : Even j.val := by
          rw [hij, Nat.even_add_one]
          exact he
        rw [Fin.le_def]
        simp only [he, ↓reduceIte, hej]
        omega
    · ext t
      have ht := hbound t
      have hgt := (g t).isLt
      by_cases he : Even t.val <;> simp only [he, ↓reduceIte] <;> omega

end StepH1

namespace StepH2

/-!
# The third coefficient of the zig-zag Eulerian polynomial

T. Kyle Petersen and Yan Zhuang, *Zig-zag Eulerian polynomials*, Equation (1)
and Theorem 3.2, https://arxiv.org/abs/2403.07181. The big-return interpretation
is due to Jane Ivy Coons and Seth Sullivant, https://arxiv.org/abs/1901.07443.
The application to A205493 follows Air-crypto’s reduction. The sorting argument
also appears in perturbedmuffin’s desk note 824140.

For a weakly alternating word, sort its positions by value, resolving ties by
an increasing labeling of the zig-zag poset. The resulting ranks form an
up-down permutation. For a permutation of length `N` with `d` big returns,
its fiber over an alphabet of size `m` is counted by `choose (m+N-1-d) N`.
Taking the third coefficient of the order-polynomial identity extracts `d = 3`.
-/

namespace ZigzagCoefficient
open OMA.S_oeis_a205493

open Finset Classical
open scoped BigOperators

/-- This labeling reverses the pairs `(1,2), (3,4), …` and preserves the order of nonneighbors. -/
private def zlabel (i : ℕ) : ℕ := 2 * i + (if i % 2 = 1 then 3 else 0)

private lemma zlabel_injective : Function.Injective zlabel := by
  intro i j h
  unfold zlabel at h
  split_ifs at h <;> omega

private lemma zlabel_far {i j : ℕ} (h : i+1 < j) : zlabel i < zlabel j := by
  unfold zlabel
  split_ifs <;> omega

private lemma zlabel_even {i : ℕ} (h : Even i) : zlabel i < zlabel (i+1) := by
  obtain ⟨k, hk⟩ := h
  unfold zlabel
  split_ifs <;> omega

private lemma zlabel_odd {i : ℕ} (h : Odd i) : zlabel (i+1) < zlabel i := by
  obtain ⟨k, hk⟩ := h
  unfold zlabel
  split_ifs <;> omega

private lemma desc_iff_big {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {i j : Fin N} (hij : σ i < σ j) : zlabel j.val < zlabel i.val ↔ j.val+1 < i.val := by
  refine ⟨fun hl => ?_, zlabel_far⟩
  by_contra! h
  by_cases hsame : i = j
  · subst j; exact (lt_irrefl _ hl)
  have hne : i.val ≠ j.val := fun e => hsame (Fin.ext e)
  by_cases hfar : i.val+1 < j.val
  · exact (zlabel_far hfar).not_gt hl
  by_cases he : i.val < j.val
  · have hs : j.val = i.val+1 := by omega
    rcases Nat.even_or_odd i.val with hp | hp
    · exact (hs ▸ zlabel_even hp).not_gt hl
    · exact (hσ _ _ hs).2 hp |>.not_gt hij
  · have hs : i.val = j.val+1 := by omega
    rcases Nat.even_or_odd j.val with hp | hp
    · exact ((hσ _ _ hs).1 hp).not_gt hij
    · exact (hs ▸ zlabel_odd hp).not_gt hl

private abbrev Weak {N m : ℕ} (f : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, j.val = i.val+1 → (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)

private def tag {N m : ℕ} (f : Fin N → Fin m) (i : Fin N) : Fin m ×ₗ ℕ :=
  toLex (f i, zlabel i.val)

private lemma tag_inj {N m : ℕ} (f : Fin N → Fin m) : Function.Injective (tag f) := by
  intro i j h
  exact Fin.ext <| zlabel_injective <| congrArg (fun z : Fin m ×ₗ ℕ => (ofLex z).2) h

private noncomputable def rankWord {N m : ℕ} (f : Fin N → Fin m) : Equiv.Perm (Fin N) :=
  (Tuple.sort (tag f)).symm

private lemma tag_sorted {N m : ℕ} (f : Fin N → Fin m) :
    StrictMono (fun i => tag f ((rankWord f).symm i)) := by
  exact (Tuple.monotone_sort (tag f)).strictMono_of_injective
    ((tag_inj f).comp (Tuple.sort (tag f)).injective)

private lemma rank_lt {N m : ℕ} (f : Fin N → Fin m) (i j : Fin N) :
    rankWord f i < rankWord f j ↔ tag f i < tag f j := by
  simpa using ((tag_sorted f).lt_iff_lt (a := rankWord f i) (b := rankWord f j)).symm

private lemma ranked_upDown {N m : ℕ} {f : Fin N → Fin m} (hf : Weak f) : IsUpDown (rankWord f) := by
  intro i j hj
  constructor
  · intro he
    apply (rank_lt f i j).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).1 he).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, hj ▸ zlabel_even he⟩
  · intro ho
    apply (rank_lt f j i).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).2 ho).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, hj ▸ zlabel_odd ho⟩

private def LabelSorted {N m : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → Fin m) : Prop :=
  StrictMono (fun i => toLex (g i, zlabel (σ.symm i).val))

private lemma weak_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {g : Fin N → Fin m} (hg : LabelSorted σ g) : Weak (g ∘ σ) := by
  have mono : Monotone g := by
    refine monotone_iff_forall_lt.mpr fun i j hij => ?_
    rcases Prod.Lex.toLex_lt_toLex.mp (hg hij) with hi | ⟨he,_⟩
    · exact hi.le
    · exact he.le
  intro i j h
  exact ⟨fun he => mono ((hσ i j h).1 he).le, fun ho => mono ((hσ i j h).2 ho).le⟩

private lemma rank_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)}
    {g : Fin N → Fin m} (hg : LabelSorted σ g) : rankWord (g ∘ σ) = σ := by
  have hs : StrictMono (tag (g ∘ σ) ∘ σ.symm) := by
    simpa [tag, Function.comp_def, LabelSorted] using hg
  have he : σ.symm = Tuple.sort (tag (g ∘ σ)) := Tuple.eq_sort_iff.mpr
    ⟨hs.monotone, fun i j h e => ((hs h).ne e).elim⟩
  exact congrArg Equiv.symm he.symm

private lemma fiber_ext {N m : ℕ}
    {v w : Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSorted σ.1 g}}
    (hs : v.1.1 = w.1.1) (hg : v.2.1 = w.2.1) : v = w := by
  rcases v with ⟨⟨σ,hσ⟩,⟨g,hg'⟩⟩
  rcases w with ⟨⟨τ,hτ⟩,⟨f,hf'⟩⟩
  change σ = τ at hs
  change g = f at hg
  subst τ; subst f; rfl

/-- Sorting bijects weak alternating words with up-down permutations decorated by a sorted word. -/
private noncomputable def fiberEquiv (N m : ℕ) :
    {f : Fin N → Fin m // Weak f} ≃
      (Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSorted σ.1 g}) where
  toFun f := ⟨⟨rankWord f.1, ranked_upDown f.2⟩, ⟨f.1 ∘ (rankWord f.1).symm, tag_sorted f.1⟩⟩
  invFun v := ⟨v.2.1 ∘ v.1.1, weak_of_sorted v.1.2 v.2.2⟩
  left_inv f := by ext i; simp
  right_inv := by
    rintro ⟨⟨σ,hσ⟩,⟨g,hg⟩⟩
    apply fiber_ext (rank_of_sorted hg)
    funext i
    change g (σ ((rankWord (g ∘ σ)).symm i)) = g i
    simp [rank_of_sorted hg]

private def desc {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val

private def descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset ℕ :=
  (desc σ).map Fin.valEmbedding

private lemma mem_descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    i.val ∈ descNat σ ↔ zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val := by
  simp [descNat, desc, Fin.val_inj]

private lemma descNat_subset {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : descNat σ ⊆ range n := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_map.mp hr
  exact mem_range.mpr i.isLt

private lemma bigReturns_eq {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (hσ : IsUpDown σ) :
    bigReturns σ = (descNat σ).card := by
  let nextPair : Fin n ↪ Fin (n+1) × Fin (n+1) :=
    ⟨fun i => (i.castSucc,i.succ), fun i j h => Fin.ext (congrArg (fun p => (p.1 : Fin (n+1)).val) h)⟩
  have heq : (univ.filter fun p : Fin (n+1) × Fin (n+1) => p.2.val = p.1.val+1 ∧
      (σ.symm p.2).val+1 < (σ.symm p.1).val) = (desc σ).map nextPair := by
    ext ⟨i,j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hij,hbig⟩
      have hj := j.isLt
      let r : Fin n := ⟨i.val,by omega⟩
      have he : r.castSucc = i := Fin.ext rfl
      have he' : r.succ = j := Fin.ext hij.symm
      refine ⟨r, ?_, Prod.ext he he'⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [he, he']
      exact (desc_iff_big hσ (by simpa using (show i < j from (Fin.lt_def.mpr (by omega))))).2 hbig
    · rintro ⟨r,hr,e⟩
      have e₁ : r.castSucc = i := congrArg Prod.fst e
      have e₂ : r.succ = j := congrArg Prod.snd e
      subst i; subst j
      refine ⟨rfl, ?_⟩
      apply (desc_iff_big hσ (by simp)).1
      exact (mem_filter.mp hr).2
  simp only [bigReturns, heq, descNat, card_map]

/-- Number of steps before position `k` at which equality of successive word values is allowed. -/
private def before (D : Finset ℕ) (k : ℕ) := ((range k).filter (· ∉ D)).card

private lemma before_le (D : Finset ℕ) (k : ℕ) : before D k ≤ k := by
  simpa [before] using (card_le_card (filter_subset (fun r => r ∉ D) (range k)))

private lemma before_mono (D : Finset ℕ) : Monotone (before D) := by
  intro i j hij
  exact card_le_card (filter_subset_filter _ (range_mono hij))

private lemma before_succ (D : Finset ℕ) (k : ℕ) :
    before D (k+1) = before D k + (if k ∈ D then 0 else 1) := by
  classical
  simp only [before, range_add_one, filter_insert]
  by_cases h : k ∈ D <;> simp [h]

private lemma before_last {n : ℕ} {D : Finset ℕ} (hD : D ⊆ range n) : before D n = n-D.card := by
  have he : (range n).filter (· ∉ D) = range n \ D := by ext; simp
  simp only [before, he, card_sdiff_of_subset hD, card_range]

private def Allowed {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m) :=
  ∀ i : Fin n, (g i.castSucc).val + (if i.val ∈ D then 1 else 0) ≤ (g i.succ).val

private lemma sorted_iff_allowed {n m : ℕ} (σ : Equiv.Perm (Fin (n+1))) (g : Fin (n+1) → Fin m) :
    LabelSorted σ g ↔ Allowed (descNat σ) g := by
  rw [LabelSorted, Fin.strictMono_iff_lt_succ]
  have hne (i : Fin n) : zlabel (σ.symm i.castSucc).val ≠ zlabel (σ.symm i.succ).val := by
    intro e
    exact i.castSucc_lt_succ.ne <| σ.symm.injective <| Fin.ext (zlabel_injective e)
  constructor
  · intro h i
    have hc := Prod.Lex.toLex_lt_toLex.mp (h i)
    by_cases hd : i.val ∈ descNat σ
    · have hl := (mem_descNat σ i).1 hd
      simp only [hd, if_true]
      rcases hc with lt | ⟨_,lt⟩
      · exact lt
      · exact (hl.not_gt lt).elim
    · simp only [hd, if_false, Nat.add_zero]; exact Fin.le_def.mp (hc.elim (fun h => h.le) (fun h => h.1.le))
  · intro h i
    apply Prod.Lex.toLex_lt_toLex.mpr
    have hi := h i
    by_cases hd : i.val ∈ descNat σ
    · simp [hd] at hi; exact Or.inl (Fin.lt_def.mpr hi)
    · simp [hd] at hi
      rcases (Fin.le_def.mpr hi).lt_or_eq with l|e
      · exact Or.inl l
      · exact Or.inr ⟨e, lt_of_le_of_ne (le_of_not_gt (fun hl => hd ((mem_descNat σ i).2 hl))) (hne i)⟩

private def shifted {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m)
    (i : Fin (n+1)) : Fin (m + before D n) :=
  ⟨(g i).val + before D i.val, Nat.add_lt_add_of_lt_of_le (g i).isLt (before_mono D (by omega))⟩

private lemma shifted_strict {n m : ℕ} {D : Finset ℕ} {g : Fin (n+1) → Fin m} (h : Allowed D g) :
    StrictMono (shifted D g) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have he := h i
  change (g i.castSucc).val + before D i.val < (g i.succ).val + before D (i.val+1)
  rw [before_succ]; split_ifs at * <;> omega

private lemma index_le_strict {n k : ℕ} {e : Fin (n+1) → Fin k} (h : StrictMono e) (i : Fin (n+1)) :
    i.val ≤ (e i).val := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h i.castSucc_lt_succ))

private lemma subtract_step {n m : ℕ} (D : Finset ℕ) {e : Fin (n+1) → Fin (m + before D n)}
    (h : StrictMono e) (i : Fin n) :
    ((e i.castSucc).val - before D i.val) + (if i.val ∈ D then 1 else 0) ≤
      (e i.succ).val - before D (i.val+1) := by
  have hi : (e i.castSucc).val < (e i.succ).val := h i.castSucc_lt_succ
  have hp : before D i.val ≤ (e i.castSucc).val := (before_le D _).trans (index_le_strict h i.castSucc)
  rw [before_succ]; split_ifs <;> omega

private def unshifted {n m : ℕ} (D : Finset ℕ) (e : Fin (n+1) → Fin (m + before D n))
    (h : StrictMono e) (i : Fin (n+1)) : Fin m := by
  let u (r : Fin (n+1)) := (e r).val - before D r.val
  have mono : Monotone u := by
    rw [Fin.monotone_iff_le_succ]
    intro r
    have hr := subtract_step D h r
    change (e r.castSucc).val - before D r.val ≤ (e r.succ).val - before D (r.val+1)
    omega
  have hi := mono (Fin.le_last i)
  have hl := (e (Fin.last n)).isLt
  have hp : before D n ≤ (e (Fin.last n)).val := (before_le D n).trans (index_le_strict h (Fin.last n))
  refine ⟨u i, hi.trans_lt ?_⟩
  change (e (Fin.last n)).val - before D n < m
  omega

/-- Adding the number of optional steps to each entry turns the word into a strictly increasing tuple. -/
private def shiftEquiv (n m : ℕ) (D : Finset ℕ) :
    {g : Fin (n+1) → Fin m // Allowed D g} ≃
    {e : Fin (n+1) → Fin (m + before D n) // StrictMono e} where
  toFun g := ⟨shifted D g.val, shifted_strict g.property⟩
  invFun e := ⟨unshifted D e.val e.property, fun i => subtract_step D e.property i⟩
  left_inv g := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.add_sub_cancel _ _
  right_inv e := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.sub_add_cancel ((before_le D i.val).trans (index_le_strict e.property i))

private noncomputable def subsetsEquiv (N K : ℕ) :
    {e : Fin N → Fin K // StrictMono e} ≃ {s : Finset (Fin K) // s.card = N} where
  toFun e := ⟨univ.image e.val, by rw [card_image_of_injective _ e.property.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv e := by
    apply Subtype.ext
    symm
    apply orderEmbOfFin_unique _ (fun i => mem_image_of_mem e.val (mem_univ i)) e.property
  right_inv s := Subtype.ext (image_orderEmbOfFin_univ s.val s.property)

private lemma fiber_card (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Fintype.card {g : Fin (n+1) → Fin m // LabelSorted σ g} =
      (m + (n - (descNat σ).card)).choose (n+1) := by
  classical
  let e := (Equiv.subtypeEquivRight (fun g => sorted_iff_allowed σ g)).trans
    ((shiftEquiv n m (descNat σ)).trans (subsetsEquiv _ _))
  rw [Fintype.card_congr e]
  simp [before_last (descNat_subset σ)]

private lemma weak_card (n m : ℕ) :
    ((univ.filter (Weak (N := n+1) (m := m))).card : ℝ) =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        ((m + (n - (descNat s.val).card)).choose (n+1) : ℝ) := by
  classical
  have h := Fintype.card_congr (fiberEquiv (n+1) m)
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  simp only [fiber_card] at h
  exact_mod_cast h

private lemma big_card (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 3).card : ℝ) =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        if (descNat s.val).card = 3 then (1:ℝ) else 0 := by
  classical
  let e : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ ∧ bigReturns σ = 3} ≃
      {s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ} // (descNat s.val).card = 3} :=
    { toFun := fun σ => ⟨⟨σ.val, σ.property.1⟩, (bigReturns_eq σ.val σ.property.1).symm.trans σ.property.2⟩
      invFun := fun s => ⟨s.val.val, s.val.property, (bigReturns_eq _ s.val.property).trans s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  rw [h, ← sum_filter]
  simp

private lemma choose_three_real (k : ℕ) :
    (k.choose 3 : ℝ) = (k:ℝ) * (k-1) * (k-2) / 6 := by
  by_cases hk : 2 ≤ k
  · have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub hk] at h
    linarith
  · have : k ≤ 1 := by omega
    interval_cases k <;> norm_num [Nat.choose]


/-- The alternating binomial combination extracts the terms with exactly three descents. -/
private lemma third_coefficient (n d : ℕ) (hd : d ≤ n) :
    (if d = 3 then (1:ℝ) else 0) =
      ((4 + (n-d)).choose (n+1) : ℝ) - ((n+2).choose 1 : ℝ) * ((3+(n-d)).choose (n+1) : ℝ) +
         ((n+2).choose 2 : ℝ) * ((2+(n-d)).choose (n+1) : ℝ) -
         ((n+2).choose 3 : ℝ) * ((1+(n-d)).choose (n+1) : ℝ) := by
  have cell (m : ℕ) : ((m + (n-d)).choose (n+1) : ℝ) =
      if d < m then ((n+1+(m-1-d)).choose (m-1-d) : ℝ) else 0 := by
    split_ifs with hm
    · have he : m+(n-d) = n+1+(m-1-d) := by omega
      rw [he, Nat.choose_symm_of_eq_add (a := n+1) (b := m-1-d) rfl]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m + (n-d) < n+1), Nat.cast_zero]
  rw [cell 4, cell 3, cell 2, cell 1]
  by_cases h : d ≤ 3
  · interval_cases d <;> norm_num [Nat.cast_choose_two, choose_three_real] <;> ring
  · simp [show d ≠ 3 by omega, show ¬d < 4 by omega, show ¬d < 3 by omega,
      show ¬d < 2 by omega, show ¬d < 1 by omega]

private lemma coefficient_identity (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 3).card : ℝ) =
      ((univ.filter (Weak (N := n+1) (m := 4))).card : ℝ) -
      ((n+2).choose 1 : ℝ) * (univ.filter (Weak (N := n+1) (m := 3))).card +
      ((n+2).choose 2 : ℝ) * (univ.filter (Weak (N := n+1) (m := 2))).card -
      ((n+2).choose 3 : ℝ) * (univ.filter (Weak (N := n+1) (m := 1))).card := by
  rw [big_card, weak_card, weak_card, weak_card, weak_card]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  exact third_coefficient n _ (by simpa using card_le_card (descNat_subset σ.val))

end ZigzagCoefficient

theorem h2 : OMA.R_oeis_a205493_R1.H2 := by
  intro n
  exact ZigzagCoefficient.coefficient_identity (n+4)

end StepH2

theorem OMA.solution : type_of% @OMA.S_oeis_a205493.main :=
  OMA.R_oeis_a205493_R1.main StepH1.h1 StepH2.h2
