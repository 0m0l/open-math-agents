import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/- Extracted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
Adapted by Codex (gpt-6) for the analytic/disk decomposition. -/
/-!
# Erdős–Oler, one circle fewer: no configuration has excess less than 3

This corresponds to Sections 2.3, 3 to 6 and 9 of
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (14 December 2026);
the arguments of Sections 5 and 6 are replaced by
combinatorial ones.
Version 2 withdraws the paper; its authors write that they found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026, and are therefore withdrawing that version. No new result is claimed; this is a formalization,
prepared with AI assistance.

The basic plane geometry and the definition of a triangulation of a finite point set, with its shoelace formula, are
adapted from the merged proof of wp-erdos-oler-conjecture.R1.H1 in this repository:
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/269695
-- This file is generated from many modules; comments and unused declarations are removed.
section
namespace ErdosOler.M1
open Real Set Finset
theorem pi_gt_314159 : (3.14159 : ℝ) < Real.pi := by
  have h := Real.pi_gt_d6
  linarith
theorem pi_lt_314160 : Real.pi < (3.14160 : ℝ) := by
  have h := Real.pi_lt_d6
  linarith
noncomputable def b : ℝ := 2 / Real.sqrt 3
theorem sqrt3_gt : (1.732050 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num
theorem sqrt3_lt : Real.sqrt 3 < (1.732051 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
theorem sqrt2_gt : (1.41421 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num
theorem sqrt2_lt : Real.sqrt 2 < (1.41422 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
theorem sqrt5_gt : (2.23606 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num
theorem sqrt5_lt : Real.sqrt 5 < (2.23607 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
theorem b_pos : 0 < b := by
  unfold b
  positivity
theorem b_gt : (1.15470 : ℝ) < b := by
  unfold b
  rw [lt_div_iff₀ (by positivity)]
  have h := sqrt3_lt
  linarith
theorem b_lt : b < (1.15471 : ℝ) := by
  unfold b
  rw [div_lt_iff₀ (by positivity)]
  have h := sqrt3_gt
  linarith
noncomputable def cosTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)
noncomputable def sinTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)
lemma cosTaylor_zero_arg (m : ℕ) : cosTaylor m 0 = 1 := by
  unfold cosTaylor
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have h2j : 2 * j ≠ 0 := by omega
    simp [zero_pow h2j]
  · simp
lemma sinTaylor_zero_arg (m : ℕ) : sinTaylor m 0 = 0 := by
  unfold sinTaylor
  apply Finset.sum_eq_zero
  intro j _
  simp [zero_pow (Nat.succ_ne_zero (2 * j))]
lemma hasDerivAt_sinTaylor (m : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor m) (cosTaylor m x) x := by
  unfold sinTaylor cosTaylor
  have h := HasDerivAt.fun_sum (u := Finset.range (m + 1))
    (A := fun j y => (-1 : ℝ) ^ j * y ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))
    (A' := fun j => (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ))
    (fun j _ => by
      have hp : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) ((2 * j + 1 : ℕ) * x ^ (2 * j)) x :=
        hasDerivAt_pow (2 * j + 1) x
      have h1 := (hp.const_mul ((-1 : ℝ) ^ j)).div_const (Nat.factorial (2 * j + 1) : ℝ)
      have heq : (-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) * x ^ (2 * j)) / (Nat.factorial (2 * j + 1) : ℝ) =
          (-1 : ℝ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) := by
        have hfac : (Nat.factorial (2 * j + 1) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * (Nat.factorial (2 * j) : ℝ) := by
          exact_mod_cast Nat.factorial_succ (2 * j)
        have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac]
        field_simp
      exact heq ▸ h1)
  exact h
lemma hasDerivAt_cosTaylor_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (m + 1)) (-sinTaylor m x) x := by
  unfold cosTaylor sinTaylor
  rw [← Finset.sum_neg_distrib]
  have hsplit : (fun y : ℝ => ∑ j ∈ Finset.range (m + 2),
      (-1 : ℝ) ^ j * y ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) =
      (fun y : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (j + 1) * y ^ (2 * (j + 1)) / (Nat.factorial (2 * (j + 1)) : ℝ)) := by
    ext y
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hsum := HasDerivAt.fun_sum (u := Finset.range (m + 1))
    (A := fun j y => (-1 : ℝ) ^ (j + 1) * y ^ (2 * (j + 1)) / (Nat.factorial (2 * (j + 1)) : ℝ))
    (A' := fun j => -((-1 : ℝ) ^ j * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)))
    (fun j _ => by
      have hp : HasDerivAt (fun y : ℝ => y ^ (2 * (j + 1)))
          ((2 * (j + 1) : ℕ) * x ^ (2 * j + 1)) x := by
        simpa [Nat.mul_succ] using hasDerivAt_pow (2 * (j + 1)) x
      have h1 := (hp.const_mul ((-1 : ℝ) ^ (j + 1))).div_const (Nat.factorial (2 * (j + 1)) : ℝ)
      have heq : (-1 : ℝ) ^ (j + 1) * ((2 * (j + 1) : ℕ) * x ^ (2 * j + 1)) /
          (Nat.factorial (2 * (j + 1)) : ℝ) =
          -((-1 : ℝ) ^ j * x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) := by
        have hfac : (Nat.factorial (2 * (j + 1)) : ℝ) =
            ((2 * (j + 1) : ℕ) : ℝ) * (Nat.factorial (2 * j + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_succ (2 * j + 1)
        have hne : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac, pow_succ]
        field_simp
      exact heq ▸ h1)
  exact hsum.const_add (1 : ℝ)
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf0 : 0 ≤ f 0) (hf' : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hd y).deriv]
        exact hf' y (le_of_lt (by simpa [interior_Ici] using hy)))
  exact hf0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)
theorem taylor_sin_cos_bounds : ∀ k : ℕ, ∀ x ≥ 0,
    Real.cos x ≤ cosTaylor (2 * k) x ∧
    Real.sin x ≤ sinTaylor (2 * k) x ∧
    cosTaylor (2 * k + 1) x ≤ Real.cos x ∧
    sinTaylor (2 * k + 1) x ≤ Real.sin x := by
  intro k
  induction k with
  | zero =>
    have hcos0 : ∀ x ≥ 0, Real.cos x ≤ cosTaylor 0 x := fun x _ => by
      simpa [cosTaylor] using Real.cos_le_one x
    have hsin0 : ∀ x ≥ 0, Real.sin x ≤ sinTaylor 0 x := by
      have h := nonneg_of_deriv_nonneg
        (f := fun y => sinTaylor 0 y - Real.sin y)
        (f' := fun y => cosTaylor 0 y - Real.cos y)
        (fun y => (hasDerivAt_sinTaylor 0 y).sub (Real.hasDerivAt_sin y))
        (by simp [sinTaylor_zero_arg])
        (fun y hy => sub_nonneg.mpr (hcos0 y hy))
      exact fun x hx => sub_nonneg.mp (h x hx)
    have hcos1 : ∀ x ≥ 0, cosTaylor 1 x ≤ Real.cos x := by
      have h := nonneg_of_deriv_nonneg
        (f := fun y => Real.cos y - cosTaylor 1 y)
        (f' := fun y => sinTaylor 0 y - Real.sin y)
        (fun y => by
          have h1 := (Real.hasDerivAt_cos y).fun_sub (hasDerivAt_cosTaylor_succ 0 y)
          have heq : -Real.sin y - -sinTaylor 0 y = sinTaylor 0 y - Real.sin y := by ring
          exact heq ▸ h1)
        (by simp [cosTaylor_zero_arg])
        (fun y hy => sub_nonneg.mpr (hsin0 y hy))
      exact fun x hx => sub_nonneg.mp (h x hx)
    have hsin1 : ∀ x ≥ 0, sinTaylor 1 x ≤ Real.sin x := by
      have h := nonneg_of_deriv_nonneg
        (f := fun y => Real.sin y - sinTaylor 1 y)
        (f' := fun y => Real.cos y - cosTaylor 1 y)
        (fun y => (Real.hasDerivAt_sin y).sub (hasDerivAt_sinTaylor 1 y))
        (by simp [sinTaylor_zero_arg])
        (fun y hy => sub_nonneg.mpr (hcos1 y hy))
      exact fun x hx => sub_nonneg.mp (h x hx)
    exact fun x hx => ⟨hcos0 x hx, hsin0 x hx, hcos1 x hx, hsin1 x hx⟩
  | succ k ih =>
    have hsin_prev : ∀ x ≥ 0, sinTaylor (2 * k + 1) x ≤ Real.sin x :=
      fun x hx => (ih x hx).2.2.2
    have hcos_even : ∀ x ≥ 0, Real.cos x ≤ cosTaylor (2 * (k + 1)) x := by
      have h := nonneg_of_deriv_nonneg
        (f := fun y => cosTaylor (2 * (k + 1)) y - Real.cos y)
        (f' := fun y => Real.sin y - sinTaylor (2 * k + 1) y)
        (fun y => by
          have h1 := (hasDerivAt_cosTaylor_succ (2 * k + 1) y).fun_sub (Real.hasDerivAt_cos y)
          have heq : -sinTaylor (2 * k + 1) y - -Real.sin y = Real.sin y - sinTaylor (2 * k + 1) y := by ring
          exact heq ▸ h1)
        (by simp [cosTaylor_zero_arg])
        (fun y hy => sub_nonneg.mpr (hsin_prev y hy))
      exact fun x hx => sub_nonneg.mp (h x hx)
    have hsin_even : ∀ x ≥ 0, Real.sin x ≤ sinTaylor (2 * (k + 1)) x := by
      have h := nonneg_of_deriv_nonneg
        (f := fun y => sinTaylor (2 * (k + 1)) y - Real.sin y)
        (f' := fun y => cosTaylor (2 * (k + 1)) y - Real.cos y)
        (fun y => (hasDerivAt_sinTaylor (2 * (k + 1)) y).sub (Real.hasDerivAt_sin y))
        (by simp [sinTaylor_zero_arg])
        (fun y hy => sub_nonneg.mpr (hcos_even y hy))
      exact fun x hx => sub_nonneg.mp (h x hx)
    have hcos_odd : ∀ x ≥ 0, cosTaylor (2 * (k + 1) + 1) x ≤ Real.cos x := by
      have h := nonneg_of_deriv_nonneg
        (f := fun y => Real.cos y - cosTaylor (2 * (k + 1) + 1) y)
        (f' := fun y => sinTaylor (2 * (k + 1)) y - Real.sin y)
        (fun y => by
          have h1 := (Real.hasDerivAt_cos y).fun_sub (hasDerivAt_cosTaylor_succ (2 * (k + 1)) y)
          have heq : -Real.sin y - -sinTaylor (2 * (k + 1)) y = sinTaylor (2 * (k + 1)) y - Real.sin y := by ring
          exact heq ▸ h1)
        (by simp [cosTaylor_zero_arg])
        (fun y hy => sub_nonneg.mpr (hsin_even y hy))
      exact fun x hx => sub_nonneg.mp (h x hx)
    have hsin_odd : ∀ x ≥ 0, sinTaylor (2 * (k + 1) + 1) x ≤ Real.sin x := by
      have h := nonneg_of_deriv_nonneg
        (f := fun y => Real.sin y - sinTaylor (2 * (k + 1) + 1) y)
        (f' := fun y => Real.cos y - cosTaylor (2 * (k + 1) + 1) y)
        (fun y => (Real.hasDerivAt_sin y).sub (hasDerivAt_sinTaylor (2 * (k + 1) + 1) y))
        (by simp [sinTaylor_zero_arg])
        (fun y hy => sub_nonneg.mpr (hcos_odd y hy))
      exact fun x hx => sub_nonneg.mp (h x hx)
    exact fun x hx => ⟨hcos_even x hx, hsin_even x hx, hcos_odd x hx, hsin_odd x hx⟩
theorem sinTaylor5_le_sin {x : ℝ} (hx : 0 ≤ x) : sinTaylor 5 x ≤ Real.sin x :=
  (taylor_sin_cos_bounds 2 x hx).2.2.2
theorem sin_le_sinTaylor6 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinTaylor 6 x :=
  (taylor_sin_cos_bounds 3 x hx).2.1
theorem cosTaylor5_le_cos {x : ℝ} (hx : 0 ≤ x) : cosTaylor 5 x ≤ Real.cos x :=
  (taylor_sin_cos_bounds 2 x hx).2.2.1
theorem cos_le_cosTaylor6 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cosTaylor 6 x :=
  (taylor_sin_cos_bounds 3 x hx).1
theorem sinTaylor1_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := (taylor_sin_cos_bounds 0 x hx).2.2.2
  simp [sinTaylor, Finset.sum_range_succ, Nat.factorial] at h
  linarith
theorem cosTaylor1_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := (taylor_sin_cos_bounds 0 x hx).2.2.1
  simp [cosTaylor, Finset.sum_range_succ, Nat.factorial] at h
  linarith
noncomputable def degToRad (t : ℝ) : ℝ := t * Real.pi / 180
noncomputable def radToDeg (x : ℝ) : ℝ := x * 180 / Real.pi
noncomputable def sinDeg (t : ℝ) : ℝ := Real.sin (degToRad t)
noncomputable def cosDeg (t : ℝ) : ℝ := Real.cos (degToRad t)
noncomputable def tanDeg (t : ℝ) : ℝ := Real.tan (degToRad t)
noncomputable def cotDeg (t : ℝ) : ℝ := cosDeg t / sinDeg t
noncomputable def arcsinDeg (u : ℝ) : ℝ := radToDeg (Real.arcsin u)
lemma degToRad_radToDeg (x : ℝ) : degToRad (radToDeg x) = x := by
  unfold degToRad radToDeg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
lemma radToDeg_degToRad (t : ℝ) : radToDeg (degToRad t) = t := by
  unfold degToRad radToDeg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
lemma degToRad_add (a c : ℝ) : degToRad (a + c) = degToRad a + degToRad c := by
  unfold degToRad; ring
lemma degToRad_sub (a c : ℝ) : degToRad (a - c) = degToRad a - degToRad c := by
  unfold degToRad; ring
lemma degToRad_mul (k a : ℝ) : degToRad (k * a) = k * degToRad a := by
  unfold degToRad; ring
lemma degToRad_zero : degToRad 0 = 0 := by unfold degToRad; ring
lemma degToRad_30 : degToRad 30 = Real.pi / 6 := by unfold degToRad; ring
lemma degToRad_45 : degToRad 45 = Real.pi / 4 := by unfold degToRad; ring
lemma degToRad_60 : degToRad 60 = Real.pi / 3 := by unfold degToRad; ring
lemma degToRad_90 : degToRad 90 = Real.pi / 2 := by unfold degToRad; ring
lemma degToRad_180 : degToRad 180 = Real.pi := by unfold degToRad; ring
lemma sinDeg_zero : sinDeg 0 = 0 := by simp [sinDeg, degToRad_zero]
lemma cosDeg_zero : cosDeg 0 = 1 := by simp [cosDeg, degToRad_zero]
lemma sinDeg_30 : sinDeg 30 = 1 / 2 := by simp [sinDeg, degToRad_30, Real.sin_pi_div_six]
lemma cosDeg_30 : cosDeg 30 = Real.sqrt 3 / 2 := by simp [cosDeg, degToRad_30, Real.cos_pi_div_six]
lemma sinDeg_45 : sinDeg 45 = Real.sqrt 2 / 2 := by simp [sinDeg, degToRad_45, Real.sin_pi_div_four]
lemma cosDeg_45 : cosDeg 45 = Real.sqrt 2 / 2 := by simp [cosDeg, degToRad_45, Real.cos_pi_div_four]
lemma sinDeg_60 : sinDeg 60 = Real.sqrt 3 / 2 := by simp [sinDeg, degToRad_60, Real.sin_pi_div_three]
lemma cosDeg_60 : cosDeg 60 = 1 / 2 := by simp [cosDeg, degToRad_60, Real.cos_pi_div_three]
lemma sinDeg_90 : sinDeg 90 = 1 := by simp [sinDeg, degToRad_90, Real.sin_pi_div_two]
lemma cosDeg_90 : cosDeg 90 = 0 := by simp [cosDeg, degToRad_90, Real.cos_pi_div_two]
lemma sinDeg_180_sub (t : ℝ) : sinDeg (180 - t) = sinDeg t := by
  unfold sinDeg; rw [degToRad_sub, degToRad_180, Real.sin_pi_sub]
lemma cosDeg_180_sub (t : ℝ) : cosDeg (180 - t) = -cosDeg t := by
  unfold cosDeg; rw [degToRad_sub, degToRad_180, Real.cos_pi_sub]
lemma sinDeg_90_sub (t : ℝ) : sinDeg (90 - t) = cosDeg t := by
  unfold sinDeg cosDeg; rw [degToRad_sub, degToRad_90, Real.sin_pi_div_two_sub]
lemma cosDeg_90_sub (t : ℝ) : cosDeg (90 - t) = sinDeg t := by
  unfold sinDeg cosDeg; rw [degToRad_sub, degToRad_90, Real.cos_pi_div_two_sub]
lemma sinDeg_90_add (t : ℝ) : sinDeg (90 + t) = cosDeg t := by
  unfold sinDeg cosDeg; rw [degToRad_add, degToRad_90, add_comm, Real.sin_add_pi_div_two]
lemma cosDeg_90_add (t : ℝ) : cosDeg (90 + t) = -sinDeg t := by
  unfold sinDeg cosDeg; rw [degToRad_add, degToRad_90, add_comm, Real.cos_add_pi_div_two]
lemma sinDeg_sq_add_cosDeg_sq (t : ℝ) : sinDeg t ^ 2 + cosDeg t ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq (degToRad t)
lemma sinDeg_18 : sinDeg 18 = (Real.sqrt 5 - 1) / 4 := by
  set θ := degToRad 18
  have h5 : 2 * θ + 3 * θ = Real.pi / 2 := by unfold θ degToRad; ring
  have hsc : Real.sin (2 * θ) = Real.cos (3 * θ) := by
    rw [show 2 * θ = Real.pi / 2 - 3 * θ by linarith, Real.sin_pi_div_two_sub]
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have h3 : Real.cos (3 * θ) = Real.cos θ * (1 - 4 * Real.sin θ ^ 2) := by
    rw [Real.cos_three_mul]
    linear_combination 4 * Real.cos θ * Real.sin_sq_add_cos_sq θ
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by unfold θ degToRad; nlinarith [Real.pi_pos], by unfold θ degToRad; nlinarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (by unfold θ degToRad; positivity) (by unfold θ degToRad; nlinarith [Real.pi_pos])
  have hquad : 4 * Real.sin θ ^ 2 + 2 * Real.sin θ - 1 = 0 := by nlinarith
  have hsq : (4 * Real.sin θ + 1) ^ 2 = 5 := by nlinarith
  have h4s : 4 * Real.sin θ + 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * Real.sin θ + 1), hsq]
  unfold sinDeg
  linarith
lemma hasDerivAt_degToRad (t : ℝ) : HasDerivAt degToRad (Real.pi / 180) t := by
  have h := ((hasDerivAt_id t).mul_const Real.pi).div_const 180
  have heq : (1 : ℝ) * Real.pi / 180 = Real.pi / 180 := by ring
  exact heq ▸ h
lemma hasDerivAt_sinDeg (t : ℝ) : HasDerivAt sinDeg (Real.pi / 180 * cosDeg t) t := by
  have h := (Real.hasDerivAt_sin (degToRad t)).comp t (hasDerivAt_degToRad t)
  have heq : Real.cos (degToRad t) * (Real.pi / 180) = Real.pi / 180 * cosDeg t := by
    unfold cosDeg; ring
  exact heq ▸ h
lemma hasDerivAt_cosDeg (t : ℝ) : HasDerivAt cosDeg (-(Real.pi / 180 * sinDeg t)) t := by
  have h := (Real.hasDerivAt_cos (degToRad t)).comp t (hasDerivAt_degToRad t)
  have heq : -Real.sin (degToRad t) * (Real.pi / 180) = -(Real.pi / 180 * sinDeg t) := by
    unfold sinDeg; ring
  exact heq ▸ h
lemma sinDeg_strictMonoOn : StrictMonoOn sinDeg (Set.Icc (-90) 90) := by
  intro a ha b hb hab
  unfold sinDeg
  apply Real.strictMonoOn_sin
  · constructor <;> [have := ha.1; have := ha.2] <;> unfold degToRad <;> nlinarith [Real.pi_pos]
  · constructor <;> [have := hb.1; have := hb.2] <;> unfold degToRad <;> nlinarith [Real.pi_pos]
  · unfold degToRad; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab Real.pi_pos) (by norm_num)
lemma cosDeg_strictAntiOn : StrictAntiOn cosDeg (Set.Icc 0 180) := by
  intro a ha b hb hab
  unfold cosDeg
  apply Real.strictAntiOn_cos
  · constructor <;> [have := ha.1; have := ha.2] <;> unfold degToRad <;> nlinarith [Real.pi_pos]
  · constructor <;> [have := hb.1; have := hb.2] <;> unfold degToRad <;> nlinarith [Real.pi_pos]
  · unfold degToRad; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab Real.pi_pos) (by norm_num)
lemma sinDeg_pos_of_mem_Ioo {t : ℝ} (h0 : 0 < t) (h180 : t < 180) : 0 < sinDeg t := by
  unfold sinDeg
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold degToRad; positivity
  · unfold degToRad; nlinarith [Real.pi_pos]
lemma cosDeg_pos_of_mem_Ioo {t : ℝ} (h0 : -90 < t) (h90 : t < 90) : 0 < cosDeg t := by
  unfold cosDeg
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> unfold degToRad <;> nlinarith [Real.pi_pos]
lemma sinDeg_arcsinDeg {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) : sinDeg (arcsinDeg u) = u := by
  unfold sinDeg arcsinDeg
  rw [degToRad_radToDeg, Real.sin_arcsin h1 h2]
lemma arcsinDeg_sinDeg {t : ℝ} (h1 : -90 ≤ t) (h2 : t ≤ 90) : arcsinDeg (sinDeg t) = t := by
  unfold arcsinDeg sinDeg
  rw [Real.arcsin_sin (by unfold degToRad; nlinarith [Real.pi_pos])
      (by unfold degToRad; nlinarith [Real.pi_pos]), radToDeg_degToRad]
lemma arcsinDeg_zero : arcsinDeg 0 = 0 := by simp [arcsinDeg, radToDeg]
lemma arcsinDeg_half : arcsinDeg (1 / 2) = 30 := by
  rw [← sinDeg_30, arcsinDeg_sinDeg (by norm_num) (by norm_num)]
private lemma sinDeg_gt_of_taylor {t lb : ℝ} (ht0 : 0 ≤ t) (ht90 : t ≤ 90)
    (h : lb < sinTaylor 5 (t * 3.14159 / 180)) : lb < sinDeg t := by
  have hx : 0 ≤ t * 3.14159 / 180 := by positivity
  have h1 : t * 3.14159 / 180 ≤ degToRad t := by
    unfold degToRad
    have := pi_gt_314159
    nlinarith
  have h2 : degToRad t ≤ Real.pi / 2 := by
    unfold degToRad; nlinarith [Real.pi_pos]
  have h3 : Real.sin (t * 3.14159 / 180) ≤ Real.sin (degToRad t) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1
  exact lt_of_lt_of_le (lt_of_lt_of_le h (sinTaylor5_le_sin hx)) h3
private lemma sinDeg_lt_of_taylor' {t ub : ℝ} (ht0 : 0 ≤ t) (ht89 : t ≤ 89)
    (h : sinTaylor 6 (t * 3.14160 / 180) < ub) : sinDeg t < ub := by
  have hx : 0 ≤ t * 3.14160 / 180 := by positivity
  have h1 : degToRad t ≤ t * 3.14160 / 180 := by
    unfold degToRad; nlinarith [pi_lt_314160]
  have h2 : t * 3.14160 / 180 ≤ Real.pi / 2 := by
    nlinarith [pi_gt_314159]
  have h3 : Real.sin (degToRad t) ≤ Real.sin (t * 3.14160 / 180) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by unfold degToRad; nlinarith [Real.pi_pos]) h2 h1
  exact lt_of_le_of_lt (h3.trans (sin_le_sinTaylor6 hx)) h
private lemma cosDeg_gt_of_taylor {t lb : ℝ} (ht0 : 0 ≤ t) (ht179 : t ≤ 179)
    (h : lb < cosTaylor 5 (t * 3.14160 / 180)) : lb < cosDeg t := by
  have hx : 0 ≤ t * 3.14160 / 180 := by positivity
  have h1 : degToRad t ≤ t * 3.14160 / 180 := by
    unfold degToRad; nlinarith [pi_lt_314160]
  have h2 : t * 3.14160 / 180 ≤ Real.pi := by
    nlinarith [pi_gt_314159]
  have h3 : Real.cos (t * 3.14160 / 180) ≤ Real.cos (degToRad t) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
      ⟨hx, h2⟩ h1
  exact lt_of_lt_of_le (lt_of_lt_of_le h (cosTaylor5_le_cos hx)) h3
private lemma cosDeg_lt_of_taylor {t ub : ℝ} (ht0 : 0 ≤ t) (ht180 : t ≤ 180)
    (h : cosTaylor 6 (t * 3.14159 / 180) < ub) : cosDeg t < ub := by
  have hx : 0 ≤ t * 3.14159 / 180 := by positivity
  have h1 : t * 3.14159 / 180 ≤ degToRad t := by
    unfold degToRad; nlinarith [pi_gt_314159]
  have h2 : degToRad t ≤ Real.pi := by
    unfold degToRad; nlinarith [Real.pi_pos]
  have h3 : Real.cos (degToRad t) ≤ Real.cos (t * 3.14159 / 180) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hx, h1.trans h2⟩
      ⟨by unfold degToRad; positivity, h2⟩ h1
  exact lt_of_le_of_lt (h3.trans (cos_le_cosTaylor6 hx)) h
theorem sinDeg_33_75_lt : sinDeg 33.75 < 0.56 :=
  sinDeg_lt_of_taylor' (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem cosDeg_33_75_gt : (0.83 : ℝ) < cosDeg 33.75 :=
  cosDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [cosTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem sinDeg_40_gt : (0.6427 : ℝ) < sinDeg 40 :=
  sinDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem sinDeg_40_lt : sinDeg 40 < (0.6429 : ℝ) :=
  sinDeg_lt_of_taylor' (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem cosDeg_40_gt : (0.76603 : ℝ) < cosDeg 40 :=
  cosDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [cosTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem cotDeg_40_gt : (1.1915 : ℝ) < cotDeg 40 := by
  unfold cotDeg
  have hs := sinDeg_pos_of_mem_Ioo (t := 40) (by norm_num) (by norm_num)
  rw [lt_div_iff₀ hs]
  nlinarith [sinDeg_40_lt, cosDeg_40_gt]
theorem sinDeg_41_gt : (0.656 : ℝ) < sinDeg 41 :=
  sinDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem sinDeg_49_lt : sinDeg 49 < (0.75472 : ℝ) :=
  sinDeg_lt_of_taylor' (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem cosDeg_49_gt : (0.65604 : ℝ) < cosDeg 49 :=
  cosDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [cosTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem cotDeg_49_gt : (0.869 : ℝ) < cotDeg 49 := by
  unfold cotDeg
  have hs := sinDeg_pos_of_mem_Ioo (t := 49) (by norm_num) (by norm_num)
  rw [lt_div_iff₀ hs]
  nlinarith [sinDeg_49_lt, cosDeg_49_gt]
theorem sinDeg_72_gt : (0.951 : ℝ) < sinDeg 72 :=
  sinDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem sinDeg_80_gt : (0.98 : ℝ) < sinDeg 80 :=
  sinDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem cosDeg_80_lt : cosDeg 80 < (0.18 : ℝ) :=
  cosDeg_lt_of_taylor (by norm_num) (by norm_num) (by
    simp only [cosTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem sinDeg_82_gt : (0.98 : ℝ) < sinDeg 82 :=
  sinDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
theorem sinDeg_98_gt : (0.98 : ℝ) < sinDeg 98 := by
  have : sinDeg 98 = sinDeg 82 := by
    rw [← sinDeg_180_sub 82]; norm_num
  rw [this]
  exact sinDeg_82_gt
lemma concaveOn_Icc_min {f : ℝ → ℝ} {a c m : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a c) f) (ha : m ≤ f a) (hc : m ≤ f c)
    {x : ℝ} (hx : x ∈ Set.Icc a c) : m ≤ f x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hac
  · have : x = a := le_antisymm hx.2 hx.1
    subst this; exact ha
  · set t := (x - a) / (c - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr (le_of_lt hac))
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hac)).mpr (sub_le_sub_right hx.2 a)
    have hcomb : (1 - t) • a + t • c = x := by
      simp only [smul_eq_mul, t]
      field_simp [sub_ne_zero.mpr (ne_of_gt hac)]
      ring
    have h := hf.2 ⟨le_rfl, le_of_lt hac⟩ ⟨le_of_lt hac, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hcomb] at h
    simp only [smul_eq_mul] at h
    nlinarith
lemma convexOn_Icc_max {f : ℝ → ℝ} {a c M : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a c) f) (ha : f a ≤ M) (hc : f c ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a c) : f x ≤ M := by
  have h := concaveOn_Icc_min hf.neg (neg_le_neg ha) (neg_le_neg hc) hx
  simp only [Pi.neg_apply] at h
  linarith
lemma concaveOn_Icc_of_deriv2_nonpos {f f' f'' : ℝ → ℝ} {a c : ℝ}
    (hcont : ContinuousOn f (Set.Icc a c))
    (hd1 : ∀ x ∈ Set.Ioo a c, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a c, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Set.Ioo a c, f'' x ≤ 0) :
    ConcaveOn ℝ (Set.Icc a c) f := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc a c) hcont
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd1 x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have heq : deriv f =ᶠ[nhds x] f' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd1 y hy).deriv
    exact ((hd2 x hx).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have heq : deriv f =ᶠ[nhds x] f' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hd1 y hy).deriv
    change deriv (deriv f) x ≤ 0
    rw [heq.deriv_eq, (hd2 x hx).deriv]
    exact h2 x hx
lemma convexOn_Icc_of_deriv2_nonneg {f f' f'' : ℝ → ℝ} {a c : ℝ}
    (hcont : ContinuousOn f (Set.Icc a c))
    (hd1 : ∀ x ∈ Set.Ioo a c, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a c, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f'' x) :
    ConvexOn ℝ (Set.Icc a c) f := by
  have h := concaveOn_Icc_of_deriv2_nonpos hcont.neg
    (fun x hx => (hd1 x hx).neg) (fun x hx => (hd2 x hx).neg)
    (fun x hx => neg_nonpos.mpr (h2 x hx))
  simpa using h.neg
lemma rect_min_corners {f : ℝ → ℝ → ℝ} {x₀ x₁ y₀ y₁ m : ℝ}
    (hx : ∀ y ∈ Set.Icc y₀ y₁, ConcaveOn ℝ (Set.Icc x₀ x₁) (fun x => f x y))
    (hy : ∀ x ∈ Set.Icc x₀ x₁, ConcaveOn ℝ (Set.Icc y₀ y₁) (fun y => f x y))
    (h00 : m ≤ f x₀ y₀) (h01 : m ≤ f x₀ y₁) (h10 : m ≤ f x₁ y₀) (h11 : m ≤ f x₁ y₁)
    {x y : ℝ} (hxm : x ∈ Set.Icc x₀ x₁) (hym : y ∈ Set.Icc y₀ y₁) :
    m ≤ f x y := by
  have hA : m ≤ f x₀ y := concaveOn_Icc_min (hy x₀ ⟨le_rfl, hxm.1.trans hxm.2⟩) h00 h01 hym
  have hB : m ≤ f x₁ y := concaveOn_Icc_min (hy x₁ ⟨hxm.1.trans hxm.2, le_rfl⟩) h10 h11 hym
  exact concaveOn_Icc_min (hx y hym) hA hB hxm
lemma cube_min_corners {f : ℝ → ℝ → ℝ → ℝ} {x₀ x₁ y₀ y₁ z₀ z₁ m : ℝ}
    (hx : ∀ y ∈ Set.Icc y₀ y₁, ∀ z ∈ Set.Icc z₀ z₁, ConcaveOn ℝ (Set.Icc x₀ x₁) (fun x => f x y z))
    (hy : ∀ x ∈ Set.Icc x₀ x₁, ∀ z ∈ Set.Icc z₀ z₁, ConcaveOn ℝ (Set.Icc y₀ y₁) (fun y => f x y z))
    (hz : ∀ x ∈ Set.Icc x₀ x₁, ∀ y ∈ Set.Icc y₀ y₁, ConcaveOn ℝ (Set.Icc z₀ z₁) (fun z => f x y z))
    (hc : ∀ x ∈ ({x₀, x₁} : Set ℝ), ∀ y ∈ ({y₀, y₁} : Set ℝ), ∀ z ∈ ({z₀, z₁} : Set ℝ), m ≤ f x y z)
    {x y z : ℝ} (hxm : x ∈ Set.Icc x₀ x₁) (hym : y ∈ Set.Icc y₀ y₁) (hzm : z ∈ Set.Icc z₀ z₁) :
    m ≤ f x y z := by
  have h0 : m ≤ f x y z₀ :=
    rect_min_corners (fun y hy' => hx y hy' z₀ ⟨le_rfl, hzm.1.trans hzm.2⟩)
      (fun x hx' => hy x hx' z₀ ⟨le_rfl, hzm.1.trans hzm.2⟩)
      (hc x₀ (Or.inl rfl) y₀ (Or.inl rfl) z₀ (Or.inl rfl))
      (hc x₀ (Or.inl rfl) y₁ (Or.inr rfl) z₀ (Or.inl rfl))
      (hc x₁ (Or.inr rfl) y₀ (Or.inl rfl) z₀ (Or.inl rfl))
      (hc x₁ (Or.inr rfl) y₁ (Or.inr rfl) z₀ (Or.inl rfl)) hxm hym
  have h1 : m ≤ f x y z₁ :=
    rect_min_corners (fun y hy' => hx y hy' z₁ ⟨hzm.1.trans hzm.2, le_rfl⟩)
      (fun x hx' => hy x hx' z₁ ⟨hzm.1.trans hzm.2, le_rfl⟩)
      (hc x₀ (Or.inl rfl) y₀ (Or.inl rfl) z₁ (Or.inr rfl))
      (hc x₀ (Or.inl rfl) y₁ (Or.inr rfl) z₁ (Or.inr rfl))
      (hc x₁ (Or.inr rfl) y₀ (Or.inl rfl) z₁ (Or.inr rfl))
      (hc x₁ (Or.inr rfl) y₁ (Or.inr rfl) z₁ (Or.inr rfl)) hxm hym
  exact concaveOn_Icc_min (hz x hxm y hym) h0 h1 hzm
end ErdosOler.M1
end
section
namespace ErdosOler.M1
open Real Set
noncomputable def Cstar (α x : ℝ) : ℝ :=
  min 120 (min (180 - α) (2 * arcsinDeg (Real.sqrt x / 2)))
noncomputable def fCentral (C : ℝ) : ℝ :=
  (4 / 3) * (C - 60) - 100 * (b * sinDeg C - 1)
noncomputable def A_const : ℝ := 100 / Real.sqrt 3
noncomputable def G_central (K α x : ℝ) : ℝ :=
  A_const * x * cotDeg α - 20 + K * (α - 60) - fCentral (Cstar α x)
lemma fCentral_60 : fCentral 60 = 0 := by
  unfold fCentral b
  rw [sinDeg_60]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  ring
private lemma sinDeg_two_arcsinDeg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    sinDeg (2 * arcsinDeg u) = 2 * u * Real.sqrt (1 - u ^ 2) := by
  unfold sinDeg arcsinDeg
  rw [degToRad_mul, degToRad_radToDeg, Real.sin_two_mul,
    Real.sin_arcsin (by linarith) h1, Real.cos_arcsin]
private lemma fCentral_arcsin_eq {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    fCentral (2 * arcsinDeg (Real.sqrt x / 2)) =
      (8 / 3) * arcsinDeg (Real.sqrt x / 2) + 20 - (100 / Real.sqrt 3) * Real.sqrt (x * (4 - x)) := by
  have hu0 : 0 ≤ Real.sqrt x / 2 := by positivity
  have hu1 : Real.sqrt x / 2 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    calc Real.sqrt x ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hx4
      _ = 2 := by norm_num
  unfold fCentral b
  rw [sinDeg_two_arcsinDeg hu0 hu1]
  have hsq : 1 - (Real.sqrt x / 2) ^ 2 = (4 - x) / 4 := by
    rw [div_pow, Real.sq_sqrt hx0]; ring
  rw [hsq, Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by norm_num]
  have hmul : Real.sqrt x * Real.sqrt (4 - x) = Real.sqrt (x * (4 - x)) :=
    (Real.sqrt_mul hx0 (4 - x)).symm
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  calc (4 / 3) * (2 * arcsinDeg (Real.sqrt x / 2) - 60) -
        100 * (2 / Real.sqrt 3 * (2 * (Real.sqrt x / 2) * (Real.sqrt (4 - x) / 2)) - 1)
      = (8 / 3) * arcsinDeg (Real.sqrt x / 2) + 20 -
        (100 / Real.sqrt 3) * (Real.sqrt x * Real.sqrt (4 - x)) := by ring
    _ = (8 / 3) * arcsinDeg (Real.sqrt x / 2) + 20 -
        (100 / Real.sqrt 3) * Real.sqrt (x * (4 - x)) := by rw [hmul]
private lemma hasDerivAt_arcsin_sqrt_div2 {x : ℝ} (hx0 : 0 < x) (hx4 : x < 4) :
    HasDerivAt (fun t => Real.arcsin (Real.sqrt t / 2)) (1 / (2 * Real.sqrt (x * (4 - x)))) x := by
  have hsq : HasDerivAt (fun t => Real.sqrt t / 2) (1 / (4 * Real.sqrt x)) x := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hx0)).div_const 2
    have heq : 1 / (2 * Real.sqrt x) / 2 = 1 / (4 * Real.sqrt x) := by ring
    exact heq ▸ h
  have hne1 : Real.sqrt x / 2 ≠ -1 := by
    have : 0 ≤ Real.sqrt x / 2 := by positivity
    linarith
  have hne2 : Real.sqrt x / 2 ≠ 1 := by
    have hlt : Real.sqrt x < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hcomp := (Real.hasDerivAt_arcsin hne1 hne2).comp x hsq
  have hval : (1 / Real.sqrt (1 - (Real.sqrt x / 2) ^ 2)) * (1 / (4 * Real.sqrt x)) =
      1 / (2 * Real.sqrt (x * (4 - x))) := by
    have h1 : 1 - (Real.sqrt x / 2) ^ 2 = (4 - x) / 4 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hx0)]; ring
    rw [h1, Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by norm_num,
      Real.sqrt_mul (le_of_lt hx0)]
    have hrx : Real.sqrt x ≠ 0 := by positivity
    have hr4 : Real.sqrt (4 - x) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
    field_simp
    ring
  exact hval ▸ hcomp
private lemma hasDerivAt_sqrt_quad {x : ℝ} (hx0 : 0 < x) (hx4 : x < 4) :
    HasDerivAt (fun t => Real.sqrt (t * (4 - t))) ((2 - x) / Real.sqrt (x * (4 - x))) x := by
  have hq : HasDerivAt (fun t : ℝ => t * (4 - t)) (4 - 2 * x) x := by
    have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_id x))
    have heq : 1 * (4 - x) + x * (0 - 1) = 4 - 2 * x := by ring
    exact heq ▸ h
  have hpos : x * (4 - x) ≠ 0 := by positivity
  have h := hq.sqrt hpos
  have heq : (4 - 2 * x) / (2 * Real.sqrt (x * (4 - x))) = (2 - x) / Real.sqrt (x * (4 - x)) := by
    ring
  exact heq ▸ h
private lemma fCentral_arcsin_convexOn :
    ConvexOn ℝ (Set.Icc 1 3) (fun x => fCentral (2 * arcsinDeg (Real.sqrt x / 2))) := by
  set h : ℝ → ℝ := fun x =>
    (8 / 3) * (Real.arcsin (Real.sqrt x / 2) * 180 / Real.pi) + 20 -
      (100 / Real.sqrt 3) * Real.sqrt (x * (4 - x))
  have heq : Set.EqOn (fun x => fCentral (2 * arcsinDeg (Real.sqrt x / 2))) h (Set.Icc 1 3) := by
    intro x hx
    dsimp only
    rw [fCentral_arcsin_eq (by linarith [hx.1]) (by linarith [hx.2])]
    rfl
  refine (ConvexOn.congr ?_ heq.symm)
  set h' : ℝ → ℝ := fun x => (240 / Real.pi - (100 / Real.sqrt 3) * (2 - x)) / Real.sqrt (x * (4 - x))
  set h'' : ℝ → ℝ := fun x => (400 / Real.sqrt 3 + (240 / Real.pi) * (x - 2)) / (Real.sqrt (x * (4 - x)) ^ 3)
  apply convexOn_Icc_of_deriv2_nonneg (f' := h') (f'' := h'')
  · intro x _
    unfold h
    fun_prop
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx4 : x < 4 := by linarith [hx.2]
    have hd1 := ((hasDerivAt_arcsin_sqrt_div2 hx0 hx4).mul_const (180 : ℝ) |>.div_const Real.pi)
      |>.const_mul (8 / 3 : ℝ) |>.add_const 20
    have hd2 := (hasDerivAt_sqrt_quad hx0 hx4).const_mul (100 / Real.sqrt 3)
    have hd := hd1.sub hd2
    have hval : (8 / 3 : ℝ) * (1 / (2 * Real.sqrt (x * (4 - x))) * 180 / Real.pi) -
        (100 / Real.sqrt 3) * ((2 - x) / Real.sqrt (x * (4 - x))) = h' x := by
      unfold h'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      have hr : Real.sqrt (x * (4 - x)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
      ring
    exact hval ▸ hd
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx4 : x < 4 := by linarith [hx.2]
    have hr : Real.sqrt (x * (4 - x)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hnum : HasDerivAt (fun t : ℝ => 240 / Real.pi - (100 / Real.sqrt 3) * (2 - t))
        (100 / Real.sqrt 3) x := by
      have h1 := ((hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id x)).const_mul (100 / Real.sqrt 3)
      have h2 := (hasDerivAt_const x (240 / Real.pi)).fun_sub h1
      exact h2.congr_deriv (by ring)
    have hd := hnum.div (hasDerivAt_sqrt_quad hx0 hx4) hr
    have hval : (100 / Real.sqrt 3 * Real.sqrt (x * (4 - x)) -
        (240 / Real.pi - 100 / Real.sqrt 3 * (2 - x)) * ((2 - x) / Real.sqrt (x * (4 - x)))) /
        Real.sqrt (x * (4 - x)) ^ 2 = h'' x := by
      unfold h''
      have hsq : Real.sqrt (x * (4 - x)) ^ 2 = x * (4 - x) := Real.sq_sqrt (by positivity)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp
      rw [hsq]
      ring
    exact hval ▸ hd
  · intro x hx
    unfold h''
    apply div_nonneg
    · have h3 := sqrt3_lt
      have hpi := pi_gt_314159
      have h1 : (230 : ℝ) < 400 / Real.sqrt 3 := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have h2 : (240 / Real.pi) < 77 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      have h3' : 0 < 240 / Real.pi := by positivity
      nlinarith only [h1, h2, h3', hx.1]
    · positivity
private lemma Cstar_eq_arcsin_of_le {α x : ℝ} (hα1 : 30 ≤ α) (hα2 : α ≤ 120)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 4 * sinDeg α ^ 2)
    (hcut : x ≤ 2 + 2 * cosDeg α) :
    Cstar α x = 2 * arcsinDeg (Real.sqrt x / 2) := by
  unfold Cstar
  have hx0 : 0 ≤ x := by linarith
  have hsin_pos : 0 ≤ sinDeg α := le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith))
  have h1 : Real.sqrt x / 2 ≤ cosDeg (α / 2) := by
    have hcos_nonneg : 0 ≤ cosDeg (α / 2) :=
      le_of_lt (cosDeg_pos_of_mem_Ioo (by linarith) (by linarith))
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_left (by positivity)]
    have hcos2 : 2 * cosDeg (α / 2) ^ 2 = 1 + cosDeg α := by
      unfold cosDeg
      have : degToRad α = 2 * degToRad (α / 2) := by unfold degToRad; ring
      rw [this, Real.cos_two_mul]
      ring
    linarith
  have hle180 : 2 * arcsinDeg (Real.sqrt x / 2) ≤ 180 - α := by
    have hle : arcsinDeg (Real.sqrt x / 2) ≤ 90 - α / 2 := by
      rw [← arcsinDeg_sinDeg (t := 90 - α / 2) (by linarith) (by linarith), sinDeg_90_sub]
      unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h1) (by norm_num))
        (le_of_lt Real.pi_pos)
    linarith
  have hle120 : 2 * arcsinDeg (Real.sqrt x / 2) ≤ 120 := by
    by_cases h60 : α ≤ 60
    · have h2 : Real.sqrt x / 2 ≤ sinDeg α := by
        rw [div_le_iff₀ (by norm_num), Real.sqrt_le_left (by positivity)]
        linarith
      have hle : arcsinDeg (Real.sqrt x / 2) ≤ α := by
        rw [← arcsinDeg_sinDeg (t := α) (by linarith) (by linarith)]
        unfold arcsinDeg radToDeg
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h2) (by norm_num))
          (le_of_lt Real.pi_pos)
      linarith
    · linarith
  rw [min_eq_right hle180, min_eq_right hle120]
private lemma Cstar_eq_180_sub_of_ge {α x : ℝ} (hα1 : 60 ≤ α) (hα2 : α ≤ 120)
    (hx0 : 0 ≤ x) (hcut : 2 + 2 * cosDeg α ≤ x) :
    Cstar α x = 180 - α := by
  unfold Cstar
  have hcos_nonneg : 0 ≤ cosDeg (α / 2) :=
    le_of_lt (cosDeg_pos_of_mem_Ioo (by linarith) (by linarith))
  have hcos2 : 2 * cosDeg (α / 2) ^ 2 = 1 + cosDeg α := by
    unfold cosDeg
    have : degToRad α = 2 * degToRad (α / 2) := by unfold degToRad; ring
    rw [this, Real.cos_two_mul]
    ring
  have h1 : cosDeg (α / 2) ≤ Real.sqrt x / 2 := by
    rw [le_div_iff₀ (by norm_num), Real.le_sqrt (by positivity) hx0]
    linarith
  have hge : 180 - α ≤ 2 * arcsinDeg (Real.sqrt x / 2) := by
    have hle : 90 - α / 2 ≤ arcsinDeg (Real.sqrt x / 2) := by
      rw [← arcsinDeg_sinDeg (t := 90 - α / 2) (by linarith) (by linarith), sinDeg_90_sub]
      unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h1) (by norm_num))
        (le_of_lt Real.pi_pos)
    linarith
  rw [min_eq_left hge, min_eq_right (by linarith)]
private lemma G_ge_min_le60 {K α x m : ℝ} (hα1 : 30 ≤ α) (hα2 : α ≤ 60)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 4 * sinDeg α ^ 2)
    (h1 : m ≤ G_central K α 1) (h2 : m ≤ G_central K α (4 * sinDeg α ^ 2)) :
    m ≤ G_central K α x := by
  have hsin_le : sinDeg α ≤ Real.sqrt 3 / 2 := by
    rw [← sinDeg_60]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hα2
  have hsin_ge : 1 / 2 ≤ sinDeg α := by
    rw [← sinDeg_30]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ hα1
  have hup3 : 4 * sinDeg α ^ 2 ≤ 3 := by
    have hsq : sinDeg α ^ 2 ≤ 3 / 4 := by
      have := mul_self_le_mul_self (by linarith) hsin_le
      nlinarith only [this, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    linarith
  have hup1 : 1 ≤ 4 * sinDeg α ^ 2 := by nlinarith only [hsin_ge]
  have hcos_ge : 1 / 2 ≤ cosDeg α := by
    rw [← cosDeg_60]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hα2
  have hcut : ∀ t ∈ Set.Icc 1 (4 * sinDeg α ^ 2), t ≤ 2 + 2 * cosDeg α := by
    intro t ht; linarith [ht.2]
  have hconc : ConcaveOn ℝ (Set.Icc 1 (4 * sinDeg α ^ 2)) (fun t => G_central K α t) := by
    have hsub : Set.Icc 1 (4 * sinDeg α ^ 2) ⊆ Set.Icc 1 3 := Set.Icc_subset_Icc_right hup3
    have hconv := fCentral_arcsin_convexOn.subset hsub (convex_Icc _ _)
    have haff : ConcaveOn ℝ (Set.Icc 1 (4 * sinDeg α ^ 2))
        (fun t => A_const * t * cotDeg α - 20 + K * (α - 60)) := by
      apply concaveOn_Icc_of_deriv2_nonpos (f' := fun _ => A_const * cotDeg α) (f'' := fun _ => 0)
      · fun_prop
      · intro t _
        have h := (((hasDerivAt_id t).const_mul A_const).mul_const (cotDeg α)).sub_const 20 |>.add_const (K * (α - 60))
        have heq : A_const * 1 * cotDeg α = A_const * cotDeg α := by ring
        exact heq ▸ h
      · intro t _; exact hasDerivAt_const t _
      · intro _ _; exact le_rfl
    have hsum := haff.add hconv.neg
    refine hsum.congr ?_
    intro t ht
    simp only [Pi.add_apply, Pi.neg_apply, G_central]
    rw [Cstar_eq_arcsin_of_le hα1 (by linarith) ht.1 ht.2 (hcut t ht)]
    ring
  exact concaveOn_Icc_min hconc h1 h2 ⟨hx1, hx2⟩
private lemma G_ge_min_ge60 {K α x m : ℝ} (hα1 : 60 ≤ α) (hα2 : α ≤ 120)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 4 * sinDeg α ^ 2)
    (h1 : m ≤ G_central K α 1)
    (hb : m ≤ G_central K α (2 + 2 * cosDeg α))
    (h2 : m ≤ G_central K α (4 * sinDeg α ^ 2)) :
    m ≤ G_central K α x := by
  have hcos_hi : cosDeg α ≤ 1 / 2 := by
    rw [← cosDeg_60]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ hα1
  have hcos_lo : -(1 / 2) ≤ cosDeg α := by
    have h120 : cosDeg 120 = -(1 / 2) := by
      have : (120 : ℝ) = 180 - 60 := by norm_num
      rw [this, cosDeg_180_sub, cosDeg_60]
    rw [← h120]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hα2
  set xstar := 2 + 2 * cosDeg α
  have hxs1 : 1 ≤ xstar := by linarith
  have hxs3 : xstar ≤ 3 := by linarith
  have hxs_le : xstar ≤ 4 * sinDeg α ^ 2 := by
    have hsc := sinDeg_sq_add_cosDeg_sq α
    nlinarith only [hxs3, hsc]
  have hup4 : 4 * sinDeg α ^ 2 ≤ 4 := by
    have := Real.sin_le_one (degToRad α)
    have := Real.neg_one_le_sin (degToRad α)
    unfold sinDeg; nlinarith
  by_cases hx : x ≤ xstar
  · have hconc : ConcaveOn ℝ (Set.Icc 1 xstar) (fun t => G_central K α t) := by
      have hconv := fCentral_arcsin_convexOn.subset (Set.Icc_subset_Icc_right hxs3) (convex_Icc _ _)
      have haff : ConcaveOn ℝ (Set.Icc 1 xstar)
          (fun t => A_const * t * cotDeg α - 20 + K * (α - 60)) := by
        apply concaveOn_Icc_of_deriv2_nonpos (f' := fun _ => A_const * cotDeg α) (f'' := fun _ => 0)
        · fun_prop
        · intro t _
          have h := (((hasDerivAt_id t).const_mul A_const).mul_const (cotDeg α)).sub_const 20 |>.add_const (K * (α - 60))
          have heq : A_const * 1 * cotDeg α = A_const * cotDeg α := by ring
          exact heq ▸ h
        · intro t _; exact hasDerivAt_const t _
        · intro _ _; exact le_rfl
      refine (haff.add hconv.neg).congr ?_
      intro t ht
      simp only [Pi.add_apply, Pi.neg_apply, G_central]
      rw [Cstar_eq_arcsin_of_le (by linarith) hα2 ht.1 (ht.2.trans hxs_le) ht.2]
      ring
    exact concaveOn_Icc_min hconc h1 hb ⟨hx1, hx⟩
  · push Not at hx
    have haff : ConcaveOn ℝ (Set.Icc xstar (4 * sinDeg α ^ 2)) (fun t => G_central K α t) := by
      have h0 : ConcaveOn ℝ (Set.Icc xstar (4 * sinDeg α ^ 2))
          (fun t => A_const * t * cotDeg α - 20 + K * (α - 60) - fCentral (180 - α)) := by
        apply concaveOn_Icc_of_deriv2_nonpos (f' := fun _ => A_const * cotDeg α) (f'' := fun _ => 0)
        · fun_prop
        · intro t _
          have h := ((((hasDerivAt_id t).const_mul A_const).mul_const (cotDeg α)).sub_const 20
            |>.add_const (K * (α - 60))).sub_const (fCentral (180 - α))
          have heq : A_const * 1 * cotDeg α = A_const * cotDeg α := by ring
          exact heq ▸ h
        · intro t _; exact hasDerivAt_const t _
        · intro _ _; exact le_rfl
      refine h0.congr ?_
      intro t ht
      dsimp only [G_central]
      rw [Cstar_eq_180_sub_of_ge hα1 hα2 (by linarith [ht.1]) ht.1]
    exact concaveOn_Icc_min haff hb h2 ⟨le_of_lt hx, hx2⟩
private lemma G_at_one {K α : ℝ} (hα1 : 30 ≤ α) (hα2 : α ≤ 120) :
    G_central K α 1 = A_const * cotDeg α - 20 + K * (α - 60) := by
  unfold G_central
  have hcos : -(1 / 2) ≤ cosDeg α := by
    have h120 : cosDeg 120 = -(1 / 2) := by
      rw [show (120 : ℝ) = 180 - 60 by norm_num, cosDeg_180_sub, cosDeg_60]
    rw [← h120]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hα2
  have hsin_ge : 1 / 2 ≤ sinDeg α := by
    by_cases h90 : α ≤ 90
    · rw [← sinDeg_30]
      exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h90⟩ hα1
    · push Not at h90
      rw [← sinDeg_180_sub, show sinDeg (180 - α) = sinDeg (180 - α) from rfl]
      have h60 : sinDeg 60 ≤ sinDeg (180 - α) :=
        sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [sinDeg_60] at h60
      linarith [sqrt3_gt]
  rw [Cstar_eq_arcsin_of_le hα1 hα2 le_rfl (by nlinarith only [hsin_ge]) (by linarith)]
  simp only [Real.sqrt_one, arcsinDeg_half]
  norm_num [fCentral_60]
private lemma hasDerivAt_cotDeg {t : ℝ} (hs : sinDeg t ≠ 0) :
    HasDerivAt cotDeg (-(Real.pi / 180) / sinDeg t ^ 2) t := by
  unfold cotDeg
  have h := (hasDerivAt_cosDeg t).div (hasDerivAt_sinDeg t) hs
  have heq : (-(Real.pi / 180 * sinDeg t) * sinDeg t -
      cosDeg t * (Real.pi / 180 * cosDeg t)) / sinDeg t ^ 2 =
      -(Real.pi / 180) / sinDeg t ^ 2 := by
    have hsc := sinDeg_sq_add_cosDeg_sq t
    field_simp
    nlinarith only [hsc]
  exact heq ▸ h
private lemma sinDeg_ge_of_mem_Icc {α c : ℝ} (hc1 : 30 ≤ c) (hc2 : c ≤ 60)
    (hα1 : c ≤ α) (hα2 : α ≤ 120) : sinDeg c ≤ sinDeg α := by
  by_cases h90 : α ≤ 90
  · exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h90⟩ hα1
  · push Not at h90
    rw [← sinDeg_180_sub α]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
private lemma G1_27_nonneg {α : ℝ} (hα1 : 49 ≤ α) (hα2 : α ≤ 120) :
    0 ≤ G_central 2.7 α 1 := by
  rw [G_at_one (by linarith) hα2]
  set f : ℝ → ℝ := fun t => A_const * cotDeg t - 20 + 2.7 * (t - 60)
  have hmono : MonotoneOn f (Set.Icc 49 120) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 49 120)
    · intro t ht
      unfold f cotDeg
      have hs : sinDeg t ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
      exact ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20 |>.add
        (((hasDerivAt_id t).sub_const 60).const_mul 2.7)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hs : sinDeg t ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
      exact ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20 |>.add
        (((hasDerivAt_id t).sub_const 60).const_mul 2.7)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hs : sinDeg t ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
      have hd : HasDerivAt f (2.7 - A_const * (Real.pi / 180) / sinDeg t ^ 2) t := by
        have h := ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20).add
          (((hasDerivAt_id t).sub_const 60).const_mul (2.7 : ℝ))
        have heq : A_const * (-(Real.pi / 180) / sinDeg t ^ 2) + 2.7 * 1 =
            2.7 - A_const * (Real.pi / 180) / sinDeg t ^ 2 := by ring
        exact heq ▸ h
      rw [hd.deriv]
      have hst : sinDeg 49 ≤ sinDeg t :=
        sinDeg_ge_of_mem_Icc (by norm_num) (by norm_num) (le_of_lt ht.1) (le_of_lt ht.2)
      have hs49 : (0.656 : ℝ) < sinDeg 49 :=
        lt_trans sinDeg_41_gt (sinDeg_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
      have hsq : (0.43 : ℝ) < sinDeg t ^ 2 := by nlinarith only [hst, hs49]
      have hA : A_const < 57.74 := by
        unfold A_const; rw [div_lt_iff₀ (by positivity)]; linarith [sqrt3_gt]
      have hpi := pi_lt_314160
      have hs0 : 0 < sinDeg t ^ 2 := by linarith
      rw [sub_nonneg, div_le_iff₀ hs0]
      nlinarith only [hsq, hA, hpi, show (0 : ℝ) < A_const by unfold A_const; positivity]
  have h49 : 0 ≤ f 49 := by
    unfold f A_const
    have hcot := cotDeg_49_gt
    have h3 := sqrt3_lt
    have hA : (57.73 : ℝ) < 100 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    nlinarith only [hcot, hA]
  exact h49.trans (hmono ⟨le_rfl, by norm_num⟩ ⟨hα1, hα2⟩ hα1)
private lemma G1_24_monoOn : MonotoneOn (fun t => A_const * cotDeg t - 20 + 2.4 * (t - 60)) (Set.Icc 41 120) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 41 120)
  · intro t ht
    have hs : sinDeg t ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
    exact ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20 |>.add
      (((hasDerivAt_id t).sub_const 60).const_mul 2.4)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hs : sinDeg t ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
    exact ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20 |>.add
      (((hasDerivAt_id t).sub_const 60).const_mul 2.4)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hs : sinDeg t ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
    have hd : HasDerivAt (fun u => A_const * cotDeg u - 20 + 2.4 * (u - 60))
        (2.4 - A_const * (Real.pi / 180) / sinDeg t ^ 2) t := by
      have h := ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20).add
        (((hasDerivAt_id t).sub_const 60).const_mul (2.4 : ℝ))
      have heq : A_const * (-(Real.pi / 180) / sinDeg t ^ 2) + 2.4 * 1 =
          2.4 - A_const * (Real.pi / 180) / sinDeg t ^ 2 := by ring
      exact heq ▸ h
    rw [hd.deriv]
    have hst : sinDeg 41 ≤ sinDeg t :=
      sinDeg_ge_of_mem_Icc (by norm_num) (by norm_num) (le_of_lt ht.1) (le_of_lt ht.2)
    have hs41 := sinDeg_41_gt
    have hsq : (0.430336 : ℝ) < sinDeg t ^ 2 := by nlinarith only [hst, hs41]
    have hA : A_const < 57.736 := by
      unfold A_const; rw [div_lt_iff₀ (by positivity)]; linarith [sqrt3_gt]
    have hpi := pi_lt_314160
    have hs0 : 0 < sinDeg t ^ 2 := by linarith
    rw [sub_nonneg, div_le_iff₀ hs0]
    nlinarith only [hsq, hA, hpi, show (0 : ℝ) < A_const by unfold A_const; positivity]
private lemma G1_24_ge_073 {α : ℝ} (hα1 : 30 ≤ α) (hα2 : α ≤ 120) :
    (0.73 : ℝ) ≤ G_central 2.4 α 1 := by
  rw [G_at_one hα1 hα2]
  set f : ℝ → ℝ := fun t => A_const * cotDeg t - 20 + 2.4 * (t - 60)
  have hbound_le41 : ∀ t ∈ Set.Icc 30 41, (0.73 : ℝ) ≤ f t := by
    intro t ht
    set g : ℝ → ℝ := fun u => f u - (f 40 + (2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2) * (u - 40))
    have hconv : ConvexOn ℝ (Set.Icc 30 41) f := by
      apply convexOn_Icc_of_deriv2_nonneg
        (f' := fun u => 2.4 - A_const * (Real.pi / 180) / sinDeg u ^ 2)
        (f'' := fun u => 2 * A_const * (Real.pi / 180) ^ 2 * cosDeg u / sinDeg u ^ 3)
      · intro u hu
        have hs : sinDeg u ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2]))
        exact ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20 |>.add
          (((hasDerivAt_id u).sub_const 60).const_mul 2.4)).continuousAt.continuousWithinAt
      · intro u hu
        have hs : sinDeg u ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2]))
        have h := ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20).add
          (((hasDerivAt_id u).sub_const 60).const_mul (2.4 : ℝ))
        have heq : A_const * (-(Real.pi / 180) / sinDeg u ^ 2) + 2.4 * 1 =
            2.4 - A_const * (Real.pi / 180) / sinDeg u ^ 2 := by ring
        exact heq ▸ h
      · intro u hu
        have hs : sinDeg u ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2]))
        have hsq : HasDerivAt (fun v => sinDeg v ^ 2) (2 * sinDeg u * (Real.pi / 180 * cosDeg u)) u := by
          have := (hasDerivAt_sinDeg u).fun_pow 2
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        have hdiv := (hasDerivAt_const u (A_const * (Real.pi / 180))).div hsq (pow_ne_zero 2 hs)
        have h := (hasDerivAt_const u (2.4 : ℝ)).sub hdiv
        have heq : 0 - (0 * sinDeg u ^ 2 - A_const * (Real.pi / 180) *
            (2 * sinDeg u * (Real.pi / 180 * cosDeg u))) / (sinDeg u ^ 2) ^ 2 =
            2 * A_const * (Real.pi / 180) ^ 2 * cosDeg u / sinDeg u ^ 3 := by
          field_simp; ring
        exact heq ▸ h
      · intro u hu
        have hs : 0 < sinDeg u := sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2])
        have hc : 0 < cosDeg u := cosDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2])
        have hA : 0 < A_const := by unfold A_const; positivity
        positivity
    have htan : f 40 + (2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2) * (t - 40) ≤ f t := by
      have hd40 : HasDerivAt f (2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2) 40 := by
        have hs : sinDeg 40 ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by norm_num) (by norm_num))
        have h := ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20).add
          (((hasDerivAt_id 40).sub_const 60).const_mul (2.4 : ℝ))
        have heq : A_const * (-(Real.pi / 180) / sinDeg 40 ^ 2) + 2.4 * 1 =
            2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2 := by ring
        exact heq ▸ h
      have hg0 : g 40 = 0 := by unfold g; ring
      have hdg : ∀ u ∈ Set.Ioo 30 41, HasDerivAt g
          ((A_const * (Real.pi / 180)) * (1 / sinDeg 40 ^ 2 - 1 / sinDeg u ^ 2)) u := by
        intro u hu
        have hs : sinDeg u ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2]))
        have hdf : HasDerivAt f (2.4 - A_const * (Real.pi / 180) / sinDeg u ^ 2) u := by
          have h := ((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20).add
            (((hasDerivAt_id u).sub_const 60).const_mul (2.4 : ℝ))
          have heq : A_const * (-(Real.pi / 180) / sinDeg u ^ 2) + 2.4 * 1 =
              2.4 - A_const * (Real.pi / 180) / sinDeg u ^ 2 := by ring
          exact heq ▸ h
        have hdl : HasDerivAt (fun v => f 40 + (2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2) * (v - 40))
            (2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2) u := by
          simpa using (((hasDerivAt_id u).sub_const 40).const_mul _).const_add (f 40)
        have hd := hdf.sub hdl
        have heq : (2.4 - A_const * (Real.pi / 180) / sinDeg u ^ 2) -
            (2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2) =
            A_const * (Real.pi / 180) * (1 / sinDeg 40 ^ 2 - 1 / sinDeg u ^ 2) := by ring
        exact heq ▸ hd
      have hcont_g : ContinuousOn g (Set.Icc 30 41) := by
        intro u hu
        have hs : sinDeg u ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2]))
        exact (((hasDerivAt_cotDeg hs).const_mul A_const |>.sub_const 20 |>.add
          (((hasDerivAt_id u).sub_const 60).const_mul 2.4)).sub
          ((((hasDerivAt_id u).sub_const 40).const_mul _).const_add (f 40))).continuousAt.continuousWithinAt
      have hg_nonneg : 0 ≤ g t := by
        by_cases ht40 : t ≤ 40
        · have hanti : AntitoneOn g (Set.Icc 30 40) := by
            apply antitoneOn_of_deriv_nonpos (convex_Icc 30 40)
            · exact hcont_g.mono (Set.Icc_subset_Icc_right (by norm_num))
            · intro u hu; rw [interior_Icc] at hu
              exact (hdg u ⟨hu.1, by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt
            · intro u hu; rw [interior_Icc] at hu
              rw [(hdg u ⟨hu.1, by linarith [hu.2]⟩).deriv]
              have hsu : sinDeg u < sinDeg 40 :=
                sinDeg_strictMonoOn ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, by norm_num⟩ hu.2
              have hsu0 : 0 < sinDeg u := sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2])
              have h400 : 0 < sinDeg 40 := sinDeg_pos_of_mem_Ioo (by norm_num) (by norm_num)
              have hsq : sinDeg u ^ 2 < sinDeg 40 ^ 2 := by nlinarith only [hsu, hsu0]
              have hA : 0 < A_const := by unfold A_const; positivity
              have hpi := Real.pi_pos
              have hdiv : 1 / sinDeg 40 ^ 2 ≤ 1 / sinDeg u ^ 2 :=
                one_div_le_one_div_of_le (sq_pos_of_pos hsu0) (le_of_lt hsq)
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          rw [← hg0]; exact hanti ⟨ht.1, ht40⟩ ⟨by norm_num, le_rfl⟩ ht40
        · push Not at ht40
          have hmono : MonotoneOn g (Set.Icc 40 41) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc 40 41)
            · exact hcont_g.mono (Set.Icc_subset_Icc_left (by norm_num))
            · intro u hu; rw [interior_Icc] at hu
              exact (hdg u ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt
            · intro u hu; rw [interior_Icc] at hu
              rw [(hdg u ⟨by linarith [hu.1], hu.2⟩).deriv]
              have hsu : sinDeg 40 < sinDeg u :=
                sinDeg_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1
              have hsu0 : 0 < sinDeg u := sinDeg_pos_of_mem_Ioo (by linarith [hu.1]) (by linarith [hu.2])
              have h400 : 0 < sinDeg 40 := sinDeg_pos_of_mem_Ioo (by norm_num) (by norm_num)
              have hsq : sinDeg 40 ^ 2 < sinDeg u ^ 2 := by nlinarith only [hsu, h400]
              have hA : 0 < A_const := by unfold A_const; positivity
              have hpi := Real.pi_pos
              have hdiv : 1 / sinDeg u ^ 2 ≤ 1 / sinDeg 40 ^ 2 :=
                one_div_le_one_div_of_le (sq_pos_of_pos h400) (le_of_lt hsq)
              exact mul_nonneg (by positivity) (by linarith)
          rw [← hg0]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt ht40, ht.2⟩ (le_of_lt ht40)
      unfold g at hg_nonneg; linarith
    have hf40 : (0.78 : ℝ) < f 40 := by
      unfold f A_const
      have hcot := cotDeg_40_gt
      have hA : (57.735 : ℝ) < 100 / Real.sqrt 3 := by
        rw [lt_div_iff₀ (by positivity)]; linarith [sqrt3_lt]
      nlinarith only [hcot, hA]
    have hd40_lo : (-0.05 : ℝ) < 2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2 := by
      have hs := sinDeg_40_gt
      have hsq : (0.413 : ℝ) < sinDeg 40 ^ 2 := by nlinarith only [hs]
      have hA : A_const < 57.736 := by
        unfold A_const; rw [div_lt_iff₀ (by positivity)]; linarith [sqrt3_gt]
      have hpi := pi_lt_314160
      have hs0 : 0 < sinDeg 40 ^ 2 := by linarith
      have hdiv : A_const * (Real.pi / 180) / sinDeg 40 ^ 2 < 2.45 := by
        rw [div_lt_iff₀ hs0]
        nlinarith only [hsq, hA, hpi, Real.pi_pos]
      linarith
    have hd40_hi : 2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2 < 0 := by
      have hs := sinDeg_40_lt
      have hsq : sinDeg 40 ^ 2 < (0.4134 : ℝ) := by
        have h0 := sinDeg_pos_of_mem_Ioo (t := 40) (by norm_num) (by norm_num)
        nlinarith only [hs, h0]
      have hA : (57.735 : ℝ) < A_const := by
        unfold A_const; rw [lt_div_iff₀ (by positivity)]; linarith [sqrt3_lt]
      have hpi := pi_gt_314159
      have hs0 : 0 < sinDeg 40 ^ 2 := sq_pos_of_pos (sinDeg_pos_of_mem_Ioo (by norm_num) (by norm_num))
      rw [sub_lt_zero, lt_div_iff₀ hs0]
      nlinarith only [hsq, hA, hpi]
    have hprod : (-0.05 : ℝ) ≤ (2.4 - A_const * (Real.pi / 180) / sinDeg 40 ^ 2) * (t - 40) := by
      by_cases ht40 : t ≤ 40
      · nlinarith only [hd40_hi, ht40]
      · nlinarith only [hd40_lo, hd40_hi, ht.2]
    linarith
  by_cases h41 : α ≤ 41
  · exact hbound_le41 α ⟨hα1, h41⟩
  · push Not at h41
    exact (hbound_le41 41 ⟨by norm_num, le_rfl⟩).trans
      (G1_24_monoOn ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h41, hα2⟩ (le_of_lt h41))
private lemma G1_24_ge_17 {α : ℝ} (hα1 : 45 ≤ α) (hα2 : α ≤ 49) :
    (1.7 : ℝ) ≤ G_central 2.4 α 1 := by
  rw [G_at_one (by linarith) (by linarith)]
  have h45 : (1.7 : ℝ) ≤ A_const * cotDeg 45 - 20 + 2.4 * (45 - 60) := by
    have hcot45 : cotDeg 45 = 1 := by
      unfold cotDeg; rw [cosDeg_45, sinDeg_45, div_self (by positivity)]
    rw [hcot45]
    have hA : (57.73 : ℝ) < A_const := by
      unfold A_const; rw [lt_div_iff₀ (by positivity)]; linarith [sqrt3_lt]
    linarith
  exact h45.trans (G1_24_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hα1)
private lemma G_upper_le60_eq {K α : ℝ} (hα1 : 30 ≤ α) (hα2 : α ≤ 60) :
    G_central K α (4 * sinDeg α ^ 2) =
      200 * b * sinDeg (2 * α) - 40 + K * (α - 60) - (8 / 3) * α := by
  have hcos : 1 / 2 ≤ cosDeg α := by
    rw [← cosDeg_60]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hα2
  have hsin_le : sinDeg α ≤ Real.sqrt 3 / 2 := by
    rw [← sinDeg_60]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hα2
  have hsin_ge : 1 / 2 ≤ sinDeg α := by
    rw [← sinDeg_30]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hα1
  have hup3 : 4 * sinDeg α ^ 2 ≤ 3 := by
    have := mul_self_le_mul_self (by linarith) hsin_le
    nlinarith only [this, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  unfold G_central
  rw [Cstar_eq_arcsin_of_le hα1 (by linarith) (by nlinarith only [hsin_ge]) le_rfl (by linarith)]
  have hsq : Real.sqrt (4 * sinDeg α ^ 2) / 2 = sinDeg α := by
    rw [show 4 * sinDeg α ^ 2 = (2 * sinDeg α) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring
  rw [hsq, arcsinDeg_sinDeg (by linarith) (by linarith)]
  unfold fCentral A_const b cotDeg
  have hs0 : sinDeg α ≠ 0 := by linarith
  have hsin2 : sinDeg (2 * α) = 2 * sinDeg α * cosDeg α := by
    unfold sinDeg cosDeg; rw [degToRad_mul, Real.sin_two_mul]
  rw [hsin2]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  ring
private lemma G_upper_le60_concaveOn (K : ℝ) :
    ConcaveOn ℝ (Set.Icc 30 60) (fun α => 200 * b * sinDeg (2 * α) - 40 + K * (α - 60) - (8 / 3) * α) := by
  apply concaveOn_Icc_of_deriv2_nonpos
    (f' := fun α => 400 * b * (Real.pi / 180) * cosDeg (2 * α) + K - 8 / 3)
    (f'' := fun α => -(800 * b * (Real.pi / 180) ^ 2 * sinDeg (2 * α)))
  · intro α _; unfold sinDeg degToRad; fun_prop
  · intro α _
    have hsin2 : HasDerivAt (fun t => sinDeg (2 * t)) (2 * (Real.pi / 180 * cosDeg (2 * α))) α := by
      have h := (hasDerivAt_sinDeg (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)
      have heq : Real.pi / 180 * cosDeg (2 * α) * (2 * 1) = 2 * (Real.pi / 180 * cosDeg (2 * α)) := by ring
      exact heq ▸ h
    have h1 := ((hsin2.const_mul (200 * b)).sub_const 40).add (((hasDerivAt_id α).sub_const 60).const_mul K)
    have h2 := h1.sub ((hasDerivAt_id α).const_mul (8 / 3 : ℝ))
    have heq : 200 * b * (2 * (Real.pi / 180 * cosDeg (2 * α))) + K * 1 - 8 / 3 * 1 =
        400 * b * (Real.pi / 180) * cosDeg (2 * α) + K - 8 / 3 := by ring
    exact heq ▸ h2
  · intro α _
    have hcos2 : HasDerivAt (fun t => cosDeg (2 * t)) (-(2 * (Real.pi / 180 * sinDeg (2 * α)))) α := by
      have h := (hasDerivAt_cosDeg (2 * α)).comp α ((hasDerivAt_id α).const_mul 2)
      have heq : -(Real.pi / 180 * sinDeg (2 * α)) * (2 * 1) = -(2 * (Real.pi / 180 * sinDeg (2 * α))) := by ring
      exact heq ▸ h
    have h := ((hcos2.const_mul (400 * b * (Real.pi / 180))).add_const K).sub_const (8 / 3 : ℝ)
    have heq : 400 * b * (Real.pi / 180) * -(2 * (Real.pi / 180 * sinDeg (2 * α))) =
        -(800 * b * (Real.pi / 180) ^ 2 * sinDeg (2 * α)) := by ring
    exact heq ▸ h
  · intro α hα
    have hsin : 0 < sinDeg (2 * α) := sinDeg_pos_of_mem_Ioo (by linarith [hα.1]) (by linarith [hα.2])
    have hb := b_pos
    have hpi := Real.pi_pos
    exact neg_nonpos.mpr (by positivity)
private lemma G_upper_le60_at_60 (K : ℝ) :
    200 * b * sinDeg (2 * 60) - 40 + K * (60 - 60) - (8 / 3) * 60 = 0 := by
  have h120 : sinDeg (2 * 60) = Real.sqrt 3 / 2 := by
    rw [show (2 * 60 : ℝ) = 180 - 60 by norm_num, sinDeg_180_sub, sinDeg_60]
  rw [h120]; unfold b
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring
private lemma G_upper_le60_24_ge8 {α : ℝ} (hα1 : 30 ≤ α) (hα2 : α ≤ 49) :
    8 ≤ G_central 2.4 α (4 * sinDeg α ^ 2) := by
  rw [G_upper_le60_eq hα1 (by linarith)]
  have hconc := (G_upper_le60_concaveOn 2.4).subset (Set.Icc_subset_Icc_right (by norm_num)) (convex_Icc 30 49)
  refine concaveOn_Icc_min hconc ?_ ?_ ⟨hα1, hα2⟩
  · have h60 : sinDeg (2 * 30) = Real.sqrt 3 / 2 := by norm_num [sinDeg_60]
    rw [h60]; unfold b
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; norm_num
  · have h98 : (0.98 : ℝ) < sinDeg (2 * 49) := by
      have : (2 * 49 : ℝ) = 98 := by norm_num
      rw [this]; exact sinDeg_98_gt
    have hb := b_gt
    nlinarith only [h98, hb]
private lemma G_upper_le60_24_nonneg {α : ℝ} (hα1 : 49 ≤ α) (hα2 : α ≤ 60) :
    0 ≤ G_central 2.4 α (4 * sinDeg α ^ 2) := by
  rw [G_upper_le60_eq (by linarith) hα2]
  have hconc := (G_upper_le60_concaveOn 2.4).subset (Set.Icc_subset_Icc_left (by norm_num)) (convex_Icc 49 60)
  refine concaveOn_Icc_min hconc ?_ (by rw [G_upper_le60_at_60]) ⟨hα1, hα2⟩
  have h98 : (0.98 : ℝ) < sinDeg (2 * 49) := by
    rw [show (2 * 49 : ℝ) = 98 by norm_num]; exact sinDeg_98_gt
  nlinarith only [h98, b_gt]
private lemma G_upper_le60_27_nonneg {α : ℝ} (hα1 : 49 ≤ α) (hα2 : α ≤ 60) :
    0 ≤ G_central 2.7 α (4 * sinDeg α ^ 2) := by
  rw [G_upper_le60_eq (by linarith) hα2]
  have hconc := (G_upper_le60_concaveOn 2.7).subset (Set.Icc_subset_Icc_left (by norm_num)) (convex_Icc 49 60)
  refine concaveOn_Icc_min hconc ?_ (by rw [G_upper_le60_at_60]) ⟨hα1, hα2⟩
  have h98 : (0.98 : ℝ) < sinDeg (2 * 49) := by
    rw [show (2 * 49 : ℝ) = 98 by norm_num]; exact sinDeg_98_gt
  nlinarith only [h98, b_gt]
private lemma G_upper_ge90_nonneg {K α : ℝ} (hK : 2.4 ≤ K) (hα1 : 90 ≤ α) (hα2 : α ≤ 120) :
    0 ≤ G_central K α (4 * sinDeg α ^ 2) := by
  have hcos_le : cosDeg α ≤ 0 := by
    rw [← cosDeg_90]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hα1
  have hcos_ge : -(1 / 2) ≤ cosDeg α := by
    have h120 : cosDeg 120 = -(1 / 2) := by
      rw [show (120 : ℝ) = 180 - 60 by norm_num, cosDeg_180_sub, cosDeg_60]
    rw [← h120]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hα2
  have hsc := sinDeg_sq_add_cosDeg_sq α
  have hcut : 2 + 2 * cosDeg α ≤ 4 * sinDeg α ^ 2 := by nlinarith only [hcos_le, hsc]
  have hup4 : 4 * sinDeg α ^ 2 ≤ 4 := by nlinarith only [hsc]
  unfold G_central
  rw [Cstar_eq_180_sub_of_ge (by linarith) hα2 (by positivity) hcut]
  unfold fCentral A_const b cotDeg
  have hs0 : sinDeg α ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith))
  have hs_ge : Real.sqrt 3 / 2 ≤ sinDeg α := by
    rw [← sinDeg_180_sub α, ← sinDeg_60]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsimp : 100 / Real.sqrt 3 * (4 * sinDeg α ^ 2) * (cosDeg α / sinDeg α) - 20 + K * (α - 60) -
      (4 / 3 * (180 - α - 60) - 100 * (2 / Real.sqrt 3 * sinDeg (180 - α) - 1)) =
      100 * (2 / Real.sqrt 3) * (sinDeg α * (2 * cosDeg α + 1)) + (K + 4 / 3) * α - 280 - 60 * K := by
    rw [sinDeg_180_sub]
    field_simp
    ring
  rw [hsimp]
  have hlow : 200 * cosDeg α + (K + 4 / 3) * α - 180 - 60 * K ≤
      100 * (2 / Real.sqrt 3) * (sinDeg α * (2 * cosDeg α + 1)) + (K + 4 / 3) * α - 280 - 60 * K := by
    have hfac : (Real.sqrt 3 / 2) * (2 * cosDeg α + 1) ≤ sinDeg α * (2 * cosDeg α + 1) :=
      mul_le_mul_of_nonneg_right hs_ge (by linarith)
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ 100 * (2 / Real.sqrt 3) by positivity)
    have heq : 100 * (2 / Real.sqrt 3) * (Real.sqrt 3 / 2 * (2 * cosDeg α + 1)) = 200 * cosDeg α + 100 := by
      field_simp; ring
    linarith
  refine le_trans ?_ hlow
  set L : ℝ → ℝ := fun t => 200 * cosDeg t + (K + 4 / 3) * t - 180 - 60 * K
  have hmono : MonotoneOn L (Set.Icc 90 120) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 90 120)
    · intro t _; unfold L cosDeg degToRad; fun_prop
    · intro t _
      have h := (((hasDerivAt_cosDeg t).const_mul 200).add
        ((hasDerivAt_id t).const_mul (K + 4 / 3))).sub_const 180 |>.sub_const (60 * K)
      exact h.differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt L ((K + 4 / 3) - 200 * (Real.pi / 180) * sinDeg t) t := by
        have h := (((hasDerivAt_cosDeg t).const_mul 200).add
          ((hasDerivAt_id t).const_mul (K + 4 / 3))).sub_const 180 |>.sub_const (60 * K)
        have heq : 200 * -(Real.pi / 180 * sinDeg t) + (K + 4 / 3) * 1 =
            (K + 4 / 3) - 200 * (Real.pi / 180) * sinDeg t := by ring
        exact heq ▸ h
      rw [hd.deriv]
      have hsin1 : sinDeg t ≤ 1 := Real.sin_le_one _
      have hpi := pi_lt_314160
      nlinarith only [hK, hsin1, hpi, Real.pi_pos]
  have hL90 : 0 ≤ L 90 := by
    unfold L; rw [cosDeg_90]; linarith
  exact hL90.trans (hmono ⟨le_rfl, by norm_num⟩ ⟨hα1, hα2⟩ hα1)
private lemma G_upper_ge60_le90 {K α : ℝ} (hα1 : 60 ≤ α) (hα2 : α ≤ 90) :
    G_central K α (2 + 2 * cosDeg α) ≤ G_central K α (4 * sinDeg α ^ 2) := by
  have hcos_nonneg : 0 ≤ cosDeg α := by
    rw [← cosDeg_90]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hα2
  have hcos_hi : cosDeg α ≤ 1 / 2 := by
    rw [← cosDeg_60]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hα1
  have hsc := sinDeg_sq_add_cosDeg_sq α
  have hcut : 2 + 2 * cosDeg α ≤ 4 * sinDeg α ^ 2 := by nlinarith only [hcos_hi, hsc]
  have hup4 : 4 * sinDeg α ^ 2 ≤ 4 := by nlinarith only [hsc]
  unfold G_central
  rw [Cstar_eq_180_sub_of_ge hα1 (by linarith) (by linarith) le_rfl,
      Cstar_eq_180_sub_of_ge hα1 (by linarith) (by positivity) hcut]
  have hcot : 0 ≤ cotDeg α := div_nonneg hcos_nonneg
    (le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith)))
  have hA : 0 ≤ A_const := by unfold A_const; positivity
  nlinarith only [hcut, mul_nonneg hA hcot]
noncomputable def S_K (K α : ℝ) : ℝ :=
  100 * b * cotDeg (α / 2) + (K + 4 / 3) * α - 280 - 60 * K
private lemma G_break_eq {K α : ℝ} (hα1 : 60 ≤ α) (hα2 : α ≤ 120) :
    G_central K α (2 + 2 * cosDeg α) = S_K K α := by
  have hcos_hi : cosDeg α ≤ 1 / 2 := by
    rw [← cosDeg_60]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hα1
  have hcos_lo : -(1 / 2) ≤ cosDeg α := by
    have h120 : cosDeg 120 = -(1 / 2) := by
      rw [show (120 : ℝ) = 180 - 60 by norm_num, cosDeg_180_sub, cosDeg_60]
    rw [← h120]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hα2
  unfold G_central S_K
  rw [Cstar_eq_180_sub_of_ge hα1 hα2 (by linarith) le_rfl]
  unfold fCentral A_const b cotDeg
  rw [sinDeg_180_sub]
  have hs0 : sinDeg α ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith))
  have hs20 : sinDeg (α / 2) ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith))
  have htrig : (1 + cosDeg α) * (cosDeg α / sinDeg α) + sinDeg α = cosDeg (α / 2) / sinDeg (α / 2) := by
    have hsin2 : sinDeg α = 2 * sinDeg (α / 2) * cosDeg (α / 2) := by
      unfold sinDeg cosDeg
      rw [show degToRad α = 2 * degToRad (α / 2) by unfold degToRad; ring, Real.sin_two_mul]
    have hcos2 : cosDeg α = 2 * cosDeg (α / 2) ^ 2 - 1 := by
      unfold cosDeg
      rw [show degToRad α = 2 * degToRad (α / 2) by unfold degToRad; ring, Real.cos_two_mul]
    have hsc2 := sinDeg_sq_add_cosDeg_sq (α / 2)
    field_simp
    rw [hcos2, hsin2]
    linear_combination 4 * sinDeg (α / 2) * cosDeg (α / 2) ^ 2 * hsc2
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  calc 100 / Real.sqrt 3 * (2 + 2 * cosDeg α) * (cosDeg α / sinDeg α) - 20 + K * (α - 60) -
        (4 / 3 * (180 - α - 60) - 100 * (2 / Real.sqrt 3 * sinDeg α - 1))
      = 100 * (2 / Real.sqrt 3) * ((1 + cosDeg α) * (cosDeg α / sinDeg α) + sinDeg α) +
        (K + 4 / 3) * α - 280 - 60 * K := by ring
    _ = 100 * (2 / Real.sqrt 3) * (cosDeg (α / 2) / sinDeg (α / 2)) +
        (K + 4 / 3) * α - 280 - 60 * K := by rw [htrig]
private lemma S_K_at_60 (K : ℝ) : S_K K 60 = 0 := by
  unfold S_K b cotDeg
  rw [show (60 : ℝ) / 2 = 30 by norm_num, cosDeg_30, sinDeg_30]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring
private lemma hasDerivAt_S_K (K : ℝ) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 360) :
    HasDerivAt (S_K K) ((K + 4 / 3) - 50 * b * (Real.pi / 180) / sinDeg (α / 2) ^ 2) α := by
  have hs : sinDeg (α / 2) ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith))
  have hcot : HasDerivAt (fun t => cotDeg (t / 2)) (-(Real.pi / 180) / sinDeg (α / 2) ^ 2 * (1 / 2)) α := by
    have h := (hasDerivAt_cotDeg hs).comp α ((hasDerivAt_id α).div_const 2)
    exact h
  unfold S_K
  have h := (((hcot.const_mul (100 * b)).add ((hasDerivAt_id α).const_mul (K + 4 / 3))).sub_const 280).sub_const (60 * K)
  have heq : 100 * b * (-(Real.pi / 180) / sinDeg (α / 2) ^ 2 * (1 / 2)) + (K + 4 / 3) * 1 =
      (K + 4 / 3) - 50 * b * (Real.pi / 180) / sinDeg (α / 2) ^ 2 := by ring
  exact heq ▸ h
private lemma hasDerivAt_S_K' (K : ℝ) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 360) :
    HasDerivAt (fun t => (K + 4 / 3) - 50 * b * (Real.pi / 180) / sinDeg (t / 2) ^ 2)
      (50 * b * (Real.pi / 180) ^ 2 * cosDeg (α / 2) / sinDeg (α / 2) ^ 3) α := by
  have hs : sinDeg (α / 2) ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith))
  have hsin : HasDerivAt (fun t => sinDeg (t / 2)) (Real.pi / 180 * cosDeg (α / 2) * (1 / 2)) α :=
    HasDerivAt.comp (h₂ := sinDeg) α (hasDerivAt_sinDeg (α / 2)) ((hasDerivAt_id α).div_const 2)
  have hsq : HasDerivAt (fun t => sinDeg (t / 2) ^ 2)
      (2 * sinDeg (α / 2) * (Real.pi / 180 * cosDeg (α / 2) * (1 / 2))) α := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsin.fun_pow 2
  have hdiv := (hasDerivAt_const α (50 * b * (Real.pi / 180))).div hsq (pow_ne_zero 2 hs)
  have h := (hasDerivAt_const α (K + 4 / 3)).sub hdiv
  have heq : 0 - (0 * sinDeg (α / 2) ^ 2 - 50 * b * (Real.pi / 180) *
      (2 * sinDeg (α / 2) * (Real.pi / 180 * cosDeg (α / 2) * (1 / 2)))) / (sinDeg (α / 2) ^ 2) ^ 2 =
      50 * b * (Real.pi / 180) ^ 2 * cosDeg (α / 2) / sinDeg (α / 2) ^ 3 := by
    field_simp; ring
  exact heq ▸ h
private lemma S_K_27_nonneg {α : ℝ} (hα1 : 60 ≤ α) (hα2 : α ≤ 120) :
    0 ≤ S_K 2.7 α := by
  have hmono : MonotoneOn (S_K 2.7) (Set.Icc 60 120) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 60 120)
    · intro t ht
      exact (hasDerivAt_S_K 2.7 (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hasDerivAt_S_K 2.7 (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hasDerivAt_S_K 2.7 (by linarith [ht.1]) (by linarith [ht.2])).deriv]
      have hsin : (1 / 2 : ℝ) ≤ sinDeg (t / 2) := by
        rw [← sinDeg_30]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1])
      have hsq : (1 / 4 : ℝ) ≤ sinDeg (t / 2) ^ 2 := by nlinarith only [hsin]
      have hb := b_lt
      have hpi := pi_lt_314160
      rw [sub_nonneg, div_le_iff₀ (by linarith)]
      nlinarith only [hsq, hb, hpi, Real.pi_pos]
  rw [← S_K_at_60 2.7]
  exact hmono ⟨le_rfl, by norm_num⟩ ⟨hα1, hα2⟩ hα1
private lemma S_K_24_bounds {α : ℝ} (hα1 : 60 ≤ α) (hα2 : α ≤ 120) :
    (-9 / 16 : ℝ) ≤ S_K 2.4 α ∧ (67.5 ≤ α → 0 ≤ S_K 2.4 α) := by
  set Q : ℝ → ℝ := fun t => S_K 2.4 t - (-0.3 * (t - 60) + 0.04 * (t - 60) ^ 2)
  set Q' : ℝ → ℝ := fun t =>
    ((2.4 + 4 / 3) - 50 * b * (Real.pi / 180) / sinDeg (t / 2) ^ 2) - (-0.3 + 0.08 * (t - 60))
  have hQ'_60 : 0 ≤ Q' 60 := by
    unfold Q'
    rw [show (60 : ℝ) / 2 = 30 by norm_num, sinDeg_30]
    have hb := b_lt
    have hpi := pi_lt_314160
    have hbp : b * Real.pi < 3.63 := by nlinarith only [hb, hpi, Real.pi_pos]
    have heq : 50 * b * (Real.pi / 180) / (1 / 2) ^ 2 = (200 / 180) * (b * Real.pi) := by ring
    linarith
  have hQ'_mono : MonotoneOn Q' (Set.Icc 60 67.5) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 60 67.5)
    · intro t ht
      have h1 := hasDerivAt_S_K' 2.4 (α := t) (by linarith [ht.1]) (by linarith [ht.2])
      have h2 := (((hasDerivAt_id t).sub_const 60).const_mul (0.08 : ℝ)).const_add (-0.3 : ℝ)
      exact (h1.fun_sub h2).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have h1 := hasDerivAt_S_K' 2.4 (α := t) (by linarith [ht.1]) (by linarith [ht.2])
      have h2 := (((hasDerivAt_id t).sub_const 60).const_mul (0.08 : ℝ)).const_add (-0.3 : ℝ)
      exact (h1.fun_sub h2).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have h1 := hasDerivAt_S_K' 2.4 (α := t) (by linarith [ht.1]) (by linarith [ht.2])
      have h2 : HasDerivAt (fun u : ℝ => -0.3 + 0.08 * (u - 60)) 0.08 t := by
        simpa using (((hasDerivAt_id t).sub_const 60).const_mul (0.08 : ℝ)).const_add (-0.3 : ℝ)
      rw [(h1.fun_sub h2).deriv]
      have hsin_le : sinDeg (t / 2) < 0.56 := lt_of_le_of_lt
        (sinDeg_strictMonoOn.monotoneOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by norm_num, by norm_num⟩ (by linarith [ht.2])) sinDeg_33_75_lt
      have hsin_pos : 0 < sinDeg (t / 2) := sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2])
      have hcos_ge : (0.83 : ℝ) < cosDeg (t / 2) := lt_of_lt_of_le cosDeg_33_75_gt
        (cosDeg_strictAntiOn.antitoneOn ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by norm_num, by norm_num⟩ (by linarith [ht.2]))
      have hsq : sinDeg (t / 2) ^ 2 < 0.3136 := by nlinarith only [hsin_le, hsin_pos]
      have hcube : sinDeg (t / 2) ^ 3 < 0.175616 := by nlinarith only [hsin_pos, hsq]
      have hpi := pi_gt_314159
      have hb := b_gt
      rw [sub_nonneg, le_div_iff₀ (pow_pos hsin_pos 3)]
      have hpi2 : (0.0003046 : ℝ) < (Real.pi / 180) ^ 2 := by nlinarith only [hpi]
      have h1 : (50 * 1.15470 * 0.0003046 : ℝ) < 50 * b * (Real.pi / 180) ^ 2 := by nlinarith only [
            hpi, hb]
      nlinarith only [hcos_ge, hcube, h1]
  have hQ_mono : MonotoneOn Q (Set.Icc 60 67.5) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 60 67.5)
    · intro t ht
      have h1 := hasDerivAt_S_K 2.4 (α := t) (by linarith [ht.1]) (by linarith [ht.2])
      have h2 := (((hasDerivAt_id t).sub_const 60).const_mul (-0.3 : ℝ)).add
        ((((hasDerivAt_id t).sub_const 60).pow 2).const_mul (0.04 : ℝ))
      exact (h1.fun_sub h2).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have h1 := hasDerivAt_S_K 2.4 (α := t) (by linarith [ht.1]) (by linarith [ht.2])
      have h2 := (((hasDerivAt_id t).sub_const 60).const_mul (-0.3 : ℝ)).add
        ((((hasDerivAt_id t).sub_const 60).pow 2).const_mul (0.04 : ℝ))
      exact (h1.fun_sub h2).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have h1 := hasDerivAt_S_K 2.4 (α := t) (by linarith [ht.1]) (by linarith [ht.2])
      have h2 : HasDerivAt (fun u : ℝ => -0.3 * (u - 60) + 0.04 * (u - 60) ^ 2) (-0.3 + 0.08 * (t - 60)) t := by
        have h := (((hasDerivAt_id t).sub_const 60).const_mul (-0.3 : ℝ)).add
          ((((hasDerivAt_id t).sub_const 60).pow 2).const_mul (0.04 : ℝ))
        have heq : -0.3 * 1 + 0.04 * (2 * (t - 60) ^ 1 * 1) = -0.3 + 0.08 * (t - 60) := by ring
        exact heq ▸ h
      rw [(h1.fun_sub h2).deriv]
      exact hQ'_60.trans (hQ'_mono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1))
  have hQ_60 : Q 60 = 0 := by unfold Q; rw [S_K_at_60]; ring
  have hS_675 : 0 ≤ S_K 2.4 67.5 := by
    have hq : 0 ≤ Q 67.5 := hQ_60 ▸ hQ_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    unfold Q at hq; linarith
  have hS'_675 : 0 < (2.4 + 4 / 3) - 50 * b * (Real.pi / 180) / sinDeg (67.5 / 2) ^ 2 := by
    have hq' : 0 ≤ Q' 67.5 := hQ'_60.trans (hQ'_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
    unfold Q' at hq'; linarith
  have hS_mono_ge : MonotoneOn (S_K 2.4) (Set.Icc 67.5 120) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 67.5 120)
    · intro t ht
      exact (hasDerivAt_S_K 2.4 (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hasDerivAt_S_K 2.4 (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hasDerivAt_S_K 2.4 (by linarith [ht.1]) (by linarith [ht.2])).deriv]
      have hsin : sinDeg (67.5 / 2) ≤ sinDeg (t / 2) :=
        sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1])
      have hs0 : 0 < sinDeg (67.5 / 2) := sinDeg_pos_of_mem_Ioo (by norm_num) (by norm_num)
      have hsq : sinDeg (67.5 / 2) ^ 2 ≤ sinDeg (t / 2) ^ 2 := by nlinarith only [hsin, hs0]
      have hdiv : 50 * b * (Real.pi / 180) / sinDeg (t / 2) ^ 2 ≤
          50 * b * (Real.pi / 180) / sinDeg (67.5 / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by have := b_pos; have := Real.pi_pos; positivity) (sq_pos_of_pos hs0) hsq
      linarith
  constructor
  · by_cases h67 : α ≤ 67.5
    · have hq : 0 ≤ Q α := hQ_60 ▸ hQ_mono ⟨le_rfl, by norm_num⟩ ⟨hα1, h67⟩ hα1
      unfold Q at hq
      have hquad : (-9 / 16 : ℝ) ≤ -0.3 * (α - 60) + 0.04 * (α - 60) ^ 2 := by
        nlinarith only [sq_nonneg (α - 60 - 3.75)]
      linarith
    · push Not at h67
      have h0 : 0 ≤ S_K 2.4 α := hS_675.trans (hS_mono_ge ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h67, hα2⟩ (le_of_lt h67))
      linarith
  · intro h67
    exact hS_675.trans (hS_mono_ge ⟨le_rfl, by norm_num⟩ ⟨h67, hα2⟩ h67)
private lemma G_27_nonneg {α x : ℝ} (hα : α ∈ Set.Icc 49 120) (hx : x ∈ Set.Icc 1 (4 * sinDeg α ^ 2)) :
    0 ≤ G_central 2.7 α x := by
  by_cases h60 : α ≤ 60
  · exact G_ge_min_le60 (by linarith [hα.1]) h60 hx.1 hx.2
      (G1_27_nonneg hα.1 hα.2) (G_upper_le60_27_nonneg hα.1 h60)
  · push Not at h60
    have hbr : 0 ≤ G_central 2.7 α (2 + 2 * cosDeg α) := by
      rw [G_break_eq (le_of_lt h60) hα.2]; exact S_K_27_nonneg (le_of_lt h60) hα.2
    have hup : 0 ≤ G_central 2.7 α (4 * sinDeg α ^ 2) := by
      by_cases h90 : α ≤ 90
      · exact hbr.trans (G_upper_ge60_le90 (le_of_lt h60) h90)
      · exact G_upper_ge90_nonneg (by norm_num) (le_of_lt (not_le.mp h90)) hα.2
    exact G_ge_min_ge60 (le_of_lt h60) hα.2 hx.1 hx.2 (G1_27_nonneg hα.1 hα.2) hbr hup
private lemma G_24_le45 {α x : ℝ} (hα : α ∈ Set.Icc 30 45) (hx : x ∈ Set.Icc 1 (4 * sinDeg α ^ 2)) :
    (0.73 : ℝ) ≤ G_central 2.4 α x := by
  exact G_ge_min_le60 hα.1 (by linarith [hα.2]) hx.1 hx.2
    (G1_24_ge_073 hα.1 (by linarith [hα.2]))
    (le_trans (by norm_num) (G_upper_le60_24_ge8 hα.1 (by linarith [hα.2])))
private lemma G_24_45_49 {α x : ℝ} (hα : α ∈ Set.Icc 45 49) (hx : x ∈ Set.Icc 1 (4 * sinDeg α ^ 2)) :
    (1.7 : ℝ) ≤ G_central 2.4 α x := by
  exact G_ge_min_le60 (by linarith [hα.1]) (by linarith [hα.2]) hx.1 hx.2
    (G1_24_ge_17 hα.1 hα.2)
    (le_trans (by norm_num) (G_upper_le60_24_ge8 (by linarith [hα.1]) hα.2))
private lemma G_24_ge675 {α x : ℝ} (hα : α ∈ Set.Icc 67.5 120) (hx : x ∈ Set.Icc 1 (4 * sinDeg α ^ 2)) :
    0 ≤ G_central 2.4 α x := by
  have hbr : 0 ≤ G_central 2.4 α (2 + 2 * cosDeg α) := by
    rw [G_break_eq (by linarith [hα.1]) hα.2]
    exact (S_K_24_bounds (by linarith [hα.1]) hα.2).2 hα.1
  have hup : 0 ≤ G_central 2.4 α (4 * sinDeg α ^ 2) := by
    by_cases h90 : α ≤ 90
    · exact hbr.trans (G_upper_ge60_le90 (by linarith [hα.1]) h90)
    · exact G_upper_ge90_nonneg le_rfl (le_of_lt (not_le.mp h90)) hα.2
  exact G_ge_min_ge60 (by linarith [hα.1]) hα.2 hx.1 hx.2
    (le_trans (by norm_num) (G1_24_ge_073 (by linarith [hα.1]) hα.2)) hbr hup
private lemma G_24_all {α x : ℝ} (hα : α ∈ Set.Icc 30 120) (hx : x ∈ Set.Icc 1 (4 * sinDeg α ^ 2)) :
    (-9 / 16 : ℝ) ≤ G_central 2.4 α x := by
  by_cases h60 : α ≤ 60
  · refine G_ge_min_le60 hα.1 h60 hx.1 hx.2
      (le_trans (by norm_num) (G1_24_ge_073 hα.1 hα.2)) ?_
    by_cases h49 : α ≤ 49
    · exact le_trans (by norm_num) (G_upper_le60_24_ge8 hα.1 h49)
    · exact le_trans (by norm_num) (G_upper_le60_24_nonneg (le_of_lt (not_le.mp h49)) h60)
  · push Not at h60
    have hbr : (-9 / 16 : ℝ) ≤ G_central 2.4 α (2 + 2 * cosDeg α) := by
      rw [G_break_eq (le_of_lt h60) hα.2]
      exact (S_K_24_bounds (le_of_lt h60) hα.2).1
    have hup : (-9 / 16 : ℝ) ≤ G_central 2.4 α (4 * sinDeg α ^ 2) := by
      by_cases h90 : α ≤ 90
      · exact hbr.trans (G_upper_ge60_le90 (le_of_lt h60) h90)
      · exact le_trans (by norm_num) (G_upper_ge90_nonneg le_rfl (le_of_lt (not_le.mp h90)) hα.2)
    exact G_ge_min_ge60 (le_of_lt h60) hα.2 hx.1 hx.2
      (le_trans (by norm_num) (G1_24_ge_073 hα.1 hα.2)) hbr hup
private lemma centralarea_ordered {α₁ α₂ α₃ x₁ x₂ x₃ : ℝ}
    (hsum : α₁ + α₂ + α₃ = 180) (h12 : α₁ ≤ α₂) (h23 : α₂ ≤ α₃)
    (hα₁ : α₁ ∈ Set.Icc 30 120) (hα₂ : α₂ ∈ Set.Icc 30 120) (hα₃ : α₃ ∈ Set.Icc 30 120)
    (hx₁ : x₁ ∈ Set.Icc 1 (4 * sinDeg α₁ ^ 2))
    (hx₂ : x₂ ∈ Set.Icc 1 (4 * sinDeg α₂ ^ 2))
    (hx₃ : x₃ ∈ Set.Icc 1 (4 * sinDeg α₃ ^ 2)) :
    fCentral (Cstar α₁ x₁) + fCentral (Cstar α₂ x₂) + fCentral (Cstar α₃ x₃) ≤
      100 * ((1 / Real.sqrt 3) * (x₁ * cotDeg α₁ + x₂ * cotDeg α₂ + x₃ * cotDeg α₃) - 1) + 40 := by
  have hkey : ∀ K : ℝ, 0 ≤ G_central K α₁ x₁ + G_central K α₂ x₂ + G_central K α₃ x₃ →
      fCentral (Cstar α₁ x₁) + fCentral (Cstar α₂ x₂) + fCentral (Cstar α₃ x₃) ≤
      100 * ((1 / Real.sqrt 3) * (x₁ * cotDeg α₁ + x₂ * cotDeg α₂ + x₃ * cotDeg α₃) - 1) + 40 := by
    intro K hK
    unfold G_central A_const at hK
    have hK0 : K * (α₁ - 60) + K * (α₂ - 60) + K * (α₃ - 60) = 0 := by
      linear_combination K * hsum
    have hfact : 100 * ((1 / Real.sqrt 3) * (x₁ * cotDeg α₁ + x₂ * cotDeg α₂ + x₃ * cotDeg α₃) - 1) + 40 =
        100 / Real.sqrt 3 * x₁ * cotDeg α₁ - 20 +
        (100 / Real.sqrt 3 * x₂ * cotDeg α₂ - 20) +
        (100 / Real.sqrt 3 * x₃ * cotDeg α₃ - 20) := by ring
    linarith
  by_cases h49 : 49 ≤ α₁
  · apply hkey 2.7
    have g1 := G_27_nonneg ⟨h49, hα₁.2⟩ hx₁
    have g2 := G_27_nonneg ⟨h49.trans h12, hα₂.2⟩ hx₂
    have g3 := G_27_nonneg ⟨(h49.trans h12).trans h23, hα₃.2⟩ hx₃
    linarith
  · push Not at h49
    by_cases h45 : α₁ ≤ 45
    · apply hkey 2.4
      have g1 := G_24_le45 ⟨hα₁.1, h45⟩ hx₁
      have g2 := G_24_all hα₂ hx₂
      have g3 := G_24_ge675 ⟨by linarith, hα₃.2⟩ hx₃
      linarith
    · push Not at h45
      apply hkey 2.4
      have g1 := G_24_45_49 ⟨le_of_lt h45, le_of_lt h49⟩ hx₁
      have g2 := G_24_all hα₂ hx₂
      have g3 := G_24_all hα₃ hx₃
      linarith
theorem centralarea {α₁ α₂ α₃ x₁ x₂ x₃ : ℝ}
    (hsum : α₁ + α₂ + α₃ = 180)
    (hα₁ : α₁ ∈ Set.Icc 30 120) (hα₂ : α₂ ∈ Set.Icc 30 120) (hα₃ : α₃ ∈ Set.Icc 30 120)
    (hx₁ : x₁ ∈ Set.Icc 1 (4 * sinDeg α₁ ^ 2))
    (hx₂ : x₂ ∈ Set.Icc 1 (4 * sinDeg α₂ ^ 2))
    (hx₃ : x₃ ∈ Set.Icc 1 (4 * sinDeg α₃ ^ 2)) :
    fCentral (Cstar α₁ x₁) + fCentral (Cstar α₂ x₂) + fCentral (Cstar α₃ x₃) ≤
      100 * ((1 / Real.sqrt 3) * (x₁ * cotDeg α₁ + x₂ * cotDeg α₂ + x₃ * cotDeg α₃) - 1) + 40 := by
  rcases le_total α₁ α₂ with h12 | h21
  · rcases le_total α₂ α₃ with h23 | h32
    · exact centralarea_ordered hsum h12 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
    · rcases le_total α₁ α₃ with h13 | h31
      · have h := centralarea_ordered (by linarith : α₁ + α₃ + α₂ = 180) h13 h32 hα₁ hα₃ hα₂ hx₁ hx₃ hx₂
        linarith
      · have h := centralarea_ordered (by linarith : α₃ + α₁ + α₂ = 180) h31 h12 hα₃ hα₁ hα₂ hx₃ hx₁ hx₂
        linarith
  · rcases le_total α₁ α₃ with h13 | h31
    · have h := centralarea_ordered (by linarith : α₂ + α₁ + α₃ = 180) h21 h13 hα₂ hα₁ hα₃ hx₂ hx₁ hx₃
      linarith
    · rcases le_total α₂ α₃ with h23 | h32
      · have h := centralarea_ordered (by linarith : α₂ + α₃ + α₁ = 180) h23 h31 hα₂ hα₃ hα₁ hx₂ hx₃ hx₁
        linarith
      · have h := centralarea_ordered (by linarith : α₃ + α₂ + α₁ = 180) h32 h21 hα₃ hα₂ hα₁ hx₃ hx₂ hx₁
        linarith
end ErdosOler.M1
end

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1.H1 := by
  unfold OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1.H1
  intro s c f a b d x y z h ha hb hd hx hy hz
  exact ErdosOler.M1.centralarea h ha hb hd hx hy hz
