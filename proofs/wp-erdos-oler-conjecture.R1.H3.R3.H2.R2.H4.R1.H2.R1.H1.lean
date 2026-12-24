import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1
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
/-!
# Triangle weight and Delaunay edge inequalities
Extracted from the original Claude Code-assisted Erdős–Oler formalization by drdedge.
This corresponds to Sections 2.3, 3 to 5 and 7.3 of
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (14 December 2026);
the argument here differs substantially: the case analysis
of Section 7 is replaced by a different one.
Version 2 withdraws the paper; its authors write that they found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026, and are therefore withdrawing that version. No new result is claimed; this is a formalization,
prepared with AI assistance.

-/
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
lemma cosDeg_zero : cosDeg 0 = 1 := by simp [cosDeg, degToRad_zero]
lemma sinDeg_30 : sinDeg 30 = 1 / 2 := by simp [sinDeg, degToRad_30, Real.sin_pi_div_six]
lemma cosDeg_30 : cosDeg 30 = Real.sqrt 3 / 2 := by simp [cosDeg, degToRad_30, Real.cos_pi_div_six]
lemma sinDeg_45 : sinDeg 45 = Real.sqrt 2 / 2 := by simp [sinDeg, degToRad_45, Real.sin_pi_div_four]
lemma cosDeg_45 : cosDeg 45 = Real.sqrt 2 / 2 := by simp [cosDeg, degToRad_45, Real.cos_pi_div_four]
lemma cosDeg_60 : cosDeg 60 = 1 / 2 := by simp [cosDeg, degToRad_60, Real.cos_pi_div_three]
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
theorem sinDeg_72_gt : (0.951 : ℝ) < sinDeg 72 :=
  sinDeg_gt_of_taylor (by norm_num) (by norm_num) (by
    simp only [sinTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num)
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
noncomputable def H (x : ℝ) : ℝ := 15 * min (x - 1) 1
noncomputable def g (t : ℝ) : ℝ := 115 + t - 100 * b * cosDeg t
noncomputable def gPos (t : ℝ) : ℝ := max 0 (g t)
noncomputable def p (x θ : ℝ) : ℝ :=
  if θ > 90 then -gPos (θ - 90)
  else gPos (min (90 - θ) (arcsinDeg (min 1 (max (x - 2) 0) / 2)))
noncomputable def B_heron (x y z : ℝ) : ℝ :=
  Real.sqrt (4 * y * z - (y + z - x) ^ 2) / Real.sqrt 3
structure ValidTri where
  x : ℝ
  y : ℝ
  z : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  hx : 1 ≤ x
  hy : 1 ≤ y
  hz : 1 ≤ z
  hα_pos : 0 < α
  hβ_pos : 0 < β
  hγ_pos : 0 < γ
  hsum : α + β + γ = 180
  hcos_α : x = y + z - 2 * Real.sqrt (y * z) * cosDeg α
  hcos_β : y = z + x - 2 * Real.sqrt (z * x) * cosDeg β
  hcos_γ : z = x + y - 2 * Real.sqrt (x * y) * cosDeg γ
  hcirc_α : x < 4 * sinDeg α ^ 2
  hcirc_β : y < 4 * sinDeg β ^ 2
  hcirc_γ : z < 4 * sinDeg γ ^ 2
namespace ValidTri
lemma x_lt_four (T : ValidTri) : T.x < 4 := by
  have h1 : sinDeg T.α ^ 2 ≤ 1 := by
    have := Real.sin_le_one (degToRad T.α)
    have := Real.neg_one_le_sin (degToRad T.α)
    unfold sinDeg; nlinarith
  linarith [T.hcirc_α]
lemma y_lt_four (T : ValidTri) : T.y < 4 := by
  have h1 : sinDeg T.β ^ 2 ≤ 1 := by
    have := Real.sin_le_one (degToRad T.β)
    have := Real.neg_one_le_sin (degToRad T.β)
    unfold sinDeg; nlinarith
  linarith [T.hcirc_β]
lemma z_lt_four (T : ValidTri) : T.z < 4 := by
  have h1 : sinDeg T.γ ^ 2 ≤ 1 := by
    have := Real.sin_le_one (degToRad T.γ)
    have := Real.neg_one_le_sin (degToRad T.γ)
    unfold sinDeg; nlinarith
  linarith [T.hcirc_γ]
private lemma angle_gt_30 {x θ : ℝ} (hx : 1 ≤ x) (hpos : 0 < θ) (h180 : θ < 180)
    (hcirc : x < 4 * sinDeg θ ^ 2) : 30 < θ := by
  by_contra h
  push Not at h
  have hs : sinDeg θ ≤ 1 / 2 := by
    rw [← sinDeg_30]
    exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ h
  have hs0 : 0 < sinDeg θ := sinDeg_pos_of_mem_Ioo hpos h180
  nlinarith only [hx, hcirc, hs, hs0]
lemma α_gt_30 (T : ValidTri) : 30 < T.α :=
  angle_gt_30 T.hx T.hα_pos (by linarith [T.hβ_pos, T.hγ_pos, T.hsum]) T.hcirc_α
lemma β_gt_30 (T : ValidTri) : 30 < T.β :=
  angle_gt_30 T.hy T.hβ_pos (by linarith [T.hα_pos, T.hγ_pos, T.hsum]) T.hcirc_β
lemma γ_gt_30 (T : ValidTri) : 30 < T.γ :=
  angle_gt_30 T.hz T.hγ_pos (by linarith [T.hα_pos, T.hβ_pos, T.hsum]) T.hcirc_γ
lemma α_lt_120 (T : ValidTri) : T.α < 120 := by linarith [T.β_gt_30, T.γ_gt_30, T.hsum]
lemma β_lt_120 (T : ValidTri) : T.β < 120 := by linarith [T.α_gt_30, T.γ_gt_30, T.hsum]
lemma γ_lt_120 (T : ValidTri) : T.γ < 120 := by linarith [T.α_gt_30, T.β_gt_30, T.hsum]
lemma B_heron_eq_xy_sinγ (T : ValidTri) :
    B_heron T.x T.y T.z = b * Real.sqrt (T.x * T.y) * sinDeg T.γ := by
  unfold B_heron b
  have hxy : 0 ≤ T.x * T.y := by nlinarith only [T.hx, T.hy]
  have hsin : 0 < sinDeg T.γ := sinDeg_pos_of_mem_Ioo T.hγ_pos (by linarith [T.γ_lt_120])
  have h1 : 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 = 4 * T.x * T.y - (T.x + T.y - T.z) ^ 2 := by ring
  rw [h1]
  have h2 : T.x + T.y - T.z = 2 * Real.sqrt (T.x * T.y) * cosDeg T.γ := by linarith [T.hcos_γ]
  rw [h2]
  have h3 : 4 * T.x * T.y - (2 * Real.sqrt (T.x * T.y) * cosDeg T.γ) ^ 2 =
      (2 * Real.sqrt (T.x * T.y) * sinDeg T.γ) ^ 2 := by
    have hsq : Real.sqrt (T.x * T.y) ^ 2 = T.x * T.y := Real.sq_sqrt hxy
    have hsc := sinDeg_sq_add_cosDeg_sq T.γ
    nlinarith only [hsq, hsc]
  rw [h3, Real.sqrt_sq (by positivity)]
  ring
lemma obtuse_opp_ge (T : ValidTri) (hγ : 90 < T.γ) :
    2 + 2 * sinDeg (T.γ - 90) ≤ T.z := by
  have hcos : cosDeg T.γ = -sinDeg (T.γ - 90) := by
    have := cosDeg_90_add (T.γ - 90)
    have heq : 90 + (T.γ - 90) = T.γ := by ring
    rw [heq] at this
    exact this
  have hsin : 0 ≤ sinDeg (T.γ - 90) :=
    le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith) (by linarith [T.γ_lt_120]))
  have h1 : 1 ≤ Real.sqrt (T.x * T.y) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith only [T.hx, T.hy])]
    nlinarith only [T.hx, T.hy]
  rw [T.hcos_γ, hcos]
  nlinarith only [hsin, h1, T.hx, T.hy]
lemma angle_le_of_side_le {T : ValidTri} (hxy : T.x ≤ T.y) : T.α ≤ T.β := by
  by_contra h
  push Not at h
  have hsin_lt : sinDeg T.β < sinDeg T.α := by
    by_cases h90 : T.α ≤ 90
    · exact sinDeg_strictMonoOn ⟨by linarith [T.hβ_pos], by linarith⟩ ⟨by linarith [T.hα_pos], h90⟩ h
    · push Not at h90
      rw [← sinDeg_180_sub T.α]
      exact sinDeg_strictMonoOn ⟨by linarith [T.hβ_pos], by linarith [T.hsum, T.hγ_pos]⟩
        ⟨by linarith [T.α_lt_120], by linarith⟩ (by linarith [T.hsum, T.hγ_pos])
  have harea : Real.sqrt (T.y * T.z) * sinDeg T.α = Real.sqrt (T.z * T.x) * sinDeg T.β := by
    have h1 : (2 * Real.sqrt (T.y * T.z) * sinDeg T.α) ^ 2 = 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 := by
      have hsub : T.y + T.z - T.x = 2 * Real.sqrt (T.y * T.z) * cosDeg T.α := by linarith [T.hcos_α]
      rw [hsub]
      have hsq : Real.sqrt (T.y * T.z) ^ 2 = T.y * T.z := Real.sq_sqrt (by nlinarith only [T.hy,
          T.hz])
      nlinarith only [hsq, sinDeg_sq_add_cosDeg_sq T.α]
    have h2 : (2 * Real.sqrt (T.z * T.x) * sinDeg T.β) ^ 2 = 4 * T.z * T.x - (T.z + T.x - T.y) ^ 2 := by
      have hsub : T.z + T.x - T.y = 2 * Real.sqrt (T.z * T.x) * cosDeg T.β := by linarith [T.hcos_β]
      rw [hsub]
      have hsq : Real.sqrt (T.z * T.x) ^ 2 = T.z * T.x := Real.sq_sqrt (by nlinarith only [T.hz,
          T.hx])
      nlinarith only [hsq, sinDeg_sq_add_cosDeg_sq T.β]
    have h3 : 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 = 4 * T.z * T.x - (T.z + T.x - T.y) ^ 2 := by ring
    have ha : 0 ≤ 2 * Real.sqrt (T.y * T.z) * sinDeg T.α := by
      have := sinDeg_pos_of_mem_Ioo T.hα_pos (by linarith [T.α_lt_120]); positivity
    have hb : 0 ≤ 2 * Real.sqrt (T.z * T.x) * sinDeg T.β := by
      have := sinDeg_pos_of_mem_Ioo T.hβ_pos (by linarith [T.β_lt_120]); positivity
    have heq : 2 * Real.sqrt (T.y * T.z) * sinDeg T.α = 2 * Real.sqrt (T.z * T.x) * sinDeg T.β := by
      nlinarith only [h1, h2, ha, hb]
    linarith
  have hsq_le : Real.sqrt (T.z * T.x) ≤ Real.sqrt (T.y * T.z) :=
    Real.sqrt_le_sqrt (by nlinarith only [hxy, T.hz])
  have hsq_pos : 0 < Real.sqrt (T.y * T.z) := Real.sqrt_pos.mpr (by nlinarith only [T.hy, T.hz])
  have hsin_pos : 0 < sinDeg T.β := sinDeg_pos_of_mem_Ioo T.hβ_pos (by linarith [T.β_lt_120])
  nlinarith only [hsin_lt, harea, hsq_le, hsq_pos, hsin_pos]
end ValidTri
lemma g_zero_neg : g 0 < 0 := by
  unfold g; rw [cosDeg_zero]; linarith [b_gt]
lemma gPos_zero : gPos 0 = 0 := by
  unfold gPos; exact max_eq_left (le_of_lt g_zero_neg)
lemma g_thirty : g 30 = 45 := by
  unfold g b; rw [cosDeg_30]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp; ring
lemma gPos_thirty : gPos 30 = 45 := by
  unfold gPos; rw [g_thirty]; norm_num
lemma hasDerivAt_g (t : ℝ) :
    HasDerivAt g (1 + 100 * b * (Real.pi / 180) * sinDeg t) t := by
  unfold g
  have h1 : HasDerivAt (fun u : ℝ => 115 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add (115 : ℝ)
  have h2 := (hasDerivAt_cosDeg t).const_mul (100 * b)
  have h := h1.sub h2
  have heq : 1 - 100 * b * -(Real.pi / 180 * sinDeg t) =
      1 + 100 * b * (Real.pi / 180) * sinDeg t := by ring
  exact heq ▸ h
lemma g_monoOn : MonotoneOn g (Set.Icc 0 90) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 90)
  · intro t _; exact (hasDerivAt_g t).continuousAt.continuousWithinAt
  · intro t _; exact (hasDerivAt_g t).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    rw [(hasDerivAt_g t).deriv]
    have hs := sinDeg_pos_of_mem_Ioo ht.1 (by linarith [ht.2])
    have hb := b_pos
    have hpi := Real.pi_pos
    positivity
lemma gPos_monoOn : MonotoneOn gPos (Set.Icc 0 90) := by
  intro x hx y hy hxy
  unfold gPos
  exact max_le_max le_rfl (g_monoOn hx hy hxy)
lemma g_convexOn : ConvexOn ℝ (Set.Icc 0 90) g := by
  apply convexOn_Icc_of_deriv2_nonneg
    (f' := fun t => 1 + 100 * b * (Real.pi / 180) * sinDeg t)
    (f'' := fun t => 100 * b * (Real.pi / 180) ^ 2 * cosDeg t)
  · intro t _; exact (hasDerivAt_g t).continuousAt.continuousWithinAt
  · intro t _; exact hasDerivAt_g t
  · intro t _
    have h := ((hasDerivAt_sinDeg t).const_mul (100 * b * (Real.pi / 180))).const_add 1
    have heq : 100 * b * (Real.pi / 180) * (Real.pi / 180 * cosDeg t) =
        100 * b * (Real.pi / 180) ^ 2 * cosDeg t := by ring
    exact heq ▸ h
  · intro t ht
    have hc := cosDeg_pos_of_mem_Ioo (by linarith [ht.1]) ht.2
    have hb := b_pos
    have hpi := Real.pi_pos
    positivity
lemma gPos_convexOn : ConvexOn ℝ (Set.Icc 0 90) gPos := by
  unfold gPos
  exact (convexOn_const 0 (convex_Icc 0 90)).sup g_convexOn
lemma gPos_nonneg (t : ℝ) : 0 ≤ gPos t := le_max_left 0 _
lemma gPos_arcsin_convexOn : ConvexOn ℝ (Set.Icc 0 1) (fun v => gPos (arcsinDeg (v / 2))) := by
  have harc_conv : ConvexOn ℝ (Set.Icc 0 1) (fun v => arcsinDeg (v / 2)) := by
    apply convexOn_Icc_of_deriv2_nonneg
      (f' := fun v => (180 / Real.pi) / (2 * Real.sqrt (1 - (v / 2) ^ 2)))
      (f'' := fun v => (180 / Real.pi) * v / (8 * Real.sqrt (1 - (v / 2) ^ 2) ^ 3))
    · intro v _; unfold arcsinDeg radToDeg; fun_prop
    · intro v hv
      unfold arcsinDeg radToDeg
      have h1 : HasDerivAt (fun u : ℝ => Real.arcsin (u / 2))
          (1 / Real.sqrt (1 - (v / 2) ^ 2) * (1 / 2)) v :=
        (Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])).comp v ((hasDerivAt_id v).div_const 2)
      have h2 := (h1.mul_const (180 : ℝ)).div_const Real.pi
      have heq : 1 / Real.sqrt (1 - (v / 2) ^ 2) * (1 / 2) * 180 / Real.pi =
          180 / Real.pi / (2 * Real.sqrt (1 - (v / 2) ^ 2)) := by ring
      exact heq ▸ h2
    · intro v hv
      have hpos : 0 < 1 - (v / 2) ^ 2 := by nlinarith only [hv.1, hv.2]
      have hsq : HasDerivAt (fun u : ℝ => 1 - (u / 2) ^ 2) (-(v / 2)) v := by
        have h1 := ((hasDerivAt_id v).div_const 2).pow 2
        have h2 := (hasDerivAt_const v (1 : ℝ)).sub h1
        have heq : 0 - 2 * (v / 2) ^ 1 * (1 / 2) = -(v / 2) := by ring
        exact heq ▸ h2
      have hsr : HasDerivAt (fun u : ℝ => Real.sqrt (1 - (u / 2) ^ 2))
          (-(v / 2) / (2 * Real.sqrt (1 - (v / 2) ^ 2))) v :=
        hsq.sqrt (ne_of_gt hpos)
      have hden := hsr.const_mul 2
      have hdiv := (hasDerivAt_const v (180 / Real.pi)).div hden (by positivity)
      have heq : (0 * (2 * Real.sqrt (1 - (v / 2) ^ 2)) -
          180 / Real.pi * (2 * (-(v / 2) / (2 * Real.sqrt (1 - (v / 2) ^ 2))))) /
          (2 * Real.sqrt (1 - (v / 2) ^ 2)) ^ 2 =
          180 / Real.pi * v / (8 * Real.sqrt (1 - (v / 2) ^ 2) ^ 3) := by
        have hr : Real.sqrt (1 - (v / 2) ^ 2) ≠ 0 := by positivity
        field_simp; ring
      exact heq ▸ hdiv
    · intro v hv
      have hpos : 0 < 1 - (v / 2) ^ 2 := by nlinarith only [hv.1, hv.2]
      have hpi := Real.pi_pos
      have hv0 : 0 ≤ v := le_of_lt hv.1
      positivity
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 : arcsinDeg ((a • x + b • y) / 2) ≤ a • arcsinDeg (x / 2) + b • arcsinDeg (y / 2) :=
    harc_conv.2 hx hy ha hb hab
  have hmem : ∀ v ∈ Set.Icc (0 : ℝ) 1, arcsinDeg (v / 2) ∈ Set.Icc (0 : ℝ) 90 := by
    intro v hv
    constructor
    · rw [← arcsinDeg_zero]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [hv.1])) (by norm_num))
        (le_of_lt Real.pi_pos)
    · have h30 : arcsinDeg (v / 2) ≤ 30 := by
        rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [hv.2])) (by norm_num))
          (le_of_lt Real.pi_pos)
      linarith
  have hcomb_mem : a • arcsinDeg (x / 2) + b • arcsinDeg (y / 2) ∈ Set.Icc (0 : ℝ) 90 :=
    (convex_Icc 0 90) (hmem x hx) (hmem y hy) ha hb hab
  have hxy_mem : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  calc gPos (arcsinDeg ((a • x + b • y) / 2))
      ≤ gPos (a • arcsinDeg (x / 2) + b • arcsinDeg (y / 2)) :=
        gPos_monoOn (hmem _ hxy_mem) hcomb_mem h1
    _ ≤ a • gPos (arcsinDeg (x / 2)) + b • gPos (arcsinDeg (y / 2)) :=
        gPos_convexOn.2 (hmem x hx) (hmem y hy) ha hb hab
lemma gPos_arcsin_le_45_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    gPos (arcsinDeg (v / 2)) ≤ 45 * v := by
  have h := gPos_arcsin_convexOn.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.mpr hv1) hv0 (by ring)
  simp only [smul_eq_mul, zero_div, arcsinDeg_zero, gPos_zero, mul_zero, zero_add,
    arcsinDeg_half, gPos_thirty, mul_one] at h
  linarith
lemma p_eq_zero_of_le_two {x θ : ℝ} (hx : x ≤ 2) (hθ : θ ≤ 90) : p x θ = 0 := by
  unfold p
  rw [if_neg (not_lt.mpr hθ)]
  have hmax : max (x - 2) 0 = 0 := max_eq_right (by linarith)
  rw [hmax, min_eq_right zero_le_one, zero_div, arcsinDeg_zero]
  have hmin : min (90 - θ) 0 = 0 := min_eq_right (by linarith)
  rw [hmin, gPos_zero]
lemma abs_p_le {x θ : ℝ} (hθ120 : θ ≤ 120)
    (hobt : 90 < θ → 2 + 2 * sinDeg (θ - 90) ≤ x) :
    |p x θ| ≤ 45 * min 1 (max (x - 2) 0) := by
  set v := min 1 (max (x - 2) 0)
  have hv0 : 0 ≤ v := le_min zero_le_one (le_max_right _ _)
  have hv1 : v ≤ 1 := min_le_left _ _
  by_cases h90 : θ > 90
  · unfold p; rw [if_pos h90, abs_neg, abs_of_nonneg (gPos_nonneg _)]
    have hx := hobt h90
    have hsin : 2 * sinDeg (θ - 90) ≤ x - 2 := by linarith
    have hsin1 : 2 * sinDeg (θ - 90) ≤ 1 := by
      have : sinDeg (θ - 90) ≤ 1 / 2 := by
        rw [← sinDeg_30]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
      linarith
    have hle : 2 * sinDeg (θ - 90) ≤ v := le_min hsin1 (le_max_of_le_left hsin)
    have ht_le : θ - 90 ≤ arcsinDeg (v / 2) := by
      rw [← arcsinDeg_sinDeg (t := θ - 90) (by linarith) (by linarith)]
      unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    have harc_le : arcsinDeg (v / 2) ≤ 30 := by
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    calc gPos (θ - 90)
        ≤ gPos (arcsinDeg (v / 2)) := gPos_monoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht_le
      _ ≤ 45 * v := gPos_arcsin_le_45_mul hv0 hv1
  · unfold p; rw [if_neg h90, abs_of_nonneg (gPos_nonneg _)]
    have harc0 : 0 ≤ arcsinDeg (v / 2) := by
      rw [← arcsinDeg_zero]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    have harc30 : arcsinDeg (v / 2) ≤ 30 := by
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    calc gPos (min (90 - θ) (arcsinDeg (v / 2)))
        ≤ gPos (arcsinDeg (v / 2)) :=
          gPos_monoOn ⟨le_min (by linarith) harc0, (min_le_right _ _).trans (by linarith)⟩
            ⟨harc0, by linarith⟩ (min_le_right _ _)
      _ ≤ 45 * v := gPos_arcsin_le_45_mul hv0 hv1
theorem p_delaunay_nonneg {x θ₁ θ₂ : ℝ} (hdel : θ₁ + θ₂ ≤ 180)
    (hθ₁ : θ₁ ≤ 120) (hθ₂ : θ₂ ≤ 120)
    (hobt₁ : 90 < θ₁ → 2 + 2 * sinDeg (θ₁ - 90) ≤ x)
    (hobt₂ : 90 < θ₂ → 2 + 2 * sinDeg (θ₂ - 90) ≤ x) :
    0 ≤ p x θ₁ + p x θ₂ := by
  have aux : ∀ {a c : ℝ}, a + c ≤ 180 → 90 < a → a ≤ 120 →
      2 + 2 * sinDeg (a - 90) ≤ x → 0 ≤ p x a + p x c := by
    intro a c hac ha90 ha120 hx
    have hc90 : c ≤ 90 := by linarith
    unfold p
    rw [if_pos ha90, if_neg (not_lt.mpr hc90)]
    set t := a - 90
    have ht0 : 0 < t := by linarith
    have ht30 : t ≤ 30 := by linarith
    have hle1 : t ≤ 90 - c := by linarith
    have hsin_le : 2 * sinDeg t ≤ min 1 (max (x - 2) 0) := by
      have hs : sinDeg t ≤ 1 / 2 := by
        rw [← sinDeg_30]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht30
      exact le_min (by linarith) (le_max_of_le_left (by linarith))
    have hle2 : t ≤ arcsinDeg (min 1 (max (x - 2) 0) / 2) := by
      rw [← arcsinDeg_sinDeg (t := t) (by linarith) (by linarith)]
      unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
        (le_of_lt Real.pi_pos)
    have hle : t ≤ min (90 - c) (arcsinDeg (min 1 (max (x - 2) 0) / 2)) := le_min hle1 hle2
    have hmin_le : min (90 - c) (arcsinDeg (min 1 (max (x - 2) 0) / 2)) ≤ 30 := by
      refine (min_le_right _ _).trans ?_
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [min_le_left (1 : ℝ) (max (x - 2) 0)]))
          (by norm_num))
        (le_of_lt Real.pi_pos)
    have hmono := gPos_monoOn ⟨le_of_lt ht0, by linarith⟩ ⟨(le_of_lt ht0).trans hle, by linarith⟩ hle
    linarith
  by_cases h1 : 90 < θ₁
  · exact aux hdel h1 hθ₁ (hobt₁ h1)
  · by_cases h2 : 90 < θ₂
    · rw [add_comm]; exact aux (by linarith) h2 hθ₂ (hobt₂ h2)
    · unfold p; rw [if_neg h1, if_neg h2]
      linarith [gPos_nonneg (min (90 - θ₁) (arcsinDeg (min 1 (max (x - 2) 0) / 2))),
                gPos_nonneg (min (90 - θ₂) (arcsinDeg (min 1 (max (x - 2) 0) / 2)))]
end ErdosOler.M1
end
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1.H1 := by
  intro x a b
  dsimp only
  exact fun h ha hb hx hy => ErdosOler.M1.p_delaunay_nonneg h ha hb hx hy
