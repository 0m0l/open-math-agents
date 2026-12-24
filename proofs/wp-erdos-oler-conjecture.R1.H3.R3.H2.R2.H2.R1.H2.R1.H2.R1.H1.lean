import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős–Oler – an intrinsic edge penalty for interior and wall pairs

Adapted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
The original argument follows Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The disk geometry also draws on open-math-agents PR 269695.
Decomposition and adapter proofs by Codex (gpt-6). No new result is claimed.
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
noncomputable def H (x : ℝ) : ℝ := 15 * min (x - 1) 1
noncomputable def g (t : ℝ) : ℝ := 115 + t - 100 * b * cosDeg t
noncomputable def gPos (t : ℝ) : ℝ := max 0 (g t)
noncomputable def p (x θ : ℝ) : ℝ :=
  if θ > 90 then -gPos (θ - 90)
  else gPos (min (90 - θ) (arcsinDeg (min 1 (max (x - 2) 0) / 2)))
noncomputable def H_hat (l : ℝ) : ℝ := H (l ^ 2)
noncomputable def p_hat (l θ : ℝ) : ℝ := p (l ^ 2) θ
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
theorem boundary_p_le_62 {l θ : ℝ} (hl : 1 ≤ l) (hθ120 : θ ≤ 120)
    (hobt : 90 < θ → 2 + 2 * sinDeg (θ - 90) ≤ l ^ 2) :
    |p_hat l θ| ≤ 62 * (l - 1) := by
  unfold p_hat
  refine (abs_p_le hθ120 hobt).trans ?_
  by_cases h2 : l ^ 2 ≤ 2
  · have hmax : max (l ^ 2 - 2) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, min_eq_right zero_le_one]; linarith
  · push Not at h2
    by_cases h3 : l ^ 2 ≤ 3
    · have hmin : min 1 (max (l ^ 2 - 2) 0) = l ^ 2 - 2 := by
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      rw [hmin]
      have hlt : l ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by linarith) (by norm_num)]; linarith
      have hgt : Real.sqrt 2 ≤ l := by
        rw [Real.sqrt_le_left (by linarith)]; linarith
      have h3lt := sqrt3_lt
      have h2gt := sqrt2_gt
      nlinarith only [mul_nonneg (show 0 ≤ l - 1.41421 by linarith) (show 0 ≤ 1.732051 - l by
          linarith)]
    · push Not at h3
      have hmin : min 1 (max (l ^ 2 - 2) 0) = 1 := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      rw [hmin]
      have hgt : Real.sqrt 3 ≤ l := by
        rw [Real.sqrt_le_left (by linarith)]; linarith
      linarith [sqrt3_gt]
noncomputable def W5_bound (θ₁ θ₂ θ₃ H₁ H₂ H₃ : ℝ) : ℝ :=
  max 0 (max
    (max (max ((2 / 3) * (θ₁ - θ₂) - 2 * H₁) ((2 / 3) * (θ₁ - θ₃) - 2 * H₁))
         (max ((2 / 3) * (θ₂ - θ₁) - 2 * H₂) ((2 / 3) * (θ₂ - θ₃) - 2 * H₂)))
    (max (max ((2 / 3) * (θ₃ - θ₁) - 2 * H₃) ((2 / 3) * (θ₃ - θ₂) - 2 * H₃))
         (max (2 * (60 - θ₁) - 2 * (H₂ + H₃))
              (max (2 * (60 - θ₂) - 2 * (H₁ + H₃))
                   (2 * (60 - θ₃) - 2 * (H₁ + H₂))))))
theorem L_sub_Hsum_le_W5 {a₁ a₂ a₃ θ₁ θ₂ θ₃ H₁ H₂ H₃ : ℝ}
    (hsum : θ₁ + θ₂ + θ₃ = 180)
    (hq₁ : a₂ + a₃ - 2 * a₁ ≤ 2)
    (hq₂ : a₃ + a₁ - 2 * a₂ ≤ 2)
    (hq₃ : a₁ + a₂ - 2 * a₃ ≤ 2) :
    (a₁ * (60 - θ₁) + a₂ * (60 - θ₂) + a₃ * (60 - θ₃))
      - max (a₂ + a₃ - 2 * a₁) 0 * H₁
      - max (a₃ + a₁ - 2 * a₂) 0 * H₂
      - max (a₁ + a₂ - 2 * a₃) 0 * H₃ ≤
    W5_bound θ₁ θ₂ θ₃ H₁ H₂ H₃ := by
  set q₁ := a₂ + a₃ - 2 * a₁
  set q₂ := a₃ + a₁ - 2 * a₂
  set q₃ := a₁ + a₂ - 2 * a₃
  have hqsum : q₁ + q₂ + q₃ = 0 := by ring
  have hQ : a₁ * (60 - θ₁) + a₂ * (60 - θ₂) + a₃ * (60 - θ₃) =
      (q₁ * θ₁ + q₂ * θ₂ + q₃ * θ₃) / 3 := by
    have : 60 = (θ₁ + θ₂ + θ₃) / 3 := by linarith
    rw [this]; ring
  rw [hQ]
  have one_pos : ∀ {qi qj qk θi θj θk Hi M : ℝ},
      qi + qj + qk = 0 → qi ≤ 2 → 0 ≤ qi → qj ≤ 0 → qk ≤ 0 →
      0 ≤ M → (2 / 3) * (θi - θj) - 2 * Hi ≤ M → (2 / 3) * (θi - θk) - 2 * Hi ≤ M →
      (qi * θi + qj * θj + qk * θk) / 3 - qi * Hi ≤ M := by
    intro qi qj qk θi θj θk Hi M h0 hle2 hqi hqj hqk hM0 hM1 hM2
    have hdecomp : (qi * θi + qj * θj + qk * θk) / 3 - qi * Hi =
        (-qj) * ((θi - θj) / 3 - Hi) + (-qk) * ((θi - θk) / 3 - Hi) := by
      have : qi = -qj - qk := by linarith
      rw [this]; ring
    have hj := mul_le_mul_of_nonneg_left (show (θi - θj) / 3 - Hi ≤ M / 2 by linarith only [hM1])
      (neg_nonneg.mpr hqj)
    have hk := mul_le_mul_of_nonneg_left (show (θi - θk) / 3 - Hi ≤ M / 2 by linarith only [hM2])
      (neg_nonneg.mpr hqk)
    have hi := mul_le_mul_of_nonneg_right hle2 (show 0 ≤ M / 2 by linarith only [hM0])
    have e : -qj * (M / 2) + -qk * (M / 2) = qi * (M / 2) := by
      rw [show qi = -qj - qk by linarith only [h0]]; ring
    linarith only [hdecomp, hj, hk, hi, e]
  have two_pos : ∀ {qi qk qj θi θk θj Hi Hk M : ℝ},
      θi + θk + θj = 180 →
      qi + qk + qj = 0 → qi ≤ 2 → qk ≤ 2 → 0 ≤ qi → 0 ≤ qk →
      0 ≤ M → (2 / 3) * (θi - θj) - 2 * Hi ≤ M → (2 / 3) * (θk - θj) - 2 * Hk ≤ M →
      2 * (60 - θj) - 2 * (Hi + Hk) ≤ M →
      (qi * θi + qk * θk + qj * θj) / 3 - qi * Hi - qk * Hk ≤ M := by
    intro qi qk qj θi θk θj Hi Hk M hθ h0 hi2 hk2 hqi hqk hM0 hMi hMk hMik
    set A := (θi - θj) / 3 - Hi
    set B := (θk - θj) / 3 - Hk
    have hdecomp : (qi * θi + qk * θk + qj * θj) / 3 - qi * Hi - qk * Hk = qi * A + qk * B := by
      have : qj = -qi - qk := by linarith
      rw [this]; unfold A B; ring
    have hAB : 2 * A + 2 * B ≤ M := by unfold A B; linarith only [hθ, hMik]
    have h2A : 2 * A ≤ M := by unfold A; linarith only [hMi]
    have h2B : 2 * B ≤ M := by unfold B; linarith only [hMk]
    have key : ∀ q X : ℝ, 0 ≤ q → q ≤ 2 → q * X ≤ 2 * max X 0 := fun q X h0 h2 =>
      (mul_le_mul_of_nonneg_left (le_max_left X 0) h0).trans
        (mul_le_mul_of_nonneg_right h2 (le_max_right X 0))
    have hmax : 2 * max A 0 + 2 * max B 0 ≤ M := by
      rcases max_cases A 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases max_cases B 0 with ⟨h', -⟩ | ⟨h', -⟩ <;>
        rw [h, h'] <;> linarith only [hAB, h2A, h2B, hM0]
    linarith only [hdecomp, key qi A hqi hi2, key qk B hqk hk2, hmax]
  set M := W5_bound θ₁ θ₂ θ₃ H₁ H₂ H₃
  have hM0 : 0 ≤ M := le_max_left _ _
  have h12 : (2 / 3) * (θ₁ - θ₂) - 2 * H₁ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  have h13 : (2 / 3) * (θ₁ - θ₃) - 2 * H₁ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  have h21 : (2 / 3) * (θ₂ - θ₁) - 2 * H₂ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
  have h23 : (2 / 3) * (θ₂ - θ₃) - 2 * H₂ ≤ M :=
    le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  have h31 : (2 / 3) * (θ₃ - θ₁) - 2 * H₃ ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
  have h32 : (2 / 3) * (θ₃ - θ₂) - 2 * H₃ ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
  have h60_1 : 2 * (60 - θ₁) - 2 * (H₂ + H₃) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have h60_2 : 2 * (60 - θ₂) - 2 * (H₁ + H₃) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have h60_3 : 2 * (60 - θ₃) - 2 * (H₁ + H₂) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))
  by_cases s1 : 0 ≤ q₁ <;> by_cases s2 : 0 ≤ q₂ <;> by_cases s3 : 0 ≤ q₃
  ·
    have e1 : q₁ = 0 := by linarith only [s1, s2, s3, hqsum]
    have e2 : q₂ = 0 := by linarith only [s1, s2, s3, hqsum]
    have e3 : q₃ = 0 := by linarith only [s1, s2, s3, hqsum]
    simp [e1, e2, e3]; exact hM0
  ·
    rw [max_eq_left s1, max_eq_left s2, max_eq_right (le_of_lt (not_le.mp s3))]
    simpa [zero_mul, sub_zero] using
      two_pos hsum hqsum hq₁ hq₂ s1 s2 hM0 h13 h23 h60_3
  ·
    rw [max_eq_left s1, max_eq_right (le_of_lt (not_le.mp s2)), max_eq_left s3]
    have h := two_pos (by linarith only [hsum] : θ₁ + θ₃ + θ₂ = 180)
      (by linarith only [hqsum] : q₁ + q₃ + q₂ = 0)
      hq₁ hq₃ s1 s3 hM0 h12 h32 h60_2
    linarith only [h]
  ·
    rw [max_eq_left s1, max_eq_right (le_of_lt (not_le.mp s2)),
      max_eq_right (le_of_lt (not_le.mp s3))]
    have h := one_pos hqsum hq₁ s1 (le_of_lt (not_le.mp s2)) (le_of_lt (not_le.mp s3)) hM0 h12 h13
    linarith only [h]
  ·
    rw [max_eq_right (le_of_lt (not_le.mp s1)), max_eq_left s2, max_eq_left s3]
    have h := two_pos (by linarith only [hsum] : θ₂ + θ₃ + θ₁ = 180)
      (by linarith only [hqsum] : q₂ + q₃ + q₁ = 0)
      hq₂ hq₃ s2 s3 hM0 h21 h31 h60_1
    linarith only [h]
  ·
    rw [max_eq_right (le_of_lt (not_le.mp s1)), max_eq_left s2,
      max_eq_right (le_of_lt (not_le.mp s3))]
    have h := one_pos (by linarith only [hqsum] : q₂ + q₁ + q₃ = 0) hq₂ s2
      (le_of_lt (not_le.mp s1)) (le_of_lt (not_le.mp s3)) hM0 h21 h23
    linarith only [h]
  ·
    rw [max_eq_right (le_of_lt (not_le.mp s1)), max_eq_right (le_of_lt (not_le.mp s2)),
      max_eq_left s3]
    have h := one_pos (by linarith only [hqsum] : q₃ + q₁ + q₂ = 0) hq₃ s3
      (le_of_lt (not_le.mp s1)) (le_of_lt (not_le.mp s2)) hM0 h31 h32
    linarith only [h]
  ·
    linarith only [s1, s2, s3, hqsum]
end ErdosOler.M1
end
section
namespace ErdosOler.M1
open Real Set
private lemma rad_le_tan {u : ℝ} (hu0 : 0 ≤ u) (hu : u < Real.pi / 2) :
    u ≤ Real.tan u := by
  set f : ℝ → ℝ := fun t => Real.tan t - t
  have hmono : MonotoneOn f (Set.Ico 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2))
    · intro t ht
      have hc : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
      exact ((Real.hasDerivAt_tan hc).fun_sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ico] at ht
      have hc : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
      exact ((Real.hasDerivAt_tan hc).fun_sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ico] at ht
      have hc : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
      rw [((Real.hasDerivAt_tan hc).fun_sub (hasDerivAt_id' t)).deriv]
      have hle : Real.cos t ^ 2 ≤ 1 := by
        have := Real.cos_le_one t; have := Real.neg_one_le_cos t; nlinarith
      have hpos : 0 < Real.cos t ^ 2 := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
      rw [sub_nonneg, one_le_div hpos]
      exact hle
  have h0 : f 0 = 0 := by simp [f]
  have hle := hmono ⟨le_rfl, by positivity⟩ ⟨hu0, hu⟩ hu0
  rw [h0] at hle
  unfold f at hle; linarith
lemma half_diff_bound {x y α β γ : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hsum : α + β + γ = 180) (hγ : 90 ≤ γ)
    (hsine : Real.sqrt x * sinDeg β = Real.sqrt y * sinDeg α) :
    (β - α) / 2 ≤ (45 / Real.pi) * (y - 1) := by
  set l := (β - α) / 2 with hl_def
  set s := (α + β) / 2 with hs_def
  have hl0 : 0 ≤ l := by linarith
  have hl45 : l < 45 := by linarith
  have hs_eq : s = 90 - γ / 2 := by unfold s; linarith
  have hα_eq : α = s - l := by unfold s l; ring
  have hβ_eq : β = s + l := by unfold s l; ring
  have hsin_sub : sinDeg β - sinDeg α = 2 * cosDeg s * sinDeg l := by
    unfold sinDeg cosDeg
    rw [hβ_eq, hα_eq, degToRad_add, degToRad_sub, Real.sin_add, Real.sin_sub]
    ring
  have hsin_add : sinDeg β + sinDeg α = 2 * sinDeg s * cosDeg l := by
    unfold sinDeg cosDeg
    rw [hβ_eq, hα_eq, degToRad_add, degToRad_sub, Real.sin_add, Real.sin_sub]
    ring
  have hsin_α_pos : 0 < sinDeg α := sinDeg_pos_of_mem_Ioo hα0 (by linarith)
  have hsin_β_pos : 0 < sinDeg β := sinDeg_pos_of_mem_Ioo (by linarith) (by linarith)
  have hsin_s_pos : 0 < sinDeg s := sinDeg_pos_of_mem_Ioo (by unfold s; linarith) (by unfold s; linarith)
  have hcos_l_pos : 0 < cosDeg l := cosDeg_pos_of_mem_Ioo (by linarith) (by linarith)
  have hcos_s_pos : 0 < cosDeg s := cosDeg_pos_of_mem_Ioo (by unfold s; linarith) (by unfold s; linarith)
  have hrx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hry_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have hratio : (sinDeg β - sinDeg α) / (sinDeg β + sinDeg α) =
      (Real.sqrt y - Real.sqrt x) / (Real.sqrt y + Real.sqrt x) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    nlinarith only [hsine]
  have htan_eq : tanDeg l = (sinDeg s / cosDeg s) * ((Real.sqrt y - Real.sqrt x) / (Real.sqrt y + Real.sqrt x)) := by
    unfold tanDeg
    rw [Real.tan_eq_sin_div_cos]
    change sinDeg l / cosDeg l = _
    rw [← hratio, hsin_sub, hsin_add]
    have hc : cosDeg s ≠ 0 := ne_of_gt hcos_s_pos
    have hs' : sinDeg s ≠ 0 := ne_of_gt hsin_s_pos
    have hcl : cosDeg l ≠ 0 := ne_of_gt hcos_l_pos
    field_simp
  have hsc_le : sinDeg s / cosDeg s ≤ 1 := by
    rw [div_le_one hcos_s_pos, hs_eq, sinDeg_90_sub, cosDeg_90_sub]
    have h45 : cosDeg (γ / 2) ≤ cosDeg 45 :=
      cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h45' : sinDeg 45 ≤ sinDeg (γ / 2) :=
      sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [cosDeg_45] at h45; rw [sinDeg_45] at h45'
    linarith
  have hdiff_le : (Real.sqrt y - Real.sqrt x) / (Real.sqrt y + Real.sqrt x) ≤ (y - 1) / 4 := by
    have h1 : Real.sqrt y - Real.sqrt x = (y - x) / (Real.sqrt y + Real.sqrt x) := by
      rw [eq_div_iff (by linarith)]
      nlinarith only [Real.sq_sqrt (show 0 ≤ y by linarith), Real.sq_sqrt (show 0 ≤ x by linarith)]
    rw [h1, div_div]
    have hsum_ge : 2 ≤ Real.sqrt y + Real.sqrt x := by
      have : 1 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have : 1 ≤ Real.sqrt y := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    have hsq_ge : 4 ≤ (Real.sqrt y + Real.sqrt x) ^ 2 := by nlinarith only [hsum_ge]
    calc (y - x) / ((Real.sqrt y + Real.sqrt x) * (Real.sqrt y + Real.sqrt x))
        = (y - x) / (Real.sqrt y + Real.sqrt x) ^ 2 := by ring
      _ ≤ (y - 1) / (Real.sqrt y + Real.sqrt x) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (y - 1) / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hsq_ge
  have hrad : degToRad l ≤ tanDeg l :=
    rad_le_tan (by unfold degToRad; positivity) (by unfold degToRad; nlinarith only [hl45,
          Real.pi_pos])
  have htan_le : tanDeg l ≤ (y - 1) / 4 := by
    rw [htan_eq]
    have hnn : 0 ≤ (Real.sqrt y - Real.sqrt x) / (Real.sqrt y + Real.sqrt x) :=
      div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)) (by linarith)
    nlinarith only [hsc_le, hdiff_le, hnn]
  have hpi := Real.pi_pos
  unfold degToRad at hrad
  have hfinal : l * Real.pi / 180 ≤ (y - 1) / 4 := hrad.trans htan_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
  linarith
private lemma sqrt_xy_sub_one_ge_rect {x y : ℝ} (hx : x ∈ Set.Icc 1 2) (hy : y ∈ Set.Icc 1 2) :
    (Real.sqrt 2 - 1) * (x + y - 2) ≤ Real.sqrt (x * y) - 1 := by
  have hconc_x : ∀ v ∈ Set.Icc (1 : ℝ) 2,
      ConcaveOn ℝ (Set.Icc 1 2) (fun u => Real.sqrt (u * v) - 1 - (Real.sqrt 2 - 1) * (u + v - 2)) := by
    intro v hv
    apply concaveOn_Icc_of_deriv2_nonpos
      (f' := fun u => v / (2 * Real.sqrt (u * v)) - (Real.sqrt 2 - 1))
      (f'' := fun u => -(v ^ 2) / (4 * Real.sqrt (u * v) ^ 3))
    · intro u hu; fun_prop
    · intro u hu
      have hpos : u * v ≠ 0 := by nlinarith only [hu.1, hv.1]
      have h1 := ((hasDerivAt_id' u).mul_const v).sqrt hpos |>.sub_const 1
      have h2 := ((hasDerivAt_id' u).add_const v |>.sub_const 2).const_mul (Real.sqrt 2 - 1)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    · intro u hu
      have hpos : 0 < u * v := by nlinarith only [hu.1, hv.1]
      have hsr := ((hasDerivAt_id' u).mul_const v).sqrt (ne_of_gt hpos)
      have hden := hsr.const_mul 2
      have hdiv := (hasDerivAt_const u v).div hden (by positivity)
      have h := hdiv.sub_const (Real.sqrt 2 - 1)
      refine h.congr_deriv ?_
      have hr : Real.sqrt (u * v) ≠ 0 := by positivity
      field_simp; ring
    · intro u hu
      have hpos : 0 < u * v := by nlinarith only [hu.1, hv.1]
      have hv0 : 0 ≤ v ^ 2 := sq_nonneg v
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hconc_y : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      ConcaveOn ℝ (Set.Icc 1 2) (fun v => Real.sqrt (u * v) - 1 - (Real.sqrt 2 - 1) * (u + v - 2)) := by
    intro u hu
    refine (hconc_x u hu).congr ?_
    intro v _; ring_nf
  have h := rect_min_corners (m := 0) hconc_x hconc_y
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by rw [show (2 : ℝ) * 2 = 4 by norm_num, show Real.sqrt 4 = 2 by norm_num]; linarith [sqrt2_lt])
    hx hy
  linarith
theorem facebound_right_W6 {x y α β : ℝ} (hx : x ∈ Set.Icc 1 2) (hy : y ∈ Set.Icc 1 2)
    (hxy : x ≤ y) (hα0 : 0 < α) (hαβ : α ≤ β) (hsum : α + β = 90)
    (hsine : Real.sqrt x * sinDeg β = Real.sqrt y * sinDeg α) :
    22.5 * (x + y - 2) ≤
      100 * (b * Real.sqrt (x * y) - 1) -
        (H x + H y + H (x + y) + W5_bound α β 90 (H x) (H y) (H (x + y))) := by
  set l := (β - α) / 2 with hl_def
  have hl0 : 0 ≤ l := by linarith
  have hα_eq : α = 45 - l := by linarith
  have hβ_eq : β = 45 + l := by linarith
  have hl_bd : l ≤ (45 / Real.pi) * (y - 1) :=
    half_diff_bound hx.1 hxy hα0 hαβ (by linarith) le_rfl hsine
  have hpi := pi_gt_314159
  have h45pi : 45 / Real.pi < 14.33 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hl_lt : l ≤ 14.33 * (y - 1) := by nlinarith only [hl_bd, h45pi, hy.1]
  have hHx : H x = 15 * (x - 1) := by unfold H; rw [min_eq_left (by linarith [hx.2])]
  have hHy : H y = 15 * (y - 1) := by unfold H; rw [min_eq_left (by linarith [hy.2])]
  have hHz : H (x + y) = 15 := by unfold H; rw [min_eq_right (by linarith [hx.1, hy.1])]; ring
  have hW5 : W5_bound α β 90 (H x) (H y) (H (x + y)) ≤ 2 * l / 3 := by
    unfold W5_bound
    rw [hHx, hHy, hHz, hα_eq, hβ_eq]
    have hx1 : 1 ≤ x := hx.1; have hy1 : 1 ≤ y := hy.1
    repeat (first | apply max_le | linarith)
  have hsq := sqrt_xy_sub_one_ge_rect hx hy
  have hb := b_gt
  have h2 := sqrt2_gt
  have hb2 : (47.8 : ℝ) < 100 * b * (Real.sqrt 2 - 1) := by nlinarith only [hb, h2]
  have hB : 100 * b * Real.sqrt (x * y) - 100 ≥ 15 + 100 * b * (Real.sqrt (x * y) - 1) := by
    linarith [b_gt]
  have hgrowth : 100 * b * (Real.sqrt (x * y) - 1) ≥ 47.8 * (x + y - 2) := by
    have hnn : 0 ≤ x + y - 2 := by linarith [hx.1, hy.1]
    have h1 : 100 * b * ((Real.sqrt 2 - 1) * (x + y - 2)) ≤ 100 * b * (Real.sqrt (x * y) - 1) :=
      mul_le_mul_of_nonneg_left hsq (by have := b_pos; positivity)
    nlinarith only [hb2, hnn, h1]
  rw [hHx, hHy, hHz] at hW5 ⊢
  have hxy1 : x ≤ y := hxy; have hx1 := hx.1; have hy1 := hy.1
  linarith
private lemma obtuse_rect_bound {x y : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) (hy : y ∈ Set.Icc (2 : ℝ) 3) :
    25 + 15 * (x - 1) + 45 * (y - 2) ≤ 100 * (Real.sqrt (x * y) - 1) := by
  have hconc_x : ∀ v ∈ Set.Icc (2 : ℝ) 3,
      ConcaveOn ℝ (Set.Icc 1 2) (fun u => 100 * (Real.sqrt (u * v) - 1) - (25 + 15 * (u - 1) + 45 * (v - 2))) := by
    intro v hv
    apply concaveOn_Icc_of_deriv2_nonpos
      (f' := fun u => 50 * v / Real.sqrt (u * v) - 15)
      (f'' := fun u => -(25 * v ^ 2) / Real.sqrt (u * v) ^ 3)
    · intro u _; fun_prop
    · intro u hu
      have hpos : u * v ≠ 0 := by nlinarith only [hu.1, hv.1]
      have h1 := (((hasDerivAt_id' u).mul_const v).sqrt hpos |>.sub_const 1).const_mul 100
      have h2 := (((hasDerivAt_id' u).sub_const 1).const_mul 15).const_add 25 |>.add_const (45 * (v - 2))
      exact (h1.fun_sub h2).congr_deriv (by ring)
    · intro u hu
      have hpos : 0 < u * v := by nlinarith only [hu.1, hv.1]
      have hsr := ((hasDerivAt_id' u).mul_const v).sqrt (ne_of_gt hpos)
      have hdiv := (hasDerivAt_const u (50 * v)).div hsr (by positivity)
      refine (hdiv.sub_const 15).congr_deriv ?_
      have hr : Real.sqrt (u * v) ≠ 0 := by positivity
      field_simp; ring
    · intro u hu
      have hpos : 0 < u * v := by nlinarith only [hu.1, hv.1]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hconc_y : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      ConcaveOn ℝ (Set.Icc 2 3) (fun v => 100 * (Real.sqrt (u * v) - 1) - (25 + 15 * (u - 1) + 45 * (v - 2))) := by
    intro u hu
    apply concaveOn_Icc_of_deriv2_nonpos
      (f' := fun v => 50 * u / Real.sqrt (u * v) - 45)
      (f'' := fun v => -(25 * u ^ 2) / Real.sqrt (u * v) ^ 3)
    · intro v _; fun_prop
    · intro v hv
      have hpos : u * v ≠ 0 := by nlinarith only [hu.1, hv.1]
      have h1 := (((hasDerivAt_id' v).const_mul u).sqrt hpos |>.sub_const 1).const_mul 100
      have h2 := (((hasDerivAt_id' v).sub_const 2).const_mul 45).const_add (25 + 15 * (u - 1))
      exact (h1.fun_sub h2).congr_deriv (by ring)
    · intro v hv
      have hpos : 0 < u * v := by nlinarith only [hu.1, hv.1]
      have hsr := ((hasDerivAt_id' v).const_mul u).sqrt (ne_of_gt hpos)
      have hdiv := (hasDerivAt_const v (50 * u)).div hsr (by positivity)
      refine (hdiv.sub_const 45).congr_deriv ?_
      have hr : Real.sqrt (u * v) ≠ 0 := by positivity
      field_simp; ring
    · intro v hv
      have hpos : 0 < u * v := by nlinarith only [hu.1, hv.1]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have h6 : (2.44 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h := rect_min_corners (m := 0) hconc_x hconc_y
    (by norm_num; linarith [sqrt2_gt])
    (by norm_num; linarith [sqrt3_gt])
    (by rw [show (2 : ℝ) * 2 = 4 by norm_num, show Real.sqrt 4 = 2 by norm_num]; norm_num)
    (by rw [show (2 : ℝ) * 3 = 6 by norm_num]; linarith)
    hx hy
  linarith
private lemma ValidTri.sine_xy (T : ValidTri) :
    Real.sqrt T.x * sinDeg T.β = Real.sqrt T.y * sinDeg T.α := by
  have h1 : (2 * Real.sqrt (T.y * T.z) * sinDeg T.α) ^ 2 = 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 := by
    have hsub : T.y + T.z - T.x = 2 * Real.sqrt (T.y * T.z) * cosDeg T.α := by linarith [T.hcos_α]
    rw [hsub]
    have hsq : Real.sqrt (T.y * T.z) ^ 2 = T.y * T.z := Real.sq_sqrt (by nlinarith only [T.hy,
          T.hz])
    have hsc := sinDeg_sq_add_cosDeg_sq T.α
    linear_combination 4 * T.y * T.z * hsc + 4 * (sinDeg T.α ^ 2 + cosDeg T.α ^ 2) * hsq
  have h2 : (2 * Real.sqrt (T.z * T.x) * sinDeg T.β) ^ 2 = 4 * T.z * T.x - (T.z + T.x - T.y) ^ 2 := by
    have hsub : T.z + T.x - T.y = 2 * Real.sqrt (T.z * T.x) * cosDeg T.β := by linarith [T.hcos_β]
    rw [hsub]
    have hsq : Real.sqrt (T.z * T.x) ^ 2 = T.z * T.x := Real.sq_sqrt (by nlinarith only [T.hz,
          T.hx])
    have hsc := sinDeg_sq_add_cosDeg_sq T.β
    linear_combination 4 * T.z * T.x * hsc + 4 * (sinDeg T.β ^ 2 + cosDeg T.β ^ 2) * hsq
  have h3 : 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 = 4 * T.z * T.x - (T.z + T.x - T.y) ^ 2 := by ring
  have ha : 0 ≤ 2 * Real.sqrt (T.y * T.z) * sinDeg T.α := by
    have := sinDeg_pos_of_mem_Ioo T.hα_pos (by linarith [T.α_lt_120]); positivity
  have hb : 0 ≤ 2 * Real.sqrt (T.z * T.x) * sinDeg T.β := by
    have := sinDeg_pos_of_mem_Ioo T.hβ_pos (by linarith [T.β_lt_120]); positivity
  have heq : Real.sqrt (T.y * T.z) * sinDeg T.α = Real.sqrt (T.z * T.x) * sinDeg T.β := by nlinarith only [
        h1, h2, ha, hb]
  rw [Real.sqrt_mul (by linarith [T.hy]), Real.sqrt_mul (by linarith [T.hz])] at heq
  have hrz : 0 < Real.sqrt T.z := Real.sqrt_pos.mpr (by linarith [T.hz])
  nlinarith only [heq, hrz]
private lemma p_eq_neg_gPos_of_ge_90 {z γ : ℝ} (hγ : 90 ≤ γ) : p z γ = -gPos (γ - 90) := by
  by_cases hgt : γ > 90
  · unfold p; rw [if_pos hgt]
  · have h90 : γ = 90 := le_antisymm (not_lt.mp hgt) hγ
    rw [h90, sub_self, gPos_zero, neg_zero]
    unfold p; rw [if_neg (by linarith), sub_self]
    have hmin : min (0 : ℝ) (arcsinDeg (min 1 (max (z - 2) 0) / 2)) = 0 := by
      apply min_eq_left
      have harg : 0 ≤ min 1 (max (z - 2) 0) / 2 :=
        div_nonneg (le_min zero_le_one (le_max_right _ _)) (by norm_num)
      unfold arcsinDeg radToDeg
      exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr harg) (by norm_num)) (le_of_lt Real.pi_pos)
    rw [hmin, gPos_zero]
private lemma W5_bound_obtuse_le {t l Hx Hy : ℝ} (ht0 : 0 ≤ t) (_ht30 : t < 30)
    (hl0 : 0 ≤ l) (_hl15 : l < 15) (hHx : 0 ≤ Hx) (hHy : 0 ≤ Hy) (hlHy : l ≤ Hy) :
    W5_bound (45 - t / 2 - l) (45 - t / 2 + l) (90 + t) Hx Hy 15 ≤ t + 2 * l / 3 := by
  unfold W5_bound
  apply max_le (by linarith)
  apply max_le
  · apply max_le <;> apply max_le <;> linarith
  · apply max_le
    · apply max_le <;> linarith
    · apply max_le (by linarith) (max_le (by linarith) (by linarith))
theorem facebound_obtuse {T : ValidTri} (hxy : T.x ≤ T.y) (_hyz : T.y ≤ T.z) (hγ : 90 ≤ T.γ)
    {a₁ a₂ a₃ : ℝ}
    (hq₁ : a₂ + a₃ - 2 * a₁ ≤ 2) (hq₂ : a₃ + a₁ - 2 * a₂ ≤ 2) (hq₃ : a₁ + a₂ - 2 * a₃ ≤ 2) :
    (a₁ * (60 - T.α) + a₂ * (60 - T.β) + a₃ * (60 - T.γ))
      + (1 - max (a₂ + a₃ - 2 * a₁) 0) * H T.x
      + (1 - max (a₃ + a₁ - 2 * a₂) 0) * H T.y
      + (1 - max (a₁ + a₂ - 2 * a₃) 0) * H T.z
      + p T.x T.α + p T.y T.β + p T.z T.γ ≤
    100 * (B_heron T.x T.y T.z - 1) := by
  have hW5_gen := L_sub_Hsum_le_W5 (H₁ := H T.x) (H₂ := H T.y) (H₃ := H T.z) T.hsum hq₁ hq₂ hq₃
  set t := T.γ - 90 with ht_def
  set l := (T.β - T.α) / 2 with hl_def
  have ht0 : 0 ≤ t := by linarith
  have ht30 : t < 30 := by linarith [T.γ_lt_120]
  have hαβ : T.α ≤ T.β := T.angle_le_of_side_le hxy
  have hl0 : 0 ≤ l := by linarith
  have hl15 : l < 15 := by linarith [T.α_gt_30, T.hsum]
  have hα_eq : T.α = 45 - t / 2 - l := by linarith [T.hsum]
  have hβ_eq : T.β = 45 - t / 2 + l := by linarith [T.hsum]
  have hγ_eq : T.γ = 90 + t := by linarith
  have hl_bd : l ≤ (45 / Real.pi) * (T.y - 1) :=
    half_diff_bound T.hx hxy T.hα_pos hαβ T.hsum hγ T.sine_xy
  have h45pi : 45 / Real.pi < 14.33 := by rw [div_lt_iff₀ Real.pi_pos]; linarith [pi_gt_314159]
  have hl_lt : l ≤ 14.33 * (T.y - 1) := by nlinarith only [hl_bd, h45pi, T.hy]
  have hB_eq : B_heron T.x T.y T.z = b * Real.sqrt (T.x * T.y) * cosDeg t := by
    rw [T.B_heron_eq_xy_sinγ, hγ_eq, sinDeg_90_add]
  have hbc : 1 ≤ b * cosDeg t := by
    have hcos : Real.sqrt 3 / 2 ≤ cosDeg t := by
      rw [← cosDeg_30]
      exact cosDeg_strictAntiOn.antitoneOn ⟨ht0, by linarith⟩ ⟨by norm_num, by norm_num⟩ (le_of_lt ht30)
    unfold b
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp
    nlinarith only [hcos, this, show (0 : ℝ) < 2 / Real.sqrt 3 by positivity]
  have hxy_ge1 : 1 ≤ Real.sqrt (T.x * T.y) := by
    rw [Real.le_sqrt (by norm_num) (mul_nonneg (by linarith [T.hx]) (by linarith [T.hy]))]
    simpa using one_le_mul_of_one_le_of_one_le T.hx T.hy
  have hBg : 15 + t + 100 * (Real.sqrt (T.x * T.y) - 1) ≤ 100 * (B_heron T.x T.y T.z - 1) + gPos t := by
    have hg_le : g t ≤ gPos t := le_max_right 0 _
    rw [hB_eq]; unfold g at hg_le
    have hmul : 100 * (Real.sqrt (T.x * T.y) - 1) ≤ 100 * (b * cosDeg t) * (Real.sqrt (T.x * T.y) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hpz : p T.z T.γ = -gPos t := p_eq_neg_gPos_of_ge_90 hγ
  have hcos : cosDeg T.γ ≤ 0 := by
    rw [← cosDeg_90]
    exact cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith only [T.hγ_pos], by linarith only [T.γ_lt_120]⟩ hγ
  have hz_ge2 : 2 ≤ T.z := by
    have hmul : 2 * Real.sqrt (T.x * T.y) * cosDeg T.γ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
    linarith only [T.hcos_γ, T.hx, T.hy, hmul]
  have hHz : H T.z = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hHx0 : 0 ≤ H T.x := by unfold H; exact mul_nonneg (by norm_num) (le_min (by linarith [T.hx]) zero_le_one)
  have hHy0 : 0 ≤ H T.y := by unfold H; exact mul_nonneg (by norm_num) (le_min (by linarith [T.hy]) zero_le_one)
  have hlHy : l ≤ H T.y := by
    by_cases hy2 : T.y ≤ 2
    · have hHy : H T.y = 15 * (T.y - 1) := by unfold H; rw [min_eq_left (by linarith)]
      linarith [T.hy]
    · have hHy : H T.y = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
      linarith
  have hW5 : W5_bound T.α T.β T.γ (H T.x) (H T.y) (H T.z) ≤ t + 2 * l / 3 := by
    rw [hα_eq, hβ_eq, hγ_eq, hHz]
    exact W5_bound_obtuse_le ht0 ht30 hl0 hl15 hHx0 hHy0 hlHy
  by_cases hy2 : T.y ≤ 2
  · have hHx : H T.x = 15 * (T.x - 1) := by unfold H; rw [min_eq_left (by linarith)]
    have hHy : H T.y = 15 * (T.y - 1) := by unfold H; rw [min_eq_left (by linarith)]
    have hpx : p T.x T.α = 0 := p_eq_zero_of_le_two (by linarith) (by linarith)
    have hpy : p T.y T.β = 0 := p_eq_zero_of_le_two hy2 (by linarith)
    have hsq := sqrt_xy_sub_one_ge_rect ⟨T.hx, hxy.trans hy2⟩ ⟨T.hy, hy2⟩
    have h2 := sqrt2_gt
    rw [hpx, hpy, hpz]
    have hHsum : H T.x + H T.y + H T.z = 15 + 15 * (T.x + T.y - 2) := by rw [hHx, hHy, hHz]; ring
    nlinarith only [hW5_gen, hBg, hHz, hHx0, hHy0, hlHy, hW5, hsq, h2, hHsum]
  · push Not at hy2
    have hxy_lt4 : T.x + T.y < 4 := by
      have : T.x + T.y ≤ T.z := by nlinarith only [hxy_ge1, hcos, T.hcos_γ]
      linarith [T.z_lt_four]
    have hx2 : T.x ≤ 2 := by linarith
    have hy3 : T.y ≤ 3 := by linarith [T.hx]
    have hHx : H T.x = 15 * (T.x - 1) := by unfold H; rw [min_eq_left (by linarith)]
    have hHy : H T.y = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
    have hpx : p T.x T.α = 0 := p_eq_zero_of_le_two hx2 (by linarith)
    have hpy : p T.y T.β ≤ 45 * (T.y - 2) := by
      have habs := abs_p_le (x := T.y) (θ := T.β) (by linarith [T.β_lt_120])
        (fun h => absurd h (by linarith))
      have hmin : min 1 (max (T.y - 2) 0) = T.y - 2 := by
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      rw [hmin] at habs
      linarith [le_abs_self (p T.y T.β)]
    have hrect : 25 + 15 * (T.x - 1) + 45 * (T.y - 2) ≤ 100 * (Real.sqrt (T.x * T.y) - 1) :=
      obtuse_rect_bound ⟨T.hx, hx2⟩ ⟨le_of_lt hy2, hy3⟩
    rw [hpx, hpz]
    have hHsum : H T.x + H T.y + H T.z = 30 + 15 * (T.x - 1) := by rw [hHx, hHy, hHz]; ring
    linarith only [hW5_gen, hW5, hHsum, hpy, hrect, hBg, hl15]
noncomputable def arccosDeg (u : ℝ) : ℝ := radToDeg (Real.arccos u)
private lemma arccosDeg_cosDeg {θ : ℝ} (h0 : 0 ≤ θ) (h180 : θ ≤ 180) :
    arccosDeg (cosDeg θ) = θ := by
  unfold arccosDeg cosDeg
  rw [Real.arccos_cos (by unfold degToRad; positivity) (by unfold degToRad; nlinarith only [h180,
        Real.pi_pos]),
    radToDeg_degToRad]
lemma B_heron_concaveOn_x {y z a c : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hpos : ∀ x ∈ Set.Icc a c, 0 < 4 * y * z - (y + z - x) ^ 2) :
    ConcaveOn ℝ (Set.Icc a c) (fun x => B_heron x y z) := by
  set C : ℝ → ℝ := fun x => Real.sqrt (4 * y * z - (y + z - x) ^ 2)
  have hC_pos : ∀ x ∈ Set.Icc a c, 0 < C x := fun x hx => Real.sqrt_pos.mpr (hpos x hx)
  have hCd : ∀ x ∈ Set.Ioo a c, HasDerivAt C ((y + z - x) / C x) x := by
    intro x hx
    have hp : 4 * y * z - (y + z - x) ^ 2 ≠ 0 := ne_of_gt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hq : HasDerivAt (fun t : ℝ => 4 * y * z - (y + z - t) ^ 2) (2 * (y + z - x)) x := by
      have h1 := ((hasDerivAt_const x (y + z)).fun_sub (hasDerivAt_id' x)).fun_pow 2
      have h2 := (hasDerivAt_const x (4 * y * z)).fun_sub h1
      exact h2.congr_deriv (by ring)
    exact (hq.sqrt hp).congr_deriv (by ring)
  apply concaveOn_Icc_of_deriv2_nonpos
    (f' := fun x => (y + z - x) / (Real.sqrt 3 * C x))
    (f'' := fun x => -(4 * y * z) / (Real.sqrt 3 * C x ^ 3))
  · intro x _; unfold B_heron; fun_prop
  · intro x hx
    unfold B_heron
    exact ((hCd x hx).div_const (Real.sqrt 3)).congr_deriv (by ring)
  · intro x hx
    have hCp : C x ≠ 0 := ne_of_gt (hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hnum : HasDerivAt (fun t : ℝ => y + z - t) (-1) x := by
      exact ((hasDerivAt_const x (y + z)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hden := (hCd x hx).const_mul (Real.sqrt 3)
    have hdiv := hnum.div hden (by positivity)
    refine hdiv.congr_deriv ?_
    have hsq : C x ^ 2 = 4 * y * z - (y + z - x) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    nlinarith only [hsq]
  · intro x hx
    have hCp : 0 < C x := hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hy, hz]) (by positivity)
lemma hundredB_sub_2thetaX_concaveOn {y z a c : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hpos : ∀ x ∈ Set.Icc a c, 0 < 4 * y * z - (y + z - x) ^ 2)
    (hnonobt : ∀ x ∈ Set.Icc a c, 0 ≤ y + z - x) :
    ConcaveOn ℝ (Set.Icc a c)
      (fun x => 100 * B_heron x y z - 2 * (60 - arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))))) := by
  set C : ℝ → ℝ := fun x => Real.sqrt (4 * y * z - (y + z - x) ^ 2)
  have hC_pos : ∀ x ∈ Set.Icc a c, 0 < C x := fun x hx => Real.sqrt_pos.mpr (hpos x hx)
  have hCd : ∀ x ∈ Set.Ioo a c, HasDerivAt C ((y + z - x) / C x) x := by
    intro x hx
    have hp : 4 * y * z - (y + z - x) ^ 2 ≠ 0 := ne_of_gt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hq : HasDerivAt (fun t : ℝ => 4 * y * z - (y + z - t) ^ 2) (2 * (y + z - x)) x := by
      have h1 := ((hasDerivAt_const x (y + z)).fun_sub (hasDerivAt_id' x)).fun_pow 2
      have h2 := (hasDerivAt_const x (4 * y * z)).fun_sub h1
      exact h2.congr_deriv (by ring)
    exact (hq.sqrt hp).congr_deriv (by ring)
  have hθd : ∀ x ∈ Set.Ioo a c,
      HasDerivAt (fun t => arccosDeg ((y + z - t) / (2 * Real.sqrt (y * z)))) ((180 / Real.pi) / C x) x := by
    intro x hx
    set r := 2 * Real.sqrt (y * z)
    have hr_pos : 0 < r := by unfold r; positivity
    have hsq_r : r ^ 2 = 4 * y * z := by
      unfold r; rw [mul_pow, Real.sq_sqrt (by nlinarith only [hy, hz])]; ring
    have hlt1 : |(y + z - x) / r| < 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
      have hp := hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      rw [abs_lt]
      constructor <;> nlinarith only [hr_pos, hp, hsq_r]
    have hne1 : (y + z - x) / r ≠ -1 := by linarith [(abs_lt.mp hlt1).1]
    have hne2 : (y + z - x) / r ≠ 1 := by linarith [(abs_lt.mp hlt1).2]
    have hin : HasDerivAt (fun t : ℝ => (y + z - t) / r) (-1 / r) x :=
      (((hasDerivAt_const x (y + z)).fun_sub (hasDerivAt_id x)).div_const r).congr_deriv (by ring)
    have harc := (Real.hasDerivAt_arccos hne1 hne2).comp x hin
    have hdeg := (harc.mul_const (180 : ℝ)).div_const Real.pi
    refine hdeg.congr_deriv ?_
    have h1sub : Real.sqrt (1 - ((y + z - x) / r) ^ 2) = C x / r := by
      rw [div_pow, show 1 - (y + z - x) ^ 2 / r ^ 2 = (4 * y * z - (y + z - x) ^ 2) / r ^ 2 by
        rw [← hsq_r]; field_simp, Real.sqrt_div (le_of_lt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)),
        Real.sqrt_sq (le_of_lt hr_pos)]
    rw [h1sub]
    have hCp : C x ≠ 0 := ne_of_gt (hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  apply concaveOn_Icc_of_deriv2_nonpos
    (f' := fun x => (100 / Real.sqrt 3 * (y + z - x) + 360 / Real.pi) / C x)
    (f'' := fun x => (-(400 * y * z / Real.sqrt 3) - (360 / Real.pi) * (y + z - x)) / C x ^ 3)
  · intro x _; unfold B_heron arccosDeg radToDeg; fun_prop
  · intro x hx
    have h1 := ((hCd x hx).div_const (Real.sqrt 3)).const_mul 100
    have h2 := ((hasDerivAt_const x (60 : ℝ)).fun_sub (hθd x hx)).const_mul 2
    refine (h1.fun_sub h2).congr_deriv ?_
    have hCp : C x ≠ 0 := ne_of_gt (hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; ring
  · intro x hx
    have hCp : C x ≠ 0 := ne_of_gt (hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hnum : HasDerivAt (fun t : ℝ => 100 / Real.sqrt 3 * (y + z - t) + 360 / Real.pi)
        (-(100 / Real.sqrt 3)) x := by
      have h := (((hasDerivAt_const x (y + z)).fun_sub (hasDerivAt_id x)).const_mul (100 / Real.sqrt 3)).add_const (360 / Real.pi)
      exact h.congr_deriv (by ring)
    refine (hnum.div (hCd x hx) hCp).congr_deriv ?_
    have hsq : C x ^ 2 = 4 * y * z - (y + z - x) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    rw [hsq]; ring
  · intro x hx
    have hCp : 0 < C x := hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hu : 0 ≤ y + z - x := hnonobt x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have h1 : 0 < 400 * y * z / Real.sqrt 3 := by positivity
    have h2 : 0 ≤ 360 / Real.pi * (y + z - x) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
lemma hundredB_sub_2thetaY_concaveOn {y z a c : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z) (ha : 1 ≤ a)
    (hpos : ∀ x ∈ Set.Icc a c, 0 < 4 * y * z - (y + z - x) ^ 2)
    (hnonobt : ∀ x ∈ Set.Icc a c, 0 ≤ y + z - x ∧ 0 ≤ x + y - z ∧ 0 ≤ x + z - y) :
    ConcaveOn ℝ (Set.Icc a c)
      (fun x => 100 * B_heron x y z - 2 * (60 - arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))))) := by
  set C : ℝ → ℝ := fun x => Real.sqrt (4 * y * z - (y + z - x) ^ 2)
  have hC_pos : ∀ x ∈ Set.Icc a c, 0 < C x := fun x hx => Real.sqrt_pos.mpr (hpos x hx)
  have hCd : ∀ x ∈ Set.Ioo a c, HasDerivAt C ((y + z - x) / C x) x := by
    intro x hx
    have hp : 4 * y * z - (y + z - x) ^ 2 ≠ 0 := ne_of_gt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hq : HasDerivAt (fun t : ℝ => 4 * y * z - (y + z - t) ^ 2) (2 * (y + z - x)) x := by
      have h1 := ((hasDerivAt_const x (y + z)).fun_sub (hasDerivAt_id' x)).fun_pow 2
      have h2 := (hasDerivAt_const x (4 * y * z)).fun_sub h1
      exact h2.congr_deriv (by ring)
    exact (hq.sqrt hp).congr_deriv (by ring)
  have hθd : ∀ x ∈ Set.Ioo a c,
      HasDerivAt (fun t => arccosDeg ((z + t - y) / (2 * Real.sqrt (z * t))))
        (-(180 / Real.pi) * (1 + (y - z) / x) / (2 * C x)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    set r := 2 * Real.sqrt (z * x)
    have hr_pos : 0 < r := by unfold r; positivity
    have hsq_r : r ^ 2 = 4 * z * x := by
      unfold r; rw [mul_pow, Real.sq_sqrt (by nlinarith only [hz, hx0])]; ring
    have hheron_eq : 4 * z * x - (z + x - y) ^ 2 = 4 * y * z - (y + z - x) ^ 2 := by ring
    have hp := hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hlt1 : |(z + x - y) / r| < 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos, abs_lt]
      constructor <;> nlinarith only [hr_pos, hsq_r, hp]
    have hne1 : (z + x - y) / r ≠ -1 := by linarith [(abs_lt.mp hlt1).1]
    have hne2 : (z + x - y) / r ≠ 1 := by linarith [(abs_lt.mp hlt1).2]
    have hnum : HasDerivAt (fun t : ℝ => z + t - y) 1 x :=
      (((hasDerivAt_id' x).const_add z).sub_const y).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (z * t)) (z / Real.sqrt (z * x)) x := by
      have h := (((hasDerivAt_id' x).const_mul z).sqrt (by nlinarith only [hheron_eq,
            hp])).const_mul 2
      exact h.congr_deriv (by field_simp)
    have hin : HasDerivAt (fun t : ℝ => (z + t - y) / (2 * Real.sqrt (z * t)))
        ((x + y - z) / (4 * x * Real.sqrt (z * x))) x := by
      refine (hnum.div hden (ne_of_gt hr_pos)).congr_deriv ?_
      have hsr : Real.sqrt (z * x) ≠ 0 := by positivity
      have hsq : Real.sqrt (z * x) ^ 2 = z * x := Real.sq_sqrt (by nlinarith only [hheron_eq, hp])
      field_simp
      rw [hsq]; ring
    have harc := (Real.hasDerivAt_arccos hne1 hne2).comp x hin
    have hdeg := (harc.mul_const (180 : ℝ)).div_const Real.pi
    refine hdeg.congr_deriv ?_
    have h1sub : Real.sqrt (1 - ((z + x - y) / r) ^ 2) = C x / r := by
      rw [div_pow, show 1 - (z + x - y) ^ 2 / r ^ 2 = (4 * y * z - (y + z - x) ^ 2) / r ^ 2 by
        rw [← hheron_eq, ← hsq_r]; field_simp,
        Real.sqrt_div (le_of_lt hp), Real.sqrt_sq (le_of_lt hr_pos)]
    rw [h1sub]
    have hCp : C x ≠ 0 := ne_of_gt (hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsr : Real.sqrt (z * x) ≠ 0 := by positivity
    unfold r
    field_simp; ring
  apply concaveOn_Icc_of_deriv2_nonpos
    (f' := fun x => (100 / Real.sqrt 3 * (y + z - x) - 180 / Real.pi * (1 + (y - z) / x)) / C x)
    (f'' := fun x => (-(400 * y * z / Real.sqrt 3) +
      180 / Real.pi * ((1 + (y - z) / x) * (y + z - x) + ((y - z) / x ^ 2) * C x ^ 2)) / C x ^ 3)
  · intro x hx
    unfold B_heron arccosDeg radToDeg
    have hzx : 2 * Real.sqrt (z * x) ≠ 0 := by
      have : 0 < x := by linarith [hx.1]
      positivity
    fun_prop (disch := assumption)
  · intro x hx
    have h1 := ((hCd x hx).div_const (Real.sqrt 3)).const_mul 100
    have h2 := ((hasDerivAt_const x (60 : ℝ)).fun_sub (hθd x hx)).const_mul 2
    refine (h1.fun_sub h2).congr_deriv ?_
    have hCp : C x ≠ 0 := ne_of_gt (hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hx0 : x ≠ 0 := by linarith [hx.1]
    field_simp; ring
  · intro x hx
    have hCp : C x ≠ 0 := ne_of_gt (hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hD : HasDerivAt (fun t : ℝ => 1 + (y - z) / t) (-((y - z) / x ^ 2)) x := by
      have h := ((hasDerivAt_const x (y - z)).div (hasDerivAt_id' x) hx0).const_add 1
      exact h.congr_deriv (by ring)
    have hnum : HasDerivAt (fun t : ℝ => 100 / Real.sqrt 3 * (y + z - t) - 180 / Real.pi * (1 + (y - z) / t))
        (-(100 / Real.sqrt 3) + 180 / Real.pi * ((y - z) / x ^ 2)) x := by
      have h1 := ((hasDerivAt_const x (y + z)).fun_sub (hasDerivAt_id x)).const_mul (100 / Real.sqrt 3)
      have h2 := hD.const_mul (180 / Real.pi)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    refine (hnum.div (hCd x hx) hCp).congr_deriv ?_
    have hsq : C x ^ 2 = 4 * y * z - (y + z - x) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    rw [hsq]; ring
  · intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hCp : 0 < C x := hC_pos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hsq : C x ^ 2 = 4 * y * z - (y + z - x) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hpos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have ⟨hu, hxy, hxz⟩ := hnonobt x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    set h := (y - z) / x
    have hh_lo : -1 ≤ h := by
      unfold h; rw [le_div_iff₀ (by linarith)]; linarith
    have hh_hi : h ≤ 1 := by
      unfold h; rw [div_le_iff₀ (by linarith)]; linarith
    have hterm_le : (1 + h) * (y + z - x) + ((y - z) / x ^ 2) * C x ^ 2 ≤ 4 * y * z := by
      have hrew : ((y - z) / x ^ 2) * C x ^ 2 = h * (C x ^ 2 / x) := by
        unfold h; field_simp
      rw [hrew]
      by_cases hh0 : h ≤ 0
      · have h1 : h * (C x ^ 2 / x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh0 (by positivity)
        have h2 : (1 + h) * (y + z - x) ≤ y + z - x := by nlinarith only [hu, hh0]
        have h3 : y + z - x ≤ y * z := by nlinarith only [hy, hz, hx1]
        nlinarith only [hu, h1, h2, h3]
      · push Not at hh0
        have hy_eq : y = z + h * x := by unfold h; field_simp; ring
        have hu_le : y + z - x ≤ 2 * z := by
          have : y + z - x = 2 * z - (1 - h) * x := by linarith
          nlinarith only [hxz]
        have hC_le : C x ^ 2 / x ≤ 4 * z := by
          rw [div_le_iff₀ (by linarith), hsq]
          have : 4 * y * z - (y + z - x) ^ 2 = x * (4 * z - (1 - h) ^ 2 * x) := by
            rw [hy_eq]; ring
          rw [this]
          nlinarith only [hu_le, this]
        have h1 : (1 + h) * (y + z - x) + h * (C x ^ 2 / x) ≤ (2 + 6 * h) * z := by nlinarith only [
              hh0, hu_le, hC_le]
        have h2 : (2 + 6 * h) * z ≤ 4 * (1 + h) * z := by nlinarith only [hu, hxz, hh_hi]
        have h3 : 1 + h ≤ y := by nlinarith only [hz, hx1, hh0, hy_eq]
        nlinarith only [hy, hz, hx1, hh_hi, hh0, hy_eq, hC_le]
    have h400 : (230.9 : ℝ) < 400 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (by positivity)]; linarith [sqrt3_lt]
    have h720 : 720 / Real.pi < (229.2 : ℝ) := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [pi_gt_314159]
    have hpi_pos : 0 < 180 / Real.pi := by positivity
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hmul : 180 / Real.pi * ((1 + h) * (y + z - x) + (y - z) / x ^ 2 * C x ^ 2) ≤
        720 / Real.pi * (y * z) := by
      have : 720 / Real.pi * (y * z) = 180 / Real.pi * (4 * y * z) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hterm_le (le_of_lt hpi_pos)
    have h400' : 400 * y * z / Real.sqrt 3 = (400 / Real.sqrt 3) * (y * z) := by ring
    nlinarith only [hsq, h400, h720, hmul, h400']
lemma hundredB_sub_2thetaZ_concaveOn {y z a c : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z) (ha : 1 ≤ a)
    (hpos : ∀ x ∈ Set.Icc a c, 0 < 4 * y * z - (y + z - x) ^ 2)
    (hnonobt : ∀ x ∈ Set.Icc a c, 0 ≤ y + z - x ∧ 0 ≤ x + y - z ∧ 0 ≤ x + z - y) :
    ConcaveOn ℝ (Set.Icc a c)
      (fun x => 100 * B_heron x y z - 2 * (60 - arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))))) := by
  have h := hundredB_sub_2thetaY_concaveOn (y := z) (z := y) (a := a) (c := c) hz hy ha
    (fun x hx => by have := hpos x hx; linarith)
    (fun x hx => by have ⟨h1, h2, h3⟩ := hnonobt x hx; exact ⟨by linarith, by linarith, by linarith⟩)
  refine h.congr ?_
  intro x _
  dsimp only [B_heron]
  have h1 : 4 * z * y - (z + y - x) ^ 2 = 4 * y * z - (y + z - x) ^ 2 := by ring
  have h2 : y + x - z = x + y - z := by ring
  have h3 : y * x = x * y := mul_comm y x
  rw [h1, h2, h3]
lemma hundredB_sub_comb_concaveOn_x {y z a c c₁ c₂ c₃ : ℝ}
    (hy : 1 ≤ y) (hz : 1 ≤ z) (ha : 1 ≤ a)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hcsum : c₁ + c₂ + c₃ ≤ 1)
    (hpos : ∀ x ∈ Set.Icc a c, 0 < 4 * y * z - (y + z - x) ^ 2)
    (hnonobt : ∀ x ∈ Set.Icc a c, 0 ≤ y + z - x ∧ 0 ≤ x + y - z ∧ 0 ≤ x + z - y) :
    ConcaveOn ℝ (Set.Icc a c) (fun x =>
      100 * B_heron x y z
        - c₁ * (2 * (60 - arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z)))))
        - c₂ * (2 * (60 - arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x)))))
        - c₃ * (2 * (60 - arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y)))))) := by
  have h0 := (B_heron_concaveOn_x (by linarith) (by linarith) hpos).smul (show (0 : ℝ) ≤ 100 * (1 - c₁ - c₂ - c₃) by linarith)
  have h1 := (hundredB_sub_2thetaX_concaveOn hy hz hpos (fun x hx => (hnonobt x hx).1)).smul hc₁
  have h2 := (hundredB_sub_2thetaY_concaveOn hy hz ha hpos hnonobt).smul hc₂
  have h3 := (hundredB_sub_2thetaZ_concaveOn hy hz ha hpos hnonobt).smul hc₃
  refine (((h0.add h1).add h2).add h3).congr ?_
  intro x _
  simp only [Pi.add_apply, smul_eq_mul]
  ring
private lemma W5_le_comb_bound {x y z : ℝ} (R : ℝ)
    (h0 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z))
    (h12 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      ((2 / 3) * (arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))) -
                  arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x)))) - 2 * H x))
    (h13 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      ((2 / 3) * (arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))) -
                  arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y)))) - 2 * H x))
    (h21 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      ((2 / 3) * (arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))) -
                  arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z)))) - 2 * H y))
    (h23 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      ((2 / 3) * (arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))) -
                  arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y)))) - 2 * H y))
    (h31 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      ((2 / 3) * (arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))) -
                  arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z)))) - 2 * H z))
    (h32 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      ((2 / 3) * (arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))) -
                  arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x)))) - 2 * H z))
    (h61 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      (2 * (60 - arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z)))) - 2 * (H y + H z)))
    (h62 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      (2 * (60 - arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x)))) - 2 * (H x + H z)))
    (h63 : R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      (2 * (60 - arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y)))) - 2 * (H x + H y))) :
    R ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
      W5_bound (arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))))
               (arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))))
               (arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))))
               (H x) (H y) (H z) := by
  have hle : W5_bound (arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))))
               (arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))))
               (arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))))
               (H x) (H y) (H z) ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) - R := by
    unfold W5_bound
    repeat (first | apply max_le | linarith)
  linarith
private lemma arccosDeg_half : arccosDeg (1 / 2) = 60 := by
  rw [← cosDeg_60, arccosDeg_cosDeg (by norm_num) (by norm_num)]
private lemma arccosDeg_zero : arccosDeg 0 = 90 := by
  rw [← cosDeg_90, arccosDeg_cosDeg (by norm_num) (by norm_num)]
private lemma arccosDeg_inv_sqrt2 : arccosDeg (1 / Real.sqrt 2) = 45 := by
  have h : 1 / Real.sqrt 2 = cosDeg 45 := by
    rw [cosDeg_45]; field_simp; rw [Real.sq_sqrt (by norm_num)]
  rw [h, arccosDeg_cosDeg (by norm_num) (by norm_num)]
private lemma arccosDeg_three_fourths_gt_30 : (30 : ℝ) < arccosDeg (3 / 4) := by
  have hcos : (3 / 4 : ℝ) < cosDeg 30 := by
    rw [cosDeg_30]; linarith [sqrt3_gt]
  rw [← arccosDeg_cosDeg (θ := 30) (by norm_num) (by norm_num)]
  unfold arccosDeg radToDeg
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Real.arccos_lt_arccos (by norm_num) hcos (by rw [cosDeg_30]; linarith [sqrt3_lt])) (by norm_num)) Real.pi_pos
private lemma arccosDeg_1_div_2sqrt2_gt_60 : (60 : ℝ) < arccosDeg (1 / (2 * Real.sqrt 2)) := by
  have hcos : 1 / (2 * Real.sqrt 2) < cosDeg 60 := by
    rw [cosDeg_60, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [sqrt2_gt]
  rw [← arccosDeg_cosDeg (θ := 60) (by norm_num) (by norm_num)]
  unfold arccosDeg radToDeg
  have hneg1 : (-1 : ℝ) ≤ 1 / (2 * Real.sqrt 2) := by
    have h0 : 0 < 1 / (2 * Real.sqrt 2) := by positivity
    linarith
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Real.arccos_lt_arccos hneg1 hcos (by rw [cosDeg_60]; norm_num)) (by norm_num)) Real.pi_pos
private lemma arccosDeg_1_div_2sqrt2_lt_75 : arccosDeg (1 / (2 * Real.sqrt 2)) < 75 := by
  have hcos : cosDeg 72 < 1 / (2 * Real.sqrt 2) := by
    rw [show (72 : ℝ) = 90 - 18 by norm_num, cosDeg_90_sub, sinDeg_18]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have h2 := sqrt2_lt; have h5 := sqrt5_lt
    have hprod : (Real.sqrt 5 - 1) * (2 * Real.sqrt 2) < (2.23607 - 1) * (2 * 1.41422) := by nlinarith only [
          h2, h5, sqrt5_gt]
    linarith
  have h72 : arccosDeg (1 / (2 * Real.sqrt 2)) < 72 := by
    rw [← arccosDeg_cosDeg (θ := 72) (by norm_num) (by norm_num)]
    unfold arccosDeg radToDeg
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Real.arccos_lt_arccos
        (by linarith [cosDeg_pos_of_mem_Ioo (t := 72) (by norm_num) (by norm_num)]) hcos
        (by rw [div_le_one (by positivity)]; linarith [sqrt2_gt])) (by norm_num)) Real.pi_pos
  linarith
private lemma arccosDeg_three_fourths_lt_60 : arccosDeg (3 / 4) < 60 := by
  have hcos : cosDeg 60 < (3 / 4 : ℝ) := by rw [cosDeg_60]; norm_num
  rw [← arccosDeg_cosDeg (θ := 60) (by norm_num) (by norm_num)]
  unfold arccosDeg radToDeg
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Real.arccos_lt_arccos (by rw [cosDeg_60]; norm_num) hcos (by norm_num)) (by norm_num)) Real.pi_pos
private lemma arccosDeg_sum_180 {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hp : 0 < 4 * v * w - (v + w - u) ^ 2)
    (h1 : 0 ≤ v + w - u) (h2 : 0 ≤ w + u - v) (h3 : 0 ≤ u + v - w) :
    arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w))) +
    arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u))) +
    arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v))) = 180 := by
  set a1 := Real.arccos ((v + w - u) / (2 * Real.sqrt (v * w)))
  set a2 := Real.arccos ((w + u - v) / (2 * Real.sqrt (w * u)))
  set a3 := Real.arccos ((u + v - w) / (2 * Real.sqrt (u * v)))
  have hvw : 0 < v * w := mul_pos hv hw
  have hwu : 0 < w * u := mul_pos hw hu
  have huv : 0 < u * v := mul_pos hu hv
  have ha1_lo : 0 ≤ a1 := Real.arccos_nonneg _
  have ha1_hi : a1 ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (div_nonneg h1 (by positivity))
  have ha2_lo : 0 ≤ a2 := Real.arccos_nonneg _
  have ha2_hi : a2 ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (div_nonneg h2 (by positivity))
  have ha3_lo : 0 ≤ a3 := Real.arccos_nonneg _
  have ha3_hi : a3 ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (div_nonneg h3 (by positivity))
  have hc1 : Real.cos a1 = (v + w - u) / (2 * Real.sqrt (v * w)) := Real.cos_arccos
    (by have : 0 ≤ (v + w - u) / (2 * Real.sqrt (v * w)) := div_nonneg h1 (by positivity); linarith)
    (by rw [div_le_one (by positivity)]
        have : (v + w - u) ^ 2 ≤ (2 * Real.sqrt (v * w)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hvw)]; linarith
        nlinarith only [this, Real.sqrt_nonneg (v * w)])
  have hc2 : Real.cos a2 = (w + u - v) / (2 * Real.sqrt (w * u)) := Real.cos_arccos
    (by have : 0 ≤ (w + u - v) / (2 * Real.sqrt (w * u)) := div_nonneg h2 (by positivity); linarith)
    (by rw [div_le_one (by positivity)]
        have hp2 : 0 < 4 * w * u - (w + u - v) ^ 2 := by linarith
        have : (w + u - v) ^ 2 ≤ (2 * Real.sqrt (w * u)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hwu)]; linarith
        nlinarith only [this, Real.sqrt_nonneg (w * u)])
  have hc3 : Real.cos a3 = (u + v - w) / (2 * Real.sqrt (u * v)) := Real.cos_arccos
    (by have : 0 ≤ (u + v - w) / (2 * Real.sqrt (u * v)) := div_nonneg h3 (by positivity); linarith)
    (by rw [div_le_one (by positivity)]
        have hp3 : 0 < 4 * u * v - (u + v - w) ^ 2 := by linarith
        have : (u + v - w) ^ 2 ≤ (2 * Real.sqrt (u * v)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt huv)]; linarith
        nlinarith only [this, Real.sqrt_nonneg (u * v)])
  set C := Real.sqrt (4 * v * w - (v + w - u) ^ 2)
  have hs1 : Real.sin a1 = C / (2 * Real.sqrt (v * w)) := by
    rw [Real.sin_arccos, div_pow, show 1 - (v + w - u) ^ 2 / (2 * Real.sqrt (v * w)) ^ 2 =
      (4 * v * w - (v + w - u) ^ 2) / (2 * Real.sqrt (v * w)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hvw)]; field_simp; ring,
      Real.sqrt_div (le_of_lt hp), Real.sqrt_sq (by positivity)]
  have hs2 : Real.sin a2 = C / (2 * Real.sqrt (w * u)) := by
    rw [Real.sin_arccos, div_pow, show 1 - (w + u - v) ^ 2 / (2 * Real.sqrt (w * u)) ^ 2 =
      (4 * v * w - (v + w - u) ^ 2) / (2 * Real.sqrt (w * u)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hwu)]; field_simp; ring,
      Real.sqrt_div (le_of_lt hp), Real.sqrt_sq (by positivity)]
  have hcos_sum : Real.cos (a1 + a2) = Real.cos (Real.pi - a3) := by
    rw [Real.cos_add, Real.cos_pi_sub, hc1, hc2, hs1, hs2, hc3]
    have hsqC : C ^ 2 = 4 * v * w - (v + w - u) ^ 2 := Real.sq_sqrt (le_of_lt hp)
    have hmul : Real.sqrt (v * w) * Real.sqrt (w * u) = w * Real.sqrt (u * v) := by
      rw [← Real.sqrt_mul (le_of_lt hvw), show v * w * (w * u) = w ^ 2 * (u * v) by ring,
        Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq (le_of_lt hw)]
    have hr3 : Real.sqrt (u * v) ≠ 0 := by positivity
    have hw0 : w ≠ 0 := ne_of_gt hw
    calc (v + w - u) / (2 * Real.sqrt (v * w)) * ((w + u - v) / (2 * Real.sqrt (w * u))) -
          C / (2 * Real.sqrt (v * w)) * (C / (2 * Real.sqrt (w * u)))
        = ((v + w - u) * (w + u - v) - C ^ 2) / (4 * (Real.sqrt (v * w) * Real.sqrt (w * u))) := by ring
      _ = (-2 * w * (u + v - w)) / (4 * (w * Real.sqrt (u * v))) := by rw [hsqC, hmul]; ring
      _ = -((u + v - w) / (2 * Real.sqrt (u * v))) := by field_simp; ring
  have hinj : a1 + a2 = Real.pi - a3 :=
    Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos_sum
  unfold arccosDeg radToDeg
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  change a1 * 180 / Real.pi + a2 * 180 / Real.pi + a3 * 180 / Real.pi = 180
  field_simp; linarith
theorem facebound_cube_12 {x y z : ℝ} (hx : x ∈ Set.Icc 1 2) (hy : y ∈ Set.Icc 1 2) (hz : z ∈ Set.Icc 1 2) :
    max 0 (22.5 * (x + y + z - 4)) ≤
      100 * (B_heron x y z - 1) - (H x + H y + H z) -
        W5_bound (arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))))
                 (arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))))
                 (arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))))
                 (H x) (H y) (H z) := by
  have hpos_box : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ v ∈ Set.Icc (1 : ℝ) 2, ∀ w ∈ Set.Icc (1 : ℝ) 2,
      0 < 4 * v * w - (v + w - u) ^ 2 := by
    intro u hu v hv w hw
    have h1 : (v - w) ^ 2 ≤ 1 := by nlinarith only [hv.1, hv.2, hw.1, hw.2]
    nlinarith only [h1, hu.1, hu.2, hv.1, hw.1]
  have hnonobt_box : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ v ∈ Set.Icc (1 : ℝ) 2, ∀ w ∈ Set.Icc (1 : ℝ) 2,
      0 ≤ v + w - u ∧ 0 ≤ u + v - w ∧ 0 ≤ u + w - v := by
    intro u hu v hv w hw
    exact ⟨by linarith [hu.2, hv.1, hw.1], by linarith [hu.1, hv.1, hw.2], by linarith [hu.1, hv.2, hw.1]⟩
  have cube_check : ∀ (c₁ c₂ c₃ d₁ d₂ d₃ k : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ ≤ 1 →
      (∀ u ∈ ({1, 2} : Set ℝ), ∀ v ∈ ({1, 2} : Set ℝ), ∀ w ∈ ({1, 2} : Set ℝ),
        k * (u + v + w - 4) ≤ 100 * (B_heron u v w - 1) - (15 * (u - 1) + 15 * (v - 1) + 15 * (w - 1)) -
          (c₁ * (2 * (60 - arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w))))) +
           c₂ * (2 * (60 - arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u))))) +
           c₃ * (2 * (60 - arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v))))) -
           (d₁ * (15 * (u - 1)) + d₂ * (15 * (v - 1)) + d₃ * (15 * (w - 1))))) →
      k * (x + y + z - 4) ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
        (c₁ * (2 * (60 - arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))))) +
         c₂ * (2 * (60 - arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))))) +
         c₃ * (2 * (60 - arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))))) -
         (d₁ * H x + d₂ * H y + d₃ * H z)) := by
    intro c₁ c₂ c₃ d₁ d₂ d₃ k hc₁ hc₂ hc₃ hcsum hcorners
    have hHx : H x = 15 * (x - 1) := by unfold H; rw [min_eq_left (by linarith [hx.2])]
    have hHy : H y = 15 * (y - 1) := by unfold H; rw [min_eq_left (by linarith [hy.2])]
    have hHz : H z = 15 * (z - 1) := by unfold H; rw [min_eq_left (by linarith [hz.2])]
    rw [hHx, hHy, hHz]
    set F : ℝ → ℝ → ℝ → ℝ := fun u v w =>
      100 * (B_heron u v w - 1) - (15 * (u - 1) + 15 * (v - 1) + 15 * (w - 1)) -
        (c₁ * (2 * (60 - arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w))))) +
         c₂ * (2 * (60 - arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u))))) +
         c₃ * (2 * (60 - arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v))))) -
         (d₁ * (15 * (u - 1)) + d₂ * (15 * (v - 1)) + d₃ * (15 * (w - 1)))) -
        k * (u + v + w - 4)
    have haff : ∀ (m₀ c₀ : ℝ), ConcaveOn ℝ (Set.Icc 1 2) (fun t : ℝ => m₀ * t + c₀) := by
      intro m₀ c₀
      apply concaveOn_Icc_of_deriv2_nonpos (f' := fun _ => m₀) (f'' := fun _ => 0)
      · fun_prop
      · intro t _; exact (((hasDerivAt_id t).const_mul m₀).add_const c₀).congr_deriv (by ring)
      · intro t _; exact hasDerivAt_const t m₀
      · intro _ _; exact le_rfl
    have hF_x : ∀ v ∈ Set.Icc (1 : ℝ) 2, ∀ w ∈ Set.Icc (1 : ℝ) 2,
        ConcaveOn ℝ (Set.Icc 1 2) (fun u => F u v w) := by
      intro v hv w hw
      have hmain := hundredB_sub_comb_concaveOn_x (y := v) (z := w) (a := 1) (c := 2)
        hv.1 hw.1 le_rfl hc₁ hc₂ hc₃ hcsum
        (fun u hu => hpos_box u hu v hv w hw) (fun u hu => hnonobt_box u hu v hv w hw)
      have hlin := haff (15 * d₁ - 15 - k)
        (-100 - 15 * (v - 1) - 15 * (w - 1) + 15 - 15 * d₁ + d₂ * (15 * (v - 1)) + d₃ * (15 * (w - 1)) - k * (v + w - 4))
      refine (hmain.add hlin).congr ?_
      intro u _; simp only [Pi.add_apply, F]; ring
    have hF_y : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ w ∈ Set.Icc (1 : ℝ) 2,
        ConcaveOn ℝ (Set.Icc 1 2) (fun v => F u v w) := by
      intro u hu w hw
      have hmain := hundredB_sub_comb_concaveOn_x (y := w) (z := u) (a := 1) (c := 2)
        (c₁ := c₂) (c₂ := c₃) (c₃ := c₁) hw.1 hu.1 le_rfl hc₂ hc₃ hc₁ (by linarith)
        (fun v hv => by have := hpos_box u hu v hv w hw; linarith)
        (fun v hv => by have ⟨h1, h2, h3⟩ := hnonobt_box u hu v hv w hw; exact ⟨by linarith, by linarith, by linarith⟩)
      have hlin := haff (15 * d₂ - 15 - k)
        (-100 - 15 * (u - 1) - 15 * (w - 1) + 15 - 15 * d₂ + d₁ * (15 * (u - 1)) + d₃ * (15 * (w - 1)) - k * (u + w - 4))
      refine (hmain.add hlin).congr ?_
      intro v _; simp only [Pi.add_apply, F]
      have hB : B_heron v w u = B_heron u v w := by
        unfold B_heron; congr 1; congr 1; ring
      have ha1 : (w + u - v) / (2 * Real.sqrt (w * u)) = (w + u - v) / (2 * Real.sqrt (w * u)) := rfl
      have ha2 : (u + v - w) / (2 * Real.sqrt (u * v)) = (u + v - w) / (2 * Real.sqrt (u * v)) := rfl
      have ha3 : (v + w - u) / (2 * Real.sqrt (v * w)) = (v + w - u) / (2 * Real.sqrt (v * w)) := rfl
      rw [hB]; ring
    have hF_z : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ v ∈ Set.Icc (1 : ℝ) 2,
        ConcaveOn ℝ (Set.Icc 1 2) (fun w => F u v w) := by
      intro u hu v hv
      have hmain := hundredB_sub_comb_concaveOn_x (y := u) (z := v) (a := 1) (c := 2)
        (c₁ := c₃) (c₂ := c₁) (c₃ := c₂) hu.1 hv.1 le_rfl hc₃ hc₁ hc₂ (by linarith)
        (fun w hw => by have := hpos_box u hu v hv w hw; linarith)
        (fun w hw => by have ⟨h1, h2, h3⟩ := hnonobt_box u hu v hv w hw; exact ⟨by linarith, by linarith, by linarith⟩)
      have hlin := haff (15 * d₃ - 15 - k)
        (-100 - 15 * (u - 1) - 15 * (v - 1) + 15 - 15 * d₃ + d₁ * (15 * (u - 1)) + d₂ * (15 * (v - 1)) - k * (u + v - 4))
      refine (hmain.add hlin).congr ?_
      intro w _; simp only [Pi.add_apply, F]
      have hB : B_heron w u v = B_heron u v w := by
        unfold B_heron; congr 1; congr 1; ring
      rw [hB]; ring
    have hmin := cube_min_corners hF_x hF_y hF_z
      (fun u hu v hv w hw => sub_nonneg.mpr (hcorners u hu v hv w hw)) hx hy hz
    exact sub_nonneg.mp hmin
  have corner_B_H : ∀ {u v w k : ℝ}, u ∈ ({1, 2} : Set ℝ) → v ∈ ({1, 2} : Set ℝ) → w ∈ ({1, 2} : Set ℝ) →
      (k = 0 ∨ k = 22.5) →
      k * (u + v + w - 4) ≤ 100 * (B_heron u v w - 1) - (15 * (u - 1) + 15 * (v - 1) + 15 * (w - 1)) ∧
      W5_bound (arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w))))
               (arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u))))
               (arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v))))
               (15 * (u - 1)) (15 * (v - 1)) (15 * (w - 1)) ≤ 0 := by
    intro u v w k hu hv hw hk
    have hsqrt73 : (1.5275 : ℝ) < Real.sqrt 7 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (by positivity)]
      have h7 : (2.64575 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith [sqrt3_lt]
    have hb_raw : (1.1547 : ℝ) < 2 / Real.sqrt 3 := by
      have hb := b_gt; unfold b at hb; linarith
    have h43 : (1.1547 : ℝ) < Real.sqrt 4 / Real.sqrt 3 := by
      rw [show Real.sqrt 4 = 2 by norm_num]; exact hb_raw
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    ·
      have hB : B_heron 1 1 1 = 1 := by
        unfold B_heron; norm_num [div_self (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))]
      have ha : arccosDeg ((1 + 1 - 1) / (2 * Real.sqrt (1 * 1))) = 60 := by norm_num [arccosDeg_half]
      rw [hB, ha]; constructor
      · rcases hk with rfl | rfl <;> norm_num
      · unfold W5_bound; norm_num
    ·
      have hB : B_heron 1 1 2 = 2 / Real.sqrt 3 := by unfold B_heron; norm_num
      have h1 : arccosDeg ((1 + 2 - 1) / (2 * Real.sqrt (1 * 2))) = 45 := by
        rw [show (1 + 2 - 1) / (2 * Real.sqrt (1 * 2)) = 1 / Real.sqrt 2 by ring_nf, arccosDeg_inv_sqrt2]
      have h2 : arccosDeg ((2 + 1 - 1) / (2 * Real.sqrt (2 * 1))) = 45 := by
        rw [show (2 + 1 - 1) / (2 * Real.sqrt (2 * 1)) = 1 / Real.sqrt 2 by ring_nf, arccosDeg_inv_sqrt2]
      have h3 : arccosDeg ((1 + 1 - 2) / (2 * Real.sqrt (1 * 1))) = 90 := by norm_num [arccosDeg_zero]
      rw [hB, h1, h2, h3]; constructor
      · rcases hk with rfl | rfl <;> linarith
      · unfold W5_bound; norm_num
    ·
      have hB : B_heron 1 2 1 = 2 / Real.sqrt 3 := by unfold B_heron; norm_num
      have h1 : arccosDeg ((2 + 1 - 1) / (2 * Real.sqrt (2 * 1))) = 45 := by
        rw [show (2 + 1 - 1) / (2 * Real.sqrt (2 * 1)) = 1 / Real.sqrt 2 by ring_nf, arccosDeg_inv_sqrt2]
      have h2 : arccosDeg ((1 + 1 - 2) / (2 * Real.sqrt (1 * 1))) = 90 := by norm_num [arccosDeg_zero]
      have h3 : arccosDeg ((1 + 2 - 1) / (2 * Real.sqrt (1 * 2))) = 45 := by
        rw [show (1 + 2 - 1) / (2 * Real.sqrt (1 * 2)) = 1 / Real.sqrt 2 by ring_nf, arccosDeg_inv_sqrt2]
      rw [hB, h1, h2, h3]; constructor
      · rcases hk with rfl | rfl <;> linarith
      · unfold W5_bound; norm_num
    ·
      have hB : B_heron 1 2 2 = Real.sqrt 7 / Real.sqrt 3 := by unfold B_heron; norm_num
      have h1a : (2 + 2 - 1) / (2 * Real.sqrt (2 * 2)) = 3 / 4 := by
        rw [show (2 : ℝ) * 2 = 4 by norm_num, show Real.sqrt 4 = 2 by norm_num]; norm_num
      have h2a : (2 + 1 - 2) / (2 * Real.sqrt (2 * 1)) = 1 / (2 * Real.sqrt 2) := by norm_num
      have h3a : (1 + 2 - 2) / (2 * Real.sqrt (1 * 2)) = 1 / (2 * Real.sqrt 2) := by norm_num
      rw [hB, h1a, h2a, h3a]; constructor
      · rcases hk with rfl | rfl <;> linarith
      · unfold W5_bound
        have a1 := arccosDeg_three_fourths_gt_30; have a2 := arccosDeg_three_fourths_lt_60
        have b1 := arccosDeg_1_div_2sqrt2_gt_60; have b2 := arccosDeg_1_div_2sqrt2_lt_75
        apply max_le le_rfl
        apply max_le (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith)))
          (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (max_le (by linarith) (by linarith))))
    ·
      have hB : B_heron 2 1 1 = 2 / Real.sqrt 3 := by unfold B_heron; norm_num
      have h1 : arccosDeg ((1 + 1 - 2) / (2 * Real.sqrt (1 * 1))) = 90 := by norm_num [arccosDeg_zero]
      have h2 : arccosDeg ((1 + 2 - 1) / (2 * Real.sqrt (1 * 2))) = 45 := by
        rw [show (1 + 2 - 1) / (2 * Real.sqrt (1 * 2)) = 1 / Real.sqrt 2 by ring_nf, arccosDeg_inv_sqrt2]
      have h3 : arccosDeg ((2 + 1 - 1) / (2 * Real.sqrt (2 * 1))) = 45 := by
        rw [show (2 + 1 - 1) / (2 * Real.sqrt (2 * 1)) = 1 / Real.sqrt 2 by ring_nf, arccosDeg_inv_sqrt2]
      rw [hB, h1, h2, h3]; constructor
      · rcases hk with rfl | rfl <;> linarith
      · unfold W5_bound; norm_num
    ·
      have hB : B_heron 2 1 2 = Real.sqrt 7 / Real.sqrt 3 := by unfold B_heron; norm_num
      have h1a : (1 + 2 - 2) / (2 * Real.sqrt (1 * 2)) = 1 / (2 * Real.sqrt 2) := by norm_num
      have h2a : (2 + 2 - 1) / (2 * Real.sqrt (2 * 2)) = 3 / 4 := by
        rw [show (2 : ℝ) * 2 = 4 by norm_num, show Real.sqrt 4 = 2 by norm_num]; norm_num
      have h3a : (2 + 1 - 2) / (2 * Real.sqrt (2 * 1)) = 1 / (2 * Real.sqrt 2) := by norm_num
      rw [hB, h1a, h2a, h3a]; constructor
      · rcases hk with rfl | rfl <;> linarith
      · unfold W5_bound
        have a1 := arccosDeg_three_fourths_gt_30; have a2 := arccosDeg_three_fourths_lt_60
        have b1 := arccosDeg_1_div_2sqrt2_gt_60; have b2 := arccosDeg_1_div_2sqrt2_lt_75
        apply max_le le_rfl
        apply max_le (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith)))
          (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (max_le (by linarith) (by linarith))))
    ·
      have hB : B_heron 2 2 1 = Real.sqrt 7 / Real.sqrt 3 := by unfold B_heron; norm_num
      have h1a : (2 + 1 - 2) / (2 * Real.sqrt (2 * 1)) = 1 / (2 * Real.sqrt 2) := by norm_num
      have h2a : (1 + 2 - 2) / (2 * Real.sqrt (1 * 2)) = 1 / (2 * Real.sqrt 2) := by norm_num
      have h3a : (2 + 2 - 1) / (2 * Real.sqrt (2 * 2)) = 3 / 4 := by
        rw [show (2 : ℝ) * 2 = 4 by norm_num, show Real.sqrt 4 = 2 by norm_num]; norm_num
      rw [hB, h1a, h2a, h3a]; constructor
      · rcases hk with rfl | rfl <;> linarith
      · unfold W5_bound
        have a1 := arccosDeg_three_fourths_gt_30; have a2 := arccosDeg_three_fourths_lt_60
        have b1 := arccosDeg_1_div_2sqrt2_gt_60; have b2 := arccosDeg_1_div_2sqrt2_lt_75
        apply max_le le_rfl
        apply max_le (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith)))
          (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (max_le (by linarith) (by linarith))))
    ·
      have hB : B_heron 2 2 2 = 2 := by
        unfold B_heron
        rw [show 4 * (2 : ℝ) * 2 - (2 + 2 - 2) ^ 2 = 4 * 3 by norm_num,
            Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        have h3 : Real.sqrt 3 ≠ 0 := by positivity
        field_simp
      have ha : arccosDeg ((2 + 2 - 2) / (2 * Real.sqrt (2 * 2))) = 60 := by
        rw [show (2 : ℝ) * 2 = 4 by norm_num, show Real.sqrt 4 = 2 by norm_num]
        norm_num [arccosDeg_half]
      rw [hB, ha]; constructor
      · rcases hk with rfl | rfl <;> norm_num
      · unfold W5_bound; norm_num
  have arccos_sum_180 : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ v ∈ Set.Icc (1 : ℝ) 2, ∀ w ∈ Set.Icc (1 : ℝ) 2,
      arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w))) +
      arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u))) +
      arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v))) = 180 := by
    intro u hu v hv w hw
    have ⟨h1, h2, h3⟩ := hnonobt_box u hu v hv w hw
    exact arccosDeg_sum_180 (by linarith [hu.1]) (by linarith [hv.1]) (by linarith [hw.1])
      (hpos_box u hu v hv w hw) h1 (by linarith) h2
  have for_k : ∀ k : ℝ, (k = 0 ∨ k = 22.5) →
      k * (x + y + z - 4) ≤ 100 * (B_heron x y z - 1) - (H x + H y + H z) -
        W5_bound (arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))))
                 (arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))))
                 (arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))))
                 (H x) (H y) (H z) := by
    intro k hk
    have hsum_xyz := arccos_sum_180 x hx y hy z hz
    apply W5_le_comb_bound
    ·
      simpa using cube_check 0 0 0 0 0 0 k le_rfl le_rfl le_rfl (by norm_num)
        (fun u hu v hv w hw => by simpa using (corner_B_H hu hv hw hk).1)
    ·
      have h := cube_check 0 (2/3) (1/3) 2 0 0 k le_rfl (by norm_num) (by norm_num) (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hs := arccos_sum_180 u (by rcases hu with rfl | rfl <;> norm_num)
            v (by rcases hv with rfl | rfl <;> norm_num) w (by rcases hw with rfl | rfl <;> norm_num)
          have hle : (2 / 3) * (arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w))) -
              arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u)))) - 2 * (15 * (u - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check 0 (1/3) (2/3) 2 0 0 k le_rfl (by norm_num) (by norm_num) (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hs := arccos_sum_180 u (by rcases hu with rfl | rfl <;> norm_num)
            v (by rcases hv with rfl | rfl <;> norm_num) w (by rcases hw with rfl | rfl <;> norm_num)
          have hle : (2 / 3) * (arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w))) -
              arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v)))) - 2 * (15 * (u - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check (2/3) 0 (1/3) 0 2 0 k (by norm_num) le_rfl (by norm_num) (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hs := arccos_sum_180 u (by rcases hu with rfl | rfl <;> norm_num)
            v (by rcases hv with rfl | rfl <;> norm_num) w (by rcases hw with rfl | rfl <;> norm_num)
          have hle : (2 / 3) * (arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u))) -
              arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w)))) - 2 * (15 * (v - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check (1/3) 0 (2/3) 0 2 0 k (by norm_num) le_rfl (by norm_num) (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hs := arccos_sum_180 u (by rcases hu with rfl | rfl <;> norm_num)
            v (by rcases hv with rfl | rfl <;> norm_num) w (by rcases hw with rfl | rfl <;> norm_num)
          have hle : (2 / 3) * (arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u))) -
              arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v)))) - 2 * (15 * (v - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check (2/3) (1/3) 0 0 0 2 k (by norm_num) (by norm_num) le_rfl (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hs := arccos_sum_180 u (by rcases hu with rfl | rfl <;> norm_num)
            v (by rcases hv with rfl | rfl <;> norm_num) w (by rcases hw with rfl | rfl <;> norm_num)
          have hle : (2 / 3) * (arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v))) -
              arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w)))) - 2 * (15 * (w - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check (1/3) (2/3) 0 0 0 2 k (by norm_num) (by norm_num) le_rfl (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hs := arccos_sum_180 u (by rcases hu with rfl | rfl <;> norm_num)
            v (by rcases hv with rfl | rfl <;> norm_num) w (by rcases hw with rfl | rfl <;> norm_num)
          have hle : (2 / 3) * (arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v))) -
              arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u)))) - 2 * (15 * (w - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check 1 0 0 0 2 2 k (by norm_num) le_rfl le_rfl (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hle : 2 * (60 - arccosDeg ((v + w - u) / (2 * Real.sqrt (v * w)))) -
              2 * (15 * (v - 1) + 15 * (w - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check 0 1 0 2 0 2 k le_rfl (by norm_num) le_rfl (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hle : 2 * (60 - arccosDeg ((w + u - v) / (2 * Real.sqrt (w * u)))) -
              2 * (15 * (u - 1) + 15 * (w - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))).trans hW
          linarith)
      linarith
    ·
      have h := cube_check 0 0 1 2 2 0 k le_rfl le_rfl (by norm_num) (by norm_num)
        (fun u hu v hv w hw => by
          have ⟨hB, hW⟩ := corner_B_H hu hv hw hk
          have hle : 2 * (60 - arccosDeg ((u + v - w) / (2 * Real.sqrt (u * v)))) -
              2 * (15 * (u - 1) + 15 * (v - 1)) ≤ 0 :=
            (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))).trans hW
          linarith)
      linarith
  exact max_le (by simpa using for_k 0 (Or.inl rfl)) (for_k 22.5 (Or.inr rfl))
private lemma facebound_right_endpoint {x y : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2)
    (hy : y ∈ Set.Icc (1 : ℝ) 2) (hxy : x ≤ y) :
    22.5 * (x + y - 2) ≤ 100 * (B_heron x y (x + y) - 1) - (H x + H y + 15) -
      W5_bound (arccosDeg ((y + (x + y) - x) / (2 * Real.sqrt (y * (x + y)))))
        (arccosDeg (((x + y) + x - y) / (2 * Real.sqrt ((x + y) * x))))
        (arccosDeg ((x + y - (x + y)) / (2 * Real.sqrt (x * y)))) (H x) (H y) 15 ∧
    arccosDeg ((y + (x + y) - x) / (2 * Real.sqrt (y * (x + y)))) +
      arccosDeg (((x + y) + x - y) / (2 * Real.sqrt ((x + y) * x))) +
      arccosDeg ((x + y - (x + y)) / (2 * Real.sqrt (x * y))) = 180 := by
  set αR := arccosDeg (Real.sqrt (y / (x + y)))
  set βR := arccosDeg (Real.sqrt (x / (x + y)))
  have hαR_eq : arccosDeg ((y + (x + y) - x) / (2 * Real.sqrt (y * (x + y)))) = αR := by
    unfold αR; congr 1
    have hy0 : 0 < y := by linarith [hy.1]
    have hxy0 : 0 < x + y := by linarith [hx.1, hy.1]
    rw [Real.sqrt_div (le_of_lt hy0), Real.sqrt_mul (le_of_lt hy0)]
    have : Real.sqrt y ≠ 0 := by positivity
    have : Real.sqrt (x + y) ≠ 0 := by positivity
    field_simp; rw [Real.sq_sqrt (le_of_lt hy0)]; ring
  have hβR_eq : arccosDeg (((x + y) + x - y) / (2 * Real.sqrt ((x + y) * x))) = βR := by
    unfold βR; congr 1
    have hx0 : 0 < x := by linarith [hx.1]
    have hxy0 : 0 < x + y := by linarith [hx.1, hy.1]
    rw [Real.sqrt_div (le_of_lt hx0), Real.sqrt_mul (le_of_lt hxy0)]
    have : Real.sqrt x ≠ 0 := by positivity
    have : Real.sqrt (x + y) ≠ 0 := by positivity
    field_simp; rw [Real.sq_sqrt (le_of_lt hx0)]; ring
  have hγR_eq : arccosDeg ((x + y - (x + y)) / (2 * Real.sqrt (x * y))) = 90 := by
    norm_num [arccosDeg_zero]
  have hBR_eq : B_heron x y (x + y) = b * Real.sqrt (x * y) := by
    unfold B_heron b
    have h1 : 4 * y * (x + y) - (y + (x + y) - x) ^ 2 = 4 * (x * y) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; ring
  have hαR_pos : 0 < αR := by
    unfold αR arccosDeg radToDeg
    have hlt : Real.sqrt (y / (x + y)) < 1 := by
      rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by linarith [hx.1, hy.1])]; linarith [hx.1]
    have : 0 < Real.arccos (Real.sqrt (y / (x + y))) := Real.arccos_pos.mpr hlt
    positivity
  have hsumR : αR + βR = 90 := by
    have h1 : Real.cos (degToRad αR) = Real.sqrt (y / (x + y)) := by
      unfold αR arccosDeg; rw [degToRad_radToDeg, Real.cos_arccos]
      · linarith [Real.sqrt_nonneg (y / (x + y))]
      · rw [Real.sqrt_le_one, div_le_one (by linarith [hx.1, hy.1])]; linarith [hx.1]
    have h2 : Real.cos (degToRad βR) = Real.sqrt (x / (x + y)) := by
      unfold βR arccosDeg; rw [degToRad_radToDeg, Real.cos_arccos]
      · linarith [Real.sqrt_nonneg (x / (x + y))]
      · rw [Real.sqrt_le_one, div_le_one (by linarith [hx.1, hy.1])]; linarith [hy.1]
    have h3 : Real.sin (degToRad αR) = Real.sqrt (x / (x + y)) := by
      unfold αR arccosDeg; rw [degToRad_radToDeg, Real.sin_arccos,
        Real.sq_sqrt (div_nonneg (by linarith [hy.1]) (by linarith [hx.1, hy.1]))]
      congr 1; field_simp [show x + y ≠ 0 by linarith [hx.1, hy.1]]; ring
    have hcos_eq : Real.cos (Real.pi / 2 - degToRad αR) = Real.cos (degToRad βR) := by
      rw [Real.cos_pi_div_two_sub, h3, h2]
    have hα_hi : degToRad αR ≤ Real.pi / 2 := by
      unfold αR arccosDeg; rw [degToRad_radToDeg]; exact Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
    have hβ_hi : degToRad βR ≤ Real.pi / 2 := by
      unfold βR arccosDeg; rw [degToRad_radToDeg]; exact Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
    have hα_lo : 0 ≤ degToRad αR := by unfold degToRad; positivity
    have hβ_lo : 0 ≤ degToRad βR := by
      unfold βR arccosDeg; rw [degToRad_radToDeg]; exact Real.arccos_nonneg _
    have heq := Real.injOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨hβ_lo, by linarith [Real.pi_pos]⟩ hcos_eq
    unfold degToRad at heq
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at heq; linarith
  have hαβR : αR ≤ βR := by
    unfold αR βR arccosDeg radToDeg
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact Real.arccos_le_arccos (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hxy (by linarith [hx.1, hy.1])))
  have hsineR : Real.sqrt x * sinDeg βR = Real.sqrt y * sinDeg αR := by
    have hsα : sinDeg αR = Real.sqrt (x / (x + y)) := by
      unfold sinDeg αR arccosDeg; rw [degToRad_radToDeg, Real.sin_arccos,
        Real.sq_sqrt (div_nonneg (by linarith [hy.1]) (by linarith [hx.1, hy.1]))]
      congr 1; field_simp [show x + y ≠ 0 by linarith [hx.1, hy.1]]; ring
    have hsβ : sinDeg βR = Real.sqrt (y / (x + y)) := by
      unfold sinDeg βR arccosDeg; rw [degToRad_radToDeg, Real.sin_arccos,
        Real.sq_sqrt (div_nonneg (by linarith [hx.1]) (by linarith [hx.1, hy.1]))]
      congr 1; field_simp [show x + y ≠ 0 by linarith [hx.1, hy.1]]; ring
    rw [hsα, hsβ, Real.sqrt_div (by linarith [hy.1]), Real.sqrt_div (by linarith [hx.1])]
    ring
  have hW6 := facebound_right_W6 hx hy hxy hαR_pos hαβR hsumR hsineR
  have hHR : H (x + y) = 15 := by unfold H; rw [min_eq_right (by linarith [hx.1, hy.1])]; ring
  rw [hHR] at hW6
  rw [hαR_eq, hβR_eq, hγR_eq, hBR_eq]
  exact ⟨by linarith only [hW6], by linarith only [hsumR]⟩
private lemma facebound_interp_W5_z {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz2 : 2 ≤ z) (hz_le : z ≤ x + y)
    (hpos_z : ∀ w ∈ Set.Icc (2 : ℝ) (x + y), 0 < 4 * x * y - (x + y - w) ^ 2)
    (hnonobt_z : ∀ w ∈ Set.Icc (2 : ℝ) (x + y), 0 ≤ x + y - w ∧ 0 ≤ w + x - y ∧ 0 ≤ w + y - x)
    (hsum2 : arccosDeg ((y + 2 - x) / (2 * Real.sqrt (y * 2))) +
      arccosDeg ((2 + x - y) / (2 * Real.sqrt (2 * x))) +
      arccosDeg ((x + y - 2) / (2 * Real.sqrt (x * y))) = 180)
    (hsumR : arccosDeg ((y + (x + y) - x) / (2 * Real.sqrt (y * (x + y)))) +
      arccosDeg (((x + y) + x - y) / (2 * Real.sqrt ((x + y) * x))) +
      arccosDeg ((x + y - (x + y)) / (2 * Real.sqrt (x * y))) = 180)
    (hsumz : arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))) +
      arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))) +
      arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y))) = 180)
    (h2 : 22.5 * (x + y - 2) ≤ 100 * (B_heron x y 2 - 1) - (H x + H y + 15) -
      W5_bound (arccosDeg ((y + 2 - x) / (2 * Real.sqrt (y * 2))))
        (arccosDeg ((2 + x - y) / (2 * Real.sqrt (2 * x))))
        (arccosDeg ((x + y - 2) / (2 * Real.sqrt (x * y)))) (H x) (H y) 15)
    (hR : 22.5 * (x + y - 2) ≤ 100 * (B_heron x y (x + y) - 1) - (H x + H y + 15) -
      W5_bound (arccosDeg ((y + (x + y) - x) / (2 * Real.sqrt (y * (x + y)))))
        (arccosDeg (((x + y) + x - y) / (2 * Real.sqrt ((x + y) * x))))
        (arccosDeg ((x + y - (x + y)) / (2 * Real.sqrt (x * y)))) (H x) (H y) 15) :
    22.5 * (x + y - 2) ≤ 100 * (B_heron x y z - 1) - (H x + H y + 15) -
      W5_bound (arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z))))
        (arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x))))
        (arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y)))) (H x) (H y) 15 := by
  set α2 := arccosDeg ((y + 2 - x) / (2 * Real.sqrt (y * 2)))
  set β2 := arccosDeg ((2 + x - y) / (2 * Real.sqrt (2 * x)))
  set γ2 := arccosDeg ((x + y - 2) / (2 * Real.sqrt (x * y)))
  set αR := arccosDeg ((y + (x + y) - x) / (2 * Real.sqrt (y * (x + y))))
  set βR := arccosDeg (((x + y) + x - y) / (2 * Real.sqrt ((x + y) * x)))
  set γR := arccosDeg ((x + y - (x + y)) / (2 * Real.sqrt (x * y)))
  set αz := arccosDeg ((y + z - x) / (2 * Real.sqrt (y * z)))
  set βz := arccosDeg ((z + x - y) / (2 * Real.sqrt (z * x)))
  set γz := arccosDeg ((x + y - z) / (2 * Real.sqrt (x * y)))
  have interp : ∀ (c₁ c₂ c₃ d₁ d₂ d₃ : ℝ),
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ ≤ 1 →
      (22.5 * (x + y - 2) ≤ 100 * (B_heron x y 2 - 1) - (H x + H y + 15) -
        (c₁ * (2 * (60 - α2)) + c₂ * (2 * (60 - β2)) + c₃ * (2 * (60 - γ2)) - (d₁ * H x + d₂ * H y + d₃ * 15))) →
      (22.5 * (x + y - 2) ≤ 100 * (B_heron x y (x + y) - 1) - (H x + H y + 15) -
        (c₁ * (2 * (60 - αR)) + c₂ * (2 * (60 - βR)) + c₃ * (2 * (60 - γR)) - (d₁ * H x + d₂ * H y + d₃ * 15))) →
      22.5 * (x + y - 2) ≤ 100 * (B_heron x y z - 1) - (H x + H y + 15) -
        (c₁ * (2 * (60 - αz)) + c₂ * (2 * (60 - βz)) + c₃ * (2 * (60 - γz)) - (d₁ * H x + d₂ * H y + d₃ * 15)) := by
    intro c₁ c₂ c₃ d₁ d₂ d₃ hc₁ hc₂ hc₃ hcsum hend2 hendR
    have hconc := hundredB_sub_comb_concaveOn_x (y := x) (z := y) (a := 2) (c := x + y)
      (c₁ := c₃) (c₂ := c₁) (c₃ := c₂) hx hy (by norm_num) hc₃ hc₁ hc₂ (by linarith) hpos_z hnonobt_z
    have hconc' : ConcaveOn ℝ (Set.Icc 2 (x + y)) (fun w =>
        100 * (B_heron x y w - 1) - (H x + H y + 15) -
          (c₁ * (2 * (60 - arccosDeg ((y + w - x) / (2 * Real.sqrt (y * w))))) +
           c₂ * (2 * (60 - arccosDeg ((w + x - y) / (2 * Real.sqrt (w * x))))) +
           c₃ * (2 * (60 - arccosDeg ((x + y - w) / (2 * Real.sqrt (x * y))))) -
           (d₁ * H x + d₂ * H y + d₃ * 15))) := by
      refine (hconc.add (concaveOn_const (-100 - (H x + H y + 15) + (d₁ * H x + d₂ * H y + d₃ * 15))
        (convex_Icc 2 (x + y)))).congr ?_
      intro w _; simp only [Pi.add_apply]
      have hB : B_heron w x y = B_heron x y w := by unfold B_heron; congr 1; congr 1; ring
      rw [hB]; ring
    exact concaveOn_Icc_min hconc' hend2 hendR ⟨hz2, hz_le⟩
  have hHz : H z = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  rw [← hHz]
  apply W5_le_comb_bound
  all_goals rw [hHz]
  · have h0_2 : 0 ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 := le_max_left _ _
    have h0_R : 0 ≤ W5_bound αR βR γR (H x) (H y) 15 := le_max_left _ _
    have h := interp 0 0 0 0 0 0 le_rfl le_rfl le_rfl (by norm_num) (by linarith only [h2, h0_2]) (by linarith only [hR, h0_R])
    linarith only [h]
  · have hm2 : (2/3) * (α2 - β2) - 2 * H x ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
    have hmR : (2/3) * (αR - βR) - 2 * H x ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
    have h := interp 0 (2/3) (1/3) 2 0 0 le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h2, hm2, hsum2]) (by linarith only [hR, hmR, hsumR])
    linarith only [h, hsumz]
  · have hm2 : (2/3) * (α2 - γ2) - 2 * H x ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
    have hmR : (2/3) * (αR - γR) - 2 * H x ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
    have h := interp 0 (1/3) (2/3) 2 0 0 le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h2, hm2, hsum2]) (by linarith only [hR, hmR, hsumR])
    linarith only [h, hsumz]
  · have hm2 : (2/3) * (β2 - α2) - 2 * H y ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
    have hmR : (2/3) * (βR - αR) - 2 * H y ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
    have h := interp (2/3) 0 (1/3) 0 2 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by linarith only [h2, hm2, hsum2]) (by linarith only [hR, hmR, hsumR])
    linarith only [h, hsumz]
  · have hm2 : (2/3) * (β2 - γ2) - 2 * H y ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
    have hmR : (2/3) * (βR - γR) - 2 * H y ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
    have h := interp (1/3) 0 (2/3) 0 2 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by linarith only [h2, hm2, hsum2]) (by linarith only [hR, hmR, hsumR])
    linarith only [h, hsumz]
  · have hm2 : (2/3) * (γ2 - α2) - 2 * 15 ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
    have hmR : (2/3) * (γR - αR) - 2 * 15 ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
    have h := interp (2/3) (1/3) 0 0 0 2 (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by linarith only [h2, hm2, hsum2]) (by linarith only [hR, hmR, hsumR])
    linarith only [h, hsumz]
  · have hm2 : (2/3) * (γ2 - β2) - 2 * 15 ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
    have hmR : (2/3) * (γR - βR) - 2 * 15 ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
    have h := interp (1/3) (2/3) 0 0 0 2 (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by linarith only [h2, hm2, hsum2]) (by linarith only [hR, hmR, hsumR])
    linarith only [h, hsumz]
  · have hm2 : 2 * (60 - α2) - 2 * (H y + 15) ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have hmR : 2 * (60 - αR) - 2 * (H y + 15) ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have h := interp 1 0 0 0 2 2 (by norm_num) le_rfl le_rfl (by norm_num)
      (by linarith only [h2, hm2]) (by linarith only [hR, hmR])
    linarith only [h]
  · have hm2 : 2 * (60 - β2) - 2 * (H x + 15) ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    have hmR : 2 * (60 - βR) - 2 * (H x + 15) ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    have h := interp 0 1 0 2 0 2 le_rfl (by norm_num) le_rfl (by norm_num)
      (by linarith only [h2, hm2]) (by linarith only [hR, hmR])
    linarith only [h]
  · have hm2 : 2 * (60 - γ2) - 2 * (H x + H y) ≤ W5_bound α2 β2 γ2 (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
    have hmR : 2 * (60 - γR) - 2 * (H x + H y) ≤ W5_bound αR βR γR (H x) (H y) 15 :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
    have h := interp 0 0 1 2 2 0 le_rfl le_rfl (by norm_num) (by norm_num)
      (by linarith only [h2, hm2]) (by linarith only [hR, hmR])
    linarith only [h]
theorem facebound_nonobtuse_yle2 {T : ValidTri} (hxy : T.x ≤ T.y) (hyz : T.y ≤ T.z)
    (hy2 : T.y ≤ 2) (hγ : T.γ ≤ 90)
    {a₁ a₂ a₃ : ℝ}
    (hq₁ : a₂ + a₃ - 2 * a₁ ≤ 2) (hq₂ : a₃ + a₁ - 2 * a₂ ≤ 2) (hq₃ : a₁ + a₂ - 2 * a₃ ≤ 2) :
    (a₁ * (60 - T.α) + a₂ * (60 - T.β) + a₃ * (60 - T.γ))
      + (1 - max (a₂ + a₃ - 2 * a₁) 0) * H T.x
      + (1 - max (a₃ + a₁ - 2 * a₂) 0) * H T.y
      + (1 - max (a₁ + a₂ - 2 * a₃) 0) * H T.z
      + p T.x T.α + p T.y T.β + p T.z T.γ ≤
    100 * (B_heron T.x T.y T.z - 1) := by
  have hW5_gen := L_sub_Hsum_le_W5 (H₁ := H T.x) (H₂ := H T.y) (H₃ := H T.z) T.hsum hq₁ hq₂ hq₃
  have hα_eq : T.α = arccosDeg ((T.y + T.z - T.x) / (2 * Real.sqrt (T.y * T.z))) := by
    have hcos : cosDeg T.α = (T.y + T.z - T.x) / (2 * Real.sqrt (T.y * T.z)) := by
      have hyz0 : 0 < T.y * T.z := by nlinarith only [T.hy, T.hz]
      have hden : 0 < 2 * Real.sqrt (T.y * T.z) := by positivity
      rw [eq_div_iff (ne_of_gt hden)]; linarith [T.hcos_α]
    rw [← hcos, arccosDeg_cosDeg (le_of_lt T.hα_pos) (by linarith [T.α_lt_120])]
  have hβ_eq : T.β = arccosDeg ((T.z + T.x - T.y) / (2 * Real.sqrt (T.z * T.x))) := by
    have hcos : cosDeg T.β = (T.z + T.x - T.y) / (2 * Real.sqrt (T.z * T.x)) := by
      have hzx0 : 0 < T.z * T.x := by nlinarith only [T.hz, T.hx]
      have hden : 0 < 2 * Real.sqrt (T.z * T.x) := by positivity
      rw [eq_div_iff (ne_of_gt hden)]; linarith [T.hcos_β]
    rw [← hcos, arccosDeg_cosDeg (le_of_lt T.hβ_pos) (by linarith [T.β_lt_120])]
  have hγ_eq : T.γ = arccosDeg ((T.x + T.y - T.z) / (2 * Real.sqrt (T.x * T.y))) := by
    have hcos : cosDeg T.γ = (T.x + T.y - T.z) / (2 * Real.sqrt (T.x * T.y)) := by
      have hxy0 : 0 < T.x * T.y := by nlinarith only [T.hx, T.hy]
      have hden : 0 < 2 * Real.sqrt (T.x * T.y) := by positivity
      rw [eq_div_iff (ne_of_gt hden)]; linarith [T.hcos_γ]
    rw [← hcos, arccosDeg_cosDeg (le_of_lt T.hγ_pos) (by linarith [T.γ_lt_120])]
  have hαβ : T.α ≤ T.β := T.angle_le_of_side_le hxy
  have hβγ : T.β ≤ T.γ := by
    let T' : ValidTri := {
      x := T.y, y := T.z, z := T.x, α := T.β, β := T.γ, γ := T.α,
      hx := T.hy, hy := T.hz, hz := T.hx,
      hα_pos := T.hβ_pos, hβ_pos := T.hγ_pos, hγ_pos := T.hα_pos,
      hsum := by linarith [T.hsum],
      hcos_α := T.hcos_β, hcos_β := T.hcos_γ, hcos_γ := T.hcos_α,
      hcirc_α := T.hcirc_β, hcirc_β := T.hcirc_γ, hcirc_γ := T.hcirc_α }
    exact T'.angle_le_of_side_le hyz
  have hpx : p T.x T.α = 0 := p_eq_zero_of_le_two (hxy.trans hy2) (by linarith)
  have hpy : p T.y T.β = 0 := p_eq_zero_of_le_two hy2 (by linarith)
  by_cases hz2 : T.z ≤ 2
  · have hpz : p T.z T.γ = 0 := p_eq_zero_of_le_two hz2 hγ
    have hcube := facebound_cube_12 ⟨T.hx, hxy.trans hy2⟩ ⟨T.hy, hy2⟩ ⟨T.hz, hz2⟩
    have h0 := (le_max_left _ _).trans hcube
    rw [hpx, hpy, hpz, ← hα_eq, ← hβ_eq, ← hγ_eq] at *
    linarith
  · push Not at hz2
    have hcos_nn : 0 ≤ cosDeg T.γ := by
      rw [← cosDeg_90]
      exact cosDeg_strictAntiOn.antitoneOn ⟨le_of_lt T.hγ_pos, by linarith⟩ ⟨by norm_num, by norm_num⟩ hγ
    have hz_le : T.z ≤ T.x + T.y := by
      have := Real.sqrt_nonneg (T.x * T.y); nlinarith only [hcos_nn, this, T.hcos_γ]
    have hpz_le : p T.z T.γ ≤ 22.5 * (T.x + T.y - 2) := by
      have h1 : p T.z T.γ ≤ 45 * (T.z - 2) := by
        have habs := abs_p_le (x := T.z) (θ := T.γ) (by linarith) (fun h => absurd h (not_lt.mpr hγ))
        have hmin : min 1 (max (T.z - 2) 0) ≤ T.z - 2 := (min_le_right _ _).trans (by rw [max_eq_left (by linarith)])
        linarith [le_abs_self (p T.z T.γ)]
      have h2 : p T.z T.γ ≤ 45 * (T.x + T.y - T.z) := by
        unfold p; rw [if_neg (not_lt.mpr hγ)]
        have hcos_le : cosDeg T.γ ≤ (T.x + T.y - T.z) / 2 := by
          have hsq1 : 1 ≤ Real.sqrt (T.x * T.y) := by
            rw [Real.le_sqrt (by norm_num) (by nlinarith only [T.hx,
                  T.hy])]; nlinarith only [T.hx, T.hy]
          nlinarith only [hz_le, hsq1, T.hcos_γ]
        have hsin_le : sinDeg (90 - T.γ) ≤ (T.x + T.y - T.z) / 2 := by
          rw [sinDeg_90_sub]; exact hcos_le
        have hle1 : T.x + T.y - T.z ≤ 2 := by linarith
        by_cases hv1 : T.x + T.y - T.z ≤ 1
        · have hle_arc : 90 - T.γ ≤ arcsinDeg ((T.x + T.y - T.z) / 2) := by
            rw [← arcsinDeg_sinDeg (t := 90 - T.γ) (by linarith [T.γ_gt_30]) (by linarith [T.hγ_pos])]
            unfold arcsinDeg radToDeg
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin hsin_le) (by norm_num))
              (le_of_lt Real.pi_pos)
          have harc30 : arcsinDeg ((T.x + T.y - T.z) / 2) ≤ 30 := by
            rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num))
              (le_of_lt Real.pi_pos)
          calc gPos (min (90 - T.γ) (arcsinDeg (min 1 (max (T.z - 2) 0) / 2)))
              ≤ gPos (90 - T.γ) := gPos_monoOn
                ⟨le_min (by linarith) (by
                  have harg : 0 ≤ min 1 (max (T.z - 2) 0) / 2 :=
                    div_nonneg (le_min zero_le_one (le_max_right _ _)) (by norm_num)
                  unfold arcsinDeg radToDeg
                  exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr harg) (by norm_num)) (le_of_lt Real.pi_pos)),
                 (min_le_left _ _).trans (by linarith [T.γ_gt_30])⟩
                ⟨by linarith, by linarith [T.γ_gt_30]⟩ (min_le_left _ _)
            _ ≤ gPos (arcsinDeg ((T.x + T.y - T.z) / 2)) :=
                gPos_monoOn ⟨by linarith, by linarith [T.γ_gt_30]⟩
                  ⟨by linarith [hle_arc], by linarith⟩ hle_arc
            _ ≤ 45 * (T.x + T.y - T.z) := gPos_arcsin_le_45_mul (by linarith) hv1
        · push Not at hv1
          have harc30 : arcsinDeg (min 1 (max (T.z - 2) 0) / 2) ≤ 30 := by
            rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [min_le_left (1 : ℝ) (max (T.z - 2) 0)])) (by norm_num)) (le_of_lt Real.pi_pos)
          have harc0 : 0 ≤ arcsinDeg (min 1 (max (T.z - 2) 0) / 2) := by
            have harg : 0 ≤ min 1 (max (T.z - 2) 0) / 2 :=
              div_nonneg (le_min zero_le_one (le_max_right _ _)) (by norm_num)
            unfold arcsinDeg radToDeg
            exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr harg) (by norm_num)) (le_of_lt Real.pi_pos)
          have hle45 : gPos (min (90 - T.γ) (arcsinDeg (min 1 (max (T.z - 2) 0) / 2))) ≤ 45 := by
            rw [← gPos_thirty]
            exact gPos_monoOn ⟨le_min (by linarith) harc0, (min_le_right _ _).trans (by linarith)⟩
              ⟨by norm_num, by norm_num⟩ ((min_le_right _ _).trans harc30)
          linarith
      linarith
    have hpos_z : ∀ w ∈ Set.Icc (2 : ℝ) (T.x + T.y), 0 < 4 * T.x * T.y - (T.x + T.y - w) ^ 2 := by
      intro w hw
      have h1 : (T.x + T.y - w) ^ 2 ≤ (T.x + T.y - 2) ^ 2 := by nlinarith only [hw.1, hw.2]
      nlinarith only [h1, T.hx, hy2, hxy]
    have hnonobt_z : ∀ w ∈ Set.Icc (2 : ℝ) (T.x + T.y),
        0 ≤ T.x + T.y - w ∧ 0 ≤ w + T.x - T.y ∧ 0 ≤ w + T.y - T.x := by
      intro w hw
      exact ⟨by linarith [hw.2], by linarith [hw.1, T.hx, hy2], by linarith [hw.1, T.hy, hxy, hy2]⟩
    have hH2 : H 2 = 15 := by unfold H; norm_num
    have hHz : H T.z = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
    have hcube2 := (le_max_right _ _).trans (facebound_cube_12 ⟨T.hx, hxy.trans hy2⟩ ⟨T.hy, hy2⟩ ⟨by norm_num, le_rfl⟩)
    rw [hH2] at hcube2
    have hcube2' : 22.5 * (T.x + T.y - 2) ≤ 100 * (B_heron T.x T.y 2 - 1) - (H T.x + H T.y + 15) -
        W5_bound (arccosDeg ((T.y + 2 - T.x) / (2 * Real.sqrt (T.y * 2))))
          (arccosDeg ((2 + T.x - T.y) / (2 * Real.sqrt (2 * T.x))))
          (arccosDeg ((T.x + T.y - 2) / (2 * Real.sqrt (T.x * T.y)))) (H T.x) (H T.y) 15 := by
      have : T.x + T.y + 2 - 4 = T.x + T.y - 2 := by ring
      rw [this] at hcube2; exact hcube2
    have ⟨hR, hsumR⟩ := facebound_right_endpoint ⟨T.hx, hxy.trans hy2⟩ ⟨T.hy, hy2⟩ hxy
    have hsum2 : arccosDeg ((T.y + 2 - T.x) / (2 * Real.sqrt (T.y * 2))) +
        arccosDeg ((2 + T.x - T.y) / (2 * Real.sqrt (2 * T.x))) +
        arccosDeg ((T.x + T.y - 2) / (2 * Real.sqrt (T.x * T.y))) = 180 := by
      have hp := hpos_z 2 ⟨le_rfl, by linarith [T.hx, T.hy]⟩
      have hno := hnonobt_z 2 ⟨le_rfl, by linarith [T.hx, T.hy]⟩
      have hp' : 0 < 4 * T.y * 2 - (T.y + 2 - T.x) ^ 2 := by
        have : 4 * T.y * 2 - (T.y + 2 - T.x) ^ 2 = 4 * T.x * T.y - (T.x + T.y - 2) ^ 2 := by ring
        linarith only [hp, this]
      exact arccosDeg_sum_180 (by linarith only [T.hx]) (by linarith only [T.hy]) (by norm_num)
        hp' (by linarith only [hno.2.2]) (by linarith only [hno.2.1]) hno.1
    have hsumz : arccosDeg ((T.y + T.z - T.x) / (2 * Real.sqrt (T.y * T.z))) +
        arccosDeg ((T.z + T.x - T.y) / (2 * Real.sqrt (T.z * T.x))) +
        arccosDeg ((T.x + T.y - T.z) / (2 * Real.sqrt (T.x * T.y))) = 180 := by
      rw [← hα_eq, ← hβ_eq, ← hγ_eq]; exact T.hsum
    have hmain := facebound_interp_W5_z T.hx T.hy (le_of_lt hz2) hz_le hpos_z hnonobt_z hsum2 hsumR hsumz hcube2' hR
    rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hHz] at hmain
    rw [hpx, hpy]
    linarith only [hW5_gen, hmain, hpz_le]
end ErdosOler.M1
end
section
namespace ErdosOler.M1
open Real Set
private lemma B_heron_le_of_x_le {x x' y z : ℝ} (hxx' : x ≤ x') (hnonobt : x' ≤ y + z) :
    B_heron x y z ≤ B_heron x' y z := by
  unfold B_heron
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  nlinarith only [hxx', hnonobt]
private lemma B_heron_symm_yz (x y z : ℝ) : B_heron x y z = B_heron x z y := by
  unfold B_heron; congr 1; congr 1; ring
private lemma B_heron_symm_xz (x y z : ℝ) : B_heron x y z = B_heron z y x := by
  unfold B_heron; congr 1; congr 1; ring
private lemma B_heron_symm_xy (x y z : ℝ) : B_heron x y z = B_heron y x z := by
  unfold B_heron; congr 1; congr 1; ring
private lemma ValidTri.angle_le_of_side_le_yz {T : ValidTri} (hyz : T.y ≤ T.z) : T.β ≤ T.γ := by
  let T' : ValidTri := {
    x := T.y, y := T.z, z := T.x, α := T.β, β := T.γ, γ := T.α,
    hx := T.hy, hy := T.hz, hz := T.hx,
    hα_pos := T.hβ_pos, hβ_pos := T.hγ_pos, hγ_pos := T.hα_pos,
    hsum := by linarith [T.hsum],
    hcos_α := T.hcos_β, hcos_β := T.hcos_γ, hcos_γ := T.hcos_α,
    hcirc_α := T.hcirc_β, hcirc_β := T.hcirc_γ, hcirc_γ := T.hcirc_α }
  exact T'.angle_le_of_side_le hyz
private lemma W5_le_W7 {T : ValidTri} (hxy : T.x ≤ T.y) (hyz : T.y ≤ T.z)
    (hy2 : 2 ≤ T.y) (hγ : T.γ ≤ 90) :
    W5_bound T.α T.β T.γ (H T.x) (H T.y) (H T.z) ≤ max (10 - 2 * (90 - T.γ) / 3) 0 := by
  have hαβ : T.α ≤ T.β := T.angle_le_of_side_le hxy
  have hβγ : T.β ≤ T.γ := T.angle_le_of_side_le_yz hyz
  have hβ45 : 45 ≤ T.β := by linarith [T.hsum]
  have hγ60 : 60 ≤ T.γ := by linarith [T.hsum]
  have hHx : 0 ≤ H T.x := by unfold H; exact mul_nonneg (by norm_num) (le_min (by linarith [T.hx]) zero_le_one)
  have hHy : H T.y = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hHz : H T.z = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hα30 := T.α_gt_30
  have h0 : 0 ≤ max (10 - 2 * (90 - T.γ) / 3) 0 := le_max_right _ _
  have h1 : 10 - 2 * (90 - T.γ) / 3 ≤ max (10 - 2 * (90 - T.γ) / 3) 0 := le_max_left _ _
  unfold W5_bound
  rw [hHy, hHz]
  repeat (first | apply max_le | linarith)
private lemma facebound_nonobtuse_xge2 {T : ValidTri} (hxy : T.x ≤ T.y) (hyz : T.y ≤ T.z)
    (hx2 : 2 ≤ T.x) (hγ : T.γ ≤ 90)
    {a₁ a₂ a₃ : ℝ}
    (hq₁ : a₂ + a₃ - 2 * a₁ ≤ 2) (hq₂ : a₃ + a₁ - 2 * a₂ ≤ 2) (hq₃ : a₁ + a₂ - 2 * a₃ ≤ 2) :
    (a₁ * (60 - T.α) + a₂ * (60 - T.β) + a₃ * (60 - T.γ))
      + (1 - max (a₂ + a₃ - 2 * a₁) 0) * H T.x
      + (1 - max (a₃ + a₁ - 2 * a₂) 0) * H T.y
      + (1 - max (a₁ + a₂ - 2 * a₃) 0) * H T.z
      + p T.x T.α + p T.y T.β + p T.z T.γ ≤
    100 * (B_heron T.x T.y T.z - 1) := by
  have hW5_gen := L_sub_Hsum_le_W5 (H₁ := H T.x) (H₂ := H T.y) (H₃ := H T.z) T.hsum hq₁ hq₂ hq₃
  have hW7 := W5_le_W7 hxy hyz (hx2.trans hxy) hγ
  have hHx : H T.x = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hHy : H T.y = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hHz : H T.z = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hW7_le : max (10 - 2 * (90 - T.γ) / 3) 0 ≤ 10 := max_le (by linarith) (by norm_num)
  set x' := min T.x 3
  set y' := min T.y 3
  set z' := min T.z 3
  have hx' : x' ∈ Set.Icc (2 : ℝ) 3 := ⟨le_min hx2 (by norm_num), min_le_right _ _⟩
  have hy' : y' ∈ Set.Icc (2 : ℝ) 3 := ⟨le_min (hx2.trans hxy) (by norm_num), min_le_right _ _⟩
  have hz' : z' ∈ Set.Icc (2 : ℝ) 3 := ⟨le_min ((hx2.trans hxy).trans hyz) (by norm_num), min_le_right _ _⟩
  have hp_le : ∀ {s θ : ℝ}, 2 ≤ s → θ ≤ 90 → p s θ ≤ 45 * (min s 3 - 2) := by
    intro s θ hs hθ
    have habs := abs_p_le (x := s) (θ := θ) (by linarith) (fun h => absurd h (not_lt.mpr hθ))
    have heq : min 1 (max (s - 2) 0) = min s 3 - 2 := by
      rw [max_eq_left (by linarith)]
      by_cases h3 : s ≤ 3
      · rw [min_eq_right (by linarith), min_eq_left h3]
      · push Not at h3; rw [min_eq_left (by linarith), min_eq_right (le_of_lt h3)]; ring
    rw [heq] at habs
    linarith [le_abs_self (p s θ)]
  have hαβ : T.α ≤ T.β := T.angle_le_of_side_le hxy
  have hβγ : T.β ≤ T.γ := T.angle_le_of_side_le_yz hyz
  have hpx := hp_le hx2 (hαβ.trans (hβγ.trans hγ))
  have hpy := hp_le (hx2.trans hxy) (hβγ.trans hγ)
  have hpz := hp_le ((hx2.trans hxy).trans hyz) hγ
  have hB_cap : B_heron x' y' z' ≤ B_heron T.x T.y T.z := by
    have hcos_nn : 0 ≤ cosDeg T.γ := by
      rw [← cosDeg_90]
      exact cosDeg_strictAntiOn.antitoneOn ⟨le_of_lt T.hγ_pos, by linarith⟩ ⟨by norm_num, by norm_num⟩ hγ
    have hz_le : T.z ≤ T.x + T.y := by
        nlinarith only [hcos_nn, T.hcos_γ, Real.sqrt_nonneg (T.x * T.y)]
    have step1 : B_heron T.x T.y z' ≤ B_heron T.x T.y T.z := by
      rw [B_heron_symm_xz T.x T.y z', B_heron_symm_xz T.x T.y T.z]
      exact B_heron_le_of_x_le (min_le_left _ _) (by linarith)
    have step2 : B_heron T.x y' z' ≤ B_heron T.x T.y z' := by
      rw [B_heron_symm_xy T.x y' z', B_heron_symm_xy T.x T.y z']
      exact B_heron_le_of_x_le (min_le_left _ _) (by linarith [T.y_lt_four, hz'.1])
    have step3 : B_heron x' y' z' ≤ B_heron T.x y' z' :=
      B_heron_le_of_x_le (min_le_left _ _) (by linarith [T.x_lt_four, hy'.1, hz'.1])
    exact step3.trans (step2.trans step1)
  have hpos_box : ∀ u ∈ Set.Icc (2 : ℝ) 3, ∀ v ∈ Set.Icc (2 : ℝ) 3, ∀ w ∈ Set.Icc (2 : ℝ) 3,
      0 < 4 * v * w - (v + w - u) ^ 2 := by
    intro u hu v hv w hw
    have h1 : (v - w) ^ 2 ≤ 1 := by nlinarith only [hv.1, hv.2, hw.1, hw.2]
    nlinarith only [h1, hu.1, hu.2, hv.1, hw.1]
  set F : ℝ → ℝ → ℝ → ℝ := fun u v w =>
    100 * (B_heron u v w - 1) - 55 - 45 * (u - 2) - 45 * (v - 2) - 45 * (w - 2)
  have haff : ∀ m₀ c₀ : ℝ, ConcaveOn ℝ (Set.Icc 2 3) (fun t : ℝ => m₀ * t + c₀) := by
    intro m₀ c₀
    apply concaveOn_Icc_of_deriv2_nonpos (f' := fun _ => m₀) (f'' := fun _ => 0)
    · fun_prop
    · intro t _; exact (((hasDerivAt_id' t).const_mul m₀).add_const c₀).congr_deriv (by ring)
    · intro t _; exact hasDerivAt_const t m₀
    · intro _ _; exact le_rfl
  have hFx : ∀ v ∈ Set.Icc (2 : ℝ) 3, ∀ w ∈ Set.Icc (2 : ℝ) 3, ConcaveOn ℝ (Set.Icc 2 3) (fun u => F u v w) := by
    intro v hv w hw
    have hb := (B_heron_concaveOn_x (y := v) (z := w) (by linarith [hv.1]) (by linarith [hw.1])
      (fun u hu => hpos_box u hu v hv w hw)).smul (show (0 : ℝ) ≤ 100 by norm_num)
    refine (hb.add (haff (-45) (-100 - 55 + 90 - 45 * (v - 2) - 45 * (w - 2)))).congr ?_
    intro u _; simp only [Pi.add_apply, smul_eq_mul, F]; ring
  have hFy : ∀ u ∈ Set.Icc (2 : ℝ) 3, ∀ w ∈ Set.Icc (2 : ℝ) 3, ConcaveOn ℝ (Set.Icc 2 3) (fun v => F u v w) := by
    intro u hu w hw
    refine (hFx u hu w hw).congr ?_
    intro v _; simp only [F]; rw [B_heron_symm_xy]; ring
  have hFz : ∀ u ∈ Set.Icc (2 : ℝ) 3, ∀ v ∈ Set.Icc (2 : ℝ) 3, ConcaveOn ℝ (Set.Icc 2 3) (fun w => F u v w) := by
    intro u hu v hv
    refine (hFx v hv u hu).congr ?_
    intro w _; simp only [F]; rw [B_heron_symm_xz, B_heron_symm_yz]; ring
  have hcube : 0 ≤ F x' y' z' := by
    apply cube_min_corners hFx hFy hFz _ hx' hy' hz'
    intro u hu v hv w hw
    have h12 : Real.sqrt 12 / Real.sqrt 3 = 2 := by rw [← Real.sqrt_div (by norm_num)]; norm_num
    have h27 : Real.sqrt 27 / Real.sqrt 3 = 3 := by rw [← Real.sqrt_div (by norm_num)]; norm_num
    have h203 : (2.58 : ℝ) < Real.sqrt 20 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (by positivity)]
      have h20 : (4.472 : ℝ) < Real.sqrt 20 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith [sqrt3_lt]
    have h153 : (2.236 : ℝ) < Real.sqrt 15 / Real.sqrt 3 := by
      rw [← Real.sqrt_div (by norm_num), show (15 : ℝ) / 3 = 5 by norm_num]
      linarith [sqrt5_gt]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    · unfold F B_heron; norm_num; linarith [h12, h27, h203, h153]
  unfold F at hcube
  linarith
noncomputable def M_fn (v : ℝ) : ℝ := max 10 (gPos v + max (10 - 2 * v / 3) 0)
noncomputable def F_fn (x u : ℝ) : ℝ :=
  100 * (Real.sqrt (x * (4 * (2 + u) - x) / 3) - 1) - 15 * (1 + x)
private lemma M_fn_convexOn : ConvexOn ℝ (Set.Icc 0 30) M_fn := by
  unfold M_fn
  have h1 : ConvexOn ℝ (Set.Icc 0 30) (fun v => gPos v) :=
    gPos_convexOn.subset (Set.Icc_subset_Icc_right (by norm_num)) (convex_Icc 0 30)
  have h2 : ConvexOn ℝ (Set.Icc 0 30) (fun v : ℝ => max (10 - 2 * v / 3) 0) := by
    have haff : ConvexOn ℝ (Set.Icc 0 30) (fun v : ℝ => 10 - 2 * v / 3) := by
      apply convexOn_Icc_of_deriv2_nonneg (f' := fun _ => -2 / 3) (f'' := fun _ => 0)
      · fun_prop
      · intro t _; exact ((hasDerivAt_const t (10 : ℝ)).fun_sub (((hasDerivAt_id t).const_mul 2).div_const 3)).congr_deriv (by ring)
      · intro t _; exact hasDerivAt_const t _
      · intro _ _; exact le_rfl
    exact haff.sup (convexOn_const 0 (convex_Icc 0 30))
  exact (convexOn_const 10 (convex_Icc 0 30)).sup (h1.add h2)
private lemma M_fn_zero : M_fn 0 = 10 := by
  unfold M_fn; rw [gPos_zero]; norm_num
private lemma M_fn_ge_10 (v : ℝ) : 10 ≤ M_fn v := le_max_left 10 _
private lemma M_fn_monoOn : MonotoneOn M_fn (Set.Icc 0 30) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have : x = 0 := le_antisymm hxy hx.1
    subst this; exact le_rfl
  · set t := x / y
    have ht0 : 0 ≤ t := div_nonneg hx.1 (le_of_lt hy0)
    have ht1 : t ≤ 1 := (div_le_one hy0).mpr hxy
    have hcomb : (1 - t) • (0 : ℝ) + t • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [ne_of_gt hy0]
    have h := M_fn_convexOn.2 ⟨le_rfl, by norm_num⟩ hy (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hcomb, M_fn_zero] at h
    simp only [smul_eq_mul] at h
    have h10 := M_fn_ge_10 y
    nlinarith only [ht1, h, h10]
private lemma g_16_gt_10 : (10 : ℝ) < g 16 := by
  have hcos : cosDeg 16 < 0.962 := by
    have h := cos_le_cosTaylor6 (x := 16 * 3.14159 / 180) (by norm_num)
    have h1 : 16 * 3.14159 / 180 ≤ degToRad 16 := by unfold degToRad; nlinarith only [pi_gt_314159]
    have h2 : degToRad 16 ≤ Real.pi := by unfold degToRad; nlinarith only [Real.pi_pos]
    have hanti : cosDeg 16 ≤ Real.cos (16 * 3.14159 / 180) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, h1.trans h2⟩ ⟨by unfold degToRad; positivity, h2⟩ h1
    have ht : cosTaylor 6 (16 * 3.14159 / 180) < 0.962 := by
      simp only [cosTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    linarith
  unfold g
  have hb := b_lt
  have hc0 : 0 ≤ cosDeg 16 := le_of_lt (cosDeg_pos_of_mem_Ioo (by norm_num) (by norm_num))
  nlinarith only [hcos, hb, hc0]
private lemma M_fn_eq_g_of_ge16 {v : ℝ} (hv1 : 16 ≤ v) (hv2 : v ≤ 30) : M_fn v = g v := by
  have hg10 : 10 < g v := lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hv1)
  unfold M_fn gPos
  have h1 : max (0 : ℝ) (g v) = g v := max_eq_right (by linarith)
  have h2 : max (10 - 2 * v / 3) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2, add_zero, max_eq_right (le_of_lt hg10)]
private lemma M_fn_le_45 {v : ℝ} (hv0 : 0 ≤ v) (hv30 : v ≤ 30) : M_fn v ≤ 45 := by
  have h30 : M_fn 30 = 45 := by rw [M_fn_eq_g_of_ge16 (by norm_num) le_rfl, g_thirty]
  rw [← h30]
  exact M_fn_monoOn ⟨hv0, hv30⟩ ⟨by norm_num, le_rfl⟩ hv30
private lemma M_fn_6_lt_13 : M_fn 6 < 13 := by
  have hcos : 1 - (Real.pi / 30) ^ 2 / 2 ≤ cosDeg 6 := by
    unfold cosDeg degToRad
    have : (6 : ℝ) * Real.pi / 180 = Real.pi / 30 := by ring
    rw [this]; exact cosTaylor1_le_cos (by positivity)
  have hpi := pi_lt_314160
  have hcos' : (0.9945 : ℝ) < cosDeg 6 := by nlinarith only [hcos, hpi, Real.pi_pos]
  have hg6 : g 6 < 6.2 := by
    unfold g; have hb := b_gt; nlinarith only [hcos', hb]
  unfold M_fn gPos
  apply max_lt (by norm_num)
  have h1 : max 0 (g 6) < 6.2 := max_lt (by norm_num) hg6
  have h2 : max (10 - 2 * (6 : ℝ) / 3) 0 = 6 := by norm_num
  linarith
private lemma sinDeg_16_lt : sinDeg 16 < 1 / Real.sqrt 12 := by
  have h1 : sinDeg 16 ≤ degToRad 16 := by
    have := (taylor_sin_cos_bounds 0 (degToRad 16) (by unfold degToRad; positivity)).2.1
    simpa [sinTaylor, sinDeg] using this
  have h2 : degToRad 16 < 0.28 := by unfold degToRad; linarith [pi_lt_314160]
  have h3 : (0.28 : ℝ) < 1 / Real.sqrt 12 := by
    rw [lt_div_iff₀ (by positivity)]
    have h12 : Real.sqrt 12 < 3.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  linarith
private lemma F_fn_at_2 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    45 * u + 45 ≤ F_fn 2 u := by
  set h : ℝ → ℝ := fun v => 100 * (Real.sqrt (4 + 8 * v / 3) - 1) - 45 - (45 * v + 45)
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) h := by
    apply concaveOn_Icc_of_deriv2_nonpos
      (f' := fun v => (400 / 3) / Real.sqrt (4 + 8 * v / 3) - 45)
      (f'' := fun v => -(1600 / 9) / Real.sqrt (4 + 8 * v / 3) ^ 3)
    · intro v _; unfold h; fun_prop
    · intro v hv
      have hpos : 4 + 8 * v / 3 ≠ 0 := by linarith [hv.1]
      have hd1 := ((((hasDerivAt_id' v).const_mul 8).div_const 3).const_add 4).sqrt hpos
      have hd := ((hd1.sub_const 1).const_mul 100).sub_const 45 |>.fun_sub (((hasDerivAt_id' v).const_mul 45).add_const 45)
      refine hd.congr_deriv ?_; field_simp; ring
    · intro v hv
      have hpos : 0 < 4 + 8 * v / 3 := by linarith [hv.1]
      have hd1 := ((((hasDerivAt_id' v).const_mul 8).div_const 3).const_add 4).sqrt (ne_of_gt hpos)
      have hd := ((hasDerivAt_const v (400 / 3 : ℝ)).div hd1 (by positivity)).sub_const 45
      refine hd.congr_deriv ?_
      have hr : Real.sqrt (4 + 8 * v / 3) ≠ 0 := by positivity
      field_simp; ring
    · intro v hv
      have hpos : 0 < 4 + 8 * v / 3 := by linarith [hv.1]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have h0 : 0 ≤ h 0 := by
    unfold h; norm_num
  have h1 : 0 ≤ h 1 := by
    unfold h
    have h20 : (2.58 : ℝ) < Real.sqrt (4 + 8 * 1 / 3) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hm := concaveOn_Icc_min hconc h0 h1 hu
  dsimp only [h] at hm; unfold F_fn
  have heq : 2 * (4 * (2 + u) - 2) / 3 = 4 + 8 * u / 3 := by ring
  rw [heq]; linarith
private lemma two_g_18_lt_F1_u0 : 2 * g 18 < F_fn 1 ((Real.sqrt 5 - 1) / 2) := by
  have hcos18 : (0.951 : ℝ) < cosDeg 18 := by
    rw [show (18 : ℝ) = 90 - 72 by norm_num, cosDeg_90_sub]; exact sinDeg_72_gt
  have hg18 : g 18 < 23.2 := by
    unfold g; have hb := b_gt; nlinarith only [hcos18, hb]
  have hF : (47 : ℝ) < F_fn 1 ((Real.sqrt 5 - 1) / 2) := by
    unfold F_fn
    have h5 := sqrt5_gt
    have hrad : (3.15 : ℝ) < 1 * (4 * (2 + (Real.sqrt 5 - 1) / 2) - 1) / 3 := by linarith
    have hsq : (1.77 : ℝ) < Real.sqrt (1 * (4 * (2 + (Real.sqrt 5 - 1) / 2) - 1) / 3) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    linarith
  linarith
private lemma x1_u0_second_bound :
    g (arcsinDeg (1 / Real.sqrt 8)) - 4 * Real.sqrt 2 < F_fn 1 0 := by
  have harc_lt21 : arcsinDeg (1 / Real.sqrt 8) < 21 := by
    have hsin21 : 1 / Real.sqrt 8 < sinDeg 21 := by
      have h1 := sinTaylor1_le_sin (x := degToRad 21) (by unfold degToRad; positivity)
      have hrad_lo : (0.3665 : ℝ) < degToRad 21 := by unfold degToRad; linarith [pi_gt_314159]
      have hrad_hi : degToRad 21 < 0.3666 := by unfold degToRad; linarith [pi_lt_314160]
      have hcube : degToRad 21 ^ 3 < 0.0493 := by
        have hsq : degToRad 21 ^ 2 < 0.1344 := by nlinarith only [hrad_lo, hrad_hi]
        nlinarith only [hrad_hi, hsq]
      have hsin_gt : (0.358 : ℝ) < sinDeg 21 := by unfold sinDeg; linarith
      have h8 : (2.828 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hdiv : 1 / Real.sqrt 8 < (0.354 : ℝ) := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    rw [← arcsinDeg_sinDeg (t := 21) (by norm_num) (by norm_num)]
    unfold arcsinDeg radToDeg
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Real.arcsin_lt_arcsin (by linarith [show (0 : ℝ) < 1 / Real.sqrt 8 by positivity])
        hsin21 (by unfold sinDeg; exact Real.sin_le_one _)) (by norm_num))
      Real.pi_pos
  have hcos_eq : cosDeg (arcsinDeg (1 / Real.sqrt 8)) = Real.sqrt (7 / 8) := by
    unfold cosDeg arcsinDeg; rw [degToRad_radToDeg, Real.cos_arcsin, one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hg_lt : g (arcsinDeg (1 / Real.sqrt 8)) - 4 * Real.sqrt 2 < 22.5 := by
    unfold g b
    rw [hcos_eq]
    have h78 : (0.9354 : ℝ) < Real.sqrt (7 / 8) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hb := b_gt
    unfold b at hb
    have h2 := sqrt2_gt
    nlinarith only [harc_lt21, h78, hb, h2]
  have hF0 : (22.7 : ℝ) < F_fn 1 0 := by
    unfold F_fn
    have h73 : (1.527 : ℝ) < Real.sqrt (1 * (4 * (2 + 0) - 1) / 3) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  linarith
private lemma M_fn_arcsin_convexOn : ConvexOn ℝ (Set.Icc 0 1) (fun v => M_fn (arcsinDeg (v / 2))) := by
  have harc : ConvexOn ℝ (Set.Icc 0 1) (fun v => arcsinDeg (v / 2)) := by
    apply convexOn_Icc_of_deriv2_nonneg
      (f' := fun v => (180 / Real.pi) / (2 * Real.sqrt (1 - (v / 2) ^ 2)))
      (f'' := fun v => (180 / Real.pi) * v / (8 * Real.sqrt (1 - (v / 2) ^ 2) ^ 3))
    · intro v _; unfold arcsinDeg radToDeg; fun_prop
    · intro v hv
      unfold arcsinDeg radToDeg
      have h1 := (Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])).comp v ((hasDerivAt_id' v).div_const 2)
      exact ((h1.mul_const (180 : ℝ)).div_const Real.pi).congr_deriv (by ring)
    · intro v hv
      have hpos : 0 < 1 - (v / 2) ^ 2 := by nlinarith only [hv.1, hv.2]
      have hsr := ((hasDerivAt_const v (1 : ℝ)).fun_sub (((hasDerivAt_id' v).div_const 2).fun_pow 2)).sqrt (ne_of_gt hpos)
      refine ((hasDerivAt_const v (180 / Real.pi)).div (hsr.const_mul 2) (by positivity)).congr_deriv ?_
      have hr : Real.sqrt (1 - (v / 2) ^ 2) ≠ 0 := by positivity
      field_simp; ring
    · intro v hv
      have hpos : 0 < 1 - (v / 2) ^ 2 := by nlinarith only [hv.1, hv.2]
      have hpi := Real.pi_pos; have hv0 : 0 ≤ v := le_of_lt hv.1; positivity
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmem : ∀ v ∈ Set.Icc (0 : ℝ) 1, arcsinDeg (v / 2) ∈ Set.Icc (0 : ℝ) 30 := by
    intro v hv
    constructor
    · rw [← arcsinDeg_zero]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [hv.1])) (by norm_num)) (le_of_lt Real.pi_pos)
    · rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith [hv.2])) (by norm_num)) (le_of_lt Real.pi_pos)
  have h1 := harc.2 hx hy ha hb hab
  exact (M_fn_monoOn (hmem _ ((convex_Icc 0 1) hx hy ha hb hab))
    ((convex_Icc 0 30) (hmem x hx) (hmem y hy) ha hb hab) h1).trans
    (M_fn_convexOn.2 (hmem x hx) (hmem y hy) ha hb hab)
private lemma F_fn_1_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) (fun v => F_fn 1 v) := by
  apply concaveOn_Icc_of_deriv2_nonpos
    (f' := fun v => (200 / 3) / Real.sqrt ((7 + 4 * v) / 3))
    (f'' := fun v => -(400 / 9) / Real.sqrt ((7 + 4 * v) / 3) ^ 3)
  · intro v _; unfold F_fn; fun_prop
  · intro v hv
    unfold F_fn
    have heq : (fun t : ℝ => 100 * (Real.sqrt (1 * (4 * (2 + t) - 1) / 3) - 1) - 15 * (1 + 1)) =
        (fun t : ℝ => 100 * (Real.sqrt ((7 + 4 * t) / 3) - 1) - 30) := by ext t; ring_nf
    rw [heq]
    have hpos : (7 + 4 * v) / 3 ≠ 0 := by linarith [hv.1]
    have hd := (((((hasDerivAt_id' v).const_mul 4).const_add 7).div_const 3).sqrt hpos |>.sub_const 1).const_mul 100 |>.sub_const 30
    refine hd.congr_deriv ?_; field_simp; ring
  · intro v hv
    have hpos : 0 < (7 + 4 * v) / 3 := by linarith [hv.1]
    have hd1 := ((((hasDerivAt_id' v).const_mul 4).const_add 7).div_const 3).sqrt (ne_of_gt hpos)
    refine ((hasDerivAt_const v (200 / 3 : ℝ)).div hd1 (by positivity)).congr_deriv ?_
    have hr : Real.sqrt ((7 + 4 * v) / 3) ≠ 0 := by positivity
    field_simp; ring
  · intro v hv
    have hpos : 0 < (7 + 4 * v) / 3 := by linarith [hv.1]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
private lemma F_fn_at_1_lo {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (Real.sqrt 5 - 1) / 2) :
    gPos (arcsinDeg (u / 2)) + M_fn (arcsinDeg (u / 2)) ≤ F_fn 1 u ∧
    gPos (arcsinDeg (u / 2)) + M_fn (arcsinDeg (1 / (2 * Real.sqrt (2 + u))))
      - 8 * (1 / Real.sqrt (2 + u) - u) ≤ F_fn 1 u := by
  set u₀ := (Real.sqrt 5 - 1) / 2
  have hu₀_pos : 0 < u₀ := by unfold u₀; linarith [sqrt5_gt]
  have hu₀_lt1 : u₀ < 1 := by unfold u₀; linarith [sqrt5_lt]
  have hu₀_eq : (2 + u₀) * u₀ ^ 2 = 1 := by
    unfold u₀
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith only [h5]
  have hU_u0 : arcsinDeg (u₀ / 2) = 18 := by
    rw [show u₀ / 2 = sinDeg 18 by unfold u₀; rw [sinDeg_18]; ring, arcsinDeg_sinDeg (by norm_num) (by norm_num)]
  have hT_u0 : arcsinDeg (1 / (2 * Real.sqrt (2 + u₀))) = 18 := by
    have h1 : 1 / (2 * Real.sqrt (2 + u₀)) = u₀ / 2 := by
      have hsq : Real.sqrt (2 + u₀) * u₀ = 1 := by
        have hpos : 0 ≤ Real.sqrt (2 + u₀) * u₀ := by positivity
        rw [← Real.sqrt_sq hpos, mul_pow, Real.sq_sqrt (by linarith), hu₀_eq, Real.sqrt_one]
      have hr : Real.sqrt (2 + u₀) ≠ 0 := by positivity
      field_simp; linarith
    rw [h1, hU_u0]
  have hF_conc : ConcaveOn ℝ (Set.Icc 0 u₀) (fun v => F_fn 1 v) :=
    F_fn_1_concaveOn.subset (Set.Icc_subset_Icc_right (le_of_lt hu₀_lt1)) (convex_Icc 0 u₀)
  have hM_arc_conv : ConvexOn ℝ (Set.Icc 0 u₀) (fun v => M_fn (arcsinDeg (v / 2))) :=
    M_fn_arcsin_convexOn.subset (Set.Icc_subset_Icc_right (le_of_lt hu₀_lt1)) (convex_Icc 0 u₀)
  constructor
  ·
    have hconv := (gPos_arcsin_convexOn.subset (Set.Icc_subset_Icc_right (le_of_lt hu₀_lt1)) (convex_Icc 0 u₀)).add hM_arc_conv
    have hconc := hF_conc.add hconv.neg
    have h0 : 0 ≤ F_fn 1 0 - (gPos (arcsinDeg (0 / 2)) + M_fn (arcsinDeg (0 / 2))) := by
      rw [zero_div, arcsinDeg_zero, gPos_zero, M_fn_zero]
      unfold F_fn
      have h73 : (1.52 : ℝ) < Real.sqrt (1 * (4 * (2 + 0) - 1) / 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hu0' : 0 ≤ F_fn 1 u₀ - (gPos (arcsinDeg (u₀ / 2)) + M_fn (arcsinDeg (u₀ / 2))) := by
      rw [hU_u0, M_fn_eq_g_of_ge16 (by norm_num) (by norm_num)]
      have hg18_pos : 0 ≤ g 18 := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))))
      unfold gPos; rw [max_eq_right hg18_pos]
      linarith [two_g_18_lt_F1_u0]
    have hm := concaveOn_Icc_min hconc h0 hu0' ⟨hu0, hu1⟩
    simp only [Pi.add_apply, Pi.neg_apply] at hm; linarith
  ·
    have hT_mem : ∀ v ∈ Set.Icc 0 u₀, arcsinDeg (1 / (2 * Real.sqrt (2 + v))) ∈ Set.Icc (16 : ℝ) 30 := by
      intro v hv
      constructor
      · have h1 : sinDeg 16 ≤ 1 / (2 * Real.sqrt (2 + v)) := by
          have h2v : 0 < 2 + v := by linarith [hv.1]
          have h12 : Real.sqrt (2 + v) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by linarith [hv.2])
          have h2 : 1 / Real.sqrt 12 ≤ 1 / (2 * Real.sqrt (2 + v)) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            have : Real.sqrt 12 = 2 * Real.sqrt 3 := by
              rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
            linarith
          exact (le_of_lt sinDeg_16_lt).trans h2
        rw [← arcsinDeg_sinDeg (t := 16) (by norm_num) (by norm_num)]
        unfold arcsinDeg radToDeg
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h1) (by norm_num)) (le_of_lt Real.pi_pos)
      · rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
        apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply Real.arcsin_le_arcsin
        have h1 : 1 ≤ Real.sqrt (2 + v) := by rw [Real.le_sqrt (by norm_num) (by linarith [hv.1])]; linarith [hv.1]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hT_conv : ConvexOn ℝ (Set.Icc 0 u₀) (fun v => arcsinDeg (1 / (2 * Real.sqrt (2 + v)))) := by
      apply convexOn_Icc_of_deriv2_nonneg
        (f' := fun v => -(180 / Real.pi) / (2 * (2 + v) * Real.sqrt (7 + 4 * v)))
        (f'' := fun v => (180 / Real.pi) * (2 * Real.sqrt (7 + 4 * v) + 4 * (2 + v) / Real.sqrt (7 + 4 * v)) /
          (2 * (2 + v) * Real.sqrt (7 + 4 * v)) ^ 2)
      · intro v hv
        unfold arcsinDeg radToDeg
        have h2v : 0 < 2 + v := by linarith [hv.1]
        have hne : 2 * Real.sqrt (2 + v) ≠ 0 := by positivity
        fun_prop (disch := assumption)
      · intro v hv
        have hpos : 0 < 2 + v := by linarith [hv.1]
        have h1 : HasDerivAt (fun t => 1 / (2 * Real.sqrt (2 + t))) (-1 / (4 * (2 + v) * Real.sqrt (2 + v))) v := by
          have hsr := ((hasDerivAt_id' v).const_add 2).sqrt (ne_of_gt hpos)
          have hdiv := (hasDerivAt_const v (1 : ℝ)).div (hsr.const_mul 2) (by positivity)
          refine hdiv.congr_deriv ?_
          have hr : Real.sqrt (2 + v) ≠ 0 := by positivity
          have hsq : Real.sqrt (2 + v) ^ 2 = 2 + v := Real.sq_sqrt (le_of_lt hpos)
          field_simp; rw [hsq]; ring
        have hpos1 : 0 < 1 / (2 * Real.sqrt (2 + v)) := by positivity
        have hne1 : 1 / (2 * Real.sqrt (2 + v)) ≠ -1 := by linarith
        have hne2 : 1 / (2 * Real.sqrt (2 + v)) ≠ 1 := by
          have : 1 < Real.sqrt (2 + v) := by rw [Real.lt_sqrt (by norm_num)]; linarith [hv.1]
          have : 1 / (2 * Real.sqrt (2 + v)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        unfold arcsinDeg radToDeg
        refine (((Real.hasDerivAt_arcsin hne1 hne2).comp v h1).mul_const (180 : ℝ) |>.div_const Real.pi).congr_deriv ?_
        have hsub : 1 - (1 / (2 * Real.sqrt (2 + v))) ^ 2 = (7 + 4 * v) / (4 * (2 + v)) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos)]; field_simp; ring
        rw [hsub, Real.sqrt_div (by linarith [hv.1]), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        have hr1 : Real.sqrt (2 + v) ≠ 0 := by positivity
        have hr2 : Real.sqrt (7 + 4 * v) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [hv.1])
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp; ring
      · intro v hv
        have hpos : 0 < 2 + v := by linarith [hv.1]
        have h7 : 0 < 7 + 4 * v := by linarith [hv.1]
        have hd1 : HasDerivAt (fun t : ℝ => 2 * (2 + t)) 2 v :=
          (((hasDerivAt_id' v).const_add 2).const_mul 2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (7 + 4 * t)) (2 / Real.sqrt (7 + 4 * v)) v := by
          have h := (((hasDerivAt_id' v).const_mul 4).const_add 7).sqrt (ne_of_gt h7)
          exact h.congr_deriv (by field_simp; ring)
        have hden := hd1.fun_mul hd2
        have hdiv := (hasDerivAt_const v (-(180 / Real.pi))).fun_div hden (by positivity)
        refine hdiv.congr_deriv ?_
        have hr2 : Real.sqrt (7 + 4 * v) ≠ 0 := by positivity
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp; ring
      · intro v hv
        have hpos : 0 < 2 + v := by linarith [hv.1]
        have h7 : 0 < 7 + 4 * v := by linarith [hv.1]
        have hpi := Real.pi_pos
        positivity
    set ψ : ℝ → ℝ := fun t => g t - 16 * sinDeg t
    have hψ_mono : MonotoneOn ψ (Set.Icc 16 30) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 16 30)
      · intro t _; exact ((hasDerivAt_g t).fun_sub ((hasDerivAt_sinDeg t).const_mul 16)).continuousAt.continuousWithinAt
      · intro t _; exact ((hasDerivAt_g t).fun_sub ((hasDerivAt_sinDeg t).const_mul 16)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [((hasDerivAt_g t).fun_sub ((hasDerivAt_sinDeg t).const_mul 16)).deriv]
        have hcos1 : cosDeg t ≤ 1 := Real.cos_le_one _
        have hsin0 : 0 ≤ sinDeg t := le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
        have hpi := pi_lt_314160
        have hb := b_pos
        have hpos_term : 0 ≤ 100 * b * (Real.pi / 180) * sinDeg t := by positivity
        nlinarith only [hcos1, hpi, hpos_term, Real.pi_pos]
    have hψ_conv : ConvexOn ℝ (Set.Icc 16 30) ψ := by
      apply convexOn_Icc_of_deriv2_nonneg
        (f' := fun t => 1 + (Real.pi / 180) * (100 * b * sinDeg t - 16 * cosDeg t))
        (f'' := fun t => (Real.pi / 180) ^ 2 * (100 * b * cosDeg t + 16 * sinDeg t))
      · intro t _; exact ((hasDerivAt_g t).fun_sub ((hasDerivAt_sinDeg t).const_mul 16)).continuousAt.continuousWithinAt
      · intro t _; exact ((hasDerivAt_g t).fun_sub ((hasDerivAt_sinDeg t).const_mul 16)).congr_deriv (by ring)
      · intro t _
        have h := (((hasDerivAt_sinDeg t).const_mul (100 * b)).fun_sub ((hasDerivAt_cosDeg t).const_mul 16)).const_mul (Real.pi / 180) |>.const_add 1
        exact h.congr_deriv (by ring)
      · intro t ht
        have hs : 0 ≤ sinDeg t := le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
        have hc : 0 ≤ cosDeg t := le_of_lt (cosDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
        have hb := b_pos
        positivity
    have hcomp_conv : ConvexOn ℝ (Set.Icc 0 u₀) (fun v => ψ (arcsinDeg (1 / (2 * Real.sqrt (2 + v))))) := by
      refine ⟨convex_Icc 0 u₀, ?_⟩
      intro x hx y hy a b ha hb hab
      have h1 := hT_conv.2 hx hy ha hb hab
      have hxy_mem := (convex_Icc 0 u₀) hx hy ha hb hab
      have hcomb_mem := (convex_Icc 16 30) (hT_mem x hx) (hT_mem y hy) ha hb hab
      exact (hψ_mono (hT_mem _ hxy_mem) hcomb_mem h1).trans
        (hψ_conv.2 (hT_mem x hx) (hT_mem y hy) ha hb hab)
    have h8v : ConvexOn ℝ (Set.Icc 0 u₀) (fun v : ℝ => 8 * v) := by
      apply convexOn_Icc_of_deriv2_nonneg (f' := fun _ => 8) (f'' := fun _ => 0)
      · fun_prop
      · intro t _; exact ((hasDerivAt_id' t).const_mul 8).congr_deriv (by ring)
      · intro t _; exact hasDerivAt_const t _
      · intro _ _; exact le_rfl
    have htot_conv := ((gPos_arcsin_convexOn.subset (Set.Icc_subset_Icc_right (le_of_lt hu₀_lt1)) (convex_Icc 0 u₀)).add hcomp_conv).add h8v
    have hconc := hF_conc.add htot_conv.neg
    have h0 : 0 ≤ (F_fn 1 0 + -(gPos (arcsinDeg (0 / 2)) + ψ (arcsinDeg (1 / (2 * Real.sqrt (2 + 0)))) + 8 * 0)) := by
      rw [zero_div, arcsinDeg_zero, gPos_zero, mul_zero, add_zero, zero_add]
      unfold ψ
      have h1 : sinDeg (arcsinDeg (1 / (2 * Real.sqrt (2 + 0)))) = 1 / (2 * Real.sqrt 2) := by
        rw [add_zero, sinDeg_arcsinDeg]
        · linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt 2) by positivity]
        · rw [div_le_one (by positivity)]; linarith [sqrt2_gt]
      rw [h1]
      have h8eq : 2 * Real.sqrt (2 + 0) = Real.sqrt 8 := by
        rw [add_zero, show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      rw [h8eq]
      have h42 : 16 * (1 / (2 * Real.sqrt 2)) = 4 * Real.sqrt 2 := by
        have h2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
      rw [h42]
      linarith [x1_u0_second_bound]
    have hu0' : 0 ≤ (F_fn 1 u₀ + -(gPos (arcsinDeg (u₀ / 2)) + ψ (arcsinDeg (1 / (2 * Real.sqrt (2 + u₀)))) + 8 * u₀)) := by
      rw [hU_u0, hT_u0]
      unfold ψ
      have hsin18 : 16 * sinDeg 18 = 8 * u₀ := by unfold u₀; rw [sinDeg_18]; ring
      rw [hsin18]
      have hg18_pos : 0 ≤ g 18 := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))))
      unfold gPos; rw [max_eq_right hg18_pos]
      linarith [two_g_18_lt_F1_u0]
    have hm := concaveOn_Icc_min hconc h0 hu0' ⟨hu0, hu1⟩
    simp only [Pi.add_apply, Pi.neg_apply] at hm
    have hMeq := M_fn_eq_g_of_ge16 (hT_mem u ⟨hu0, hu1⟩).1 (hT_mem u ⟨hu0, hu1⟩).2
    have hsinT : sinDeg (arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) = 1 / (2 * Real.sqrt (2 + u)) := by
      rw [sinDeg_arcsinDeg]
      · linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt (2 + u)) by positivity]
      · rw [div_le_one (by positivity)]; have : 1 ≤ Real.sqrt (2 + u) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith
    rw [hMeq]; unfold ψ at hm; rw [hsinT] at hm
    have h16 : 16 * (1 / (2 * Real.sqrt (2 + u))) = 8 * (1 / Real.sqrt (2 + u)) := by ring
    linarith
private lemma F_fn_at_1_hi {u : ℝ} (hu0 : (Real.sqrt 5 - 1) / 2 ≤ u) (hu1 : u ≤ 1) :
    2 * g (arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) ≤ F_fn 1 u ∧
    g (arcsinDeg (u / 2)) + M_fn (2 * arcsinDeg (1 / (2 * Real.sqrt (2 + u))) - arcsinDeg (u / 2)) ≤ F_fn 1 u := by
  set u₀ := (Real.sqrt 5 - 1) / 2
  have hu₀_pos : 0 < u₀ := by unfold u₀; linarith [sqrt5_gt]
  have hu₀_eq : (2 + u₀) * u₀ ^ 2 = 1 := by
    unfold u₀; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [h5]
  have hU_u0 : arcsinDeg (u₀ / 2) = 18 := by
    rw [show u₀ / 2 = sinDeg 18 by unfold u₀; rw [sinDeg_18]; ring, arcsinDeg_sinDeg (by norm_num) (by norm_num)]
  have hT_u0 : arcsinDeg (1 / (2 * Real.sqrt (2 + u₀))) = 18 := by
    have h1 : 1 / (2 * Real.sqrt (2 + u₀)) = u₀ / 2 := by
      have hsq : Real.sqrt (2 + u₀) * u₀ = 1 := by
        have hpos : 0 ≤ Real.sqrt (2 + u₀) * u₀ := by positivity
        rw [← Real.sqrt_sq hpos, mul_pow, Real.sq_sqrt (by linarith), hu₀_eq, Real.sqrt_one]
      have hr : Real.sqrt (2 + u₀) ≠ 0 := by positivity
      field_simp; linarith
    rw [h1, hU_u0]
  have hT_le18 : arcsinDeg (1 / (2 * Real.sqrt (2 + u))) ≤ 18 := by
    rw [← hT_u0]; unfold arcsinDeg radToDeg
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply Real.arcsin_le_arcsin
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
  have hT_ge0 : 0 ≤ arcsinDeg (1 / (2 * Real.sqrt (2 + u))) := by
    rw [← arcsinDeg_zero]; unfold arcsinDeg radToDeg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by positivity)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hF_mono : F_fn 1 u₀ ≤ F_fn 1 u := by
    unfold F_fn
    have : Real.sqrt (1 * (4 * (2 + u₀) - 1) / 3) ≤ Real.sqrt (1 * (4 * (2 + u) - 1) / 3) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  constructor
  · have hg_le : g (arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) ≤ g 18 :=
      g_monoOn ⟨hT_ge0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hT_le18
    linarith [two_g_18_lt_F1_u0]
  · set U := arcsinDeg (u / 2)
    have hU_ge18 : 18 ≤ U := by
      rw [← hU_u0]; unfold U arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
    have hU_le30 : U ≤ 30 := by
      rw [← arcsinDeg_half]; unfold U arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
    have hM_le : M_fn (2 * arcsinDeg (1 / (2 * Real.sqrt (2 + u))) - U) ≤ M_fn (36 - U) := by
      have h16 : 16 ≤ arcsinDeg (1 / (2 * Real.sqrt (2 + u))) := by
        have hs : sinDeg 16 ≤ 1 / (2 * Real.sqrt (2 + u)) := by
          have h2u : 0 < 2 + u := by linarith
          have h12 : Real.sqrt (2 + u) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by linarith)
          have h2 : 1 / Real.sqrt 12 ≤ 1 / (2 * Real.sqrt (2 + u)) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            have : Real.sqrt 12 = 2 * Real.sqrt 3 := by
              rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
            linarith
          exact (le_of_lt sinDeg_16_lt).trans h2
        rw [← arcsinDeg_sinDeg (t := 16) (by norm_num) (by norm_num)]
        unfold arcsinDeg radToDeg
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin hs) (by norm_num)) (le_of_lt Real.pi_pos)
      exact M_fn_monoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hu_eq : u = 2 * sinDeg U := by
      unfold U; rw [sinDeg_arcsinDeg (by linarith) (by linarith)]; ring
    have hf_conc : ConcaveOn ℝ (Set.Icc 18 30) (fun V => F_fn 1 (2 * sinDeg V)) := by
      have hF1_conc : ConcaveOn ℝ (Set.Icc 0 1) (fun v => F_fn 1 v) := F_fn_1_concaveOn
      have hsin_conc : ConcaveOn ℝ (Set.Icc 18 30) (fun V => 2 * sinDeg V) := by
        apply concaveOn_Icc_of_deriv2_nonpos
          (f' := fun V => 2 * (Real.pi / 180) * cosDeg V)
          (f'' := fun V => -(2 * (Real.pi / 180) ^ 2 * sinDeg V))
        · intro V _; unfold sinDeg degToRad; fun_prop
        · intro V _; exact ((hasDerivAt_sinDeg V).const_mul 2).congr_deriv (by ring)
        · intro V _; exact ((hasDerivAt_cosDeg V).const_mul (2 * (Real.pi / 180))).congr_deriv (by ring)
        · intro V hV
          have hs : 0 ≤ sinDeg V := le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith [hV.1]) (by linarith [hV.2]))
          exact neg_nonpos.mpr (by positivity)
      refine ⟨convex_Icc 18 30, ?_⟩
      intro x hx y hy a b ha hb hab
      have hmem : ∀ V ∈ Set.Icc (18 : ℝ) 30, 2 * sinDeg V ∈ Set.Icc (0 : ℝ) 1 := by
        intro V hV
        constructor
        · have := sinDeg_pos_of_mem_Ioo (t := V) (by linarith [hV.1]) (by linarith [hV.2]); linarith
        · have : sinDeg V ≤ 1 / 2 := by
            rw [← sinDeg_30]
            exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith [hV.1], by linarith [hV.2]⟩ ⟨by norm_num, by norm_num⟩ hV.2
          linarith
      have h1 := hsin_conc.2 hx hy ha hb hab
      have hxy_mem := (convex_Icc 18 30) hx hy ha hb hab
      have hcomb_mem := (convex_Icc 0 1) (hmem x hx) (hmem y hy) ha hb hab
      have hmono : F_fn 1 (a • (2 * sinDeg x) + b • (2 * sinDeg y)) ≤ F_fn 1 (2 * sinDeg (a • x + b • y)) := by
        unfold F_fn
        have := Real.sqrt_le_sqrt (show 1 * (4 * (2 + (a • (2 * sinDeg x) + b • (2 * sinDeg y))) - 1) / 3 ≤
          1 * (4 * (2 + 2 * sinDeg (a • x + b • y)) - 1) / 3 by linarith)
        linarith
      exact (hF1_conc.2 (hmem x hx) (hmem y hy) ha hb hab).trans hmono
    have hM36_conv : ConvexOn ℝ (Set.Icc 18 30) (fun V => M_fn (36 - V)) := by
      refine ⟨convex_Icc 18 30, ?_⟩
      intro x hx y hy a b ha hb hab
      have heq : 36 - (a • x + b • y) = a • (36 - x) + b • (36 - y) := by
        simp only [smul_eq_mul]; nlinarith only [hab]
      dsimp only; rw [heq]
      exact M_fn_convexOn.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩ ha hb hab
    have hconv := (g_convexOn.subset (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (convex_Icc 18 30)).add hM36_conv
    have hconc := hf_conc.add hconv.neg
    have h18 : 0 ≤ F_fn 1 (2 * sinDeg 18) + -(g 18 + M_fn (36 - 18)) := by
      rw [show (36 : ℝ) - 18 = 18 by norm_num, M_fn_eq_g_of_ge16 (by norm_num) (by norm_num),
        show 2 * sinDeg 18 = u₀ by rw [sinDeg_18]; unfold u₀; ring]
      linarith [two_g_18_lt_F1_u0]
    have h30 : 0 ≤ F_fn 1 (2 * sinDeg 30) + -(g 30 + M_fn (36 - 30)) := by
      rw [sinDeg_30, show 2 * ((1 : ℝ) / 2) = 1 by norm_num, g_thirty, show (36 : ℝ) - 30 = 6 by norm_num]
      have hF1 : (61 : ℝ) < F_fn 1 1 := by
        unfold F_fn
        have h11 : (1.91 : ℝ) < Real.sqrt (1 * (4 * (2 + 1) - 1) / 3) := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      linarith [M_fn_6_lt_13]
    have hm := concaveOn_Icc_min hconc h18 h30 ⟨hU_ge18, hU_le30⟩
    simp only [Pi.add_apply, Pi.neg_apply] at hm
    rw [← hu_eq] at hm; linarith
private lemma F_fn_at_TU {u : ℝ} (hu0 : (Real.sqrt 5 - 1) / 2 ≤ u) (hu1 : (2 + u) * u ^ 2 ≤ 2) :
    2 * g (arcsinDeg (u / 2)) ≤ F_fn ((2 + u) * u ^ 2) u := by
  set u₀ := (Real.sqrt 5 - 1) / 2
  have hu_lt85 : u < 0.85 := by
    by_contra h; push Not at h
    have : (2 + 0.85) * 0.85 ^ 2 ≤ (2 + u) * u ^ 2 := by nlinarith only [h]
    linarith
  have hu0_gt : (0.618 : ℝ) < u₀ := by unfold u₀; linarith [sqrt5_gt]
  set D : ℝ → ℝ := fun v => F_fn ((2 + v) * v ^ 2) v - 2 * g (arcsinDeg (v / 2))
  have hmono : MonotoneOn D (Set.Icc u₀ 0.85) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u₀ 0.85)
    · intro v hv
      unfold D F_fn g cosDeg arcsinDeg radToDeg degToRad
      fun_prop
    · intro v hv; rw [interior_Icc] at hv
      have hv_pos : 0 < v := by linarith [hv.1]
      have hx_ge1 : 1 ≤ (2 + v) * v ^ 2 := by
        have h1 : (2 + u₀) * u₀ ^ 2 = 1 := by
          unfold u₀; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [
                h5]
        have hsq : u₀ ^ 2 ≤ v ^ 2 := by nlinarith only [hu0_gt, hv.1]
        nlinarith only [hv_pos, h1, hsq, hv.1]
      have hx_le21 : (2 + v) * v ^ 2 < 2.1 := by nlinarith only [hv_pos, hv.2]
      have hrad_pos : 0 < (2 + v) * v ^ 2 * (4 * (2 + v) - (2 + v) * v ^ 2) / 3 := by
          nlinarith only [hv_pos, hx_ge1, hx_le21]
      have hdF : DifferentiableAt ℝ (fun t => F_fn ((2 + t) * t ^ 2) t) v := by
        unfold F_fn
        have h1 : DifferentiableAt ℝ (fun t => (2 + t) * t ^ 2 * (4 * (2 + t) - (2 + t) * t ^ 2) / 3) v := by fun_prop
        have h2 := h1.sqrt (ne_of_gt hrad_pos)
        fun_prop (disch := exact ne_of_gt hrad_pos)
      have hdg : DifferentiableAt ℝ (fun t => 2 * g (arcsinDeg (t / 2))) v := by
        have h1 := (Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])).comp v ((hasDerivAt_id' v).div_const 2)
        have h2 := (h1.mul_const (180 : ℝ)).div_const Real.pi
        exact ((hasDerivAt_g (arcsinDeg (v / 2))).comp v h2).const_mul 2 |>.differentiableAt
      exact (hdF.sub hdg).differentiableWithinAt
    · intro v hv; rw [interior_Icc] at hv
      have hv_pos : 0 < v := by linarith [hv.1]
      set x := (2 + v) * v ^ 2
      set Y := 2 + v
      have hx_ge1 : 1 ≤ x := by
        have h1 : (2 + u₀) * u₀ ^ 2 = 1 := by
          unfold u₀; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [
                h5]
        have hsq : u₀ ^ 2 ≤ v ^ 2 := by nlinarith only [hu0_gt, hv.1]
        unfold x; nlinarith only [hv_pos, h1, hsq, hv.1]
      have hx_lt206 : x < 2.06 := by unfold x; nlinarith only [hv_pos, hv.2]
      have hrad_pos : 0 < x * (4 * Y - x) / 3 := by unfold x Y; nlinarith only [hv_pos, hx_ge1,
            hx_lt206]
      set B₀ := Real.sqrt (x * (4 * Y - x) / 3)
      have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hrad_pos
      have hB₀_lt : B₀ < 2.59 := by
        unfold B₀; rw [Real.sqrt_lt' (by norm_num)]
        have : x * (4 * Y - x) ≤ 20 := by unfold x Y; nlinarith only [hx_ge1, hx_lt206, hv.2]
        linarith
      have hdx : HasDerivAt (fun t : ℝ => (2 + t) * t ^ 2) (4 * v + 3 * v ^ 2) v := by
        have h := ((hasDerivAt_id' v).const_add 2).mul ((hasDerivAt_id' v).fun_pow 2)
        exact h.congr_deriv (by ring)
      have hd_rad : HasDerivAt (fun t : ℝ => (2 + t) * t ^ 2 * (4 * (2 + t) - (2 + t) * t ^ 2) / 3)
          (((2 * (2 * Y - x) * (4 * v + 3 * v ^ 2) + 4 * x)) / 3) v := by
        have h4Y : HasDerivAt (fun t : ℝ => 4 * (2 + t) - (2 + t) * t ^ 2) (4 - (4 * v + 3 * v ^ 2)) v := by
          have h := (((hasDerivAt_id' v).const_add 2).const_mul 4).fun_sub hdx
          exact h.congr_deriv (by ring)
        refine ((hdx.mul h4Y).div_const 3).congr_deriv ?_
        unfold x Y; ring
      have hdF : HasDerivAt (fun t => F_fn ((2 + t) * t ^ 2) t)
          ((100 * (2 * Y - x) / (3 * B₀) - 15) * (4 * v + 3 * v ^ 2) + 200 * x / (3 * B₀)) v := by
        unfold F_fn
        have h1 := ((hd_rad.sqrt (ne_of_gt hrad_pos)).sub_const 1).const_mul 100
        have h2 := (hdx.const_add 1).const_mul 15
        refine (h1.fun_sub h2).congr_deriv ?_
        unfold B₀ x Y; field_simp; ring
      have hdg : HasDerivAt (fun t => 2 * g (arcsinDeg (t / 2)))
          ((180 / Real.pi + 100 * b * (v / 2)) / Real.sqrt (1 - v ^ 2 / 4)) v := by
        have h1 := (Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])).comp v ((hasDerivAt_id' v).div_const 2)
        have h2 := (h1.mul_const (180 : ℝ)).div_const Real.pi
        have h3 := ((hasDerivAt_g (arcsinDeg (v / 2))).comp v h2).const_mul 2
        refine h3.congr_deriv ?_
        rw [sinDeg_arcsinDeg (by linarith [hv.1]) (by linarith [hv.2])]
        have hsq : 1 - (v / 2) ^ 2 = 1 - v ^ 2 / 4 := by ring
        rw [hsq]
        have hr : Real.sqrt (1 - v ^ 2 / 4) ≠ 0 := Real.sqrt_ne_zero'.mpr (by nlinarith only [
              hx_ge1, hv.2])
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      rw [(hdF.fun_sub hdg).deriv]
      have h2Yx : (3.17 : ℝ) < 2 * Y - x := by unfold Y; linarith [hv.1, hu0_gt, hx_lt206]
      have h43 : (3.61 : ℝ) < 4 * v + 3 * v ^ 2 := by nlinarith only [hv_pos, hx_ge1]
      have h3B : 3 * B₀ < 7.77 := by linarith
      have hterm1 : (40.7 : ℝ) < 100 * (2 * Y - x) / (3 * B₀) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hterm2 : (25.7 : ℝ) < 200 * x / (3 * B₀) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hdF_gt : (118.4 : ℝ) < (100 * (2 * Y - x) / (3 * B₀) - 15) * (4 * v + 3 * v ^ 2) + 200 * x / (3 * B₀) := by
        nlinarith only [h43, hterm1, hterm2]
      have hpi := pi_gt_314159
      have hb := b_lt
      have h180 : 180 / Real.pi < (57.3 : ℝ) := by rw [div_lt_iff₀ Real.pi_pos]; linarith
      have h100b : 100 * b * (v / 2) < (49.08 : ℝ) := by nlinarith only [hb, hv.2, b_pos]
      have hden : (0.905 : ℝ) < Real.sqrt (1 - v ^ 2 / 4) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hx_ge1, hx_lt206, h2Yx]
      have hdg_lt : (180 / Real.pi + 100 * b * (v / 2)) / Real.sqrt (1 - v ^ 2 / 4) < (117.6 : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hD0 : 0 ≤ D u₀ := by
    unfold D
    have h1 : (2 + u₀) * u₀ ^ 2 = 1 := by
      unfold u₀; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [h5]
    have hU : arcsinDeg (u₀ / 2) = 18 := by
      rw [show u₀ / 2 = sinDeg 18 by unfold u₀; rw [sinDeg_18]; ring, arcsinDeg_sinDeg (by norm_num) (by norm_num)]
    rw [h1, hU]; linarith [two_g_18_lt_F1_u0]
  have hm := hD0.trans (hmono ⟨le_rfl, by linarith⟩ ⟨hu0, le_of_lt hu_lt85⟩ hu0)
  unfold D at hm; linarith
private lemma F_fn_eq_W8 {T : ValidTri} (hx2 : T.x ≤ 2) (hy2 : 2 ≤ T.y) (hyz : T.y ≤ T.z) (hγ : T.γ ≤ 90) :
    F_fn T.x (min 1 (T.y - 2)) + 8 * (min 1 (T.z - 2) - min 1 (T.y - 2)) ≤
      100 * (B_heron T.x T.y T.z - 1) - (H T.x + H T.y + H T.z) := by
  set u := min 1 (T.y - 2)
  set w := min 1 (T.z - 2)
  set Y := 2 + u
  set Z := 2 + w
  have hu0 : 0 ≤ u := le_min zero_le_one (by linarith)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hw0 : 0 ≤ w := le_min zero_le_one (by linarith)
  have hw1 : w ≤ 1 := min_le_left _ _
  have huw : u ≤ w := min_le_min le_rfl (by linarith)
  have hY2 : 2 ≤ Y := by unfold Y; linarith
  have hY3 : Y ≤ 3 := by unfold Y; linarith
  have hHx : H T.x = 15 * (T.x - 1) := by unfold H; rw [min_eq_left (by linarith)]
  have hHy : H T.y = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hHz : H T.z = 15 := by unfold H; rw [min_eq_right (by linarith)]; ring
  have hHsum : H T.x + H T.y + H T.z = 15 * (1 + T.x) := by rw [hHx, hHy, hHz]; ring
  rw [hHsum]; unfold F_fn
  have hcos_nn : 0 ≤ cosDeg T.γ := by
    rw [← cosDeg_90]
    exact cosDeg_strictAntiOn.antitoneOn ⟨le_of_lt T.hγ_pos, by linarith⟩ ⟨by norm_num, by norm_num⟩ hγ
  have hz_le : T.z ≤ T.x + T.y := by
      nlinarith only [hcos_nn, T.hcos_γ, Real.sqrt_nonneg (T.x * T.y)]
  have hZ_le_z : Z ≤ T.z := by unfold Z w; linarith [min_le_right (1 : ℝ) (T.z - 2)]
  have hY_le_y : Y ≤ T.y := by unfold Y u; linarith [min_le_right (1 : ℝ) (T.y - 2)]
  have hB_cap : B_heron T.x Y Z ≤ B_heron T.x T.y T.z := by
    have step1 : B_heron T.x T.y Z ≤ B_heron T.x T.y T.z := by
      rw [B_heron_symm_xz T.x T.y Z, B_heron_symm_xz T.x T.y T.z]
      exact B_heron_le_of_x_le hZ_le_z (by linarith)
    have step2 : B_heron T.x Y Z ≤ B_heron T.x T.y Z := by
      rw [B_heron_symm_xy T.x Y Z, B_heron_symm_xy T.x T.y Z]
      apply B_heron_le_of_x_le hY_le_y
      by_cases hz3 : T.z ≤ 3
      · have : Z = T.z := by unfold Z w; rw [min_eq_right (by linarith)]; ring
        linarith [T.hx]
      · push Not at hz3
        have : Z = 3 := by unfold Z w; rw [min_eq_left (by linarith)]; ring
        linarith [T.hx, T.y_lt_four]
    exact step2.trans step1
  have hB_YY : B_heron T.x Y Y = Real.sqrt (T.x * (4 * Y - T.x) / 3) := by
    unfold B_heron
    rw [← Real.sqrt_div (by nlinarith only [hx2, hu0, T.hx])]
    congr 1; ring
  have hdiff_sq : B_heron T.x Y Z ^ 2 - B_heron T.x Y Y ^ 2 = (w - u) * (2 * T.x - (w - u)) / 3 := by
    unfold B_heron
    have h1 : 0 ≤ 4 * Y * Z - (Y + Z - T.x) ^ 2 := by
      have hYZ : (Z - Y) ^ 2 ≤ 1 := by unfold Y Z; nlinarith only [hw1, huw, hY2]
      nlinarith only [hx2, hw1, huw, hY2, T.hx]
    have h2 : 0 ≤ 4 * Y * Y - (Y + Y - T.x) ^ 2 := by nlinarith only [hx2, hu0, T.hx]
    rw [div_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt (by norm_num)]
    unfold Y Z; ring
  have hB_sum_le : B_heron T.x Y Z + B_heron T.x Y Y ≤ 2 * Real.sqrt (T.x * (12 - T.x) / 3) := by
    have h1 : B_heron T.x Y Z ≤ Real.sqrt (T.x * (12 - T.x) / 3) := by
      unfold B_heron
      have hnn : 0 ≤ 4 * Y * Z - (Y + Z - T.x) ^ 2 := by
        have hZ2 : 2 ≤ Z := by unfold Z; linarith only [hw0]
        have hZY : (Z - Y) ^ 2 ≤ 1 := by unfold Y Z; nlinarith only [hu0, hu1, hw0, hw1, huw]
        nlinarith only [T.hx, hx2, hY2, hZ2, hZY]
      rw [← Real.sqrt_div hnn]
      apply Real.sqrt_le_sqrt
      have hZ3' : Z ≤ 3 := by unfold Z; linarith only [hw1]
      nlinarith only [T.hx, hY3, hZ3', sq_nonneg (Z - Y)]
    have h2 : B_heron T.x Y Y ≤ Real.sqrt (T.x * (12 - T.x) / 3) := by
      rw [hB_YY]; apply Real.sqrt_le_sqrt; nlinarith only [T.hx, hY3]
    linarith only [h1, h2]
  have hB_sum_pos : 0 < B_heron T.x Y Z + B_heron T.x Y Y := by
    have h1 : 0 < B_heron T.x Y Y := by rw [hB_YY]; apply Real.sqrt_pos.mpr; nlinarith only [T.hx, hx2, hY2]
    have h2 : 0 ≤ B_heron T.x Y Z := by unfold B_heron; positivity
    linarith only [h1, h2]
  have h8_le : 8 * (w - u) ≤ 100 * (B_heron T.x Y Z - B_heron T.x Y Y) := by
    have hfactor : B_heron T.x Y Z - B_heron T.x Y Y =
        (w - u) * (2 * T.x - (w - u)) / (3 * (B_heron T.x Y Z + B_heron T.x Y Y)) := by
      rw [eq_div_iff (by linarith only [hB_sum_pos])]
      nlinarith only [hdiff_sq]
    rw [hfactor]
    have h2x1 : 2 * T.x - 1 ≤ 2 * T.x - (w - u) := by linarith only [hu0, hw1]
    have hnum : (w - u) * (2 * T.x - 1) ≤ (w - u) * (2 * T.x - (w - u)) :=
      mul_le_mul_of_nonneg_left h2x1 (by linarith only [huw])
    have hkey : 8 * (6 * Real.sqrt (T.x * (12 - T.x) / 3)) ≤ 100 * (2 * T.x - 1) := by
      have hsq_ineq : (48 * Real.sqrt (T.x * (12 - T.x) / 3)) ^ 2 ≤ (100 * (2 * T.x - 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith only [T.hx, hx2])]
        nlinarith only [T.hx, hx2]
      nlinarith only [hsq_ineq, Real.sqrt_nonneg (T.x * (12 - T.x) / 3), T.hx]
    have hmul := mul_le_mul_of_nonneg_left hkey (show 0 ≤ w - u by linarith only [huw])
    have hden_le : 3 * (B_heron T.x Y Z + B_heron T.x Y Y) ≤ 6 * Real.sqrt (T.x * (12 - T.x) / 3) := by
      linarith only [hB_sum_le]
    rw [mul_div_assoc', le_div_iff₀ (by linarith only [hB_sum_pos])]
    nlinarith only [hmul, hden_le, hnum, huw]
  linarith only [h8_le, hB_cap, hB_YY]
private lemma F_fn_conc_in_T {u : ℝ} (hu0 : 0 ≤ u) :
    ConcaveOn ℝ (Set.Icc 16 30) (fun v => F_fn (4 * (2 + u) * sinDeg v ^ 2) u) := by
  set Y := 2 + u
  have hY2 : 2 ≤ Y := by unfold Y; linarith
  have hF_in_T : ∀ v ∈ Set.Icc (16 : ℝ) 30,
      F_fn (4 * Y * sinDeg v ^ 2) u = 200 * Y / Real.sqrt 3 * sinDeg (2 * v) - 115 - 30 * Y * (1 - cosDeg (2 * v)) := by
    intro v hv
    unfold F_fn
    have hrad : 4 * Y * sinDeg v ^ 2 * (4 * Y - 4 * Y * sinDeg v ^ 2) / 3 =
        (2 * Y * sinDeg (2 * v) / Real.sqrt 3) ^ 2 := by
      have hsin2 : sinDeg (2 * v) = 2 * sinDeg v * cosDeg v := by
        unfold sinDeg cosDeg; rw [degToRad_mul, Real.sin_two_mul]
      have hsc := sinDeg_sq_add_cosDeg_sq v
      rw [hsin2, div_pow, Real.sq_sqrt (by norm_num)]
      have h1 : 1 - sinDeg v ^ 2 = cosDeg v ^ 2 := by linarith
      calc 4 * Y * sinDeg v ^ 2 * (4 * Y - 4 * Y * sinDeg v ^ 2) / 3
          = 16 * Y ^ 2 * sinDeg v ^ 2 * (1 - sinDeg v ^ 2) / 3 := by ring
        _ = 16 * Y ^ 2 * sinDeg v ^ 2 * cosDeg v ^ 2 / 3 := by rw [h1]
        _ = (2 * Y * (2 * sinDeg v * cosDeg v)) ^ 2 / 3 := by ring
    have hsin2_nn : 0 ≤ sinDeg (2 * v) := le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith [hv.1]) (by linarith [hv.2]))
    rw [hrad, Real.sqrt_sq (by positivity)]
    have hcos2 : 2 * sinDeg v ^ 2 = 1 - cosDeg (2 * v) := by
      unfold sinDeg cosDeg; rw [degToRad_mul, Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq (degToRad v)
    linear_combination -30 * Y * hcos2
  have hconc : ConcaveOn ℝ (Set.Icc 16 30)
      (fun v => 200 * Y / Real.sqrt 3 * sinDeg (2 * v) - 115 - 30 * Y * (1 - cosDeg (2 * v))) := by
    apply concaveOn_Icc_of_deriv2_nonpos
      (f' := fun v => 2 * (Real.pi / 180) * (200 * Y / Real.sqrt 3 * cosDeg (2 * v) - 30 * Y * sinDeg (2 * v)))
      (f'' := fun v => -(4 * (Real.pi / 180) ^ 2 * (200 * Y / Real.sqrt 3 * sinDeg (2 * v) + 30 * Y * cosDeg (2 * v))))
    · intro v _; unfold sinDeg cosDeg degToRad; fun_prop
    · intro v _
      have hs : HasDerivAt (fun t => sinDeg (2 * t)) (2 * (Real.pi / 180 * cosDeg (2 * v))) v :=
        ((hasDerivAt_sinDeg (2 * v)).comp v ((hasDerivAt_id' v).const_mul 2)).congr_deriv (by ring)
      have hc : HasDerivAt (fun t => cosDeg (2 * t)) (-(2 * (Real.pi / 180 * sinDeg (2 * v)))) v :=
        ((hasDerivAt_cosDeg (2 * v)).comp v ((hasDerivAt_id' v).const_mul 2)).congr_deriv (by ring)
      have h1 := (hs.const_mul (200 * Y / Real.sqrt 3)).sub_const 115
      have h2 := ((hasDerivAt_const v (1 : ℝ)).fun_sub hc).const_mul (30 * Y)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    · intro v _
      have hs : HasDerivAt (fun t => sinDeg (2 * t)) (2 * (Real.pi / 180 * cosDeg (2 * v))) v :=
        ((hasDerivAt_sinDeg (2 * v)).comp v ((hasDerivAt_id' v).const_mul 2)).congr_deriv (by ring)
      have hc : HasDerivAt (fun t => cosDeg (2 * t)) (-(2 * (Real.pi / 180 * sinDeg (2 * v)))) v :=
        ((hasDerivAt_cosDeg (2 * v)).comp v ((hasDerivAt_id' v).const_mul 2)).congr_deriv (by ring)
      have h := ((hc.const_mul (200 * Y / Real.sqrt 3)).fun_sub (hs.const_mul (30 * Y))).const_mul (2 * (Real.pi / 180))
      exact h.congr_deriv (by ring)
    · intro v hv
      have hs : 0 < sinDeg (2 * v) := sinDeg_pos_of_mem_Ioo (by linarith [hv.1]) (by linarith [hv.2])
      have hc : 0 < cosDeg (2 * v) := cosDeg_pos_of_mem_Ioo (by linarith [hv.1]) (by linarith [hv.2])
      exact neg_nonpos.mpr (by positivity)
  exact hconc.congr (fun v hv => (hF_in_T v hv).symm)
private lemma u_ge_u0_of_Tlo_le_U {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : arcsinDeg (1 / (2 * Real.sqrt (2 + u))) ≤ arcsinDeg (u / 2)) :
    (Real.sqrt 5 - 1) / 2 ≤ u := by
  by_contra hc; push Not at hc
  have hu0_eq : (2 + (Real.sqrt 5 - 1) / 2) * ((Real.sqrt 5 - 1) / 2) ^ 2 = 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [h5]
  have h1 : 1 / (2 * Real.sqrt (2 + u)) ≤ u / 2 := by
    have h2u : 0 < 2 + u := by linarith
    have hle1 : 1 / (2 * Real.sqrt (2 + u)) ≤ 1 := by
      have : 1 ≤ Real.sqrt (2 + u) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      rw [div_le_one (by positivity)]; linarith
    have hmono : sinDeg (arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) ≤ sinDeg (arcsinDeg (u / 2)) := by
      have hlo0 : 0 ≤ arcsinDeg (1 / (2 * Real.sqrt (2 + u))) := by
        unfold arcsinDeg radToDeg
        exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr (by positivity)) (by norm_num)) (le_of_lt Real.pi_pos)
      have hU30 : arcsinDeg (u / 2) ≤ 30 := by
        rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
      exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    rw [sinDeg_arcsinDeg (by linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt (2 + u)) by positivity]) hle1,
      sinDeg_arcsinDeg (by linarith) (by linarith)] at hmono
    exact hmono
  have h2u : 0 < 2 + u := by linarith
  have hsq : 1 ≤ Real.sqrt (2 + u) * u := by rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h1; linarith
  have hsq2 : 1 ≤ (2 + u) * u ^ 2 := by
    have := mul_self_le_mul_self zero_le_one hsq
    have hr : Real.sqrt (2 + u) * Real.sqrt (2 + u) = 2 + u := Real.mul_self_sqrt (by linarith)
    nlinarith only [this, hr]
  have hu0_pos : 0 < (Real.sqrt 5 - 1) / 2 := by linarith [sqrt5_gt]
  have hsq_lt : u ^ 2 < ((Real.sqrt 5 - 1) / 2) ^ 2 := by nlinarith only [hu0, hc, hu0_pos]
  nlinarith only [hu0_eq, hsq2, hc, hsq_lt, hu0_pos]
private lemma u_le_u0_of_U_lt_Tlo {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : arcsinDeg (u / 2) < arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) :
    u ≤ (Real.sqrt 5 - 1) / 2 := by
  by_contra hc; push Not at hc
  have hu0_eq : (2 + (Real.sqrt 5 - 1) / 2) * ((Real.sqrt 5 - 1) / 2) ^ 2 = 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [h5]
  have h2u : 0 < 2 + u := by linarith
  have hle1 : 1 / (2 * Real.sqrt (2 + u)) ≤ 1 := by
    have : 1 ≤ Real.sqrt (2 + u) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    rw [div_le_one (by positivity)]; linarith
  have h1 : u / 2 < 1 / (2 * Real.sqrt (2 + u)) := by
    have hU0 : 0 ≤ arcsinDeg (u / 2) := by
      unfold arcsinDeg radToDeg
      exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
    have hlo30 : arcsinDeg (1 / (2 * Real.sqrt (2 + u))) ≤ 30 := by
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      have : 1 ≤ Real.sqrt (2 + u) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
    have hmono : sinDeg (arcsinDeg (u / 2)) < sinDeg (arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) :=
      sinDeg_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
    rw [sinDeg_arcsinDeg (by linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt (2 + u)) by positivity]) hle1,
      sinDeg_arcsinDeg (by linarith) (by linarith)] at hmono
    exact hmono
  have hsq : Real.sqrt (2 + u) * u < 1 := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at h1; linarith
  have hsq2 : (2 + u) * u ^ 2 < 1 := by
    have := mul_self_lt_mul_self (by positivity) hsq
    have hr : Real.sqrt (2 + u) * Real.sqrt (2 + u) = 2 + u := Real.mul_self_sqrt (by linarith)
    nlinarith only [this, hr]
  have hu0_pos : 0 < (Real.sqrt 5 - 1) / 2 := by linarith [sqrt5_gt]
  have hsq_gt : ((Real.sqrt 5 - 1) / 2) ^ 2 < u ^ 2 := by nlinarith only [hc, hu0_pos]
  nlinarith only [hu0_eq, hsq2, hc, hsq_gt, hu0_pos]
private lemma cube_le_two_of_U_le_Thi {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : arcsinDeg (u / 2) ≤ arcsinDeg (Real.sqrt (1 / (2 * (2 + u))))) :
    (2 + u) * u ^ 2 ≤ 2 := by
  have hU0 : 0 ≤ arcsinDeg (u / 2) := by
    unfold arcsinDeg radToDeg
    exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hhi30 : arcsinDeg (Real.sqrt (1 / (2 * (2 + u)))) ≤ 30 := by
    rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin
      (by rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hmono : sinDeg (arcsinDeg (u / 2)) ≤ sinDeg (arcsinDeg (Real.sqrt (1 / (2 * (2 + u))))) :=
    sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  rw [sinDeg_arcsinDeg (by linarith) (by linarith),
    sinDeg_arcsinDeg (by linarith [Real.sqrt_nonneg (1 / (2 * (2 + u)))])
      (by rw [Real.sqrt_le_one, div_le_one (by linarith)]; linarith)] at hmono
  have hsq := mul_self_le_mul_self (by linarith) hmono
  have hr : Real.sqrt (1 / (2 * (2 + u))) * Real.sqrt (1 / (2 * (2 + u))) = 1 / (2 * (2 + u)) :=
    Real.mul_self_sqrt (by positivity)
  have hdiv : u ^ 2 / 4 ≤ 1 / (2 * (2 + u)) := by nlinarith only [hsq, hr]
  rw [div_le_div_iff₀ (by norm_num) (by linarith)] at hdiv
  linarith
private lemma facebound_12_U_le_T {x u w s t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hw1 : w ≤ 1) (huw : u ≤ w) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hs_le_U : s ≤ arcsinDeg (u / 2)) (ht_le_w : t ≤ arcsinDeg (w / 2))
    (hT_gt16 : 16 < arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (hT_le30 : arcsinDeg (Real.sqrt (x / (4 * (2 + u)))) ≤ 30)
    (ht_le_T : t ≤ arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (hUT : arcsinDeg (u / 2) ≤ arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (hx_eq_T : x = 4 * (2 + u) * sinDeg (arcsinDeg (Real.sqrt (x / (4 * (2 + u))))) ^ 2)
    (hT_lo_mem : arcsinDeg (1 / (2 * Real.sqrt (2 + u))) ∈ Set.Icc (16 : ℝ) 30)
    (hT_hi_mem : arcsinDeg (Real.sqrt (1 / (2 * (2 + u)))) ∈ Set.Icc (16 : ℝ) 30)
    (hT_ge_lo : arcsinDeg (1 / (2 * Real.sqrt (2 + u))) ≤ arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (hT_le_hi : arcsinDeg (Real.sqrt (x / (4 * (2 + u)))) ≤ arcsinDeg (Real.sqrt (1 / (2 * (2 + u)))))
    (hF_lo : F_fn (4 * (2 + u) * sinDeg (arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) ^ 2) u = F_fn 1 u)
    (hF_hi : F_fn (4 * (2 + u) * sinDeg (arcsinDeg (Real.sqrt (1 / (2 * (2 + u))))) ^ 2) u = F_fn 2 u) :
    gPos s + M_fn t ≤ F_fn x u + 8 * (w - u) := by
  set Y := 2 + u
  set U := arcsinDeg (u / 2)
  set Tang := arcsinDeg (Real.sqrt (x / (4 * Y)))
  set T_lo := arcsinDeg (1 / (2 * Real.sqrt Y))
  set T_hi := arcsinDeg (Real.sqrt (1 / (2 * Y)))
  have hY2 : 2 ≤ Y := by unfold Y; linarith
  have hU0 : 0 ≤ U := by
    unfold U arcsinDeg radToDeg
    exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hU30 : U ≤ 30 := by
    rw [← arcsinDeg_half]; unfold U arcsinDeg radToDeg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hF_conc_T : ConcaveOn ℝ (Set.Icc 16 30) (fun v => F_fn (4 * Y * sinDeg v ^ 2) u) := F_fn_conc_in_T hu0
  have hF_U : F_fn (4 * Y * sinDeg U ^ 2) u = F_fn ((2 + u) * u ^ 2) u := by
    congr 1; unfold U Y; rw [sinDeg_arcsinDeg (by linarith) (by linarith)]; ring
  have hgs : gPos s ≤ gPos U :=
    gPos_monoOn ⟨hs0, hs_le_U.trans (hU30.trans (by norm_num))⟩ ⟨hU0, hU30.trans (by norm_num)⟩ hs_le_U
  have hMt_bd : M_fn t - 8 * (w - u) ≤ max (M_fn U) (M_fn Tang - 8 * (2 * sinDeg Tang - u)) := by
    by_cases hwT : w ≤ 2 * sinDeg Tang
    · have h2s_le1 : 2 * sinDeg Tang ≤ 1 := by
        have : sinDeg Tang ≤ 1 / 2 := by
          rw [← sinDeg_30]
          exact sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hT_le30
        linarith
      have hconv : ConvexOn ℝ (Set.Icc u (2 * sinDeg Tang)) (fun v => M_fn (arcsinDeg (v / 2)) - 8 * (v - u)) := by
        have hsub := M_fn_arcsin_convexOn.subset (Set.Icc_subset_Icc hu0 h2s_le1) (convex_Icc u (2 * sinDeg Tang))
        have haff : ConvexOn ℝ (Set.Icc u (2 * sinDeg Tang)) (fun v : ℝ => -(8 * (v - u))) := by
          apply convexOn_Icc_of_deriv2_nonneg (f' := fun _ => -8) (f'' := fun _ => 0)
          · fun_prop
          · intro v _; exact (((hasDerivAt_id' v).sub_const u).const_mul 8).neg.congr_deriv (by ring)
          · intro v _; exact hasDerivAt_const v _
          · intro _ _; exact le_rfl
        refine (hsub.add haff).congr ?_
        intro v _; simp only [Pi.add_apply]; ring
      have hw_arc0 : 0 ≤ arcsinDeg (w / 2) := by
        unfold arcsinDeg radToDeg
        exact div_nonneg (mul_nonneg (Real.arcsin_nonneg.mpr (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
      have hw_arc30 : arcsinDeg (w / 2) ≤ 30 := by
        rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
      have hMt_le : M_fn t ≤ M_fn (arcsinDeg (w / 2)) :=
        M_fn_monoOn ⟨ht0, ht_le_T.trans hT_le30⟩ ⟨hw_arc0, hw_arc30⟩ ht_le_w
      have hmax := convexOn_Icc_max hconv
        (show M_fn (arcsinDeg (u / 2)) - 8 * (u - u) ≤ max (M_fn U) (M_fn Tang - 8 * (2 * sinDeg Tang - u)) by
          simp only [sub_self, mul_zero, sub_zero]; exact le_max_left _ _)
        (show M_fn (arcsinDeg (2 * sinDeg Tang / 2)) - 8 * (2 * sinDeg Tang - u) ≤ max (M_fn U) (M_fn Tang - 8 * (2 * sinDeg Tang - u)) by
          rw [show 2 * sinDeg Tang / 2 = sinDeg Tang by ring, arcsinDeg_sinDeg (by linarith) (by linarith)]
          exact le_max_right _ _)
        ⟨huw, hwT⟩
      linarith
    · push Not at hwT
      have hMt_le : M_fn t ≤ M_fn Tang :=
        M_fn_monoOn ⟨ht0, ht_le_T.trans hT_le30⟩ ⟨by linarith, hT_le30⟩ ht_le_T
      exact le_trans (by linarith) (le_max_right _ _)
  set L_end := max T_lo U
  have hL_le : L_end ≤ Tang := max_le hT_ge_lo hUT
  have hL_hi : L_end ≤ T_hi := hL_le.trans hT_le_hi
  have hsub : Set.Icc L_end T_hi ⊆ Set.Icc 16 30 :=
    Set.Icc_subset_Icc (hT_lo_mem.1.trans (le_max_left _ _)) hT_hi_mem.2
  have hF_sub := hF_conc_T.subset hsub (convex_Icc L_end T_hi)
  have he1 : gPos U + M_fn U ≤ F_fn x u := by
    rw [hx_eq_T]
    refine concaveOn_Icc_min hF_sub ?_ ?_ ⟨hL_le, hT_le_hi⟩
    · by_cases hLU : T_lo ≤ U
      · unfold L_end; rw [max_eq_right hLU, hF_U]
        have hu0_le := u_ge_u0_of_Tlo_le_U hu0 hu1 hLU
        have hx_le2 := cube_le_two_of_U_le_Thi hu0 hu1 ((le_max_right T_lo U).trans hL_hi)
        have hTU := F_fn_at_TU hu0_le hx_le2
        have hU16 : 16 ≤ U := hT_lo_mem.1.trans hLU
        have hgU_nn : 0 ≤ g U := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hU16)))
        rw [M_fn_eq_g_of_ge16 hU16 hU30]; unfold gPos; rw [max_eq_right hgU_nn]; linarith
      · push Not at hLU
        unfold L_end; rw [max_eq_left (le_of_lt hLU), hF_lo]
        exact (F_fn_at_1_lo hu0 (u_le_u0_of_U_lt_Tlo hu0 hu1 hLU)).1
    · rw [hF_hi]
      have h1 : gPos U ≤ 45 * u := gPos_arcsin_le_45_mul hu0 hu1
      have h2 : M_fn U ≤ 45 := M_fn_le_45 hU0 hU30
      linarith [F_fn_at_2 ⟨hu0, hu1⟩]
  have he2 : gPos U + M_fn Tang - 8 * (2 * sinDeg Tang - u) ≤ F_fn x u := by
    have hψ_conv : ConvexOn ℝ (Set.Icc L_end T_hi) (fun v => g v - 16 * sinDeg v) := by
      apply (convexOn_Icc_of_deriv2_nonneg
        (f' := fun t => 1 + (Real.pi / 180) * (100 * b * sinDeg t - 16 * cosDeg t))
        (f'' := fun t => (Real.pi / 180) ^ 2 * (100 * b * cosDeg t + 16 * sinDeg t))
        (fun t _ => ((hasDerivAt_g t).fun_sub ((hasDerivAt_sinDeg t).const_mul 16)).continuousAt.continuousWithinAt)
        (fun t _ => ((hasDerivAt_g t).fun_sub ((hasDerivAt_sinDeg t).const_mul 16)).congr_deriv (by ring))
        (fun t _ => ((((hasDerivAt_sinDeg t).const_mul (100 * b)).fun_sub ((hasDerivAt_cosDeg t).const_mul 16)).const_mul (Real.pi / 180) |>.const_add 1).congr_deriv (by ring))
        (fun t ht => by
          have hs : 0 ≤ sinDeg t := le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
          have hc : 0 ≤ cosDeg t := le_of_lt (cosDeg_pos_of_mem_Ioo (by linarith [ht.1]) (by linarith [ht.2]))
          have hb := b_pos; positivity)).subset hsub (convex_Icc L_end T_hi)
    have hconc := hF_sub.add (hψ_conv.add (convexOn_const (gPos U + 8 * u) (convex_Icc L_end T_hi))).neg
    have hm : 0 ≤ F_fn (4 * Y * sinDeg Tang ^ 2) u + -((g Tang - 16 * sinDeg Tang) + (gPos U + 8 * u)) := by
      refine concaveOn_Icc_min hconc ?_ ?_ ⟨hL_le, hT_le_hi⟩
      · simp only [Pi.add_apply, Pi.neg_apply]
        by_cases hLU : T_lo ≤ U
        · unfold L_end; rw [max_eq_right hLU, hF_U]
          have hsinU : 2 * sinDeg U = u := by unfold U; rw [sinDeg_arcsinDeg (by linarith) (by linarith)]; ring
          have hu0_le := u_ge_u0_of_Tlo_le_U hu0 hu1 hLU
          have hx_le2 := cube_le_two_of_U_le_Thi hu0 hu1 ((le_max_right T_lo U).trans hL_hi)
          have hU16 : 16 ≤ U := hT_lo_mem.1.trans hLU
          have hgU_nn : 0 ≤ g U := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hU16)))
          unfold gPos; rw [max_eq_right hgU_nn]
          linarith [F_fn_at_TU hu0_le hx_le2]
        · push Not at hLU
          unfold L_end; rw [max_eq_left (le_of_lt hLU), hF_lo]
          have h1 := (F_fn_at_1_lo hu0 (u_le_u0_of_U_lt_Tlo hu0 hu1 hLU)).2
          have hsin_lo : sinDeg T_lo = 1 / (2 * Real.sqrt Y) := by
            unfold T_lo; rw [sinDeg_arcsinDeg (by linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt Y) by positivity])
              (by have : 1 ≤ Real.sqrt Y := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
                  rw [div_le_one (by positivity)]; linarith)]
          rw [hsin_lo]; rw [M_fn_eq_g_of_ge16 hT_lo_mem.1 hT_lo_mem.2] at h1
          have h16 : 16 * (1 / (2 * Real.sqrt Y)) = 8 * (1 / Real.sqrt Y) := by ring
          unfold T_lo Y U at *; linarith
      · simp only [Pi.add_apply, Pi.neg_apply]
        rw [hF_hi]
        have h1 : gPos U ≤ 45 * u := gPos_arcsin_le_45_mul hu0 hu1
        have h2 : g T_hi ≤ 45 := by rw [← g_thirty]; exact g_monoOn ⟨by linarith [hT_hi_mem.1], by linarith [hT_hi_mem.2]⟩ ⟨by norm_num, by norm_num⟩ hT_hi_mem.2
        have h3 : u ≤ 2 * sinDeg T_hi := by
          have hle : sinDeg U ≤ sinDeg T_hi :=
            sinDeg_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [hT_hi_mem.1], by linarith [hT_hi_mem.2]⟩
              ((le_max_right _ _).trans hL_hi)
          have : sinDeg U = u / 2 := by unfold U; rw [sinDeg_arcsinDeg (by linarith) (by linarith)]
          linarith
        linarith [F_fn_at_2 ⟨hu0, hu1⟩]
    rw [hx_eq_T, M_fn_eq_g_of_ge16 (le_of_lt hT_gt16) hT_le30]
    linarith
  have hmax_le : max (M_fn U) (M_fn Tang - 8 * (2 * sinDeg Tang - u)) ≤ F_fn x u - gPos U :=
    max_le (by linarith) (by linarith)
  linarith
private lemma facebound_12_T_lt_U {x u s t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hs_le_U : s ≤ arcsinDeg (u / 2))
    (hT_gt16 : 16 < arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (hT_le30 : arcsinDeg (Real.sqrt (x / (4 * (2 + u)))) ≤ 30)
    (hst_le : s + t ≤ 2 * arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (ht_le_T : t ≤ arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (hUT : arcsinDeg (Real.sqrt (x / (4 * (2 + u)))) < arcsinDeg (u / 2))
    (hx_eq_T : x = 4 * (2 + u) * sinDeg (arcsinDeg (Real.sqrt (x / (4 * (2 + u))))) ^ 2)
    (hT_lo_mem : arcsinDeg (1 / (2 * Real.sqrt (2 + u))) ∈ Set.Icc (16 : ℝ) 30)
    (hT_hi_mem : arcsinDeg (Real.sqrt (1 / (2 * (2 + u)))) ∈ Set.Icc (16 : ℝ) 30)
    (hT_ge_lo : arcsinDeg (1 / (2 * Real.sqrt (2 + u))) ≤ arcsinDeg (Real.sqrt (x / (4 * (2 + u)))))
    (hT_le_hi : arcsinDeg (Real.sqrt (x / (4 * (2 + u)))) ≤ arcsinDeg (Real.sqrt (1 / (2 * (2 + u)))))
    (hF_lo : F_fn (4 * (2 + u) * sinDeg (arcsinDeg (1 / (2 * Real.sqrt (2 + u)))) ^ 2) u = F_fn 1 u)
    (hF_hi : F_fn (4 * (2 + u) * sinDeg (arcsinDeg (Real.sqrt (1 / (2 * (2 + u))))) ^ 2) u = F_fn 2 u) :
    gPos s + M_fn t ≤ F_fn x u := by
  set Y := 2 + u
  set U := arcsinDeg (u / 2)
  set Tang := arcsinDeg (Real.sqrt (x / (4 * Y)))
  set T_lo := arcsinDeg (1 / (2 * Real.sqrt Y))
  set T_hi := arcsinDeg (Real.sqrt (1 / (2 * Y)))
  have hY2 : 2 ≤ Y := by unfold Y; linarith
  have hU30 : U ≤ 30 := by
    rw [← arcsinDeg_half]; unfold U arcsinDeg radToDeg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hF_conc_T : ConcaveOn ℝ (Set.Icc 16 30) (fun v => F_fn (4 * Y * sinDeg v ^ 2) u) := F_fn_conc_in_T hu0
  have hF_U : F_fn (4 * Y * sinDeg U ^ 2) u = F_fn ((2 + u) * u ^ 2) u := by
    congr 1; unfold U Y; rw [sinDeg_arcsinDeg (by linarith) (by linarith)]; ring
  have hMT : M_fn Tang = g Tang := M_fn_eq_g_of_ge16 (le_of_lt hT_gt16) hT_le30
  have hgs_Mt : gPos s + M_fn t ≤ max (2 * g Tang) (g U + M_fn (2 * Tang - U)) := by
    by_cases hsT : s ≤ Tang
    · have h1 : gPos s ≤ g Tang := by
        have hnn : 0 ≤ g Tang := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (le_of_lt hT_gt16))))
        have := gPos_monoOn ⟨hs0, (hsT.trans hT_le30).trans (by norm_num)⟩ ⟨by linarith, hT_le30.trans (by norm_num)⟩ hsT
        unfold gPos at this; rw [max_eq_right hnn] at this; exact this
      have h2 : M_fn t ≤ g Tang := by
        rw [← hMT]; exact M_fn_monoOn ⟨ht0, ht_le_T.trans hT_le30⟩ ⟨by linarith, hT_le30⟩ ht_le_T
      exact le_trans (by linarith) (le_max_left _ _)
    · push Not at hsT
      have ht_le_2Ts : t ≤ 2 * Tang - s := by linarith
      have hMt_le : M_fn t ≤ M_fn (2 * Tang - s) :=
        M_fn_monoOn ⟨ht0, ht_le_T.trans hT_le30⟩ ⟨by linarith, by linarith⟩ ht_le_2Ts
      have hgs_eq : gPos s = g s := by
        have hnn : 0 ≤ g s := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith))))
        unfold gPos; exact max_eq_right hnn
      have hconv : ConvexOn ℝ (Set.Icc Tang U) (fun v => g v + M_fn (2 * Tang - v)) := by
        have hg_c := g_convexOn.subset (Set.Icc_subset_Icc (by linarith) (hU30.trans (by norm_num))) (convex_Icc Tang U)
        have hM_c : ConvexOn ℝ (Set.Icc Tang U) (fun v => M_fn (2 * Tang - v)) := by
          refine ⟨convex_Icc Tang U, ?_⟩
          intro a' ha' b' hb' p q hp hq hpq
          have heq : 2 * Tang - (p • a' + q • b') = p • (2 * Tang - a') + q • (2 * Tang - b') := by
            simp only [smul_eq_mul]; nlinarith only [hT_le30, hpq]
          dsimp only; rw [heq]
          exact M_fn_convexOn.2 ⟨by linarith [ha'.2], by linarith [ha'.1]⟩ ⟨by linarith [hb'.2], by linarith [hb'.1]⟩ hp hq hpq
        exact hg_c.add hM_c
      have hmax := convexOn_Icc_max hconv
        (show g Tang + M_fn (2 * Tang - Tang) ≤ max (2 * g Tang) (g U + M_fn (2 * Tang - U)) by
          rw [show 2 * Tang - Tang = Tang by ring, hMT]; exact le_trans (by linarith) (le_max_left _ _))
        (le_max_right _ _) ⟨le_of_lt hsT, hs_le_U⟩
      rw [hgs_eq]; linarith
  set R_end := min T_hi U
  have hT_le_R : Tang ≤ R_end := le_min hT_le_hi (le_of_lt hUT)
  have hlo_le_R : T_lo ≤ R_end := hT_ge_lo.trans hT_le_R
  have hsub : Set.Icc T_lo R_end ⊆ Set.Icc 16 30 :=
    Set.Icc_subset_Icc hT_lo_mem.1 ((min_le_left _ _).trans hT_hi_mem.2)
  have hF_sub := hF_conc_T.subset hsub (convex_Icc T_lo R_end)
  have hu_ge_u0 : (Real.sqrt 5 - 1) / 2 ≤ u :=
    u_ge_u0_of_Tlo_le_U hu0 hu1 (hT_ge_lo.trans (le_of_lt hUT))
  have he1 : 2 * g Tang ≤ F_fn x u := by
    have hconv := (g_convexOn.subset (hsub.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))) (convex_Icc T_lo R_end)).smul (show (0 : ℝ) ≤ 2 by norm_num)
    have hconc := hF_sub.add hconv.neg
    have hm : 0 ≤ F_fn (4 * Y * sinDeg Tang ^ 2) u + -(2 * g Tang) := by
      refine concaveOn_Icc_min hconc ?_ ?_ ⟨hT_ge_lo, hT_le_R⟩
      · simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul]
        rw [hF_lo]; linarith [(F_fn_at_1_hi hu_ge_u0 hu1).1]
      · simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul]
        by_cases hRU : T_hi ≤ U
        · unfold R_end; rw [min_eq_left hRU, hF_hi]
          have h1 : g T_hi ≤ g U := g_monoOn ⟨by linarith [hT_hi_mem.1], by linarith [hT_hi_mem.2]⟩ ⟨by linarith, by linarith⟩ hRU
          have h2 : g U ≤ 45 * u := by
            have hnn : 0 ≤ g U := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith))))
            have := gPos_arcsin_le_45_mul hu0 hu1; unfold gPos at this; rw [max_eq_right hnn] at this; exact this
          have h3 : g T_hi ≤ 45 := by rw [← g_thirty]; exact g_monoOn ⟨by linarith [hT_hi_mem.1], by linarith [hT_hi_mem.2]⟩ ⟨by norm_num, by norm_num⟩ hT_hi_mem.2
          linarith [F_fn_at_2 ⟨hu0, hu1⟩]
        · push Not at hRU
          unfold R_end; rw [min_eq_right (le_of_lt hRU), hF_U]
          linarith [F_fn_at_TU hu_ge_u0 (cube_le_two_of_U_le_Thi hu0 hu1 (le_of_lt hRU))]
    rw [hx_eq_T]; linarith
  have he2 : g U + M_fn (2 * Tang - U) ≤ F_fn x u := by
    have hM_c : ConvexOn ℝ (Set.Icc T_lo R_end) (fun v => M_fn (2 * v - U)) := by
      refine ⟨convex_Icc T_lo R_end, ?_⟩
      intro a' ha' b' hb' p q hp hq hpq
      have heq : 2 * (p • a' + q • b') - U = p • (2 * a' - U) + q • (2 * b' - U) := by
        simp only [smul_eq_mul]; nlinarith only [hU30, hpq]
      dsimp only; rw [heq]
      exact M_fn_convexOn.2 ⟨by linarith [hT_lo_mem.1, ha'.1], by linarith [ha'.2, min_le_right T_hi U]⟩
        ⟨by linarith [hT_lo_mem.1, hb'.1], by linarith [hb'.2, min_le_right T_hi U]⟩ hp hq hpq
    have hconc := hF_sub.add (hM_c.add (convexOn_const (g U) (convex_Icc T_lo R_end))).neg
    have hm : 0 ≤ F_fn (4 * Y * sinDeg Tang ^ 2) u + -(M_fn (2 * Tang - U) + g U) := by
      refine concaveOn_Icc_min hconc ?_ ?_ ⟨hT_ge_lo, hT_le_R⟩
      · simp only [Pi.add_apply, Pi.neg_apply]
        rw [hF_lo]; linarith [(F_fn_at_1_hi hu_ge_u0 hu1).2]
      · simp only [Pi.add_apply, Pi.neg_apply]
        by_cases hRU : T_hi ≤ U
        · unfold R_end; rw [min_eq_left hRU, hF_hi]
          have h1 : g U ≤ 45 * u := by
            have hnn : 0 ≤ g U := le_of_lt (lt_trans (by norm_num) (lt_of_lt_of_le g_16_gt_10 (g_monoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith))))
            have := gPos_arcsin_le_45_mul hu0 hu1; unfold gPos at this; rw [max_eq_right hnn] at this; exact this
          have h2 : M_fn (2 * T_hi - U) ≤ 45 := M_fn_le_45 (by linarith [hT_hi_mem.1]) (by linarith [hT_hi_mem.2])
          linarith [F_fn_at_2 ⟨hu0, hu1⟩]
        · push Not at hRU
          unfold R_end; rw [min_eq_right (le_of_lt hRU), hF_U, show 2 * U - U = U by ring, M_fn_eq_g_of_ge16 (by linarith) hU30]
          linarith [F_fn_at_TU hu_ge_u0 (cube_le_two_of_U_le_Thi hu0 hu1 (le_of_lt hRU))]
    rw [hx_eq_T]; linarith
  have hmax_le : max (2 * g Tang) (g U + M_fn (2 * Tang - U)) ≤ F_fn x u := max_le he1 he2
  linarith
private lemma facebound_nonobtuse_12_yz2 {T : ValidTri} (hxy : T.x ≤ T.y) (hyz : T.y ≤ T.z)
    (hx2 : T.x ≤ 2) (hy2 : 2 ≤ T.y) (hγ : T.γ ≤ 90)
    {a₁ a₂ a₃ : ℝ}
    (hq₁ : a₂ + a₃ - 2 * a₁ ≤ 2) (hq₂ : a₃ + a₁ - 2 * a₂ ≤ 2) (hq₃ : a₁ + a₂ - 2 * a₃ ≤ 2) :
    (a₁ * (60 - T.α) + a₂ * (60 - T.β) + a₃ * (60 - T.γ))
      + (1 - max (a₂ + a₃ - 2 * a₁) 0) * H T.x
      + (1 - max (a₃ + a₁ - 2 * a₂) 0) * H T.y
      + (1 - max (a₁ + a₂ - 2 * a₃) 0) * H T.z
      + p T.x T.α + p T.y T.β + p T.z T.γ ≤
    100 * (B_heron T.x T.y T.z - 1) := by
  have hW5_gen := L_sub_Hsum_le_W5 (H₁ := H T.x) (H₂ := H T.y) (H₃ := H T.z) T.hsum hq₁ hq₂ hq₃
  have hW7 := W5_le_W7 hxy hyz hy2 hγ
  have hαβ : T.α ≤ T.β := T.angle_le_of_side_le hxy
  have hβγ : T.β ≤ T.γ := T.angle_le_of_side_le_yz hyz
  have hpx : p T.x T.α = 0 := p_eq_zero_of_le_two hx2 (hαβ.trans (hβγ.trans hγ))
  set u := min 1 (T.y - 2)
  set w := min 1 (T.z - 2)
  set Y := 2 + u
  set U := arcsinDeg (u / 2)
  set Tang := arcsinDeg (Real.sqrt (T.x / (4 * Y)))
  have hu0 : 0 ≤ u := le_min zero_le_one (by linarith)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hw0 : 0 ≤ w := le_min zero_le_one (by linarith)
  have hw1 : w ≤ 1 := min_le_left _ _
  have huw : u ≤ w := min_le_min le_rfl (by linarith)
  have hY2 : 2 ≤ Y := by unfold Y; linarith
  have hY3 : Y ≤ 3 := by unfold Y; linarith
  have hU0 : 0 ≤ U := by
    rw [← arcsinDeg_zero]; unfold U arcsinDeg radToDeg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hU30 : U ≤ 30 := by
    rw [← arcsinDeg_half]; unfold U arcsinDeg radToDeg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos)
  have hT_gt16 : 16 < Tang := by
    have h1 : sinDeg 16 < Real.sqrt (T.x / (4 * Y)) := by
      have h12 : 1 / 12 ≤ T.x / (4 * Y) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith only [hY3, T.hx]
      have hsq : 1 / Real.sqrt 12 ≤ Real.sqrt (T.x / (4 * Y)) := by
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]; exact Real.sqrt_le_sqrt h12
      exact lt_of_lt_of_le sinDeg_16_lt hsq
    rw [← arcsinDeg_sinDeg (t := 16) (by norm_num) (by norm_num)]
    unfold Tang arcsinDeg radToDeg
    have hle1 : Real.sqrt (T.x / (4 * Y)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by linarith)]; linarith
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Real.arcsin_lt_arcsin (by linarith [sinDeg_pos_of_mem_Ioo (t := 16) (by norm_num) (by norm_num)]) h1 hle1) (by norm_num)) Real.pi_pos
  have hT_le30 : Tang ≤ 30 := by
    rw [← arcsinDeg_half]; unfold Tang arcsinDeg radToDeg
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply Real.arcsin_le_arcsin
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; linarith
  have hα_le_2T : T.α ≤ 2 * Tang := by
    have hcos_eq : cosDeg T.α = 1 - 2 * sinDeg (T.α / 2) ^ 2 := by
      unfold cosDeg sinDeg
      rw [show degToRad T.α = 2 * degToRad (T.α / 2) by unfold degToRad; ring, Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq (degToRad (T.α / 2))
    have hx_ge : 4 * Real.sqrt (T.y * T.z) * sinDeg (T.α / 2) ^ 2 ≤ T.x := by
      have h1 : T.x = (Real.sqrt T.z - Real.sqrt T.y) ^ 2 + 4 * Real.sqrt (T.y * T.z) * sinDeg (T.α / 2) ^ 2 := by
        rw [T.hcos_α, hcos_eq, sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
          Real.sqrt_mul (by linarith)]
        ring
      nlinarith only [h1]
    have hY_le_yz : Y ≤ Real.sqrt (T.y * T.z) := by
      rw [Real.le_sqrt (by linarith) (by nlinarith only [hyz, hy2])]
      have hYy : Y ≤ T.y := by unfold Y u; linarith [min_le_right (1 : ℝ) (T.y - 2)]
      nlinarith only [hyz, hY2, hYy]
    have hsin_le : sinDeg (T.α / 2) ≤ Real.sqrt (T.x / (4 * Y)) := by
      have hs0 : 0 ≤ sinDeg (T.α / 2) := le_of_lt (sinDeg_pos_of_mem_Ioo (by linarith [T.hα_pos]) (by linarith [T.α_lt_120]))
      rw [Real.le_sqrt hs0 (div_nonneg (by linarith [T.hx]) (by linarith)), le_div_iff₀ (by linarith)]
      nlinarith only [hx_ge, hY_le_yz]
    have hle : T.α / 2 ≤ Tang := by
      rw [← arcsinDeg_sinDeg (t := T.α / 2) (by linarith [T.hα_pos]) (by linarith [T.α_lt_120])]
      unfold Tang arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin hsin_le) (by norm_num)) (le_of_lt Real.pi_pos)
    linarith
  set r := 90 - T.γ
  have hr0 : 0 ≤ r := by unfold r; linarith
  have hr_le_T : r ≤ Tang := by unfold r; linarith [T.hsum]
  set s := min (90 - T.β) U
  set t := min r (arcsinDeg (w / 2))
  have hs0 : 0 ≤ s := le_min (by linarith) hU0
  have ht0 : 0 ≤ t := le_min hr0 (by
    rw [← arcsinDeg_zero]; unfold arcsinDeg radToDeg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin (by linarith)) (by norm_num)) (le_of_lt Real.pi_pos))
  have hst_le : s + t ≤ 2 * Tang := by
    have : s ≤ 90 - T.β := min_le_left _ _
    have : t ≤ r := min_le_left _ _
    unfold r at *; linarith [T.hsum]
  have ht_le_T : t ≤ Tang := (min_le_left _ _).trans hr_le_T
  have hp_sum_le : p T.y T.β + p T.z T.γ + max (10 - 2 * r / 3) 0 ≤ gPos s + M_fn t := by
    have hpy_eq : p T.y T.β = gPos s := by
      unfold p; rw [if_neg (not_lt.mpr (hβγ.trans hγ))]
      have : min 1 (max (T.y - 2) 0) = u := by unfold u; rw [max_eq_left (by linarith)]
      rw [this]
    have hpz_eq : p T.z T.γ = gPos t := by
      unfold p; rw [if_neg (not_lt.mpr hγ)]
      have : min 1 (max (T.z - 2) 0) = w := by unfold w; rw [max_eq_left (by linarith)]
      rw [this]
    rw [hpy_eq, hpz_eq]
    have htr : t ≤ r := min_le_left _ _
    have hmax : max (10 - 2 * r / 3) 0 ≤ max (10 - 2 * t / 3) 0 := max_le_max (by linarith) le_rfl
    have hMt : gPos t + max (10 - 2 * t / 3) 0 ≤ M_fn t := le_max_right 10 _
    linarith
  have hW8 : F_fn T.x u + 8 * (w - u) ≤ 100 * (B_heron T.x T.y T.z - 1) - (H T.x + H T.y + H T.z) :=
    F_fn_eq_W8 hx2 hy2 hyz hγ
  have hx_eq_T : T.x = 4 * Y * sinDeg Tang ^ 2 := by
    unfold Tang
    rw [sinDeg_arcsinDeg (by linarith [Real.sqrt_nonneg (T.x / (4 * Y))])
      (by rw [Real.sqrt_le_one, div_le_one (by linarith)]; linarith),
      Real.sq_sqrt (div_nonneg (by linarith [T.hx]) (by linarith))]
    field_simp
  have hF_conc_T : ConcaveOn ℝ (Set.Icc 16 30) (fun v => F_fn (4 * Y * sinDeg v ^ 2) u) :=
    F_fn_conc_in_T hu0
  set T_lo := arcsinDeg (1 / (2 * Real.sqrt Y))
  set T_hi := arcsinDeg (Real.sqrt (1 / (2 * Y)))
  have hT_lo_mem : T_lo ∈ Set.Icc (16 : ℝ) 30 := by
    constructor
    · have h1 : sinDeg 16 ≤ 1 / (2 * Real.sqrt Y) := by
        have : Real.sqrt 12 = 2 * Real.sqrt 3 := by
          rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        have : Real.sqrt Y ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hY3
        exact (le_of_lt sinDeg_16_lt).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
      rw [← arcsinDeg_sinDeg (t := 16) (by norm_num) (by norm_num)]
      unfold T_lo arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h1) (by norm_num)) (le_of_lt Real.pi_pos)
    · rw [← arcsinDeg_half]; unfold T_lo arcsinDeg radToDeg
      apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      apply Real.arcsin_le_arcsin
      have : 1 ≤ Real.sqrt Y := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hT_hi_mem : T_hi ∈ Set.Icc (16 : ℝ) 30 := by
    constructor
    · have h1 : sinDeg 16 ≤ Real.sqrt (1 / (2 * Y)) := by
        have h12 : 1 / 12 ≤ 1 / (2 * Y) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have hsq : 1 / Real.sqrt 12 ≤ Real.sqrt (1 / (2 * Y)) := by
          have h112 : 1 / Real.sqrt 12 = Real.sqrt (1 / 12) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
          rw [h112]; exact Real.sqrt_le_sqrt h12
        exact (le_of_lt sinDeg_16_lt).trans hsq
      rw [← arcsinDeg_sinDeg (t := 16) (by norm_num) (by norm_num)]
      unfold T_hi arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h1) (by norm_num)) (le_of_lt Real.pi_pos)
    · rw [← arcsinDeg_half]; unfold T_hi arcsinDeg radToDeg
      apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      apply Real.arcsin_le_arcsin
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; linarith
  have hT_ge_lo : T_lo ≤ Tang := by
    unfold T_lo Tang arcsinDeg radToDeg
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply Real.arcsin_le_arcsin
    have h1 : 1 / (2 * Real.sqrt Y) = Real.sqrt (1 / (4 * Y)) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [h1]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right T.hx (by linarith))
  have hT_le_hi : Tang ≤ T_hi := by
    unfold T_hi Tang arcsinDeg radToDeg
    apply div_le_div_of_nonneg_right _ (le_of_lt Real.pi_pos)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply Real.arcsin_le_arcsin
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hx2, hu0]
  have hF_lo : F_fn (4 * Y * sinDeg T_lo ^ 2) u = F_fn 1 u := by
    congr 1; unfold T_lo
    rw [sinDeg_arcsinDeg (by linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt Y) by positivity])
      (by have : 1 ≤ Real.sqrt Y := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          rw [div_le_one (by positivity)]; linarith),
      div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]
    field_simp; norm_num
  have hF_hi : F_fn (4 * Y * sinDeg T_hi ^ 2) u = F_fn 2 u := by
    congr 1; unfold T_hi
    rw [sinDeg_arcsinDeg (by linarith [Real.sqrt_nonneg (1 / (2 * Y))])
      (by rw [Real.sqrt_le_one, div_le_one (by linarith)]; linarith),
      Real.sq_sqrt (by positivity)]
    field_simp; ring
  have hF_U : U ∈ Set.Icc T_lo T_hi → F_fn (4 * Y * sinDeg U ^ 2) u = F_fn ((2 + u) * u ^ 2) u := by
    intro _; congr 1; unfold U Y
    rw [sinDeg_arcsinDeg (by linarith) (by linarith)]; ring
  have hmain : gPos s + M_fn t ≤ F_fn T.x u + 8 * (w - u) := by
    by_cases hUT : U ≤ Tang
    · exact facebound_12_U_le_T hu0 hu1 hw1 huw hs0 ht0 (min_le_right _ _) (min_le_right _ _)
        hT_gt16 hT_le30 ht_le_T hUT hx_eq_T hT_lo_mem hT_hi_mem hT_ge_lo hT_le_hi hF_lo hF_hi
    · push Not at hUT
      have h := facebound_12_T_lt_U hu0 hu1 hs0 ht0 (min_le_right _ _) hT_gt16 hT_le30 hst_le ht_le_T hUT
        hx_eq_T hT_lo_mem hT_hi_mem hT_ge_lo hT_le_hi hF_lo hF_hi
      linarith
  rw [hpx]; linarith
private lemma facebound_ordered {T : ValidTri} (hxy : T.x ≤ T.y) (hyz : T.y ≤ T.z)
    {a₁ a₂ a₃ : ℝ}
    (hq₁ : a₂ + a₃ - 2 * a₁ ≤ 2) (hq₂ : a₃ + a₁ - 2 * a₂ ≤ 2) (hq₃ : a₁ + a₂ - 2 * a₃ ≤ 2) :
    (a₁ * (60 - T.α) + a₂ * (60 - T.β) + a₃ * (60 - T.γ))
      + (1 - max (a₂ + a₃ - 2 * a₁) 0) * H T.x
      + (1 - max (a₃ + a₁ - 2 * a₂) 0) * H T.y
      + (1 - max (a₁ + a₂ - 2 * a₃) 0) * H T.z
      + p T.x T.α + p T.y T.β + p T.z T.γ ≤
    100 * (B_heron T.x T.y T.z - 1) := by
  by_cases hγ : 90 ≤ T.γ
  · exact facebound_obtuse hxy hyz hγ hq₁ hq₂ hq₃
  · push Not at hγ
    by_cases hy2 : T.y ≤ 2
    · exact facebound_nonobtuse_yle2 hxy hyz hy2 (le_of_lt hγ) hq₁ hq₂ hq₃
    · push Not at hy2
      by_cases hx2 : 2 ≤ T.x
      · exact facebound_nonobtuse_xge2 hxy hyz hx2 (le_of_lt hγ) hq₁ hq₂ hq₃
      · push Not at hx2
        exact facebound_nonobtuse_12_yz2 hxy hyz (le_of_lt hx2) (le_of_lt hy2) (le_of_lt hγ) hq₁ hq₂ hq₃
private def ValidTri.swapXY (T : ValidTri) : ValidTri where
  x := T.y; y := T.x; z := T.z; α := T.β; β := T.α; γ := T.γ
  hx := T.hy; hy := T.hx; hz := T.hz
  hα_pos := T.hβ_pos; hβ_pos := T.hα_pos; hγ_pos := T.hγ_pos
  hsum := by linarith [T.hsum]
  hcos_α := by rw [mul_comm T.x T.z, add_comm T.x T.z]; exact T.hcos_β
  hcos_β := by rw [mul_comm T.z T.y, add_comm T.z T.y]; exact T.hcos_α
  hcos_γ := by rw [mul_comm T.y T.x, add_comm T.y T.x]; exact T.hcos_γ
  hcirc_α := T.hcirc_β; hcirc_β := T.hcirc_α; hcirc_γ := T.hcirc_γ
private def ValidTri.swapYZ (T : ValidTri) : ValidTri where
  x := T.x; y := T.z; z := T.y; α := T.α; β := T.γ; γ := T.β
  hx := T.hx; hy := T.hz; hz := T.hy
  hα_pos := T.hα_pos; hβ_pos := T.hγ_pos; hγ_pos := T.hβ_pos
  hsum := by linarith [T.hsum]
  hcos_α := by rw [mul_comm T.z T.y, add_comm T.z T.y]; exact T.hcos_α
  hcos_β := by rw [mul_comm T.y T.x, add_comm T.y T.x]; exact T.hcos_γ
  hcos_γ := by rw [mul_comm T.x T.z, add_comm T.x T.z]; exact T.hcos_β
  hcirc_α := T.hcirc_α; hcirc_β := T.hcirc_γ; hcirc_γ := T.hcirc_β
theorem facebound (T : ValidTri) {a₁ a₂ a₃ : ℝ}
    (hq₁ : a₂ + a₃ - 2 * a₁ ≤ 2) (hq₂ : a₃ + a₁ - 2 * a₂ ≤ 2) (hq₃ : a₁ + a₂ - 2 * a₃ ≤ 2) :
    (a₁ * (60 - T.α) + a₂ * (60 - T.β) + a₃ * (60 - T.γ))
      + (1 - max (a₂ + a₃ - 2 * a₁) 0) * H T.x
      + (1 - max (a₃ + a₁ - 2 * a₂) 0) * H T.y
      + (1 - max (a₁ + a₂ - 2 * a₃) 0) * H T.z
      + p T.x T.α + p T.y T.β + p T.z T.γ ≤
    100 * (B_heron T.x T.y T.z - 1) := by
  have hswapXY : ∀ (S : ValidTri) (b₁ b₂ b₃ : ℝ),
      (b₂ + b₃ - 2 * b₁ ≤ 2) → (b₃ + b₁ - 2 * b₂ ≤ 2) → (b₁ + b₂ - 2 * b₃ ≤ 2) →
      S.y ≤ S.x → S.x ≤ S.z →
      (b₁ * (60 - S.α) + b₂ * (60 - S.β) + b₃ * (60 - S.γ))
        + (1 - max (b₂ + b₃ - 2 * b₁) 0) * H S.x
        + (1 - max (b₃ + b₁ - 2 * b₂) 0) * H S.y
        + (1 - max (b₁ + b₂ - 2 * b₃) 0) * H S.z
        + p S.x S.α + p S.y S.β + p S.z S.γ ≤
      100 * (B_heron S.x S.y S.z - 1) := by
    intro S b₁ b₂ b₃ h1 h2 h3 hyx hxz
    have h := facebound_ordered (T := S.swapXY) hyx hxz (a₁ := b₂) (a₂ := b₁) (a₃ := b₃) (by linarith) (by linarith) (by linarith)
    simp only [ValidTri.swapXY] at h
    rw [B_heron_symm_xy] at h
    have e1 : b₁ + b₃ - 2 * b₂ = b₃ + b₁ - 2 * b₂ := by ring
    have e2 : b₃ + b₂ - 2 * b₁ = b₂ + b₃ - 2 * b₁ := by ring
    have e3 : b₂ + b₁ - 2 * b₃ = b₁ + b₂ - 2 * b₃ := by ring
    rw [e1, e2, e3] at h; linarith
  rcases le_total T.x T.y with hxy | hyx
  · rcases le_total T.y T.z with hyz | hzy
    · exact facebound_ordered hxy hyz hq₁ hq₂ hq₃
    · rcases le_total T.x T.z with hxz | hzx
      · have h := facebound_ordered (T := T.swapYZ) hxz hzy (a₁ := a₁) (a₂ := a₃) (a₃ := a₂) (by linarith) (by linarith) (by linarith)
        simp only [ValidTri.swapYZ] at h; rw [B_heron_symm_yz] at h
        have e1 : a₃ + a₂ - 2 * a₁ = a₂ + a₃ - 2 * a₁ := by ring
        have e2 : a₂ + a₁ - 2 * a₃ = a₁ + a₂ - 2 * a₃ := by ring
        have e3 : a₁ + a₃ - 2 * a₂ = a₃ + a₁ - 2 * a₂ := by ring
        rw [e1, e2, e3] at h; linarith
      · have h := hswapXY T.swapYZ a₁ a₃ a₂ (by linarith) (by linarith) (by linarith) hzx hxy
        simp only [ValidTri.swapYZ] at h; rw [B_heron_symm_yz] at h
        have e1 : a₃ + a₂ - 2 * a₁ = a₂ + a₃ - 2 * a₁ := by ring
        have e2 : a₂ + a₁ - 2 * a₃ = a₁ + a₂ - 2 * a₃ := by ring
        have e3 : a₁ + a₃ - 2 * a₂ = a₃ + a₁ - 2 * a₂ := by ring
        rw [e1, e2, e3] at h; linarith
  · rcases le_total T.x T.z with hxz | hzx
    · exact hswapXY T a₁ a₂ a₃ hq₁ hq₂ hq₃ hyx hxz
    · rcases le_total T.y T.z with hyz | hzy
      · have h' := facebound_ordered (T := T.swapXY.swapYZ) hyz hzx (a₁ := a₂) (a₂ := a₃) (a₃ := a₁) (by linarith) (by linarith) (by linarith)
        simp only [ValidTri.swapXY, ValidTri.swapYZ] at h'
        rw [B_heron_symm_yz, B_heron_symm_xy] at h'
        linarith
      · have h' := hswapXY T.swapXY.swapYZ a₂ a₃ a₁ (by linarith) (by linarith) (by linarith) hzy hyx
        simp only [ValidTri.swapXY, ValidTri.swapYZ] at h'
        rw [B_heron_symm_yz, B_heron_symm_xy] at h'
        linarith
theorem facebound_zero_weights (T : ValidTri) :
    p T.x T.α + p T.y T.β + p T.z T.γ ≤ 100 * (B_heron T.x T.y T.z - 1) := by
  have h := facebound T (a₁ := 0) (a₂ := 0) (a₃ := 0) (by norm_num) (by norm_num) (by norm_num)
  have hHx : 0 ≤ H T.x := by unfold H; exact mul_nonneg (by norm_num) (le_min (by linarith [T.hx]) zero_le_one)
  have hHy : 0 ≤ H T.y := by unfold H; exact mul_nonneg (by norm_num) (le_min (by linarith [T.hy]) zero_le_one)
  have hHz : 0 ≤ H T.z := by unfold H; exact mul_nonneg (by norm_num) (le_min (by linarith [T.hz]) zero_le_one)
  norm_num at h
  linarith
end ErdosOler.M1
end

open ErdosOler.M1

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1
  intro patch L V B
  refine ⟨p, ?_⟩
  intro W x y z a b d T
  obtain ⟨⟨hx,ha,cx,sx⟩,⟨hy,hb,cy,sy⟩,⟨hz,hd,cz,sz⟩,sum⟩ := id T
  let X : ValidTri := ⟨y,z,x,b,d,a,hy,hz,hx,hb,hd,ha,by linarith,cy,cz,cx,sy,sz,sx⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact abs_p_le (le_of_lt X.γ_lt_120) X.obtuse_opp_ge
  · rintro u v m n h ⟨⟨hu,hm,cu,su⟩,⟨hv,hn,cv,sv⟩,⟨_,hh,ch,sh⟩,s⟩ he
    let U : ValidTri := ⟨u,v,x,m,n,h,hu,hv,hx,hm,hn,hh,s,cu,cv,ch,su,sv,sh⟩
    exact p_delaunay_nonneg he (le_of_lt X.γ_lt_120) (le_of_lt U.γ_lt_120)
      X.obtuse_opp_ge U.obtuse_opp_ge
  · intro i j k hi hj hk
    let A : ValidTri := ⟨x,y,z,a,b,d,hx,hy,hz,ha,hb,hd,sum,cx,cy,cz,sx,sy,sz⟩
    have h := facebound A hi hj hk
    change (i*(60-A.α)+(1-max (j+k-2*i) 0)*H A.x+p A.x A.α) +
      (j*(60-A.β)+(1-max (k+i-2*j) 0)*H A.y+p A.y A.β) +
      (k*(60-A.γ)+(1-max (i+j-2*k) 0)*H A.z+p A.z A.γ) ≤ 100*(B_heron A.x A.y A.z-1)
    linarith only [h]
  · intro b₁ d₁ D shape
    exact patch z x y a b d b₁ d₁ D T shape
