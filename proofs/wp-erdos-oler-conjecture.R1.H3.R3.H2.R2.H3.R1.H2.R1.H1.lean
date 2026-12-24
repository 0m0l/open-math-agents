import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1
import Mathlib
/-!
# Erdős–Oler – three ears around a Delaunay triangle

Extracted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
The original argument follows Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The underlying disk geometry also draws on open-math-agents PR 269695.
Decomposition and adapter proofs by Codex (gpt-6). No new result is claimed.
-/
def EOBound : Prop :=
  let s := fun t : ℝ => Real.sin (t * Real.pi / 180)
  let c := fun t : ℝ => Real.cos (t * Real.pi / 180) / s t
  let f := fun a x : ℝ =>
    let t := min 120 (min (180-a) (2*(Real.arcsin (Real.sqrt x/2)*180/Real.pi)))
    4/3*(t-60)-100*(2/Real.sqrt 3*s t-1)
  ∀ a b d x y z : ℝ, a+b+d = 180 → a ∈ Set.Icc 30 120 → b ∈ Set.Icc 30 120 →
    d ∈ Set.Icc 30 120 → x ∈ Set.Icc 1 (4*s a^2) → y ∈ Set.Icc 1 (4*s b^2) →
    z ∈ Set.Icc 1 (4*s d^2) →
    f a x+f b y+f d z ≤ 100*(1/Real.sqrt 3*(x*c a+y*c b+z*c d)-1)+40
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
private lemma rad_le_tan' {u : ℝ} (hu0 : 0 ≤ u) (hu : u < Real.pi / 2) :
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
      rw [sub_nonneg, one_le_div hpos]; exact hle
  have h0 : f 0 = 0 := by simp [f]
  have hle := hmono ⟨le_rfl, by positivity⟩ ⟨hu0, hu⟩ hu0
  rw [h0] at hle; unfold f at hle; linarith
lemma base_angle_dev_bound {T : ValidTri} (hγ1 : 60 ≤ T.γ) :
    |T.α - (180 - T.γ) / 2| ≤ (90 * Real.sqrt 3 / Real.pi) * (Real.sqrt T.x * Real.sqrt T.y - 1) := by
  set r := Real.sqrt T.x
  set s := Real.sqrt T.y
  have hr1 : 1 ≤ r := by unfold r; rw [Real.le_sqrt (by norm_num) (by linarith [T.hx])]; linarith [T.hx]
  have hs1 : 1 ≤ s := by unfold s; rw [Real.le_sqrt (by norm_num) (by linarith [T.hy])]; linarith [T.hy]
  set l := |(T.β - T.α) / 2|
  have hdev_eq : |T.α - (180 - T.γ) / 2| = l := by
    unfold l
    have : T.α - (180 - T.γ) / 2 = -((T.β - T.α) / 2) := by linarith [T.hsum]
    rw [this, abs_neg]
  rw [hdev_eq]
  have hsine : r * sinDeg T.β = s * sinDeg T.α := by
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
    unfold r s; nlinarith only [heq, hrz]
  set mid := (T.α + T.β) / 2
  have hmid : mid = 90 - T.γ / 2 := by unfold mid; linarith [T.hsum]
  set d_ang := (T.β - T.α) / 2
  have hsin_sub : sinDeg T.β - sinDeg T.α = 2 * cosDeg mid * sinDeg d_ang := by
    have h1 : T.β = mid + d_ang := by unfold mid d_ang; ring
    have h2 : T.α = mid - d_ang := by unfold mid d_ang; ring
    rw [h1, h2]
    unfold sinDeg cosDeg
    rw [degToRad_add, degToRad_sub, Real.sin_add, Real.sin_sub]; ring
  have hsin_add : sinDeg T.β + sinDeg T.α = 2 * sinDeg mid * cosDeg d_ang := by
    have h1 : T.β = mid + d_ang := by unfold mid d_ang; ring
    have h2 : T.α = mid - d_ang := by unfold mid d_ang; ring
    rw [h1, h2]
    unfold sinDeg cosDeg
    rw [degToRad_add, degToRad_sub, Real.sin_add, Real.sin_sub]; ring
  have hl_lt : l < 45 := by
    unfold l; rw [abs_lt]; constructor <;> linarith [T.α_gt_30, T.β_gt_30, T.hsum]
  have hsin_α_pos : 0 < sinDeg T.α := sinDeg_pos_of_mem_Ioo T.hα_pos (by linarith [T.α_lt_120])
  have hsin_β_pos : 0 < sinDeg T.β := sinDeg_pos_of_mem_Ioo T.hβ_pos (by linarith [T.β_lt_120])
  have hsin_m_pos : 0 < sinDeg mid := sinDeg_pos_of_mem_Ioo (by linarith [T.γ_lt_120]) (by linarith)
  have hcos_m_pos : 0 < cosDeg mid := cosDeg_pos_of_mem_Ioo (by linarith [T.γ_lt_120]) (by linarith)
  have hcos_d_pos : 0 < cosDeg ((T.β - T.α) / 2) :=
    cosDeg_pos_of_mem_Ioo (by linarith [T.α_gt_30, T.β_gt_30, T.hsum]) (by linarith [T.α_gt_30, T.β_gt_30, T.hsum])
  have hratio : (sinDeg T.β - sinDeg T.α) / (sinDeg T.β + sinDeg T.α) = (s - r) / (s + r) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; nlinarith only [hsine]
  have htan_abs : tanDeg l = (sinDeg mid / cosDeg mid) * (|s - r| / (s + r)) := by
    have h1 : sinDeg d_ang / cosDeg d_ang =
        (sinDeg mid / cosDeg mid) * ((s - r) / (s + r)) := by
      rw [← hratio, hsin_sub, hsin_add]
      have hc := ne_of_gt hcos_m_pos; have hs' := ne_of_gt hsin_m_pos; have hcd : cosDeg d_ang ≠ 0 := ne_of_gt hcos_d_pos
      field_simp
    have h2 : |sinDeg ((T.β - T.α) / 2) / cosDeg ((T.β - T.α) / 2)| = tanDeg l := by
      unfold tanDeg l
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_d_pos]
      change |sinDeg ((T.β - T.α) / 2)| / cosDeg ((T.β - T.α) / 2) =
        sinDeg |(T.β - T.α) / 2| / cosDeg |(T.β - T.α) / 2|
      rcases le_total 0 ((T.β - T.α) / 2) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by
          rcases eq_or_lt_of_le hpos with h0 | hlt
          · rw [← h0, sinDeg_zero]
          · exact le_of_lt (sinDeg_pos_of_mem_Ioo hlt (by linarith [T.α_gt_30, T.β_gt_30, T.hsum])))]
      · rw [abs_of_nonpos hneg]
        have hsn : sinDeg (-((T.β - T.α) / 2)) = -sinDeg ((T.β - T.α) / 2) := by
          unfold sinDeg degToRad; rw [neg_mul, neg_div, Real.sin_neg]
        have hcn : cosDeg (-((T.β - T.α) / 2)) = cosDeg ((T.β - T.α) / 2) := by
          unfold cosDeg degToRad; rw [neg_mul, neg_div, Real.cos_neg]
        rw [hsn, hcn, abs_of_nonpos (by
          have : 0 ≤ sinDeg (-((T.β - T.α) / 2)) := by
            rcases eq_or_lt_of_le (neg_nonneg.mpr hneg) with h0 | hlt
            · rw [← h0, sinDeg_zero]
            · exact le_of_lt (sinDeg_pos_of_mem_Ioo hlt (by linarith [T.α_gt_30, T.β_gt_30, T.hsum]))
          linarith)]
    rw [← h2, h1, abs_mul, abs_div, abs_div, abs_of_pos hsin_m_pos, abs_of_pos hcos_m_pos,
      abs_of_pos (show 0 < s + r by linarith)]
  have hcot_le : sinDeg mid / cosDeg mid ≤ Real.sqrt 3 := by
    rw [hmid, sinDeg_90_sub, cosDeg_90_sub]
    have hcos_le : cosDeg (T.γ / 2) ≤ Real.sqrt 3 / 2 := by
      rw [← cosDeg_30]
      exact cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith [T.γ_lt_120]⟩ (by linarith)
    have hsin_ge : 1 / 2 ≤ sinDeg (T.γ / 2) := by
      rw [← sinDeg_30]
      exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith [T.γ_lt_120]⟩ (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hcos_le, hsin_ge, sqrt3_gt]
  have hsr_le : |s - r| / (s + r) ≤ (r * s - 1) / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    rcases le_total r s with hrs | hsr
    · rw [abs_of_nonneg (by linarith)]
      nlinarith only [hr1, sq_nonneg (s - 1),
            mul_nonneg (show 0 ≤ r - 1 by linarith) (show 0 ≤ s - 1 by linarith)]
    · rw [abs_of_nonpos (by linarith)]
      nlinarith only [hs1, sq_nonneg (r - 1),
            mul_nonneg (show 0 ≤ r - 1 by linarith) (show 0 ≤ s - 1 by linarith)]
  have hrad : degToRad l ≤ tanDeg l :=
    rad_le_tan' (by unfold degToRad l; positivity) (by unfold degToRad; nlinarith only [hl_lt,
          Real.pi_pos])
  have htan_le : tanDeg l ≤ Real.sqrt 3 * ((r * s - 1) / 2) := by
    rw [htan_abs]
    have hnn : 0 ≤ |s - r| / (s + r) := div_nonneg (abs_nonneg _) (by linarith)
    have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith only [hcot_le, hsr_le, hnn, h3]
  unfold degToRad at hrad
  have hpi := Real.pi_pos
  have hcomb : l * Real.pi / 180 ≤ Real.sqrt 3 * ((r * s - 1) / 2) := hrad.trans htan_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
  linarith
theorem quad_eq_Q4 {T : ValidTri} (hγ : 60 ≤ T.γ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 / 3) :
    100 * (b * sinDeg T.γ - 1) + t * (T.γ - 60) / 2 ≤
      100 * (B_heron T.x T.y T.z - 1) - t * (T.α - 60) - p T.x T.α - p T.y T.β := by
  set r := Real.sqrt T.x
  set s := Real.sqrt T.y
  have hr1 : 1 ≤ r := by unfold r; rw [Real.le_sqrt (by norm_num) (by linarith [T.hx])]; linarith [T.hx]
  have hs1 : 1 ≤ s := by unfold s; rw [Real.le_sqrt (by norm_num) (by linarith [T.hy])]; linarith [T.hy]
  have hB : B_heron T.x T.y T.z = b * (r * s) * sinDeg T.γ := by
    rw [T.B_heron_eq_xy_sinγ, Real.sqrt_mul (by linarith [T.hx])]
  have hbsin : 1 ≤ b * sinDeg T.γ := by
    have hsin : Real.sqrt 3 / 2 ≤ sinDeg T.γ := by
      by_cases h90 : T.γ ≤ 90
      · rw [← sinDeg_60]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h90⟩ hγ
      · push Not at h90
        rw [← sinDeg_180_sub T.γ, ← sinDeg_60]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [T.γ_lt_120], by linarith⟩ (by linarith [T.γ_lt_120])
    unfold b; have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp
    nlinarith only [hsin, this, show (0 : ℝ) < 2 / Real.sqrt 3 by positivity]
  have hdev := base_angle_dev_bound hγ
  have h90 : 90 * Real.sqrt 3 / Real.pi < (50 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith [sqrt3_lt, pi_gt_314159]
  have ht_dev : t * (T.α - (180 - T.γ) / 2) ≤ 34 * (r * s - 1) := by
    have h1 : T.α - (180 - T.γ) / 2 ≤ (90 * Real.sqrt 3 / Real.pi) * (r * s - 1) :=
      (le_abs_self _).trans hdev
    have hrs0 : 0 ≤ r * s - 1 := by nlinarith only [hr1, hs1]
    have h2 : (90 * Real.sqrt 3 / Real.pi) * (r * s - 1) ≤ 50 * (r * s - 1) := by nlinarith only [
          h90, hrs0]
    have h3 : t * (T.α - (180 - T.γ) / 2) ≤ t * (50 * (r * s - 1)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) ht0
    nlinarith only [ht0, ht, h1, hrs0, h2]
  have hα90 : T.α ≤ 90 := by linarith [T.β_gt_30, T.hsum]
  have hβ90 : T.β ≤ 90 := by linarith [T.α_gt_30, T.hsum]
  have hpx : p T.x T.α ≤ 62 * (r - 1) := by
    have h := boundary_p_le_62 hr1 (by linarith [T.α_lt_120]) (fun h => absurd h (not_lt.mpr hα90))
    unfold p_hat at h; rw [Real.sq_sqrt (by linarith [T.hx])] at h
    exact (le_abs_self _).trans h
  have hpy : p T.y T.β ≤ 62 * (s - 1) := by
    have h := boundary_p_le_62 hs1 (by linarith [T.β_lt_120]) (fun h => absurd h (not_lt.mpr hβ90))
    unfold p_hat at h; rw [Real.sq_sqrt (by linarith [T.hy])] at h
    exact (le_abs_self _).trans h
  have hrs_lin : (r - 1) + (s - 1) ≤ r * s - 1 := by nlinarith only [hr1, hs1]
  have harea_inc : 100 * (r * s - 1) ≤ 100 * (B_heron T.x T.y T.z - b * sinDeg T.γ) := by
    rw [hB]
    have : B_heron T.x T.y T.z = b * (r * s) * sinDeg T.γ := hB
    nlinarith only [hr1, hs1, hbsin, hrs_lin]
  have htid : t * (T.α - 60) + t * (T.γ - 60) / 2 = t * (T.α - (180 - T.γ) / 2) := by ring
  linarith
end ErdosOler.M1
end
section
/-!
Direct estimate for a short ear of a vacancy. Argument by Codex (gpt-6)
using the analytic definitions of drdedge/erdos-oler-lean, Claude Code.
This avoids the general weighted-face optimization.
-/
namespace ErdosOler.M1
open Real Set

private lemma ear_chord {l r x m c : ℝ} (hl : 0 ≤ l) (hr : r ≤ 90)
    (a : m*l+c ≤ sinDeg l) (b' : m*r+c ≤ sinDeg r)
    (hx : x ∈ Icc l r) : m*x+c ≤ sinDeg x := by
  let f : ℝ → ℝ := fun y => sinDeg y - (m*y+c)
  have h : ConcaveOn ℝ (Icc l r) f := by
    apply concaveOn_Icc_of_deriv2_nonpos
      (f' := fun y => Real.pi / 180 * cosDeg y - m)
      (f'' := fun y => -(Real.pi / 180 * (Real.pi / 180 * sinDeg y)))
    · intro y _; unfold f sinDeg degToRad; fun_prop
    · intro y _
      have hd := ((hasDerivAt_id' y).const_mul m).add_const c
      exact ((hasDerivAt_sinDeg y).fun_sub hd).congr_deriv (by ring)
    · intro y _
      exact (((hasDerivAt_cosDeg y).const_mul (Real.pi / 180)).sub_const m).congr_deriv (by ring)
    · intro y hy
      have : 0 < sinDeg y := sinDeg_pos_of_mem_Ioo (by linarith [hy.1]) (by linarith [hy.2])
      exact neg_nonpos.mpr (by positivity)
  exact sub_nonneg.mp (concaveOn_Icc_min h (sub_nonneg.mpr a) (sub_nonneg.mpr b') hx)

private lemma ear_p {a x : ℝ} (ha : a ≤ 90) :
    p x a ≤ 3/2 * (90-a) := by
  by_cases hs : a ≤ 60
  · have h := abs_p_le (x := x) (θ := a) (by linarith) (fun h => by linarith)
    linarith [le_abs_self (p x a), min_le_left (1:ℝ) (max (x-2) 0)]
  let t := 90-a
  have ht : 0 ≤ t := sub_nonneg.mpr ha
  have ht' : t ≤ 30 := by unfold t; linarith
  have h := gPos_convexOn.2 (show (0:ℝ) ∈ Icc 0 90 from ⟨le_rfl,by norm_num⟩)
    (show (30:ℝ) ∈ Icc 0 90 from ⟨by norm_num,by norm_num⟩)
    (show 0 ≤ 1-t/30 by linarith) (show 0 ≤ t/30 by linarith) (by ring)
  simp only [smul_eq_mul, gPos_zero, gPos_thirty, show (1-t/30)*0+t/30*30 = t by ring] at h
  have har : 0 ≤ arcsinDeg (min 1 (max (x-2) 0)/2) := by
    unfold arcsinDeg radToDeg
    have := Real.arcsin_nonneg.mpr (show 0 ≤ min 1 (max (x-2) 0)/2 by
      exact div_nonneg (le_min zero_le_one (le_max_right _ _)) (by norm_num))
    positivity
  unfold p; rw [if_neg (not_lt.mpr ha)]
  apply le_trans _ (show gPos t ≤ 3/2 * (90-a) by unfold t at *; linarith)
  exact gPos_monoOn ⟨le_min ht har, (min_le_left _ _).trans (by linarith : t ≤ 90)⟩
    ⟨ht,by linarith⟩ (min_le_left _ _)

private def earSwap (T : ValidTri) : ValidTri where
  x := T.y; y := T.x; z := T.z; α := T.β; β := T.α; γ := T.γ
  hx := T.hy; hy := T.hx; hz := T.hz
  hα_pos := T.hβ_pos; hβ_pos := T.hα_pos; hγ_pos := T.hγ_pos
  hsum := by linarith [T.hsum]
  hcos_α := by rw [mul_comm T.x T.z, add_comm T.x T.z]; exact T.hcos_β
  hcos_β := by rw [mul_comm T.z T.y, add_comm T.z T.y]; exact T.hcos_α
  hcos_γ := by rw [mul_comm T.y T.x, add_comm T.y T.x]; exact T.hcos_γ
  hcirc_α := T.hcirc_β; hcirc_β := T.hcirc_α; hcirc_γ := T.hcirc_γ

private lemma ear_ordered (T : ValidTri) (hg : T.γ ≤ 60) (hy : T.y ≤ T.x) :
    4/3*(T.γ-60) + (p T.x T.α + p T.y T.β) ≤ 100*(B_heron T.x T.y T.z-1) := by
  have ha : T.β ≤ T.α := (earSwap T).angle_le_of_side_le hy
  have h60 : 60 ≤ T.α := by linarith [T.hsum]
  let U : ValidTri := ⟨T.y,T.z,T.x,T.β,T.γ,T.α,T.hy,T.hz,T.hx,T.hβ_pos,T.hγ_pos,T.hα_pos,
    by linarith [T.hsum],T.hcos_β,T.hcos_γ,T.hcos_α,T.hcirc_β,T.hcirc_γ,T.hcirc_α⟩
  have hs : 1 ≤ b * sinDeg T.α := by
    have hi : Real.sqrt 3 / 2 ≤ sinDeg T.α := by
      rw [← sinDeg_60]
      by_cases h90 : T.α ≤ 90
      · exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num,by norm_num⟩ ⟨by linarith,h90⟩ h60
      · rw [← sinDeg_180_sub T.α]
        exact sinDeg_strictMonoOn.monotoneOn ⟨by norm_num,by norm_num⟩
          ⟨by linarith [T.α_lt_120],by linarith⟩ (by linarith [T.α_lt_120])
    have he : b * (Real.sqrt 3 / 2) = 1 := by unfold b; field_simp
    exact he ▸ mul_le_mul_of_nonneg_left hi b_pos.le
  have hB : B_heron U.x U.y U.z = B_heron T.x T.y T.z := by
    change B_heron T.y T.z T.x = _
    unfold B_heron; congr 1; congr 1; ring
  have hpx : p T.x T.α ≤ 0 → 4/3*(T.γ-60)+(p T.x T.α+p T.y T.β) ≤
      100*(B_heron T.x T.y T.z-1) := by
    intro hp
    have h := quad_eq_Q4 (T := U) h60 (t := 0) le_rfl (by norm_num)
    rw [hB] at h
    have hz : 0 ≤ p T.z T.γ := by
      unfold p; rw [if_neg (by linarith : ¬ T.γ > 90)]; exact gPos_nonneg _
    dsimp only [U] at h
    linarith
  by_cases hob : 90 < T.α
  · apply hpx; unfold p; rw [if_pos hob]; exact neg_nonpos.mpr (gPos_nonneg _)
  have hx : T.α ≤ 90 := le_of_not_gt hob
  by_cases hsmall : T.x ≤ 2
  · exact hpx (p_eq_zero_of_le_two hsmall hx).le
  by_cases hshort : T.y ≤ 2
  · rw [p_eq_zero_of_le_two hshort (ha.trans hx)]
    have hcos : (90-T.α)/60 ≤ cosDeg T.α := by
      rw [← sinDeg_90_sub]
      have h := ear_chord (l:=0) (r:=30) (x:=90-T.α) (m:=1/60) (c:=0)
        le_rfl (by norm_num) (by norm_num [sinDeg_zero]) (by norm_num [sinDeg_30])
        ⟨by linarith,by linarith⟩
      linarith
    let r := Real.sqrt (T.y*T.z)
    have hr : 1 ≤ r := by
      have hp := one_le_mul_of_one_le_of_one_le T.hy T.hz
      unfold r; rw [Real.le_sqrt (by norm_num) (by linarith)]; simpa
    have hr' : 1 + cosDeg T.α ≤ r := by
      have hsq : r^2 = T.y*T.z := Real.sq_sqrt (by nlinarith [T.hy,T.hz])
      have e : T.x = T.y+T.z-2*r*cosDeg T.α := T.hcos_α
      have hsum : T.y+T.z ≤ r^2+1 := by nlinarith [T.hy,T.hz]
      by_contra! h
      nlinarith only [e,hsum,hsmall,hr,h,sq_nonneg (r-1)]
    have hb : r ≤ B_heron T.x T.y T.z := by
      rw [← hB,U.B_heron_eq_xy_sinγ]
      change r ≤ b*r*sinDeg T.α
      nlinarith only [hs,hr]
    linarith [ear_p (x := T.x) hx]
  · have hr : 2 ≤ Real.sqrt (T.x*T.y) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [T.hx,T.hy])]; nlinarith
    have hsin := ear_chord (l:=30) (r:=60) (x:=T.γ) (m:=0.012) (c:=0.14)
      (by norm_num) (by norm_num) (by norm_num [sinDeg_30])
      (by rw [sinDeg_60]; linarith [sqrt3_gt]) ⟨T.γ_gt_30.le,hg⟩
    have hbr : 2.30 ≤ b * Real.sqrt (T.x*T.y) := by nlinarith only [b_gt,hr]
    have hb : 2.30 * (0.012*T.γ+0.14) ≤ B_heron T.x T.y T.z := by
      rw [T.B_heron_eq_xy_sinγ]
      exact mul_le_mul hbr hsin (by have := T.hγ_pos; positivity) (by linarith)
    linarith only [hb,T.hsum,T.γ_gt_30,hg,ear_p (x := T.x) hx,ear_p (x := T.y) (ha.trans hx)]

theorem short_ear (T : ValidTri) (hg : T.γ ≤ 60) :
    4/3*(T.γ-60) + (p T.x T.α + p T.y T.β) ≤ 100*(B_heron T.x T.y T.z-1) := by
  rcases le_total T.y T.x with hy|hx
  · exact ear_ordered T hg hy
  · have h := ear_ordered (earSwap T) hg hx
    have hB : B_heron T.y T.x T.z = B_heron T.x T.y T.z := by
      unfold B_heron; congr 1; congr 1; ring
    dsimp only [earSwap] at h
    rw [hB] at h
    linarith
end ErdosOler.M1
end

section
namespace ErdosOler.M1
open Real Set
noncomputable def Cstar (α x : ℝ) : ℝ :=
  min 120 (min (180 - α) (2 * arcsinDeg (Real.sqrt x / 2)))
noncomputable def fCentral (C : ℝ) : ℝ :=
  (4 / 3) * (C - 60) - 100 * (b * sinDeg C - 1)
theorem centralarea [hb : Fact EOBound] {α₁ α₂ α₃ x₁ x₂ x₃ : ℝ}
    (hsum : α₁ + α₂ + α₃ = 180)
    (hα₁ : α₁ ∈ Set.Icc 30 120) (hα₂ : α₂ ∈ Set.Icc 30 120) (hα₃ : α₃ ∈ Set.Icc 30 120)
    (hx₁ : x₁ ∈ Set.Icc 1 (4 * sinDeg α₁ ^ 2))
    (hx₂ : x₂ ∈ Set.Icc 1 (4 * sinDeg α₂ ^ 2))
    (hx₃ : x₃ ∈ Set.Icc 1 (4 * sinDeg α₃ ^ 2)) :
    fCentral (Cstar α₁ x₁) + fCentral (Cstar α₂ x₂) + fCentral (Cstar α₃ x₃) ≤
      100 * ((1 / Real.sqrt 3) * (x₁ * cotDeg α₁ + x₂ * cotDeg α₂ + x₃ * cotDeg α₃) - 1) + 40 := by
  exact hb.out α₁ α₂ α₃ x₁ x₂ x₃ hsum hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
end ErdosOler.M1
end
namespace ErdosOler.M7
structure CentralEarEstimate where
  ex : ℝ
  C : ℝ
  rimTerm : ℝ
  f_val : ℝ
  bound : 100 * ex + f_val ≥ (4 / 3 : ℝ) * (C - 60) + rimTerm
end ErdosOler.M7
namespace ErdosOler.GlueB
open ErdosOler.M1 ErdosOler.M7
noncomputable def centralEarEstimate_of_M1 (T_ear : ValidTri) : CentralEarEstimate where
  ex := B_heron T_ear.x T_ear.y T_ear.z - 1
  C := T_ear.γ
  rimTerm := p T_ear.x T_ear.α + p T_ear.y T_ear.β
  f_val := if 60 ≤ T_ear.γ then fCentral T_ear.γ else 0
  bound := by
    by_cases h60 : 60 ≤ T_ear.γ
    · rw [if_pos h60]
      have hQ4 := quad_eq_Q4 (T := T_ear) h60 (t := 0) le_rfl (by norm_num)
      unfold fCentral
      linarith
    · rw [if_neg h60, add_zero]
      push Not at h60
      have hfb := short_ear T_ear (le_of_lt h60)
      linarith
lemma ValidTri.cot_area_eq_B_heron (T : ValidTri) :
    (1 / Real.sqrt 3) * (T.x * cotDeg T.α + T.y * cotDeg T.β + T.z * cotDeg T.γ) =
      B_heron T.x T.y T.z := by
  have hB_pos : 0 < B_heron T.x T.y T.z := by
    rw [T.B_heron_eq_xy_sinγ]
    have hb := b_pos
    have hxy : 0 < Real.sqrt (T.x * T.y) := Real.sqrt_pos.mpr (by nlinarith [T.hx, T.hy])
    have hs := sinDeg_pos_of_mem_Ioo T.hγ_pos (by linarith [T.γ_lt_120])
    positivity
  have hB_xy : B_heron T.x T.y T.z = (2 / Real.sqrt 3) * Real.sqrt (T.x * T.y) * sinDeg T.γ :=
    T.B_heron_eq_xy_sinγ
  have hB_yz : B_heron T.x T.y T.z = (2 / Real.sqrt 3) * Real.sqrt (T.y * T.z) * sinDeg T.α := by
    let S : ValidTri := {
      x := T.y, y := T.z, z := T.x, α := T.β, β := T.γ, γ := T.α,
      hx := T.hy, hy := T.hz, hz := T.hx,
      hα_pos := T.hβ_pos, hβ_pos := T.hγ_pos, hγ_pos := T.hα_pos,
      hsum := by linarith [T.hsum],
      hcos_α := T.hcos_β, hcos_β := T.hcos_γ, hcos_γ := T.hcos_α,
      hcirc_α := T.hcirc_β, hcirc_β := T.hcirc_γ, hcirc_γ := T.hcirc_α }
    have h := S.B_heron_eq_xy_sinγ
    have hsym : B_heron T.y T.z T.x = B_heron T.x T.y T.z := by unfold B_heron; congr 1; congr 1; ring
    rw [← hsym]; exact h
  have hB_zx : B_heron T.x T.y T.z = (2 / Real.sqrt 3) * Real.sqrt (T.z * T.x) * sinDeg T.β := by
    let S : ValidTri := {
      x := T.z, y := T.x, z := T.y, α := T.γ, β := T.α, γ := T.β,
      hx := T.hz, hy := T.hx, hz := T.hy,
      hα_pos := T.hγ_pos, hβ_pos := T.hα_pos, hγ_pos := T.hβ_pos,
      hsum := by linarith [T.hsum],
      hcos_α := T.hcos_γ, hcos_β := T.hcos_α, hcos_γ := T.hcos_β,
      hcirc_α := T.hcirc_γ, hcirc_β := T.hcirc_α, hcirc_γ := T.hcirc_β }
    have h := S.B_heron_eq_xy_sinγ
    have hsym : B_heron T.z T.x T.y = B_heron T.x T.y T.z := by unfold B_heron; congr 1; congr 1; ring
    rw [← hsym]; exact h
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hB0 : B_heron T.x T.y T.z ≠ 0 := ne_of_gt hB_pos
  have hcot_α : cotDeg T.α = (T.y + T.z - T.x) / (Real.sqrt 3 * B_heron T.x T.y T.z) := by
    unfold cotDeg
    have hs : sinDeg T.α ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo T.hα_pos (by linarith [T.α_lt_120]))
    have hden : Real.sqrt 3 * B_heron T.x T.y T.z = 2 * Real.sqrt (T.y * T.z) * sinDeg T.α := by
      rw [hB_yz]; field_simp
    rw [div_eq_div_iff hs (by positivity), hden]
    linear_combination sinDeg T.α * T.hcos_α
  have hcot_β : cotDeg T.β = (T.z + T.x - T.y) / (Real.sqrt 3 * B_heron T.x T.y T.z) := by
    unfold cotDeg
    have hs : sinDeg T.β ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo T.hβ_pos (by linarith [T.β_lt_120]))
    have hden : Real.sqrt 3 * B_heron T.x T.y T.z = 2 * Real.sqrt (T.z * T.x) * sinDeg T.β := by
      rw [hB_zx]; field_simp
    rw [div_eq_div_iff hs (by positivity), hden]
    linear_combination sinDeg T.β * T.hcos_β
  have hcot_γ : cotDeg T.γ = (T.x + T.y - T.z) / (Real.sqrt 3 * B_heron T.x T.y T.z) := by
    unfold cotDeg
    have hs : sinDeg T.γ ≠ 0 := ne_of_gt (sinDeg_pos_of_mem_Ioo T.hγ_pos (by linarith [T.γ_lt_120]))
    have hden : Real.sqrt 3 * B_heron T.x T.y T.z = 2 * Real.sqrt (T.x * T.y) * sinDeg T.γ := by
      rw [hB_xy]; field_simp
    rw [div_eq_div_iff hs (by positivity), hden]
    linear_combination sinDeg T.γ * T.hcos_γ
  have hB_sq : 3 * B_heron T.x T.y T.z ^ 2 = 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 := by
    have hnn : 0 ≤ 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 := by
      have h1 : 4 * T.y * T.z - (T.y + T.z - T.x) ^ 2 = (2 * Real.sqrt (T.y * T.z) * sinDeg T.α) ^ 2 := by
        have hsub : T.y + T.z - T.x = 2 * Real.sqrt (T.y * T.z) * cosDeg T.α := by linarith [T.hcos_α]
        rw [hsub]; have hsq := Real.sq_sqrt (by nlinarith [T.hy, T.hz] : 0 ≤ T.y * T.z)
        have hsc := sinDeg_sq_add_cosDeg_sq T.α
        linear_combination -4 * T.y * T.z * hsc - 4 * (sinDeg T.α ^ 2 + cosDeg T.α ^ 2) * hsq
      rw [h1]; exact sq_nonneg _
    unfold B_heron
    rw [div_pow, Real.sq_sqrt hnn, Real.sq_sqrt (by norm_num)]
    field_simp
  rw [hcot_α, hcot_β, hcot_γ]
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination -hB_sq - B_heron T.x T.y T.z ^ 2 * h3sq
private lemma fCentral_monoOn_60_120 : MonotoneOn fCentral (Set.Icc 60 120) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 60 120)
  · intro x _; unfold fCentral sinDeg degToRad; fun_prop
  · intro x _
    unfold fCentral
    have h1 := ((hasDerivAt_id' x).sub_const 60).const_mul (4 / 3 : ℝ)
    have h2 := ((hasDerivAt_sinDeg x).const_mul b).sub_const 1 |>.const_mul 100
    exact (h1.fun_sub h2).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx
    have hd : HasDerivAt fCentral (4 / 3 - 100 * b * (Real.pi / 180) * cosDeg x) x := by
      unfold fCentral
      have h1 := ((hasDerivAt_id' x).sub_const 60).const_mul (4 / 3 : ℝ)
      have h2 := ((hasDerivAt_sinDeg x).const_mul b).sub_const 1 |>.const_mul 100
      exact (h1.fun_sub h2).congr_deriv (by ring)
    rw [hd.deriv]
    have hcos_le : cosDeg x ≤ 1 / 2 := by
      rw [← cosDeg_60]
      exact cosDeg_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ (le_of_lt hx.1)
    have hbp : b * Real.pi < 3.63 := by nlinarith [b_lt, pi_lt_314160, b_pos, Real.pi_pos]
    have hprod : 100 * b * (Real.pi / 180) * cosDeg x = (100 / 180) * (b * Real.pi) * cosDeg x := by ring
    have hle : (100 / 180) * (b * Real.pi) * cosDeg x ≤ (100 / 180) * (b * Real.pi) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hcos_le (by have := b_pos; have := Real.pi_pos; positivity)
    linarith
private lemma ear_angle_le_Cstar {E : ValidTri} {α x : ℝ} (hxz : E.z = x)
    (hα : α ≤ 120) (hdel : α + E.γ ≤ 180) (hx1 : 1 ≤ x) :
    max E.γ 60 ≤ Cstar α x := by
  have h2arc_ge60 : 60 ≤ 2 * arcsinDeg (Real.sqrt x / 2) := by
    have h1 : 1 / 2 ≤ Real.sqrt x / 2 := by
      have : 1 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    have h30 : 30 ≤ arcsinDeg (Real.sqrt x / 2) := by
      rw [← arcsinDeg_half]; unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h1) (by norm_num)) (le_of_lt Real.pi_pos)
    linarith
  have hE_le_2arc : E.γ ≤ 2 * arcsinDeg (Real.sqrt x / 2) := by
    have hcos2 : cosDeg E.γ = 1 - 2 * sinDeg (E.γ / 2) ^ 2 := by
      unfold cosDeg sinDeg
      rw [show degToRad E.γ = 2 * degToRad (E.γ / 2) by unfold degToRad; ring, Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq (degToRad (E.γ / 2))
    have hsq : (2 * sinDeg (E.γ / 2)) ^ 2 ≤ x := by
      have h1 : E.z = (Real.sqrt E.x - Real.sqrt E.y) ^ 2 +
          4 * Real.sqrt (E.x * E.y) * sinDeg (E.γ / 2) ^ 2 := by
        rw [E.hcos_γ, hcos2, sub_sq, Real.sq_sqrt (by linarith [E.hx]),
          Real.sq_sqrt (by linarith [E.hy]), Real.sqrt_mul (by linarith [E.hx])]
        ring
      have hxy1 : 1 ≤ Real.sqrt (E.x * E.y) := by
        rw [Real.le_sqrt (by norm_num) (mul_nonneg (by linarith [E.hx]) (by linarith [E.hy]))]
        simpa using one_le_mul_of_one_le_of_one_le E.hx E.hy
      rw [← hxz]; nlinarith [sq_nonneg (Real.sqrt E.x - Real.sqrt E.y), sq_nonneg (sinDeg (E.γ / 2))]
    have hs0 : 0 ≤ 2 * sinDeg (E.γ / 2) := by
      have := sinDeg_pos_of_mem_Ioo (t := E.γ / 2) (by linarith [E.hγ_pos]) (by linarith [E.γ_lt_120]); linarith
    have hle : sinDeg (E.γ / 2) ≤ Real.sqrt x / 2 := by
      have := (Real.le_sqrt hs0 (by linarith)).mpr hsq
      linarith
    have harc : E.γ / 2 ≤ arcsinDeg (Real.sqrt x / 2) := by
      rw [← arcsinDeg_sinDeg (t := E.γ / 2) (by linarith [E.hγ_pos]) (by linarith [E.γ_lt_120])]
      unfold arcsinDeg radToDeg
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin hle) (by norm_num)) (le_of_lt Real.pi_pos)
    linarith
  unfold Cstar
  apply le_min (max_le (le_of_lt E.γ_lt_120) (by norm_num))
  exact le_min (max_le (by linarith) (by linarith)) (max_le hE_le_2arc h2arc_ge60)
theorem central_patch_hC_of_M1 [Fact EOBound] (T E₁ E₂ E₃ : ValidTri)
    (he₁ : E₁.z = T.x) (he₂ : E₂.z = T.y) (he₃ : E₃.z = T.z)
    (hdel₁ : T.α + E₁.γ ≤ 180) (hdel₂ : T.β + E₂.γ ≤ 180) (hdel₃ : T.γ + E₃.γ ≤ 180) :
    (centralEarEstimate_of_M1 E₁).f_val + (centralEarEstimate_of_M1 E₂).f_val +
      (centralEarEstimate_of_M1 E₃).f_val ≤
    100 * (B_heron T.x T.y T.z - 1) + 40 := by
  have hca := centralarea T.hsum
    ⟨le_of_lt T.α_gt_30, le_of_lt T.α_lt_120⟩
    ⟨le_of_lt T.β_gt_30, le_of_lt T.β_lt_120⟩
    ⟨le_of_lt T.γ_gt_30, le_of_lt T.γ_lt_120⟩
    ⟨T.hx, le_of_lt T.hcirc_α⟩ ⟨T.hy, le_of_lt T.hcirc_β⟩ ⟨T.hz, le_of_lt T.hcirc_γ⟩
  rw [ValidTri.cot_area_eq_B_heron T] at hca
  have hf60 : fCentral 60 = 0 := by
    unfold fCentral b; rw [sinDeg_60]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; ring
  have hle_ear : ∀ (E : ValidTri) (α x : ℝ), E.z = x → α ≤ 120 → α + E.γ ≤ 180 → 1 ≤ x →
      (centralEarEstimate_of_M1 E).f_val ≤ fCentral (Cstar α x) := by
    intro E α x hxz hα hdel hx1
    have hC_le := ear_angle_le_Cstar hxz hα hdel hx1
    have hC_mem : Cstar α x ∈ Set.Icc (60 : ℝ) 120 :=
      ⟨(le_max_right E.γ 60).trans hC_le, min_le_left _ _⟩
    have hmax_mem : max E.γ 60 ∈ Set.Icc (60 : ℝ) 120 :=
      ⟨le_max_right _ _, max_le (le_of_lt E.γ_lt_120) (by norm_num)⟩
    have heq : (centralEarEstimate_of_M1 E).f_val = fCentral (max E.γ 60) := by
      dsimp only [centralEarEstimate_of_M1]
      by_cases h60 : 60 ≤ E.γ
      · rw [if_pos h60, max_eq_left h60]
      · push Not at h60; rw [if_neg (not_le.mpr h60), max_eq_right (le_of_lt h60), hf60]
    rw [heq]
    exact fCentral_monoOn_60_120 hmax_mem hC_mem hC_le
  have h1 := hle_ear E₁ T.α T.x he₁ (le_of_lt T.α_lt_120) hdel₁ T.hx
  have h2 := hle_ear E₂ T.β T.y he₂ (le_of_lt T.β_lt_120) hdel₂ T.hy
  have h3 := hle_ear E₃ T.γ T.z he₃ (le_of_lt T.γ_lt_120) hdel₃ T.hz
  linarith
end ErdosOler.GlueB

open ErdosOler.M1 ErdosOler.GlueB

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1.H1 := by
  unfold OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1.H1
  intro bound c s L V G p B E x y z a b d h i j T E1 E2 E3
  let _ : Fact EOBound := ⟨bound⟩
  obtain ⟨⟨tx,ta,tcx,tsx⟩,⟨ty,tb,tcy,tsy⟩,⟨tz,td,tcz,tsz⟩,ts⟩ := T
  let A : ValidTri := ⟨x,y,z,a,b,d,tx,ty,tz,ta,tb,td,ts,tcx,tcy,tcz,tsx,tsy,tsz⟩
  have ear : ∀ X t w, E X t w → ∃ U : ValidTri, U.z = X ∧ t + U.γ ≤ 180 ∧
      w ≤ (centralEarEstimate_of_M1 U).f_val := by
    rintro X t w ⟨u,v,m,n,q,⟨⟨ux,ma,cu,su⟩,⟨vy,nb,cv,sv⟩,⟨xz,qd,cx,sx⟩,sum⟩,hd,rfl⟩
    let U : ValidTri := ⟨u,v,X,m,n,q,ux,vy,xz,ma,nb,qd,sum,cu,cv,cx,su,sv,sx⟩
    refine ⟨U,rfl,hd,?_⟩
    have hu := (centralEarEstimate_of_M1 U).bound
    change 100 * (B_heron u v X - 1) + (centralEarEstimate_of_M1 U).f_val ≥
      4/3 * (q-60) + (ErdosOler.M1.p u m + ErdosOler.M1.p v n) at hu
    change 4/3 * (q-60) + ErdosOler.M1.p u m + ErdosOler.M1.p v n -
      100 * (B_heron u v X - 1) ≤ (centralEarEstimate_of_M1 U).f_val
    linarith only [hu]
  obtain ⟨U,ux,hu,eu⟩ := ear x a h E1
  obtain ⟨W,wy,hw,ew⟩ := ear y b i E2
  obtain ⟨R,rz,hr,er⟩ := ear z d j E3
  exact le_trans (add_le_add (add_le_add eu ew) er)
    (central_patch_hC_of_M1 A U W R ux wy rz hu hw hr)
