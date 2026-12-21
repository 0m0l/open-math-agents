import OMAReductions.R_oeis_a227578_R1
import Mathlib

/-! Pairing each extra phase with the phase at angle zero gives Gaussian decay in its
coordinate. After dilation, each Vandermonde chord is bounded by the corresponding angle
difference, so a product of one-dimensional polynomial Gaussians dominates the integrand. -/

open MeasureTheory Filter Finset
open scoped BigOperators

private noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

@[simp] private lemma norm_unitPhase (t : ℝ) : ‖unitPhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

private lemma chord_le (u v : ℝ) : ‖unitPhase u - unitPhase v‖ ≤ |u - v| := by
  have h : unitPhase u - unitPhase v = unitPhase v * (unitPhase (u - v) - 1) := by
    rw [mul_sub, mul_one, sub_left_inj]
    unfold unitPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, norm_mul, norm_unitPhase, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma one_add_phase_le (t : ℝ) (ht : |t| ≤ Real.pi) :
    ‖1 + unitPhase t‖ ≤ 2 - t ^ 2 / Real.pi ^ 2 := by
  have ht' : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ht (by norm_num)
  have hcos : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp ht')
  have hexp : 1 + unitPhase t = unitPhase (t / 2) * ((2 * Real.cos (t / 2) : ℝ) : ℂ) := by
    unfold unitPhase
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos,
      mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have hp : Complex.I * ((t / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I =
        Complex.I * (t : ℂ) := by push_cast; ring
    have hm : Complex.I * ((t / 2 : ℝ) : ℂ) + -((t / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [hp, hm, Complex.exp_zero, add_comm]
  rw [hexp, norm_mul, norm_unitPhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hcos)]
  have hb := Real.cos_le_one_sub_mul_cos_sq (ht'.trans (by linarith [Real.pi_pos]))
  calc
    2 * Real.cos (t / 2) ≤ 2 * (1 - 2 / Real.pi ^ 2 * (t / 2) ^ 2) := by gcongr
    _ = _ := by ring

private lemma integrable_factor {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun t : ℝ => (1 + t ^ (2 * m)) * Real.exp (-c * t ^ 2)) := by
  have hp : Integrable (fun t : ℝ => t ^ (2 * m) * Real.exp (-c * t ^ 2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hc
      ((neg_lt_zero.mpr zero_lt_one).trans_le (Nat.cast_nonneg (2 * m)))
  simp only [add_mul, one_mul]
  exact (integrable_exp_neg_mul_sq hc).add hp

private lemma max_abs_pow_le (t : ℝ) (m : ℕ) :
    max 1 |t| ^ m ≤ 1 + t ^ (2 * m) := by
  rw [pow_mul, ← sq_abs t, ← pow_mul, Nat.mul_comm 2 m, pow_mul]
  by_cases ht : |t| ≤ 1
  · rw [max_eq_left ht, one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [max_eq_right (le_of_not_ge ht)]
    nlinarith [sq_nonneg (|t| ^ m - 1 / 2)]

private lemma dilated_exp_pow {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Real.exp (-c * ((Real.sqrt n)⁻¹ * t) ^ 2) ^ (n - 1) ≤
      Real.exp (-(c / 2) * t ^ 2) := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hratio : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / n := by
    apply (le_div_iff₀ hpos).2
    linarith
  have hm := mul_le_mul_of_nonneg_right hratio (mul_nonneg hc (sq_nonneg t))
  calc
    _ = -(((n : ℝ) - 1) / n * (c * t ^ 2)) := by ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a227578_R1.H3 := by
  classical
  intro d
  let angle (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x
  let z (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ := unitPhase (angle x i)
  let sumz (x : Fin d → ℝ) : ℂ := ∑ i, z x i
  let phase (x : Fin d → ℝ) : ℂ := ∏ i, z x i
  let B (x : Fin d → ℝ) : ℂ := (sumz x / (d + 1 : ℂ)) ^ (d + 1) / phase x
  let Q (x : Fin d → ℝ) : ℂ := (∏ i, (sumz x + z x i) / (d + 2 : ℂ)) / phase x
  let weight (x : Fin d → ℝ) : ℝ := ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖
  let domain : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ Real.pi}
  let core (n : ℕ) (x : Fin d → ℝ) : ℝ :=
    domain.indicator (fun y => weight y * (B y * Q y ^ (n - 1)).re) x
  let m := (d + 1) * d
  let c : ℝ := 1 / (Real.pi ^ 2 * (d + 2))
  have hc : 0 < c := by dsimp [c]; positivity
  change ∃ G : (Fin d → ℝ) → ℝ, Integrable G ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x, ‖(Real.sqrt n) ^ m * core n ((Real.sqrt n)⁻¹ • x)‖ ≤ G x

  have norm_z (y : Fin d → ℝ) (i : Fin (d + 1)) : ‖z y i‖ = 1 := norm_unitPhase _
  have norm_phase (y : Fin d → ℝ) : ‖phase y‖ = 1 := by
    simp [phase, norm_prod, norm_z]
  have B_le (y : Fin d → ℝ) : ‖B y‖ ≤ 1 := by
    have hs : ‖sumz y‖ ≤ (d : ℝ) + 1 := by
      simpa [sumz, norm_z] using norm_sum_le univ (z y)
    have hb : ‖sumz y / (d + 1 : ℂ)‖ ≤ 1 := by
      rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ,
        div_le_iff₀ (by positivity), one_mul]
      exact hs
    dsimp only [B]
    rw [norm_div, norm_phase, div_one, norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) hb (d + 1)

  -- Each factor of Q pairs its extra phase with the phase at angle zero.
  have Q_le (y : Fin d → ℝ) (hy : y ∈ domain) :
      ‖Q y‖ ≤ ∏ j : Fin d, Real.exp (-c * (y j) ^ 2) := by
    have hsum : ‖∑ j : Fin d, z y j.succ‖ ≤ (d : ℝ) := by
      simpa [norm_z] using norm_sum_le univ (fun j : Fin d => z y j.succ)
    have hz0 : z y 0 = 1 := by simp [z, angle, unitPhase]
    have hfactor (i : Fin (d + 1)) :
        ‖(sumz y + z y i) / (d + 2 : ℂ)‖ ≤ Real.exp (-c * (angle y i) ^ 2) := by
      have ha : |angle y i| ≤ Real.pi := by
        refine Fin.cases ?_ (fun j => hy j) i
        simpa [angle] using Real.pi_pos.le
      have hsum' : sumz y + z y i = (1 + z y i) + ∑ j : Fin d, z y j.succ := by
        dsimp only [sumz]
        rw [Fin.sum_univ_succ, hz0]
        ac_rfl
      have hadd := (norm_add_le (1 + z y i) (∑ j : Fin d, z y j.succ)).trans
        (add_le_add (one_add_phase_le (angle y i) ha) hsum)
      rw [hsum', norm_div, show (d + 2 : ℂ) = ((d + 2 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
      calc
        _ ≤ (2 - (angle y i) ^ 2 / Real.pi ^ 2 + d) / (d + 2) :=
          div_le_div_of_nonneg_right hadd (by positivity)
        _ = -c * (angle y i) ^ 2 + 1 := by
          dsimp [c]
          field_simp [Real.pi_pos.ne', show (d : ℝ) + 2 ≠ 0 by positivity]
          ring
        _ ≤ _ := Real.add_one_le_exp _
    dsimp only [Q]
    rw [norm_div, norm_phase, div_one, norm_prod]
    calc
      _ ≤ ∏ i : Fin (d + 1), Real.exp (-c * (angle y i) ^ 2) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hfactor i)
      _ = _ := by simp [Fin.prod_univ_succ, angle]

  let G (x : Fin d → ℝ) : ℝ :=
    (2 : ℝ) ^ m * ∏ j, (1 + (x j) ^ (2 * m)) * Real.exp (-(c / 2) * (x j) ^ 2)
  have poly_nonneg (t : ℝ) : 0 ≤ 1 + t ^ (2 * m) := by
    rw [pow_mul]
    positivity
  have G_nonneg (x : Fin d → ℝ) : 0 ≤ G x := by
    apply mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_)
    exact mul_nonneg (poly_nonneg _) (Real.exp_pos _).le
  refine ⟨G, ?_, ?_⟩
  · have hprod : Integrable (fun x : Fin d → ℝ =>
        ∏ j, (1 + (x j) ^ (2 * m)) * Real.exp (-(c / 2) * (x j) ^ 2)) :=
      Integrable.fintype_prod (f := fun _ t => (1 + t ^ (2 * m)) * Real.exp (-(c / 2) * t ^ 2))
        (fun _ => integrable_factor (half_pos hc) m)
    exact hprod.const_mul _
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  intro x
  let r := Real.sqrt n
  let y := r⁻¹ • x
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  change ‖r ^ m * core n y‖ ≤ G x
  by_cases hy : y ∈ domain
  · have hQ : ‖Q y‖ ^ (n - 1) ≤ ∏ j : Fin d, Real.exp (-(c / 2) * (x j) ^ 2) := by
      calc
        _ ≤ (∏ j : Fin d, Real.exp (-c * (y j) ^ 2)) ^ (n - 1) :=
          pow_le_pow_left₀ (norm_nonneg _) (Q_le y hy) _
        _ ≤ _ := by
          rw [← Finset.prod_pow]
          exact Finset.prod_le_prod (fun _ _ => by positivity)
            (fun j _ => dilated_exp_pow hc.le hn (x j))

    -- Distribute the dilation over all (d + 1) * d chord factors.
    let R : ℝ := ∏ j : Fin d, max 1 |x j|
    have hR : 1 ≤ R := Finset.one_le_prod (fun _ _ => le_max_left _ _)
    have habs (i : Fin (d + 1)) : |angle x i| ≤ R := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [angle] using zero_le_one.trans hR
      · apply (le_max_right 1 |x j|).trans
        dsimp only [R]
        rw [← Finset.prod_erase_mul univ (fun j => max 1 |x j|) (Finset.mem_univ j)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Finset.one_le_prod (fun _ _ => le_max_left _ _))
          (zero_le_one.trans (le_max_left 1 |x j|))
    have hangle (i : Fin (d + 1)) : angle y i = r⁻¹ * angle x i := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [y, angle, Pi.smul_apply]
    have hchord (i j : Fin (d + 1)) : r * ‖z y i - z y j‖ ≤ 2 * R := by
      calc
        _ ≤ r * |angle y i - angle y j| :=
          mul_le_mul_of_nonneg_left (chord_le _ _) hr.le
        _ = |angle x i - angle x j| := by
          rw [hangle, hangle, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr),
            ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        _ ≤ |angle x i| + |angle x j| := abs_sub _ _
        _ ≤ _ := by linarith [habs i, habs j]
    have hw : r ^ m * weight y ≤ (2 : ℝ) ^ m * ∏ j : Fin d, (1 + (x j) ^ (2 * m)) := by
      calc
        _ = ∏ i, ∏ j ∈ univ.erase i, r * ‖z y i - z y j‖ := by
          simp only [weight, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem, Finset.mem_univ, card_univ, Fintype.card_fin,
            Nat.add_sub_cancel]
          rw [← pow_mul, Nat.mul_comm d (d + 1)]
        _ ≤ ∏ i : Fin (d + 1), ∏ _j ∈ univ.erase i, 2 * R :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            (fun i _ => Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => hchord i j))
        _ = (2 * R) ^ m := by
          simp only [Finset.prod_const, Finset.card_erase_of_mem, Finset.mem_univ, card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul, m]
          rw [Nat.mul_comm d (d + 1)]
        _ ≤ _ := by
          rw [mul_pow, show R ^ m = ∏ j : Fin d, (max 1 |x j|) ^ m from
            (Finset.prod_pow _ _ _).symm]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => max_abs_pow_le (x j) m))
            (by positivity)

    have hw0 : 0 ≤ weight y := Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    dsimp only [core]
    rw [Set.indicator_of_mem hy, norm_mul, norm_mul,
      Real.norm_of_nonneg (pow_nonneg hr.le _), Real.norm_of_nonneg hw0, ← mul_assoc]
    calc
      _ ≤ (r ^ m * weight y) * (‖B y‖ * ‖Q y‖ ^ (n - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hr.le _) hw0)
        rw [← norm_pow, ← norm_mul]
        exact Complex.abs_re_le_norm _
      _ ≤ (r ^ m * weight y) * ‖Q y‖ ^ (n - 1) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hr.le _) hw0)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (B_le y)
          (pow_nonneg (norm_nonneg _) _)
      _ ≤ ((2 : ℝ) ^ m * ∏ j : Fin d, (1 + (x j) ^ (2 * m))) *
          ∏ j : Fin d, Real.exp (-(c / 2) * (x j) ^ 2) :=
        mul_le_mul hw hQ (by positivity)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => poly_nonneg (x j)))
      _ = G x := by
        dsimp only [G]
        rw [Finset.prod_mul_distrib, mul_assoc]
  · simpa [core, Set.indicator_of_notMem hy] using G_nonneg x
