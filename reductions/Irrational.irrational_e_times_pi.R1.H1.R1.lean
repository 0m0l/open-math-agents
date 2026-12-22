import OMAReductions.R_Irrational_irrational_e_times_pi_R1
import Mathlib

/-!
At scale t, search the first t^(4(d-1)+1) binary shifts. The lower d-1
powers should return to a box of radius t^(-4) about the integer lattice.
The second estimate excludes a simultaneous return with the additional
coordinate a*x^d at the coarser radius t^(-2). The window lies between
the reciprocal volumes of these two boxes. Both dynamical estimates are
hypotheses. An integer polynomial relation forces the second return
whenever the first occurs at sufficiently fine scale.
-/

namespace OMA.R_Irrational_irrational_e_times_pi_R1_H1_R1

open Polynomial Finset Filter

private noncomputable def x : ℝ := Real.exp 1 * Real.pi

private def returnsAt (d n t : ℕ) : Prop :=
  ∃ z : ℕ → ℤ, ∀ i < d, (t : ℝ)^4 * |(2 : ℝ)^n * x^i - z i| ≤ 1

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ t : ℕ in atTop,
    ∃ n : ℕ, n < t^(4*(d-1)+1) ∧ returnsAt d n t

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ a : ℤ, a ≠ 0 → ∀ᶠ t : ℕ in atTop,
    ∀ n : ℕ, n < t^(4*(d-1)+1) → returnsAt d n t →
      ∀ b : ℤ, 1 ≤ (t : ℝ)^2 * |(a : ℝ) * (2^n * x^d) - b|

theorem main : H1 → H2 → OMA.R_Irrational_irrational_e_times_pi_R1.H1 := by
  intro hit sep alg
  change IsAlgebraic ℚ x at alg
  obtain ⟨p, hp, he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr alg
  let d := p.natDegree
  have ha : p.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [aeval_eq_sum_range, sum_range_succ] at he
  simp only [zsmul_eq_mul] at he
  have hd : 0 < d := by
    by_contra! h
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero h
    change p.coeff p.natDegree ≠ 0 at ha
    simp [h0] at he ha
    exact ha he
  let C := ∑ i ∈ range d, |(p.coeff i : ℝ)|
  obtain ⟨T, hT⟩ := exists_nat_gt C
  obtain ⟨t, ⟨ht, hhit⟩, hs⟩ :=
    (((eventually_gt_atTop T).and (hit d hd)).and (sep d hd _ ha)).exists
  obtain ⟨n, hn, hr⟩ := hhit
  obtain ⟨z, hz⟩ := hr
  let b : ℤ := -∑ i ∈ range d, p.coeff i * z i
  have hl := hs n hn ⟨z, hz⟩ b
  have eq : (p.coeff d : ℝ) * (2^n * x^d) - b =
      -∑ i ∈ range d, (p.coeff i : ℝ) * (2^n * x^i - z i) := by
    simp only [b, Int.cast_neg, Int.cast_sum, Int.cast_mul, mul_sub, sum_sub_distrib]
    have hm := congrArg (fun y : ℝ => 2^n * y) he
    change (2 : ℝ)^n * ((∑ i ∈ range d, (p.coeff i : ℝ) * x^i) +
      (p.coeff d : ℝ) * x^d) = 2^n * 0 at hm
    rw [mul_add, mul_sum, mul_zero] at hm
    simp_rw [mul_left_comm (2^n : ℝ)] at hm
    linarith
  rw [eq, abs_neg] at hl
  have hu : (t : ℝ)^4 * |∑ i ∈ range d, (p.coeff i : ℝ) * (2^n * x^i - z i)| ≤ C := by
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [abs_mul, mul_left_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz i (mem_range.mp hi))
  have ht' : (T : ℝ) < t := by exact_mod_cast ht
  have hlow := mul_le_mul_of_nonneg_left hl (sq_nonneg (t : ℝ))
  rw [mul_one, ← mul_assoc, ← pow_add] at hlow
  have hle : (t : ℝ)^2 ≤ C := hlow.trans hu
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  nlinarith

end OMA.R_Irrational_irrational_e_times_pi_R1_H1_R1
