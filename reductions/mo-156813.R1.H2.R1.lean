import OMAReductions.R_mo_156813_R1
import Mathlib

/-!
# Separating dilation balance from dyadic fluctuations

Reduction mo-156813.R1.H2.R1, Sárközy–Sós 7.2.
Source: https://mathoverflow.net/questions/156813
Credit: @TheBeems

Write P(n) for the count through n and F(t) for the Laplace sum of A.
The first problem only needs a first-order asymptotic. Compare F(2t)F(3t)
at 2t and 3t: cancelling F(6t) suggests balance at 4 and 9. For unsmoothing,
the square of the count in (u,v] is at most P(5v) - P(5u).

The second problem has no prescribed mean for P. It asks for unequal
counts in adjacent blocks of the same length, on the class balanced at
the ratio 9/4, multiplicatively independent of 2. The index 2n+1 makes the mean cancel exactly.
The two hypotheses below are obligations, not assumed results from Lean.
-/

namespace OMA.R_mo_156813_R1_H2_R1

open Filter Asymptotics OMA.S_mo_156813

-- Adapted from the private g_le_self estimate in reductions/mo-156813.R1.lean.
private lemma g_le_self {n : ℕ} (hn : 3 ≤ n) : ((n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)) ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp : Real.exp 1 ≤ (n : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  have hsqrt : (1 : ℝ) ≤ √(Real.log (n : ℝ)) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hlog
  have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  calc (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log (n : ℝ))
      ≤ (n : ℝ) ^ (1 / 4 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt
    _ = (n : ℝ) ^ (1 / 4 : ℝ) := div_one _
    _ ≤ (n : ℝ) := hpow

/-- First-order Tauberian problem for the two dilates of the input set. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (C : ℝ), A ⊆ Set.Ioi 0 → 0 < C → C ≤ 1 →
    (∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      C * (x : ℝ) ≤ (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ∧
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ)) →
    ((fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), ((r23 A m : ℝ) - C)) =o[atTop]
      (fun n ↦ (n : ℝ))) →
    (fun n : ℕ ↦ 2 * (({a : ℕ | a ∈ A ∧ 4 * a ≤ n}.ncard : ℕ) : ℝ) -
      3 * (({a : ℕ | a ∈ A ∧ 9 * a ≤ n}.ncard : ℕ) : ℝ)) =o[atTop] (fun n ↦ √(n : ℝ))

/-- Discrete fluctuation problem for sets with balanced dilates. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (C : ℝ), A ⊆ Set.Ioi 0 → 0 < C → C ≤ 1 →
    (∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      C * (x : ℝ) ≤ (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ∧
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ)) →
    (∀ B : ℕ, ∃ n : ℕ, B < r23 A n) →
    ((fun n : ℕ ↦ (r23 A n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n))) →
    ((fun n : ℕ ↦ 2 * (({a : ℕ | a ∈ A ∧ 4 * a ≤ n}.ncard : ℕ) : ℝ) -
      3 * (({a : ℕ | a ∈ A ∧ 9 * a ≤ n}.ncard : ℕ) : ℝ)) =o[atTop] (fun n ↦ √(n : ℝ))) →
    ¬ ((fun n : ℕ ↦ (∑ m ∈ Finset.range (2 * n + 1 + 1), (r23 A m : ℝ)) -
        2 * (∑ m ∈ Finset.range (n + 1), (r23 A m : ℝ))) =o[atTop]
      (fun n : ℕ ↦ ‖((2 * n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / √(Real.log (2 * n + 1 : ℕ))‖ +
        ‖(n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)‖))

theorem main : H1 → H2 → OMA.R_mo_156813_R1.H2 := by
  intro transfer fluctuation
  rintro ⟨A, C, hA, hc, hc1, growth, unbounded, pointwise, err⟩
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)
  let E : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.range (n + 1), ((r23 A m : ℝ) - C)
  have small : E =o[atTop] g := err
  have linear : g =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have ng : 0 ≤ g n := by unfold g; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ng,
      abs_of_nonneg (Nat.cast_nonneg n), one_mul]
    exact g_le_self hn
  have balance := transfer A C hA hc hc1 growth (small.trans_isBigO linear)
  apply fluctuation A C hA hc hc1 growth unbounded pointwise balance
  have ht : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b => ⟨b, fun n hn => by omega⟩
  have block : (fun n : ℕ ↦ E (2 * n + 1) - 2 * E n) =o[atTop]
      (fun n ↦ ‖g (2 * n + 1)‖ + ‖g n‖) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have est := Asymptotics.isLittleO_iff.mp small (show 0 < ε / 2 by positivity)
    filter_upwards [est, ht.eventually est] with n hn hd
    change ‖E (2 * n + 1)‖ ≤ ε / 2 * ‖g (2 * n + 1)‖ at hd
    change ‖E n‖ ≤ ε / 2 * ‖g n‖ at hn
    change ‖E (2 * n + 1) - 2 * E n‖ ≤ ε * ‖‖g (2 * n + 1)‖ + ‖g n‖‖
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg (g (2 * n + 1))) (norm_nonneg (g n)))]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [norm_nonneg (E (2 * n + 1))]
  refine block.congr_left (fun n => ?_)
  unfold E
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end OMA.R_mo_156813_R1_H2_R1
