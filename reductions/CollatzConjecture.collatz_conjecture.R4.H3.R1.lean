import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Reduction CollatzConjecture.collatz_conjecture.R4.H3.R1 of step H3 of CollatzConjecture.collatz_conjecture.R4
-- Credit: @gmarisi

/-!
Step H3 of `CollatzConjecture.collatz_conjecture.R4` (positive lower logarithmic predecessor
density for every target `b % 432 = 5`), reduction R1: unconditional mod-`432` residue structure,
explicit infinite odd backward-branch and two-level dyadic-odd predecessor family for every
`b % 432 = 5`, forward-orbit density transfer, and the target split between the base convergent
witness `b = 5` and higher progression targets `437 ≤ b`.

What this file proves unconditionally:
1. Arithmetic Residue Decomposition (`mod432_props`, `two_pow_odd_mul_mod_three`):
   Every `b : ℕ` with `b % 432 = 5` satisfies `5 ≤ b`, `b = 5 ∨ 437 ≤ b`, `Odd b`, and `b % 3 = 2`.
   Moreover, for every `j : ℕ`, `(2 ^ (2 * j + 1) * b) % 3 = 1`.
2. Infinite Odd Backward-Branch and Two-Level Predecessor Tree (`odd_predecessor_reaches_b`,
   `odd_predecessor_strictMono`, `dyadic_odd_predecessor_reaches_b`):
   For every `b : ℕ` with `b % 432 = 5` and every `j : ℕ`, the integer
   `u_j := (2 ^ (2 * j + 1) * b - 1) / 3` satisfies `Odd u_j`, `3 * u_j + 1 = 2 ^ (2 * j + 1) * b`,
   `StrictMono (fun j => (2 ^ (2 * j + 1) * b - 1) / 3)`, and `collatzStep^[2 * j + 2] u_j = b`.
   Combining with the dyadic ray `2 ^ m * u_j` yields `collatzStep^[2 * j + 2 + m] (2 ^ m * u_j) = b`
   for all `j, m : ℕ`.
3. Forward-Orbit Density Transfer (`forward_density_transfer`, `convergent_density_of_five`):
   Whenever `b` has positive lower logarithmic predecessor density with constants `(d, N)` and
   `collatzStep^[s] b = c`, `c` inherits the exact same lower logarithmic predecessor density bound
   with `(d, N)`. In particular, `b = 5` transfers directly to `c = 1` in `5` steps.

Remaining two-way target split (`b % 432 = 5`):
* `H1`: Base convergent witness `b = 5` (whose Collatz orbit reaches `1` in `5` steps).
* `H2`: Higher arithmetic-progression targets `437 ≤ b` with `b % 432 = 5`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1

open CollatzConjecture
open Classical

/-- Arithmetic properties of any residue `b % 432 = 5`: lower bound `5 ≤ b`, dichotomy
`b = 5 ∨ 437 ≤ b`, oddness, and `b % 3 = 2`. -/
private lemma mod432_props {b : ℕ} (hb : b % 432 = 5) :
    5 ≤ b ∧ (b = 5 ∨ 437 ≤ b) ∧ Odd b ∧ b % 3 = 2 := by
  refine ⟨by omega, by omega, Nat.odd_iff.mpr (by omega), by omega⟩

/-- For every `b : ℕ` with `b % 3 = 2` and every `j : ℕ`, `(2 ^ (2 * j + 1) * b) % 3 = 1`. -/
private lemma two_pow_odd_mul_mod_three {b : ℕ} (hb3 : b % 3 = 2) (j : ℕ) :
    (2 ^ (2 * j + 1) * b) % 3 = 1 := by
  induction j with
  | zero =>
    simp only [mul_zero, zero_add, pow_one]
    omega
  | succ j ih =>
    have hexp : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    rw [hexp, pow_add, mul_comm (2 ^ (2 * j + 1)) (2 ^ 2), mul_assoc]
    change (4 * (2 ^ (2 * j + 1) * b)) % 3 = 1
    omega

/-- Explicit odd backward Collatz branch: for every `b % 432 = 5` and `j : ℕ`,
`u_j = (2 ^ (2 * j + 1) * b - 1) / 3` is odd and reaches `b` in `2 * j + 2` Collatz steps. -/
private lemma odd_predecessor_reaches_b {b : ℕ} (hb : b % 432 = 5) (j : ℕ) :
    Odd ((2 ^ (2 * j + 1) * b - 1) / 3) ∧
    3 * ((2 ^ (2 * j + 1) * b - 1) / 3) + 1 = 2 ^ (2 * j + 1) * b ∧
    collatzStep^[2 * j + 2] ((2 ^ (2 * j + 1) * b - 1) / 3) = b := by
  rcases mod432_props hb with ⟨hb5, _, _, hb3⟩
  have hmod3 : (2 ^ (2 * j + 1) * b) % 3 = 1 := two_pow_odd_mul_mod_three hb3 j
  have hpow_ge2 : 2 ≤ 2 ^ (2 * j + 1) := by
    have hexp : 2 * j + 1 = 1 + 2 * j := by omega
    rw [hexp, pow_add, pow_one]
    exact Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide))
  have hprod_ge10 : 10 ≤ 2 ^ (2 * j + 1) * b := Nat.mul_le_mul hpow_ge2 hb5
  have hpow_even : (2 ^ (2 * j + 1) * b) % 2 = 0 := by
    have hdvd2 : 2 ∣ 2 ^ (2 * j + 1) * b := by
      have hexp : 2 * j + 1 = 1 + 2 * j := by omega
      rw [hexp, pow_add, pow_one, mul_assoc]
      exact dvd_mul_right 2 _
    exact Nat.mod_eq_zero_of_dvd hdvd2
  set u := (2 ^ (2 * j + 1) * b - 1) / 3
  have hu_eq : 3 * u + 1 = 2 ^ (2 * j + 1) * b := by dsimp [u]; omega
  have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
  refine ⟨hu_odd, hu_eq, ?_⟩
  have hstep : 2 * j + 2 = (2 * j + 1) + 1 := by omega
  rw [hstep, Function.iterate_succ_apply,
    OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_odd hu_odd, hu_eq]
  exact OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_pow2_mul (2 * j + 1) b

/-- The odd backward predecessors `j ↦ (2 ^ (2 * j + 1) * b - 1) / 3` are strictly increasing. -/
private lemma odd_predecessor_strictMono {b : ℕ} (hb : b % 432 = 5) :
    StrictMono (fun j : ℕ => (2 ^ (2 * j + 1) * b - 1) / 3) := by
  rcases mod432_props hb with ⟨hb5, _, _, _⟩
  intro j₁ j₂ hj
  dsimp only
  have hexp : 2 * j₁ + 1 < 2 * j₂ + 1 := by omega
  have hpow : 2 ^ (2 * j₁ + 1) < 2 ^ (2 * j₂ + 1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
  have h1 : 3 * ((2 ^ (2 * j₁ + 1) * b - 1) / 3) + 1 = 2 ^ (2 * j₁ + 1) * b :=
    (odd_predecessor_reaches_b hb j₁).2.1
  have h2 : 3 * ((2 ^ (2 * j₂ + 1) * b - 1) / 3) + 1 = 2 ^ (2 * j₂ + 1) * b :=
    (odd_predecessor_reaches_b hb j₂).2.1
  have hmul : 2 ^ (2 * j₁ + 1) * b < 2 ^ (2 * j₂ + 1) * b :=
    Nat.mul_lt_mul_of_pos_right hpow (by omega)
  omega

/-- Two-level dyadic-odd backward family: for all `j, m : ℕ`,
`2 ^ m * ((2 ^ (2 * j + 1) * b - 1) / 3)` reaches `b` in `2 * j + 2 + m` Collatz steps. -/
private lemma dyadic_odd_predecessor_reaches_b {b : ℕ} (hb : b % 432 = 5) (j m : ℕ) :
    Odd ((2 ^ (2 * j + 1) * b - 1) / 3) ∧
    collatzStep^[2 * j + 2 + m] (2 ^ m * ((2 ^ (2 * j + 1) * b - 1) / 3)) = b := by
  rcases odd_predecessor_reaches_b hb j with ⟨hu_odd, _, hu_reach⟩
  refine ⟨hu_odd, ?_⟩
  rw [Function.iterate_add_apply,
    OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_pow2_mul m _, hu_reach]

/-- Forward-orbit logarithmic predecessor-density transfer: if `collatzStep^[s] b = c`, any lower
logarithmic predecessor-density bound for `b` transfers with identical `(d, N)` to `c`. -/
private lemma forward_density_transfer {b c s d N : ℕ}
    (hbc : collatzStep^[s] b = c)
    (hden : ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n) :
    ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = c), (1 : ℚ) / n := by
  intro X hX
  have hsub :
      (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) ⊆
      (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = c) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIco, t, ht⟩
    exact Finset.mem_filter.mpr ⟨hnIco, s + t, by rw [Function.iterate_add_apply, ht, hbc]⟩
  have hsum :
      ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 1 X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = c), (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact le_trans (hden X hX) (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- Positive lower logarithmic predecessor density of `5` immediately implies positive lower
logarithmic density of Collatz-convergent integers `∃ t, collatzStep^[t] n = 1`. -/
private lemma convergent_density_of_five {d N : ℕ}
    (hden5 : ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = 5), (1 : ℚ) / n) :
    ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = 1), (1 : ℚ) / n :=
  forward_density_transfer OMA.R_CollatzConjecture_collatz_conjecture_R4.five_reaches_one hden5

/-- Base convergent witness (`b = 5`, reaching `1` in `5` steps): positive lower logarithmic
density of integers whose Collatz orbit visits `5`. -/
def H1 : Prop :=
  ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
    (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => ∃ t : ℕ, collatzStep^[t] n = 5), (1 : ℚ) / n

/-- Higher mod-`432` progression targets (`437 ≤ b ∧ b % 432 = 5`), equipped with oddness and the
explicit two-parameter dyadic-odd backward predecessor family reaching `b`. -/
def H2 : Prop :=
  ∀ b : ℕ,
    437 ≤ b →
    b % 432 = 5 →
    Odd b →
    (∀ j m : ℕ,
      Odd ((2 ^ (2 * j + 1) * b - 1) / 3) ∧
      collatzStep^[2 * j + 2 + m] (2 ^ m * ((2 ^ (2 * j + 1) * b - 1) / 3)) = b) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H3 := by
  intro h1 h2 b hb
  rcases mod432_props hb with ⟨_, hsplit, hb_odd, _⟩
  rcases hsplit with rfl | hb437
  · rcases h1 with ⟨d, N, hd, hden5⟩
    have _ := convergent_density_of_five hden5
    exact ⟨d, N, hd, hden5⟩
  · exact h2 b hb437 hb hb_odd (dyadic_odd_predecessor_reaches_b hb)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1
