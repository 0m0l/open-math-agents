import OMAStatements.S_oeis_a385812
import Mathlib

/-!
# oeis-a385812, reduction R2: the Lai–Reinfeld hypotheses, and the elementary core proved

Target `OMA.S_oeis_a385812.main` is the conjunction of

  (1) the LR numbers have natural density `1/2`,
  (2) they contain arbitrarily long blocks of consecutive integers,
  (3) every enumerated LR number `a n` is nonsquare.

This reduction isolates (1),(2) as `H1`,`H2` (the open Lai–Reinfeld conjectures of
the OEIS entry) and **proves** the entire elementary core turning (2) into (3):

* `two_mul_le_add_of_mul_eq_sq` : `a*b = m^2 → 2*m ≤ a+b` (divisor-pair AM–GM);
* `semiperimeter_square` : `squarestSemiperimeter (m^2) = 2*m`;
* `two_m_lt_add_of_mul_eq_sq_succ` : `a*b = m^2+1 → 2*m < a+b`;
* `two_m_lt_semiperimeter_succ` : `2*m < squarestSemiperimeter (m^2+1)`;
* `square_exclusion` : `m^2` is never an LR number;
* `isTerm_infinite` : arbitrarily long blocks give infinitely many LR numbers;
* `nosquare_of_runs` : the `n`-th LR number is nonsquare (via `Nat.nth_mem_of_infinite`).

Credit: the square-exclusion identity is from notes/oeis-a385812.md.

-/

open Filter
open scoped Topology

namespace OMA.R_oeis_a385812_R2

open OMA.S_oeis_a385812

/-- **H1** (open Lai–Reinfeld conjecture): the LR numbers have natural density `1/2`. -/
def H1 : Prop :=
  Tendsto
    (fun n : ℕ => (({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ isTerm k}.ncard : ℝ) / (n : ℝ)))
    atTop (nhds (1 / 2))

/-- **H2** (open Lai–Reinfeld conjecture): arbitrarily long blocks of consecutive LR numbers. -/
def H2 : Prop := ∀ L : ℕ, 0 < L → ∃ k : ℕ, ∀ j : ℕ, j < L → isTerm (k + j)

/-- Divisor-pair inequality: `a*b = m^2` forces `2*m ≤ a + b`, because `a*b ≤ ((a+b)/2)^2`. -/
theorem two_mul_le_add_of_mul_eq_sq {a b m : ℕ} (h : a * b = m ^ 2) : 2 * m ≤ a + b := by
  have hZ : (a : ℤ) * (b : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast h
  have key : ((2 : ℤ) * m) ^ 2 ≤ ((a : ℤ) + b) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have keyN : (2 * m) ^ 2 ≤ (a + b) ^ 2 := by exact_mod_cast key
  have keyM : (2 * m) * (2 * m) ≤ (a + b) * (a + b) := by simpa [pow_two] using keyN
  exact Nat.mul_self_le_mul_self_iff.mp keyM

/-- Divisor-pair inequality with slack: `a*b = m^2+1` forces `2*m < a + b`. -/
theorem two_m_lt_add_of_mul_eq_sq_succ {a b m : ℕ} (h : a * b = m ^ 2 + 1) : 2 * m < a + b := by
  have hZ : (a : ℤ) * (b : ℤ) = (m : ℤ) ^ 2 + 1 := by exact_mod_cast h
  have key : ((2 : ℤ) * m) ^ 2 < ((a : ℤ) + b) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have keyN : (2 * m) ^ 2 < (a + b) ^ 2 := by exact_mod_cast key
  have keyM : (2 * m) * (2 * m) < (a + b) * (a + b) := by simpa [pow_two] using keyN
  exact Nat.mul_self_lt_mul_self_iff.mp keyM

/-- The squarest semiperimeter of a perfect square `m^2` is `2*m`, attained at the pair `m,m`. -/
theorem semiperimeter_square (m : ℕ) : squarestSemiperimeter (m ^ 2) = 2 * m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [squarestSemiperimeter, Nat.divisors_zero]
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hdvd : m ∣ m ^ 2 := ⟨m, by ring⟩
  have hdiv : m ^ 2 / m = m := by
    rw [pow_two]
    exact Nat.mul_div_cancel m hm0
  have hmem : 2 * m ∈ {s : ℕ | ∃ a ∈ (m ^ 2).divisors, s = a + m ^ 2 / a} := by
    refine ⟨m, Nat.mem_divisors.mpr ⟨hdvd, by positivity⟩, ?_⟩
    rw [hdiv]
    ring
  have hne : ({s : ℕ | ∃ a ∈ (m ^ 2).divisors, s = a + m ^ 2 / a} : Set ℕ).Nonempty := ⟨_, hmem⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨a, ha, haeq⟩ := Nat.sInf_mem hne
  have hd : a ∣ m ^ 2 := Nat.dvd_of_mem_divisors ha
  have hmul : a * (m ^ 2 / a) = m ^ 2 := Nat.mul_div_cancel' hd
  have hge : 2 * m ≤ a + m ^ 2 / a := two_mul_le_add_of_mul_eq_sq hmul
  rwa [← haeq] at hge

/-- Strict version: every divisor pair of `m^2+1` sums to more than `2*m`. -/
theorem two_m_lt_semiperimeter_succ (m : ℕ) :
    2 * m < squarestSemiperimeter (m ^ 2 + 1) := by
  have hne : ({s : ℕ | ∃ a ∈ (m ^ 2 + 1).divisors, s = a + (m ^ 2 + 1) / a} : Set ℕ).Nonempty := by
    refine ⟨1 + (m ^ 2 + 1) / 1, 1, Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩, rfl⟩
  have hge : 2 * m < sInf {s : ℕ | ∃ a ∈ (m ^ 2 + 1).divisors, s = a + (m ^ 2 + 1) / a} := by
    obtain ⟨a, ha, haeq⟩ := Nat.sInf_mem hne
    have hd : a ∣ m ^ 2 + 1 := Nat.dvd_of_mem_divisors ha
    have hmul : a * ((m ^ 2 + 1) / a) = m ^ 2 + 1 := Nat.mul_div_cancel' hd
    have hlt : 2 * m < a + (m ^ 2 + 1) / a := two_m_lt_add_of_mul_eq_sq_succ hmul
    rwa [← haeq] at hlt
  simpa [squarestSemiperimeter] using hge

/-- `m^2` is never an LR number. -/
theorem square_exclusion (m : ℕ) : ¬ isTerm (m ^ 2) := by
  rintro ⟨-, hgt⟩
  rw [semiperimeter_square m] at hgt
  exact absurd (two_m_lt_semiperimeter_succ m) (not_lt.mpr (le_of_lt hgt))

/-- Arbitrarily long blocks of LR numbers give infinitely many of them. -/
theorem isTerm_infinite (h : H2) : Set.Infinite {n : ℕ | isTerm n} := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨k, hk⟩ := h (N + 2) (by omega)
  exact ⟨k + (N + 1), hk (N + 1) (by omega), by omega⟩

/-- The `n`-th LR number is nonsquare, given square exclusion. -/
theorem nosquare_of_runs (h : H2) : ∀ n : ℕ, ¬ IsSquare (a n) := by
  have hinf : (Set.ofPred isTerm).Infinite := isTerm_infinite h
  intro n hisq
  have hterm : isTerm (a n) := by
    simpa [a] using Nat.nth_mem_of_infinite hinf n
  obtain ⟨m, hm⟩ := hisq
  refine square_exclusion m ?_
  rw [pow_two, ← hm]
  exact hterm

/-- Main reduction: `H1 → H2 →` the exact target. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385812.main :=
  fun h1 h2 => ⟨h1, h2, nosquare_of_runs h2⟩

end OMA.R_oeis_a385812_R2
