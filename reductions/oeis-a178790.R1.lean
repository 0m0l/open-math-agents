import OMAStatements.S_oeis_a178790
import Mathlib

/-!
The weighted divisibility is the univariate specialization of a result of
Zhi-Wei Sun (arXiv:1101.1946), also covered by Guo's generalization
(arXiv:1108.1546). The proof below uses a binomial telescoping identity.
The two remaining hypotheses are the two branches of Sun's supercongruence.
-/

namespace OMA.R_oeis_a178790_R1

open OMA.S_oeis_a178790

private def summand (k j : ℕ) : ℕ := (k.choose j * (k + j).choose j) ^ 2

private def boundary (k j : ℕ) : ℕ := (k - j) * k.choose j * (k + j).choose j

private theorem choose_step (k j : ℕ) :
    (k + 1 - j) * (k + 1).choose j = (k + 1) * k.choose j := by
  simpa only [mul_comm] using (Nat.choose_mul_succ_eq k j).symm

private theorem boundary_step (k j : ℕ) :
    boundary (k + 1) j = (k + j + 1) * k.choose j * (k + j).choose j := by
  have right : (k + 1) * (k + 1 + j).choose j = (k + j + 1) * (k + j).choose j := by
    calc
      _ = (k + j + 1).choose j * (k + j + 1 - j) := by
        rw [show k + j + 1 - j = k + 1 by omega, show k + j + 1 = k + 1 + j by omega]
        exact mul_comm _ _
      _ = _ := (Nat.choose_mul_succ_eq (k + j) j).symm.trans (mul_comm _ _)
  unfold boundary
  calc
    _ = k.choose j * ((k + 1) * (k + 1 + j).choose j) := by rw [choose_step]; ring
    _ = _ := by rw [right]; ring

private theorem telescope_step (k j : ℕ) :
    boundary (k + 1) j ^ 2 =
      boundary k j ^ 2 + (2 * j + 1) * ((2 * k + 1) * summand k j) := by
  rw [boundary_step]
  unfold boundary summand
  by_cases le : j ≤ k
  · have hk : k + j + 1 = (k - j) + (2 * j + 1) := by omega
    have hk' : 2 * k + 1 = 2 * (k - j) + (2 * j + 1) := by omega
    rw [hk, hk']
    ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge le)]

private theorem telescope (n j : ℕ) :
    (2 * j + 1) * (∑ k ∈ Finset.range n, (2 * k + 1) * summand k j) =
      boundary n j ^ 2 := by
  induction n with
  | zero => simp [boundary]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, telescope_step]

private theorem index_dvd_boundary (n j : ℕ) : n ∣ boundary n j := by
  cases n with
  | zero => simp [boundary]
  | succ n =>
    refine ⟨n.choose j * (n + 1 + j).choose j, ?_⟩
    unfold boundary
    rw [choose_step]
    ring

private theorem odd_dvd_boundary (n j : ℕ) : (2 * j + 1) ∣ boundary n j := by
  cases n with
  | zero => simp [boundary]
  | succ n =>
    refine ⟨(n + 1 + j).choose (2 * j + 1) * (2 * j).choose j, ?_⟩
    have select := Nat.choose_mul (n := n + 1 + j) (k := 2 * j + 1) (s := j)
      (by omega)
    rw [show n + 1 + j - j = n + 1 by omega, show 2 * j + 1 - j = j + 1 by omega]
      at select
    have central := (Nat.choose_mul_succ_eq (2 * j) j).symm
    rw [show 2 * j + 1 - j = j + 1 by omega] at central
    unfold boundary
    rw [choose_step, Nat.add_one_mul_choose_eq]
    calc
      _ = ((n + 1 + j).choose j * (n + 1).choose (j + 1)) * (j + 1) := by ring
      _ = (n + 1 + j).choose (2 * j + 1) * ((2 * j + 1).choose j * (j + 1)) := by
        rw [← select]
        ring
      _ = _ := by rw [central]; ring

private theorem column_dvd (n j : ℕ) :
    n ∣ ∑ k ∈ Finset.range n, (2 * k + 1) * summand k j := by
  obtain ⟨u, hu⟩ := index_dvd_boundary n j
  obtain ⟨v, hv⟩ := odd_dvd_boundary n j
  refine ⟨u * v, mul_left_cancel₀ (by omega : 2 * j + 1 ≠ 0) ?_⟩
  rw [telescope, pow_two]
  calc
    _ = (n * u) * ((2 * j + 1) * v) := congrArg₂ (· * ·) hu hv
    _ = _ := by ring

private theorem apery_eq_rectangular {k n : ℕ} (hk : k ∈ Finset.range n) :
    apery k = ∑ j ∈ Finset.range n, summand k j := by
  unfold apery
  simp only [summand, mul_pow]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  intro j _ outside
  have hj : k < j := by simpa using outside
  simp [Nat.choose_eq_zero_of_lt hj]

private theorem weighted_dvd (n : ℕ) :
    n ∣ ∑ k ∈ Finset.range n, (2 * k + 1) * apery k := by
  have swapped :
      (∑ k ∈ Finset.range n, (2 * k + 1) * apery k) =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (2 * k + 1) * summand k j := by
    calc
      _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, (2 * k + 1) * summand k j := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [apery_eq_rectangular hk, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  rw [swapped]
  exact Finset.dvd_sum fun j _ => column_dvd n j

/-- The vanishing congruence at the inert primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → p ^ 2 ∣ ∑ k ∈ Finset.range p, apery k

/-- The trace congruence at the split primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → 3 < p →
    ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
      (p : ℤ) ^ 2 ∣ (∑ k ∈ Finset.range p, (apery k : ℤ)) - (4 * x ^ 2 - 2 * p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178790.main := by
  intro inert split
  exact ⟨fun n _ => weighted_dvd n, fun p prime => ⟨inert p prime, split p prime⟩⟩

end OMA.R_oeis_a178790_R1
