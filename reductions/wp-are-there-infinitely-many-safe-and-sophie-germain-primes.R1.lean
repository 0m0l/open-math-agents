import OMAStatements.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace OMA.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R1

/-- A lower sieve estimate for all rough inputs with a prime companion in this class. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  23 * 2 ^ k ≤ 4 * (k + 1) ^ 2 *
    ((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun n : ℕ =>
      n % 12 = 11 ∧ (2 * n + 1).Prime ∧ 2 ^ (k + 1) ≤ n.minFac ^ 8)).card

/-- An upper estimate along unbounded dyads, counting only the composite inputs. -/
def H2 : Prop := ∀ K : ℕ, ∃ k ≥ K,
  2 * (k + 1) ^ 2 *
    (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun n : ℕ =>
      n % 12 = 11 ∧ (2 * n + 1).Prime ∧ 2 ^ (k + 1) ≤ n.minFac ^ 8)).filter
      (fun n => ¬ n.Prime)).card ≤ 11 * 2 ^ k

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_safe_and_sophie_germain_primes.main := by
  intro ⟨K, lower⟩ upper
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hupper⟩ := upper (max K N)
  have hlower := lower k ((le_max_left K N).trans hk)
  let A := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun n : ℕ =>
    n % 12 = 11 ∧ (2 * n + 1).Prime ∧ 2 ^ (k + 1) ≤ n.minFac ^ 8)
  change 23 * 2 ^ k ≤ 4 * (k + 1) ^ 2 * A.card at hlower
  change 2 * (k + 1) ^ 2 * (A.filter (fun n => ¬ n.Prime)).card ≤ 11 * 2 ^ k at hupper
  have witness : ∃ p ∈ A, Nat.Prime p := by
    by_contra! hall
    have heq : A.filter (fun n => ¬ n.Prime) = A := by
      ext n
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hall n
    rw [heq] at hupper
    have h := calc
      23 * 2 ^ k ≤ 4 * (k + 1) ^ 2 * A.card := hlower
      _ = 2 * (2 * (k + 1) ^ 2 * A.card) := by ring
      _ ≤ 2 * (11 * 2 ^ k) := Nat.mul_le_mul_left _ hupper
    have hpos : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
    omega
  obtain ⟨p, hp, hprime⟩ := witness
  obtain ⟨hinterval, _, hcompanion, _⟩ := Finset.mem_filter.mp hp
  have hstart := (Finset.mem_Ioc.mp hinterval).1
  have hNk := (le_max_right K N).trans hk
  exact ⟨p, ⟨hprime, hcompanion⟩, hNk.trans_lt (k.lt_two_pow_self.trans hstart)⟩

end OMA.R_wp_are_there_infinitely_many_safe_and_sophie_germain_primes_R1
