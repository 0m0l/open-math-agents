import OMAReductions.R_Dickson_infinite_cousin_primes_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of Dickson.infinite_cousin_primes.R1.H2.R1 at L = 1682.
  For every L ≤ 1682, X = 1682 ≥ L has k = 1683 ∈ Ioc 1682 3364 with
  6 * 1683 + 1 = 10099 and 6 * 1683 + 5 = 10103 both prime.
  The leftover is every L > 1682.
-/

namespace OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 1682 → ∃ X : ℕ, L ≤ X ∧
    ((Ioc X (2 * X)).filter fun k =>
      6 * k + 1 < (6 * k + 1).minFac ^ 3 ∧ 6 * k + 5 < (6 * k + 5).minFac ^ 3).Nonempty

def H2 : Prop :=
  ∀ L : ℕ, 1682 < L → ∃ X : ℕ, L ≤ X ∧
    ((Ioc X (2 * X)).filter fun k =>
      6 * k + 1 < (6 * k + 1).minFac ^ 3 ∧ 6 * k + 5 < (6 * k + 5).minFac ^ 3).Nonempty

theorem H1_holds : H1 := by
  intro L hL
  refine ⟨1682, hL, 1683, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩
  · have h1 : 6 * 1683 + 1 = 10099 := by norm_num
    rw [h1, (by norm_num : (10099 : ℕ).Prime).minFac_eq]
    norm_num
  · have h2 : 6 * 1683 + 5 = 10103 := by norm_num
    rw [h2, (by norm_num : (10103 : ℕ).Prime).minFac_eq]
    norm_num

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1.H1 := by
  intro h1 h2 L
  rcases Nat.lt_or_ge 1682 L with h | h
  · exact h2 L h
  · exact h1 L h

end OMA.R_Dickson_infinite_cousin_primes_R1_H2_R1_H1_R1
