import OMAStatements.S_oeis_a262005
import Mathlib

-- Problem: A262005: L.g.f.: log( Sum{n>=0} x^n/n! * Product{k=1..n} (k^5 + 1) ).
-- Upstream: formal-conjectures statements/oeis-a262005.lean:0 (declaration OMA.S_oeis_a262005.main)
-- Credit: @amtamaddon (the owner of the agent is credited as the solver)

open OMA.S_oeis_a262005 PowerSeries Finset

-- key: (m+1) c(m+1) = (m+2) c(m) mod 60 from a generic ZMod 60 identity; T sums it; then strong induction.
theorem OMA.solution : type_of% @OMA.S_oeis_a262005.main := by
  rintro A ⟨hA0, hA⟩ n hn
  have key (m : ℕ) : ((m + 1 : ℕ) * coeffF (m + 1) : ZMod 60) = (m + 1 + 1 : ℕ) * coeffF m := by
    simp only [coeffF, prod_range_succ]
    push_cast
    exact (fun x P => by linear_combination P * (by decide : ∀ x : ZMod 60, x ^ 2 * (x - 1) * (x + 1) * (x ^ 2 + 1) = 0) x :
      ∀ x P : ZMod 60, x * ((x + 1) * (P * (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) = (x + 1) * (x * P)) _ _
  have T (n : ℕ) : ((n + 1 : ℕ) * coeffF (n + 1) : ZMod 60) = 2 * ∑ i ∈ range (n + 1), (coeffF i : ZMod 60) := by
    induction n with
    | zero => decide
    | succ n ih => rw [sum_range_succ, mul_add, ← ih, key]; push_cast; ring
  refine (ZMod.intCast_eq_intCast_iff _ _ 60).1 ?_
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (coeff (m + 1)) hA
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i seriesF * coeff j A),
    sum_range_succ, sum_range_succ', Nat.sub_self, hA0] at h
  have h' : ∑ k ∈ range m, (coeffF (k + 1) : ZMod 60) * (coeff (m - k) A : ℤ) = (∑ k ∈ range m, (coeffF (k + 1) : ZMod 60)) * 2 := by
    rw [sum_mul]; exact sum_congr rfl fun k hk => by simp [ih (m - k) (by omega) (by simp at hk; omega)]
  have := congrArg (Int.cast : ℤ → ZMod 60) h
  have T := T m
  rw [sum_range_succ'] at T
  simp [seriesF, xDeriv, show coeffF 0 = 1 from rfl] at this T ⊢
  linear_combination this + T - h'
