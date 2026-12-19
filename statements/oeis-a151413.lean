import Mathlib

/-!
# OEIS A151413 and positions of the primes in A160256

Sources: https://oeis.org/A151413, https://oeis.org/A160256, https://oeis.org/A160218
Credit: @shingokmg

Read A160218 as the indices of prime terms in order of encounter, as in
its PARI program and the comments distinguishing encounter order from
the increasing order of the primes. Indices in all three entries start at 1.
-/

namespace OMA.S_oeis_a151413

/-- The terms of A160256 in reverse order, starting with the first two terms. -/
noncomputable def reversedPrefix : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 =>
    let previous := reversedPrefix k
    let next := sInf {m : ℕ | 0 < m ∧ m ∉ previous ∧
      previous.getD 1 0 ∣ m * previous.getD 0 0}
    next :: previous

noncomputable def term (i : ℕ) : ℕ :=
  (reversedPrefix i).reverse.getD (i - 1) 0

/-- The first positive index satisfying the predicate, or -1 if there is none. -/
noncomputable def firstIndex (P : ℕ → Prop) : ℤ := by
  classical
  exact if ∃ i, 0 < i ∧ P i then Int.ofNat (sInf {i : ℕ | 0 < i ∧ P i}) else -1

/-- A151413 assigns an index to a value of A160256. -/
noncomputable def valueIndex (m : ℕ) : ℤ :=
  firstIndex (fun i => term i = m)

/-- A160218 assigns an index to the nth prime encounter. -/
noncomputable def primeEncounterIndex (n : ℕ) : ℤ :=
  firstIndex (fun i => (term i).Prime ∧
    ((Finset.Ico 1 i).filter (fun j => (term j).Prime)).card = n - 1)

theorem main : ∀ n : ℕ, 0 < n →
    primeEncounterIndex n = valueIndex (Nat.nth Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a151413
