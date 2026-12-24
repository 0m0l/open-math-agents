import OMAStatements.S_oeis_a087445

-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e365addd0889b331ab5b42500d85b3d84f65a8cb/proofs/oeis-a087445.lean

/-!
Every positive Collatz trajectory hits the class 1 or 5 modulo 12.
The first odd step clears divisibility by three. After halving to an odd number,
each pair of steps from the class 3 modulo 4 removes one factor of two from
the successor of the current odd number.
-/

namespace OMA.P_oeis_a087445

open OMA.S_oeis_a087445

private theorem reach_odd (m : ℕ) (hm : 0 < m) :
    ∃ k, collatz^[k] m % 2 = 1 ∧ (m % 3 ≠ 0 → collatz^[k] m % 3 ≠ 0) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases odd : m % 2 = 1
    · exact ⟨0, odd, id⟩
    · obtain ⟨k, parity, three⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨k+1, ?_⟩
      rw [Function.iterate_succ_apply, collatz, if_pos (by omega)]
      exact ⟨parity, fun h => three (by omega)⟩

private theorem from_odd (e y : ℕ) (odd : y % 2 = 1) (three : y % 3 ≠ 0)
    (bound : ¬ 2^e ∣ y+1) :
    ∃ k, collatz^[k] y % 12 = 1 ∨ collatz^[k] y % 12 = 5 := by
  induction e generalizing y with
  | zero => simp at bound
  | succ e ih =>
    by_cases done_ : y % 4 = 1
    · exact ⟨0, by change y % 12 = 1 ∨ y % 12 = 5; omega⟩
    · let z := (3*y+1)/2
      have nextBound : ¬ 2^e ∣ z+1 := by
        intro hz
        have eqn : z+1 = 3*((y+1)/2) := by dsimp [z]; omega
        rw [eqn] at hz
        have half := (Nat.Coprime.pow_left e (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hz
        apply bound
        rw [pow_succ', show y+1 = 2*((y+1)/2) by omega]
        exact Nat.mul_dvd_mul_left 2 half
      obtain ⟨k,hk⟩ := ih z (by dsimp [z]; omega) (by dsimp [z]; omega) nextBound
      refine ⟨k+2, ?_⟩
      simpa only [Function.iterate_succ_apply, collatz, if_neg (show y%2 ≠ 0 by omega),
        if_pos (show (3*y+1)%2 = 0 by omega)] using hk

end OMA.P_oeis_a087445

open OMA.S_oeis_a087445 OMA.P_oeis_a087445 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087445.main := by
  intro n hn
  obtain ⟨i, hi, _⟩ := reach_odd n hn
  obtain ⟨j, hj, h⟩ := reach_odd (3*collatz^[i] n+1) (by omega)
  obtain ⟨k,hk⟩ := from_odd _ _ hj (h (by omega))
    (Nat.not_dvd_of_pos_of_lt (by omega) Nat.lt_two_pow_self)
  refine ⟨k+(j+(1+i)),?_⟩
  simp only [Function.iterate_add_apply, Function.iterate_one]
  rw [collatz, if_neg (by omega)]
  let v := collatz^[k] (collatz^[j] (3*collatz^[i] n+1))
  refine ⟨(v+1)/6+1, by omega, ?_⟩
  unfold a
  split <;> omega
