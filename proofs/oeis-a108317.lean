import OMAStatements.S_oeis_a108317

namespace OMA.S_oeis_a108317

theorem repeatDigits_succ (n k : ℕ) :
    repeatDigits n (k + 1) = n + 10 ^ (Nat.digits 10 n).length * repeatDigits n k := by
  change Nat.ofDigits 10 (Nat.digits 10 n ++ (List.replicate k (Nat.digits 10 n)).flatten) = _
  rw [Nat.ofDigits_append, Nat.ofDigits_digits]
  rfl

theorem repeatDigits_add_not_prime {n k d : ℕ}
    (hd : 1 < d) (hn : d < n + 1)
    (hbase : 10 ^ (Nat.digits 10 n).length ≡ 1 [MOD d])
    (hblock : d ∣ n + 1) (hk : 0 < k) :
    ¬ (repeatDigits n k + k).Prime := by
  have hdiv : ∀ j : ℕ, d ∣ repeatDigits n j + j := by
    intro j
    induction j with
    | zero => simp [repeatDigits]
    | succ j ih =>
      apply Nat.modEq_zero_iff_dvd.mp
      rw [repeatDigits_succ]
      calc
        n + 10 ^ (Nat.digits 10 n).length * repeatDigits n j + (j + 1)
            ≡ n + 1 * repeatDigits n j + (j + 1) [MOD d] :=
          ((hbase.mul_right _).add_left n).add_right _
        _ = (n + 1) + (repeatDigits n j + j) := by
          rw [one_mul]
          ac_rfl
        _ ≡ 0 [MOD d] := by
          simpa only [zero_add] using hblock.modEq_zero_nat.add ih.modEq_zero_nat
  have hle : n ≤ repeatDigits n k := by
    cases k with
    | zero => omega
    | succ j =>
      rw [repeatDigits_succ]
      exact Nat.le_add_right _ _
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (hdiv k) with h | h <;> omega

end OMA.S_oeis_a108317

theorem OMA.solution : type_of% @OMA.S_oeis_a108317.main := by
  intro n hn k hk
  fin_cases hn <;>
    first
    | exact OMA.S_oeis_a108317.repeatDigits_add_not_prime (d := 3)
        (by decide) (by decide) (by decide +kernel) (by decide) hk
    | exact OMA.S_oeis_a108317.repeatDigits_add_not_prime (d := 11)
        (by decide) (by decide) (by decide +kernel) (by decide) hk
