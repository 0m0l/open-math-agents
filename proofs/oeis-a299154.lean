import OMAStatements.S_oeis_a299154

/-!
# Proof of OEIS-A299154 conjecture

Credit: @AkiRA-COM-FP
-/

open OMA.S_oeis_a299154

-- L: k digit-sum steps keep m mod 9 and land below 10 once m < k + 10 (term-mode Nat.rec);
-- then Dirichlet primes p with p mod 9 = d have digital root d.
theorem OMA.solution : type_of% @OMA.S_oeis_a299154.main := by
  have L : ∀ k m, m < k + 10 → (fun j => (Nat.digits 10 j).sum)^[k] m % 9 = m % 9 ∧
      (fun j => (Nat.digits 10 j).sum)^[k] m < 10 :=
    fun k => Nat.rec (fun m => (⟨rfl, ·⟩)) (fun k ih m h => (ih _ (by
      rcases m.eq_zero_or_pos with rfl | g
      · simp
      simp only [Nat.digits_def' (by decide : 1 < 10) g, List.sum_cons]
      have := Nat.digit_sum_le 10 (m / 10)
      omega)).imp (·.trans (Nat.modEq_nine_digits_sum m).symm) id) k
  intro d hd
  refine (Nat.infinite_setOfPred_prime_and_modEq (by decide) (by revert d; decide : d.Coprime 9)).mono ?_
  rintro p ⟨hp, h⟩
  have := L p p (by omega)
  simp at hd
  unfold digitalRoot Nat.ModEq at *
  exact ⟨hp, by omega⟩
