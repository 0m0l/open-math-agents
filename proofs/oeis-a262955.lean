import OMAStatements.S_oeis_a262955

/-!
# A disproof of Sun's conjecture on OEIS A262955

Like the accepted disproof for the template entry A262999, we exhibit an n outside the printed
list with a(n) = 1. Here n = 4000: the only pair is (6, 20), with
4000 = 6^4 + 20*21/2 + 2*p_5(29) and p_5(29) = 1247. The OEIS b-file of A262955 also lists
a(4000) = 1. Bounds x < 8, y < 89 and index k < 53 reduce the claim to a finite kernel check,
stated additively (no truncated subtraction) so that its Decidable instance stays small.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262955.main) := fun h => by
  have c : ∀ x < 8, ∀ y < 89, ∀ k < 53, x^4 + y*(y+1)/2 + k*(3*k-1)/2 = 4000 ∨
    x^4 + y*(y+1)/2 + 2*(k*(3*k-1)/2) = 4000 → (x, y) = (6, 20) := by decide +kernel
  simpa using h.2 4000 <| Set.ncard_eq_one.2 ⟨_, Set.ext fun p => ⟨by
    rintro ⟨-, _, ⟨k, _⟩ | ⟨_, ⟨k, rfl⟩, _⟩⟩ <;> exact c _ (lt_of_pow_lt_pow_left' 4 (by omega : p.1^4 < 8^4))
      _ (by by_contra! g; have := Nat.mul_le_mul g (by omega : 90 ≤ p.2+1); omega) k
      (by by_contra! g; have := Nat.mul_le_mul g (by omega : 158 ≤ 3*k-1); omega) (by omega),
    fun h => h ▸ ⟨by decide, by decide, .inr ⟨_, ⟨29, rfl⟩, rfl⟩⟩⟩⟩
