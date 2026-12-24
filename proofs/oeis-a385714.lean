import OMAStatements.S_oeis_a385714

open OMA.S_oeis_a385714

-- One scaling lemma S gives both memberships; 1 is excluded by size, 2 by cubes mod 9 after 2^6 = 1 there.
theorem OMA.solution : type_of% @OMA.S_oeis_a385714.main := by
  have L (n k) : k ∈ R n → 1 < k := fun ⟨h0, x, y, z, hx, hxy, hyz, h⟩ => lt_of_le_of_ne' h0 (by rintro rfl; rw [one_pow] at h; have := Nat.le_self_pow three_ne_zero z; omega)
  have S (k a b c N m) : 0 < k ∧ 0 < a ∧ a < b ∧ b < c ∧ a ^ 3 + b ^ 3 + c ^ 3 = k ^ N → k ∈ R (3 * m + N) :=
    fun ⟨h0, _, _, _, h⟩ => ⟨h0, a * k ^ m, b * k ^ m, c * k ^ m, by positivity, by gcongr, by gcongr, by rw [pow_add, ← h]; ring⟩
  refine ⟨fun n _ _ => ?_, fun n _ _ => ?_⟩
  · rw [show n = 3 * ((n - 24) / 3) + 24 by omega]
    exact IsLeast.csInf_eq ⟨S 2 9 58 255 24 _ (by norm_num), L _⟩
  · rw [show n = 3 * ((n - 23) / 3) + 23 by omega]
    refine IsLeast.csInf_eq ⟨S 3 1658 3202 3843 23 _ (by norm_num), fun k hk => Nat.lt_of_le_of_ne (L _ _ hk) ?_⟩
    rintro rfl
    obtain ⟨-, x, y, z, -, -, -, h⟩ := hk
    have := congrArg (Nat.cast : ℕ → ZMod 9) h
    push_cast at this
    rw [pow_eq_pow_mod _ (by decide : (2 : ZMod 9) ^ 6 = 1)] at this
    exact (by decide : ∀ a b c : ZMod 9, ∀ k ∈ [2, 5], a ^ 3 + b ^ 3 + c ^ 3 ≠ 2 ^ k) _ _ _ _ (by simp; omega) this
