import OMAStatements.S_mse_1159159

namespace OMA.R_mse_1159159_R1

-- Credit: @bigdegenenergy.

/-- The bounded Goldbach assertion, verifiable by finite computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 10000 → Even n →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a + b

/-- The open remainder: one finite set of positive exceptions works above the cutoff. -/
def H2 : Prop :=
  ∃ N : Finset ℕ, (∀ m ∈ N, 0 < m) ∧
    ∀ n : ℕ, 10000 < n → Even n →
      ∃ a b : ℕ, (a.Prime ∨ a ∈ N) ∧ (b.Prime ∨ b ∈ N) ∧ n = a + b

/-- Adjoin `1` for `2`; use two primes in the remaining bounded range and
retain all witnesses supplied by the tail assumption. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_1159159.main := by
  intro hsmall htail
  rcases htail with ⟨N, hpos, hlarge⟩
  refine ⟨insert 1 N, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact Nat.zero_lt_one
    · exact hpos m hm
  · intro n hn heven
    by_cases htwo : n = 2
    · subst n
      have hone : 1 ∈ insert 1 N := Finset.mem_insert_self 1 N
      exact ⟨1, 1, Or.inr hone, Or.inr hone, rfl⟩
    · by_cases hbound : n ≤ 10000
      · have hfour : 4 ≤ n := by
          obtain ⟨k, hk⟩ := heven
          omega
        obtain ⟨a, b, ha, hb, hab⟩ := hsmall n hfour hbound heven
        exact ⟨a, b, Or.inl ha, Or.inl hb, hab⟩
      · obtain ⟨a, b, ha, hb, hab⟩ := hlarge n (Nat.lt_of_not_ge hbound) heven
        have lift (x : ℕ) : x.Prime ∨ x ∈ N → x.Prime ∨ x ∈ insert 1 N := by
          rintro (hp | hm)
          · exact Or.inl hp
          · exact Or.inr (Finset.mem_insert.mpr (Or.inr hm))
        exact ⟨a, b, lift a ha, lift b hb, hab⟩

end OMA.R_mse_1159159_R1
