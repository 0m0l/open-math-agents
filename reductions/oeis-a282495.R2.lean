import OMAStatements.S_oeis_a282495

-- Reduction oeis-a282495.R2 of A282495
-- Credit: @joce

namespace OMA.R_oeis_a282495_R2

/-- The odd positive integers with no nontrivial fourth-power divisor
have a representation of the required form. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2)

/-- The even positive integers with no nontrivial fourth-power divisor
have a representation of the required form. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (y ^ 2 + 228 * y * z + 60 * z ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282495.main := by
  intro hodd heven n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hfree : ∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n
    · rcases Nat.even_or_odd n with hp | hp
      · exact heven n hn hp hfree
      · exact hodd n hn hp hfree
    · push Not at hfree
      obtain ⟨k, hk, hd⟩ := hfree
      obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hn
      have hpow : 1 < k ^ 4 := one_lt_pow₀ hk (by decide)
      have hlt : m < k ^ 4 * m := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hpow hm
      obtain ⟨x, y, z, w, hw, hrep, ⟨q, hq⟩⟩ := ih m hlt hm
      refine ⟨k * x, k ^ 2 * y, k ^ 2 * z, k ^ 2 * w, by positivity, ?_, ⟨k ^ 2 * q, ?_⟩⟩
      · calc
          k ^ 4 * m = k ^ 4 * (x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2) :=
            congrArg (fun q => k ^ 4 * q) hrep
          _ = _ := by ring
      · calc
          _ = k ^ 4 * (y ^ 2 + 228 * y * z + 60 * z ^ 2) := by ring
          _ = k ^ 4 * (q * q) := congrArg (fun r => k ^ 4 * r) hq
          _ = _ := by ring

end OMA.R_oeis_a282495_R2
