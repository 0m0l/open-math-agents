import OMAStatements.S_oeis_a365938

/-!
Source: https://oeis.org/A365938

Every entry from the third column onward is even. It is enough to show
that the third column takes values at most 2 in each row parity. Taking
absolute differences with those entries keeps the second column at 1,
and the value 1 in the second column makes the first column alternate.
-/

namespace OMA.R_oeis_a365938_R2

open OMA.S_oeis_a365938

/-- The third column is bounded by 2 in even rows. -/
def H1 : Prop := ∀ k : ℕ, Even k → G k 2 ≤ 2

/-- The third column is bounded by 2 in odd rows. -/
def H2 : Prop := ∀ k : ℕ, Odd k → G k 2 ≤ 2

private theorem even_tail (k : ℕ) : ∀ j : ℕ, 2 ≤ j → Even (G k j) := by
  induction k with
  | zero =>
    intro j hj
    exact Nat.totient_even (by omega : 2 < j + 1)
  | succ k ih =>
    intro j hj
    have hleft : Even (G k (j + 1) : ℤ) := by
      exact_mod_cast ih (j + 1) (by omega)
    have hright : Even (G k j : ℤ) := by exact_mod_cast ih j hj
    exact (hleft.sub hright).natAbs

private theorem second_column (bound : ∀ k : ℕ, G k 2 ≤ 2) : ∀ k : ℕ, G k 1 = 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hcases : G k 2 = 0 ∨ G k 2 = 2 := by
      obtain ⟨a, ha⟩ := even_tail k 2 le_rfl
      have hk := bound k
      omega
    rcases hcases with h | h <;> simp [G, ih, h]

private theorem first_column (second : ∀ k : ℕ, G k 1 = 1) :
    ∀ k : ℕ, G k 0 = if Even k then 1 else 0 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : Even k <;> simp [G, second k, ih, Nat.even_add_one, hk]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365938.main := by
  intro he ho
  have bound (k : ℕ) : G k 2 ≤ 2 := (Nat.even_or_odd k).elim (he k) (ho k)
  exact ⟨first_column (second_column bound), second_column bound⟩

end OMA.R_oeis_a365938_R2
