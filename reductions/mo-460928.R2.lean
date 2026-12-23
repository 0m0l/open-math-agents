import OMAStatements.S_mo_460928

-- Credit: @bigdegenenergy

namespace OMA.R_mo_460928_R2

/-- At a fixed sum of the bases, the fifth-power sum determines the unordered pair. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, a + b = c + d → a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Open remainder: distinct sums of positive bases give disjoint sets of fifth-power sums. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → a + b ≠ c + d →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

private lemma fixed_sum_int (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a + b = c + d)
    (hp : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hz : a + b = 0
  · exact Or.inl ⟨by omega, by omega⟩
  have hspos : 0 < a + b := by omega
  have hsq := congrArg (fun x : ℤ => x ^ 2) hs
  have hpos : 0 < (a + b) ^ 2 - a * b - c * d := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), pow_pos hspos 2]
  -- With sum s and product p, the fifth-power sum is s^5 - 5*s^3*p + 5*s*p^2.
  have hfactor : 5 * (a + b) * ((a + b) ^ 2 - a * b - c * d) * (c * d - a * b) = 0 := by
    calc
      _ = ((a + b) ^ 5 - 5 * (a + b) ^ 3 * (a * b) + 5 * (a + b) * (a * b) ^ 2) -
          ((a + b) ^ 5 - 5 * (a + b) ^ 3 * (c * d) + 5 * (a + b) * (c * d) ^ 2) := by ring
      _ = (a ^ 5 + b ^ 5) - (c ^ 5 + d ^ 5) := by
        congr 1
        · ring
        · rw [hs]
          ring
      _ = 0 := sub_eq_zero.mpr hp
  have hnonzero : 5 * (a + b) * ((a + b) ^ 2 - a * b - c * d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hspos.ne') hpos.ne'
  have hprod : c * d - a * b = 0 := (mul_eq_zero.mp hfactor).resolve_left hnonzero
  have hroot : (a - c) * (a - d) = 0 := by
    linear_combination a * hs + hprod
  rcases mul_eq_zero.mp hroot with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem h1_holds : H1 := by
  intro a b c d hs hp
  have hs' : (a : ℤ) + b = (c : ℤ) + d := by exact_mod_cast hs
  have hp' : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by
    exact_mod_cast hp
  rcases fixed_sum_int (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ)
      (by positivity) (by positivity) (by positivity) (by positivity) hs' hp' with h | h
  · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_460928.main := by
  intro h1 h2
  change OMA.S_mo_460928.IsSidon {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ m = n ^ 5}
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hp
  have hs : a + b = c + d := by
    by_contra hne
    exact h2 a b c d ha hb hc hd hne hp
  rcases h1 a b c d hs hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end OMA.R_mo_460928_R2
