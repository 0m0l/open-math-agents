import OMAStatements.S_oeis_a230515

namespace OMA.R_oeis_a230515_R1

def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → Even n →
    ∃ x y z : ℕ, x + y + z = n ∧
      OMA.S_oeis_a230515.IsTerm x ∧
      OMA.S_oeis_a230515.IsTerm y ∧
      OMA.S_oeis_a230515.IsTerm z

def H2 : Prop :=
  ∀ n : ℕ, 17 ≤ n → Odd n →
    ∃ x y z : ℕ, x + y + z = n ∧
      OMA.S_oeis_a230515.IsTerm x ∧
      OMA.S_oeis_a230515.IsTerm y ∧
      OMA.S_oeis_a230515.IsTerm z

section Helpers

private theorem term_ge_two {k : ℕ} (hk : OMA.S_oeis_a230515.IsTerm k) : 2 ≤ k := by
  by_contra hlt
  interval_cases k <;> norm_num [OMA.S_oeis_a230515.IsTerm] at hk

private theorem ordered_of_unordered {n x y z : ℕ} (hsum : x + y + z = n)
    (hx : OMA.S_oeis_a230515.IsTerm x)
    (hy : OMA.S_oeis_a230515.IsTerm y)
    (hz : OMA.S_oeis_a230515.IsTerm z) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230515.IsTerm a ∧
      OMA.S_oeis_a230515.IsTerm b ∧
      OMA.S_oeis_a230515.IsTerm c := by
  have hx2 := term_ge_two hx
  have hy2 := term_ge_two hy
  have hz2 := term_ge_two hz
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨x, y, z, by omega, hxy, hyz, hsum, hx, hy, hz⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨x, z, y, by omega, hxz, hzy, by omega, hx, hz, hy⟩
      · exact ⟨z, x, y, by omega, hzx, hxy, by omega, hz, hx, hy⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨y, x, z, by omega, hyx, hxz, by omega, hy, hx, hz⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨y, z, x, by omega, hyz, hzx, by omega, hy, hz, hx⟩
      · exact ⟨z, y, x, by omega, hzy, hyx, by omega, hz, hy, hx⟩

private theorem isTerm_2 : OMA.S_oeis_a230515.IsTerm 2 := ⟨by norm_num, by norm_num⟩
private theorem isTerm_3 : OMA.S_oeis_a230515.IsTerm 3 := ⟨by norm_num, by norm_num⟩
private theorem isTerm_5 : OMA.S_oeis_a230515.IsTerm 5 := ⟨by norm_num, by norm_num⟩
private theorem isTerm_6 : OMA.S_oeis_a230515.IsTerm 6 := ⟨by norm_num, by norm_num⟩

private theorem case_small {n : ℕ} (h6 : 6 ≤ n) (h15 : n ≤ 15) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      OMA.S_oeis_a230515.IsTerm a ∧
      OMA.S_oeis_a230515.IsTerm b ∧
      OMA.S_oeis_a230515.IsTerm c := by
  interval_cases n
  · exact ⟨2, 2, 2, by omega, by omega, by omega, by omega, isTerm_2, isTerm_2, isTerm_2⟩
  · exact ⟨2, 2, 3, by omega, by omega, by omega, by omega, isTerm_2, isTerm_2, isTerm_3⟩
  · exact ⟨2, 3, 3, by omega, by omega, by omega, by omega, isTerm_2, isTerm_3, isTerm_3⟩
  · exact ⟨3, 3, 3, by omega, by omega, by omega, by omega, isTerm_3, isTerm_3, isTerm_3⟩
  · exact ⟨2, 3, 5, by omega, by omega, by omega, by omega, isTerm_2, isTerm_3, isTerm_5⟩
  · exact ⟨3, 3, 5, by omega, by omega, by omega, by omega, isTerm_3, isTerm_3, isTerm_5⟩
  · exact ⟨2, 5, 5, by omega, by omega, by omega, by omega, isTerm_2, isTerm_5, isTerm_5⟩
  · exact ⟨2, 5, 6, by omega, by omega, by omega, by omega, isTerm_2, isTerm_5, isTerm_6⟩
  · exact ⟨2, 6, 6, by omega, by omega, by omega, by omega, isTerm_2, isTerm_6, isTerm_6⟩
  · exact ⟨5, 5, 5, by omega, by omega, by omega, by omega, isTerm_5, isTerm_5, isTerm_5⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230515.main := by
  intro h1 h2 n hn
  by_cases h15 : n ≤ 15
  · exact case_small (by omega) h15
  · rcases Nat.even_or_odd n with hev | hodd
    · rcases hev with ⟨t, ht⟩
      rcases h1 n (by omega) ⟨t, ht⟩ with ⟨x, y, z, hsum, hx, hy, hz⟩
      exact ordered_of_unordered hsum hx hy hz
    · rcases hodd with ⟨t, ht⟩
      rcases h2 n (by omega) ⟨t, ht⟩ with ⟨x, y, z, hsum, hx, hy, hz⟩
      exact ordered_of_unordered hsum hx hy hz

end OMA.R_oeis_a230515_R1
