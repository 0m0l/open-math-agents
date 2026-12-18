import FormalConjectures.ErdosProblems.«402»

namespace OMA.R_Erdos402_erdos_402_variants_equality_R3

-- Credit: @bigdegenenergy

/-- A member coprime to all members forces the set to be the initial interval.
The condition includes the member itself, so it is equivalent to membership of 1. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty →
    (∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) →
    (∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b) →
    A = Finset.Icc 1 A.card

/-- The remaining classification when no member is coprime to all members. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) →
    (¬ ∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b) →
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
    A = {2, 3, 4, 6}

theorem h1_proved : H1 := by
  intro A hzero hne hbound ⟨b, hb, hcop⟩
  have hcard : (0 : ℚ) < A.card := by exact_mod_cast hne.card_pos
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have hpos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (fun he => hzero (he ▸ ha))
    have hg : a.gcd b = 1 := hcop a ha
    have hle : (a / A.card : ℚ) ≤ 1 := by simpa [hg] using hbound a ha b hb
    have hle' : (a : ℚ) ≤ A.card := by
      simpa only [one_mul] using (div_le_iff₀ hcard).mp hle
    exact Finset.mem_Icc.mpr ⟨hpos, by exact_mod_cast hle'⟩
  · simp [Nat.card_Icc]

theorem main : H1 → H2 → type_of% @Erdos402.erdos_402.variants.equality := by
  intro interval remainder A hzero hne hgcd hbound
  by_cases hc : ∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b
  · exact Or.inl (interval A hzero hne hbound hc)
  · exact Or.inr (remainder A hzero hne hgcd hbound hc)

end OMA.R_Erdos402_erdos_402_variants_equality_R3
