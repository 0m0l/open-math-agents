import OMAStatements.S_oeis_a265687

-- Reduction oeis-a265687.R1 of A265687: 3x+1 trajectories above the chord, finiteness
-- Credit: @vmancier
namespace OMA.R_oeis_a265687_R1

def H1 : Prop := {k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 4 = 1}.Finite

def H2 : Prop := {k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 8 = 3}.Finite

def H3 : Prop := {k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 8 = 7}.Finite

section Helpers

private theorem odd_of_P {k : ℕ} (h : OMA.S_oeis_a265687.P k) : k % 2 = 1 := by
  by_contra hev
  obtain ⟨h3, ⟨i, hi⟩, hall⟩ := h
  have hex : ∃ i : ℕ, OMA.S_oeis_a265687.T^[i] k = 1 := ⟨i, hi⟩
  have hmem := Nat.sInf_mem hex
  set r := OMA.S_oeis_a265687.steps k with hr
  have hrk : OMA.S_oeis_a265687.T^[r] k = 1 := hmem
  have hk2 : OMA.S_oeis_a265687.T k = k / 2 := by
    unfold OMA.S_oeis_a265687.T; rw [if_pos (by omega)]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    interval_cases hv : r
    · simp at hrk; omega
    · simp at hrk
      rw [hk2] at hrk
      omega
  have h1 := hall 1 (by omega) (by omega)
  simp only [Function.iterate_one, hk2] at h1
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
  have hjk : k / 2 = j := by omega
  rw [hjk] at h1
  subst hj
  have hj2 : 2 ≤ j := by omega
  push_cast at h1
  have hr' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
  have hj' : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj2
  nlinarith

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a265687.main := by
  intro h1 h2 h3
  have hsub : {k : ℕ | OMA.S_oeis_a265687.P k} ⊆
      {k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 4 = 1} ∪
      ({k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 8 = 3} ∪
        {k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 8 = 7}) := by
    intro k hk
    have ho := odd_of_P hk
    simp only [Set.mem_setOf_eq] at hk
    have hc : k % 4 = 1 ∨ k % 8 = 3 ∨ k % 8 = 7 := by omega
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases hc with h | h | h
    · exact Or.inl ⟨hk, h⟩
    · exact Or.inr (Or.inl ⟨hk, h⟩)
    · exact Or.inr (Or.inr ⟨hk, h⟩)
  exact Set.Finite.subset (h1.union (h2.union h3)) hsub

end OMA.R_oeis_a265687_R1
