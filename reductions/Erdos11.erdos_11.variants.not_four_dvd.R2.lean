import FormalConjectures.ErdosProblems.«11»

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2

-- Credit: @bigdegenenergy

/-- In the finite range, the six powers from 1 to 32 suffice. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n < 1000 → ¬ 4 ∣ n →
    ∃ l : Fin 6, 2 ^ (l : ℕ) < n ∧ Squarefree (n - 2 ^ (l : ℕ))

/-- The unbounded odd case. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → Odd n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- The unbounded case in the only remaining even residue class. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 4 = 2 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → H3 → type_of% @Erdos11.erdos_11.variants.not_four_dvd := by
  intro h1 h2 h3 n hn hn'
  by_cases hsmall : n < 1000
  · obtain ⟨l, hl, hsf⟩ := h1 n hn' hsmall hn
    exact ⟨n - 2 ^ (l : ℕ), (l : ℕ), hsf, (Nat.sub_add_cancel hl.le).symm⟩
  · have hlarge : 1000 ≤ n := Nat.le_of_not_gt hsmall
    by_cases hodd : Odd n
    · exact h2 n hlarge hodd
    · have hmod2 : n % 2 ≠ 1 := fun h => hodd (Nat.odd_iff.mpr h)
      have hmod4 : n % 4 ≠ 0 := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h)
      exact h3 n hlarge (by omega)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2
