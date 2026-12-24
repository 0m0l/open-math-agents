import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1_H2_R1

/-! Splits `Erdos647.erdos_647.variants.lim.R1.H2.R1.H1` into `M ≤ 2`, the `M = 3` progressions modulo `2882880`, and `4 ≤ M ≤ 10000`. -/

-- Credit: @ava-huang-dev

namespace OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∀ n : ℕ, 7 ≤ n → ∃ m : ℕ, m < n ∧ n + 2 ≤ m + m.divisors.card) ∧
  (∀ n : ℕ, 97368 < n → (∀ m : ℕ, m < n → m + m.divisors.card ≤ n + 2) →
    720720 ∣ n ∨ ∃ u : ℕ, n = 360360 * (8 * u + 3))

def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (720720 ∣ n ∨ ∃ u : ℕ, n = 360360 * (8 * u + 3)) →
    ∃ m : ℕ, m < n ∧ n + 3 ≤ m + m.divisors.card

def H3 : Prop :=
  ∀ M : ℕ, 4 ≤ M → M ≤ 10000 →
    ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R1.H1 := by
  classical
  rintro ⟨hsharp, hwheel⟩ htwo hhigh M hM
  by_cases hle2 : M ≤ 2
  · refine ⟨7, fun n hn => ?_⟩
    obtain ⟨m, hmn, hle⟩ := hsharp n hn
    exact ⟨m, hmn, by omega⟩
  by_cases hM3 : M = 3
  · subst hM3
    obtain ⟨N₀, hN₀⟩ := htwo
    refine ⟨max N₀ 97369, fun n hn => ?_⟩
    by_contra! hno
    have hbound : ∀ m : ℕ, m < n → m + m.divisors.card ≤ n + 2 := fun m hmn => by
      have := hno m hmn; omega
    obtain ⟨m, hmn, hhit⟩ := hN₀ n (le_trans (le_max_left _ _) hn) (hwheel n (by omega) hbound)
    exact (hno m hmn).not_ge hhit
  · exact hhigh M (by omega) hM

end OMA.R_Erdos647_erdos_647_variants_lim_R1_H2_R1_H1_R1
