import OMAReductions.R_oeis_a365259_R1

-- Reduction of the prime-occurrence step for OEIS A365259.
-- Credit: @Takagi-Keen
namespace OMA.R_oeis_a365259_R1_H1_R1

open OMA.S_oeis_a365259 (Eligible)

/-- The actual prime values in the greedy sequence are unbounded. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 1 = 1 ∧ a 2 = 2 ∧
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) ∧
    ∀ B : ℕ, ∃ q, q.Prime ∧ B < q ∧ ∃ i, 0 < i ∧ a i = q

/-- In a pair of consecutive primes, occurrence of the larger forces
occurrence of the smaller. Their positions need not be in numerical order. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (∀ r, p < r → r < q → ¬ Nat.Prime r) →
      (∃ i, 0 < i ∧ a i = q) → ∃ j, 0 < j ∧ a j = p

theorem main : H1 → H2 → OMA.R_oeis_a365259_R1.H1 := by
  classical
  rintro ⟨a, h1, h2, hmin, hunbounded⟩ hback
  refine ⟨a, h1, h2, hmin, ?_⟩
  intro p hp
  obtain ⟨q, hq, hpq, hocc⟩ := hunbounded p
  have ex : ∃ r : ℕ, p ≤ r ∧ r.Prime ∧ ∃ i, 0 < i ∧ a i = r :=
    ⟨q,hpq.le,hq,hocc⟩
  let s := Nat.find ex
  obtain ⟨hps, hsp, hsocc⟩ := Nat.find_spec ex
  change p ≤ s at hps
  rcases hps.eq_or_lt with he | hlt
  · exact he ▸ hsocc
  · let previous := (Finset.Ico p s).filter Nat.Prime
    have hne : previous.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hlt⟩,hp⟩⟩
    let r := previous.max' hne
    obtain ⟨hI, hrp⟩ := Finset.mem_filter.mp (previous.max'_mem hne)
    obtain ⟨hpr, hrs⟩ := Finset.mem_Ico.mp hI
    have hgap (u : ℕ) (hru : r < u) (hus : u < s) (hu : u.Prime) : False := by
      have hmem : u ∈ previous := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_trans hpr hru.le, hus⟩,hu⟩
      exact hru.not_ge (Finset.le_max' _ _ hmem)
    have hrocc := hback a h1 h2 hmin r s hrp hsp hrs hgap hsocc
    exact (Nat.find_min ex hrs ⟨hpr, hrp, hrocc⟩).elim

end OMA.R_oeis_a365259_R1_H1_R1
