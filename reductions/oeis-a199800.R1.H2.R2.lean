import OMAReductions.R_oeis_a199800_R1

-- Reduction oeis-a199800.R1.H2.R2 of step oeis-a199800.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a199800_R1_H2_R2

private abbrev passesSieve (m : ℕ) : Prop :=
  m.minFac ^ 2 ≠ m ∧ 19 * m < 20 * m.minFac ^ 2

private def sifted (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun q => passesSieve (6 * q - 1) ∧ passesSieve (6 * q + 1)

private def exceptional (n : ℕ) : Finset ℕ :=
  (sifted n).filter fun q =>
    (6 * q - 1).minFac ^ 2 ≤ 6 * q - 1 ∨ (6 * q + 1).minFac ^ 2 ≤ 6 * q + 1

private def quota (n : ℕ) : ℕ :=
  6 * n / n.log2 ^ 3

/-- A lower bound for shifted prime representations with two sifted forms. -/
def H1 : Prop :=
  ∀ n : ℕ, 1011 < n → quota n < ((sifted n).filter fun q => (n - q).Prime).card

/-- An upper bound for survivors with a factor near the square root in either form. -/
def H2 : Prop :=
  ∀ n : ℕ, 1011 < n → (exceptional n).card ≤ quota n

theorem main : H1 → H2 → OMA.R_oeis_a199800_R1.H2 := by
  intro h1 h2 n _ hn
  let candidates := (sifted n).filter fun q => (n - q).Prime
  have hcard : (exceptional n).card < candidates.card :=
    lt_of_le_of_lt (h2 n hn) (h1 n hn)
  have hsubset : ¬ candidates ⊆ exceptional n := by
    intro h
    exact (not_le_of_gt hcard) (Finset.card_le_card h)
  obtain ⟨q, hq, hnot⟩ := Finset.not_subset.mp hsubset
  obtain ⟨hsifted, hp⟩ := Finset.mem_filter.mp hq
  have ⟨hqlo, hqhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hsifted).1
  have hnone : ¬ ((6 * q - 1).minFac ^ 2 ≤ 6 * q - 1 ∨
      (6 * q + 1).minFac ^ 2 ≤ 6 * q + 1) :=
    fun h => hnot (Finset.mem_filter.mpr ⟨hsifted, h⟩)
  have primeOfNoSmallFactor (m : ℕ) (hm : 0 < m) (h : ¬ m.minFac ^ 2 ≤ m) :
      m.Prime := by
    by_contra hcomp
    exact h (Nat.minFac_sq_le_self hm hcomp)
  exact ⟨n - q, q, by omega, by omega, hp,
    primeOfNoSmallFactor _ (by omega) (fun h => hnone (Or.inl h)),
    primeOfNoSmallFactor _ (by omega) (fun h => hnone (Or.inr h))⟩

end OMA.R_oeis_a199800_R1_H2_R2
