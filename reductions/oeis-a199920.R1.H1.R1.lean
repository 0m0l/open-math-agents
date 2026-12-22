import OMAReductions.R_oeis_a199920_R1

-- Reduction oeis-a199920.R1.H1.R1 of step oeis-a199920.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a199920_R1_H1_R1

open scoped Pointwise

private def primeStarts : Set ℕ :=
  {p | p.Prime ∧ (p + 6).Prime}

private def twinCenters : Set ℕ :=
  {k | 1 ≤ k ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime}

private def squareCenters : Set ℕ :=
  {k | 1 ≤ k ∧ 4 ∣ k ∧ (6 * k - 1).Prime ∧
    ∃ q : ℕ, q.Prime ∧ 6 * k + 1 = q ^ 2}

def H1 : Prop :=
  ∀ n : ℕ, 11 < n →
    ∃ p ∈ primeStarts, ∃ k : ℕ,
      1 ≤ k ∧ n = p + k ∧ (6 * k - 1).Prime ∧
        6 * k + 1 ≤ (6 * k + 1).minFac ^ 2

def H2 : Prop :=
  (primeStarts + squareCenters) ∩ Set.Ioi 11 ⊆ primeStarts + twinCenters

private theorem four_dvd_of_square {k q : ℕ} (hsq : 6 * k + 1 = q ^ 2) :
    4 ∣ k := by
  have hq : q % 24 < 24 := Nat.mod_lt _ (by decide)
  have hmod : (q % 24) ^ 2 % 24 = (6 * k + 1) % 24 := by
    simpa [pow_two, Nat.mul_mod_mod, Nat.mod_mul_mod] using
      congrArg (fun x : ℕ => x % 24) hsq.symm
  have hkmod : (6 * k + 1) % 24 = 6 * (k % 4) + 1 := by omega
  rw [hkmod] at hmod
  interval_cases h : q % 24 <;> norm_num at hmod <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a199920_R1.H1 := by
  intro hsieve hreplace n hn
  obtain ⟨p, hp, k, hk, hsum, hleft, hsieved⟩ := hsieve n hn
  by_cases hright : (6 * k + 1).Prime
  · exact ⟨p, k, hk, hsum, hp.1, hp.2, hleft, hright⟩
  · have hsq : 6 * k + 1 = (6 * k + 1).minFac ^ 2 :=
      le_antisymm hsieved (Nat.minFac_sq_le_self (by omega) hright)
    have hq : (6 * k + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hkSquare : k ∈ squareCenters :=
      ⟨hk, four_dvd_of_square hsq, hleft, _, hq, hsq⟩
    have hnSquare : n ∈ primeStarts + squareCenters :=
      Set.mem_add.mpr ⟨p, hp, k, hkSquare, hsum.symm⟩
    obtain ⟨r, hr, s, hs, hrs⟩ :=
      Set.mem_add.mp (hreplace ⟨hnSquare, Set.mem_Ioi.mpr hn⟩)
    exact ⟨r, s, hs.1, hrs.symm, hr.1, hr.2, hs.2.1, hs.2.2⟩

end OMA.R_oeis_a199920_R1_H1_R1
