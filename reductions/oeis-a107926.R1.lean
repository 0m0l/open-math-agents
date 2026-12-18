import OMAStatements.S_oeis_a107926

-- Reduction oeis-a107926.R1 of OEIS A107926: least k = p + q with p - q = 2n for the nearest symmetric prime pair.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the arithmetic content of Wilson's observation: for primes q = c - i >= 5 and p = c + i,
-- both are 1 or 2 mod 3 and p - q = 2i, so p + q = 2c is divisible by 6 exactly when 3 does not
-- divide i. H2 is the open core: for every i >= 2 the nearest symmetric prime pair exists (a weak
-- de Polignac statement) and its smaller prime is at least 5 (excluding c - i = 3 is Goldbach-type:
-- it needs 2c to be a sum of two primes >= 5 at distance less than 2i). The case i = 0 is direct:
-- the center is 2 and a 0 = 4.

namespace OMA.R_oeis_a107926_R1

open OMA.S_oeis_a107926

/-- Divisibility of `2c` by `6` for a symmetric prime pair `c - i, c + i` with `c - i ≥ 5`. -/
def H1 : Prop :=
  ∀ i c : ℕ, i ≤ c → 5 ≤ c - i → (c - i).Prime → (c + i).Prime →
    (¬ 3 ∣ i → 6 ∣ 2 * c) ∧ (3 ∣ i → ¬ 6 ∣ 2 * c)

/-- For `i ≥ 2` the nearest symmetric prime pair at distance `i` exists and has smaller prime `≥ 5`. -/
def H2 : Prop :=
  ∀ i : ℕ, 2 ≤ i →
    ∃ c, c ∈ {c : ℕ | i ≤ c ∧ (c - i).Prime ∧ (c + i).Prime ∧
      ∀ m < i, ¬ ((c - m).Prime ∧ (c + m).Prime)} ∧ 5 ≤ center i - i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a107926.main := by
  intro h1 h2 i hi
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · -- i = 0 (i = 1 is excluded)
    have hi0 : i = 0 := by omega
    subst hi0
    have hc : center 0 = 2 := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨Nat.zero_le 2, Nat.prime_two, Nat.prime_two, fun m hm => absurd hm (by omega)⟩
      · exact le_csInf ⟨2, Nat.zero_le 2, Nat.prime_two, Nat.prime_two, fun m hm => absurd hm (by omega)⟩
          (fun c hc => by simpa using hc.2.1.two_le)
    refine ⟨fun h => absurd (dvd_zero 3) h, fun _ => ?_⟩
    simp only [a, hc]
    decide
  · obtain ⟨c, hcmem, h5⟩ := h2 i hge
    have hmem := Nat.sInf_mem ⟨c, hcmem⟩
    obtain ⟨hle, hq, hp, -⟩ := hmem
    exact h1 i (center i) hle h5 hq hp

end OMA.R_oeis_a107926_R1
