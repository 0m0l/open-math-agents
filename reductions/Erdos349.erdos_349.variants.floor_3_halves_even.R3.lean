import FormalConjectures.ErdosProblems.«349»

/-!
# A forbidden residue in blocks of odd floors

While the floors stay odd, the right endpoints of their unit intervals,
divided by two, follow the integer map m ↦ ⌊3m/2⌋. A state congruent to 1
modulo 4 prevents three consecutive odd floors starting at that state.
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3

/-- An odd block of length k + 3 excludes a hit at time k for any real seed. -/
def H1 : Prop :=
  ∀ (x : ℝ) (k : ℕ), (∀ i : ℕ, i ≤ k + 2 → Odd ⌊x * (3 / 2 : ℝ) ^ i⌋) →
    (fun m : ℤ => 3 * m / 2)^[k] (⌊x / 2⌋ + 1) % 4 ≠ 1

/-- Arbitrarily late dyadic seeds have a finite integer orbit segment hitting 1 mod 4. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n > N, ∃ k : ℕ, (fun m : ℤ => 3 * m / 2)^[k] (3 ^ n / 2 ^ (n + 1) + 1) % 4 = 1

theorem main : H1 → H2 → type_of% @Erdos349.erdos_349.variants.floor_3_halves_even := by
  intro block hits finite
  obtain ⟨N, hN⟩ := finite.bddAbove
  obtain ⟨n, hn, k, hit⟩ := hits N
  have seed : ⌊(3 / 2 : ℝ) ^ n / 2⌋ = (3 : ℤ) ^ n / 2 ^ (n + 1) := by
    have h := Int.floor_div_cast_of_nonneg (show 0 ≤ (2 : ℤ) ^ (n + 1) by positivity)
      (((3 : ℤ) ^ n : ℤ) : ℝ)
    rw [Int.floor_intCast] at h
    push_cast at h
    rw [div_pow, div_div, ← pow_succ]
    exact h
  apply block ((3 / 2 : ℝ) ^ n) k _ (by rw [seed]; exact hit)
  intro i _
  rw [← pow_add, ← Int.not_even_iff_odd]
  intro he
  exact (not_le_of_gt (hn.trans_le (Nat.le_add_right n i))) (hN (a := n + i) he)

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3
