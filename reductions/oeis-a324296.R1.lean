import OMAStatements.S_oeis_a324296

/-!
Reduction of A324296 (every m at least 2 has some k in 1..16 with m^k having two
consecutive equal decimal digits) to the finite range m at most 200 and a
strengthened open tail: m > 200 with no adjacent repeated decimal digits in m
itself (which already eliminates a density-1 set of natural numbers) and whose
residue mod 100 does not force a repeated pair in the last two digits of m^k
for any 1 <= k <= 16 (which eliminates 50 of the 100 residue classes mod 100).
Origin: unsubmitted/e4 + antigravity/gemini-4-neon (tail strengthened).
-/
-- Credit: @gblacher2

open OMA.S_oeis_a324296

namespace OMA.R_oeis_a324296_R1

/-- The finite range. -/
def H1 : Prop := ∀ m : ℕ, m ≤ 200 → 2 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeat (m ^ k)

/-- The strengthened open tail: m > 200 with no repeat in m and no mod-100 repeat in m^k (1 <= k <= 16). -/
def H2 : Prop :=
  ∀ m : ℕ, 200 < m → ¬ HasRepeat m →
    (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ((m % 100) ^ k % 100) % 11 ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeat (m ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324296.main := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 200 m with hgt | hle
  · by_cases hrep : HasRepeat m
    · exact ⟨1, by omega, by omega, by simpa using hrep⟩
    · by_cases hmod : ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ((m % 100) ^ k % 100) % 11 ≠ 0
      · exact h2 m hgt hrep hmod
      · push Not at hmod
        rcases hmod with ⟨k, hk1, hk16, h11⟩
        have hN : 100 ≤ m ^ k := by
          calc 100 ≤ m := by omega
            _ = m ^ 1 := (pow_one m).symm
            _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk1
        have hN11 : (m ^ k % 100) % 11 = 0 := by
          rw [Nat.pow_mod m k 100]
          exact h11
        have hd1 : Nat.digits 10 (m ^ k) = (m ^ k) % 10 :: Nat.digits 10 (m ^ k / 10) :=
          Nat.digits_def' (by omega) (by omega)
        have hd2 : Nat.digits 10 (m ^ k / 10) =
            (m ^ k / 10) % 10 :: Nat.digits 10 (m ^ k / 10 / 10) :=
          Nat.digits_def' (by omega) (by omega)
        have hdiv : m ^ k / 10 / 10 = m ^ k / 100 := Nat.div_div_eq_div_mul (m ^ k) 10 10
        refine ⟨k, hk1, hk16, 0, ?_, ?_⟩
        · rw [hd1, hd2]
          simp
        · rw [hd1, hd2]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          omega
  · exact h1 m hle hm

end OMA.R_oeis_a324296_R1
