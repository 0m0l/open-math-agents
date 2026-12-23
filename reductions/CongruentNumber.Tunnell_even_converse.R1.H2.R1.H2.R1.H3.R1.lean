import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1

/-!
# Split of `CongruentNumber.Tunnell_even_converse.R1.H2.R1.H2.R1.H3` by Residue `m mod 4`

Separates odd squarefree `m ≥ 65` for the congruent-number elliptic curves `y² = x³ - (2m)² x`
into the two odd residue classes `m % 4 = 1` and `m % 4 = 3` (which govern the 2-adic root number
and Heegner-point parity).
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1

/-- Analytic rank `≥ 1` implies infinite-order rational point on `y² = x³ - (2m)² x` for `m ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 65 ≤ m → Squarefree m → m % 4 = 1 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    ∃ P : E.Point, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

/-- Analytic rank `≥ 1` implies infinite-order rational point on `y² = x³ - (2m)² x` for `m ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 67 ≤ m → Squarefree m → m % 4 = 3 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    ∃ P : E.Point, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

theorem main : H1 → H2 →
    OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 m hm hsq hodd
  dsimp only
  intro hL
  obtain ⟨k, hk⟩ := hodd
  by_cases hmod : m % 4 = 1
  · exact h1 m hm hsq hmod hL
  · have hmod3 : m % 4 = 3 := by omega
    exact h2 m (by omega) hsq hmod3 hL

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1_H3_R1
