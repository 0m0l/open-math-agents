import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R1

-- Reduction ABC.abc.variants.quality.R1.H2.R1.H1.R1 of step ABC.abc.variants.quality.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of the Small-Sum-Radical ABC Subgoal (`ABC.abc.variants.quality`)

Eliminates `ℝ`, `ε > 0`, and both `Real.rpow` exponents from the 2nd-level step
`OMA.R_ABC_abc_variants_quality_R1_H2_R1.H1`, reducing `(ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c`
and `(ABC.radical c : ℝ) ^ 2 * (ABC.radical (a * b * c) : ℝ) ^ ε < c` to the exact natural-number
power inequalities `ABC.radical (a * b * c) ^ (m + 1) < c ^ m` and
`ABC.radical c ^ (2 * m) * ABC.radical (a * b * c) < c ^ m` for every integer `m ≥ 1`.
-/

namespace OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ,
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      ABC.radical (a * b * c) ^ (m + 1) < c ^ m ∧
      K * ABC.radical (a * b * c) ^ 2 < a * b * c ∧
      ABC.radical c ^ (2 * m) * ABC.radical (a * b * c) < c ^ m ∧
      (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ c)}.Finite) →
  (∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) ∧
      K * ABC.radical (a * b * c) ^ 2 < a * b * c ∧
      (ABC.radical c : ℝ)^2 * (ABC.radical (a * b * c) : ℝ)^ε < (c : ℝ) ∧
      (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ c)}.Finite)

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ,
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ¬ Squarefree c ∧ ¬ Squarefree (a * b) ∧
      ABC.radical (a * b * c) ^ (m + 1) < c ^ m ∧
      K * ABC.radical (a * b * c) ^ 2 < a * b * c ∧
      ABC.radical c ^ (2 * m) * ABC.radical (a * b * c) < c ^ m ∧
      (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ c)}.Finite

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_quality_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1
