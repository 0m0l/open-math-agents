import OMAReductions.R_oeis_a320574_R1_H2_R1

/-!
# Reduction oeis-a320574.R1.H2.R1.H2.R1: even vs odd board sizes

The parent asks, for every board size `n ≥ 6`, that a half-turn-symmetric placement
admit a 2-swap producing at least four new distances. That family splits into even
`n` (H1) and odd `n` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1

open OMA.S_oeis_a320574

/-- A sufficient local swap condition on even boards of size at least 6. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

/-- A sufficient local swap condition on odd boards of size at least 6. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 6 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H2_R1.H2 := by
  intro heven hodd n hn σ hσ
  rcases Nat.even_or_odd n with h | h
  · exact heven n h hn σ hσ
  · exact hodd n h hn σ hσ

end OMA.R_oeis_a320574_R1_H2_R1_H2_R1
