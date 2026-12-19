import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1

-- Credit: @mathceo
namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 200 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H2 : Prop :=
  ∀ n : ℕ, Even n → 201 ≤ n → n ≤ 790000 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H3 : Prop :=
  ∀ n : ℕ, 790001 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a320574_R1_H2_R1_H2_R1.H1 := by
  intro small middle large n parity lower
  by_cases first : n ≤ 200
  · exact small n parity lower first
  by_cases second : n ≤ 790000
  · exact middle n parity (by omega) second
  exact large n (by omega)

end OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1
