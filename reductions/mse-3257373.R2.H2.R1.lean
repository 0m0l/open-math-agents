import OMAReductions.R_mse_3257373_R2

namespace OMA.R_mse_3257373_R2_H2_R1

/-- Odd indices `n > 23` with `n ≡ 1 (mod 4)` (so `n + 1 ≡ 2 (mod 4)`). -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 23 < n → n % 4 = 1 →
    ¬ ∃ p : ℕ, p.Prime ∧ OMA.S_mse_3257373.floorZetaNeg n = (p : ℤ)

/-- Odd indices `n > 23` with `n ≡ 3 (mod 4)` (so `n + 1 ≡ 0 (mod 4)`). -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 23 < n → n % 4 = 3 →
    ¬ ∃ p : ℕ, p.Prime ∧ OMA.S_mse_3257373.floorZetaNeg n = (p : ℤ)

theorem main : H1 → H2 → OMA.R_mse_3257373_R2.H2 := by
  intro h1 h2 n ho hgt
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨k, hk⟩ := ho
    omega
  rcases hmod with hm | hm
  · exact h1 n ho hgt hm
  · exact h2 n ho hgt hm

end OMA.R_mse_3257373_R2_H2_R1
