import OMAReductions.R_mo_514708_R1

namespace OMA.R_mo_514708_R1_H2_R1

/-- Infinitely many prime decimal repunits of length `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, n % 4 = 1 ∧ p = Nat.ofDigits 10 (List.replicate n 1)}.Infinite

/-- Infinitely many prime decimal repunits of length `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, n % 4 = 3 ∧ p = Nat.ofDigits 10 (List.replicate n 1)}.Infinite

theorem main : H1 → H2 → OMA.R_mo_514708_R1.H2 := by
  intro h1 _
  apply h1.mono
  intro p hp
  rcases hp with ⟨hp, n, _, hrep⟩
  exact ⟨hp, n, hrep⟩

end OMA.R_mo_514708_R1_H2_R1
