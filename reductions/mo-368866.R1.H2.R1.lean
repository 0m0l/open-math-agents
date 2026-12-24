import OMAReductions.R_mo_368866_R1

namespace OMA.R_mo_368866_R1_H2_R1

/-- Case `y ≡ 0 (mod 3)` with `y % 4 ≠ 1`. -/
def H1 : Prop :=
  ∀ x y z : ℕ, 21 < z → y % 3 = 0 → y % 4 ≠ 1 →
    x ^ 2 + y ^ 3 ≠ z.factorial

/-- Case `y ≡ 2 (mod 3)` with `y % 4 ≠ 1`. -/
def H2 : Prop :=
  ∀ x y z : ℕ, 21 < z → y % 3 = 2 → y % 4 ≠ 1 →
    x ^ 2 + y ^ 3 ≠ z.factorial

theorem main : H1 → H2 → OMA.R_mo_368866_R1.H2 := by
  intro h1 h2 x y z hz hy3 hy4
  have hmod : y % 3 = 0 ∨ y % 3 = 2 := by omega
  rcases hmod with h0 | h2m
  · exact h1 x y z hz h0 hy4
  · exact h2 x y z hz h2m hy4

end OMA.R_mo_368866_R1_H2_R1
