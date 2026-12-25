import OMAReductions.R_mo_299705_R1_H1_R1

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_mo_299705_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 4 → ¬ (OMA.S_mo_299705.f m).Prime

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 4 → ¬ (OMA.S_mo_299705.f m).Prime

theorem main : H1 → H2 → OMA.R_mo_299705_R1_H1_R1.H2 := by
  intro h1 h2 m hm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  by_cases hle : m ≤ 300
  · exact h1 m hm hle a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  · exact h2 m (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16

end OMA.R_mo_299705_R1_H1_R1_H2_R1
