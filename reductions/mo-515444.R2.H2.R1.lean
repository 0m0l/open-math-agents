import OMAReductions.R_mo_515444_R2

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_mo_515444_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → n ≠ 5 → Irreducible (OMA.S_mo_515444.shiftedPascal n).charpoly

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → n ≠ 5 → Irreducible (OMA.S_mo_515444.shiftedPascal n).charpoly

theorem main : H1 → H2 → OMA.R_mo_515444_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_515444_R2_H2_R1
