import OMAReductions.R_oeis_a224480_R2

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a224480_R2_H2_R1

open OMA.S_oeis_a224480

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → Odd n →
    ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod q)))

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n →
    ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod q)))

theorem main : H1 → H2 → OMA.R_oeis_a224480_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a224480_R2_H2_R1
