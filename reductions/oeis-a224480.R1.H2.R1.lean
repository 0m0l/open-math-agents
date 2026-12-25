import OMAReductions.R_oeis_a224480_R1

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_oeis_a224480_R1_H2_R1

open OMA.S_oeis_a224480

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((P n).map (Int.castRingHom (ZMod q)))

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧ Irreducible ((P n).map (Int.castRingHom (ZMod q)))

theorem main : H1 → H2 → OMA.R_oeis_a224480_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 400
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a224480_R1_H2_R1
