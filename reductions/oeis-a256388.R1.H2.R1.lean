import OMAReductions.R_oeis_a256388_R1

/-!
# Reduction oeis-a256388.R1.H2.R1: even `n` by residue modulo 4

The parent says that an even `n ≥ 2` is never the unique value for which
exactly one prime `p` makes `p - n` and `p + n` both semiprime. That family
splits into `n ≡ 0 (mod 4)` (H1) and `n ≡ 2 (mod 4)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a256388_R1_H2_R1

open OMA.S_oeis_a256388

/-- The uniqueness prohibition for multiples of 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 4 = 0 → (primesFor n).ncard ≠ 1

/-- The uniqueness prohibition for even `n ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 4 = 2 → (primesFor n).ncard ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a256388_R1.H2 := by
  intro h0 h2 n hn heven
  have hmod2 : n % 2 = 0 := Nat.even_iff.mp heven
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h
  · exact h0 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a256388_R1_H2_R1
