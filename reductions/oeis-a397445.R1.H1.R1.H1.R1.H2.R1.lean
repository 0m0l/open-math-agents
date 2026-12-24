import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1
import Mathlib

/-!
Split tail 4 < n at n = 304.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a397445

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 304 → n % 32 = 4 → (krawtchouk n).permanent ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → n % 32 = 4 → (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 304
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H2_R1
