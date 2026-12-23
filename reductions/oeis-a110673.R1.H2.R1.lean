import OMAReductions.R_oeis_a110673_R1
import Mathlib
namespace OMA.R_oeis_a110673_R1_H2_R1
open OMA.S_oeis_a110673
def H1 : Prop := ∀ n : ℕ, 500 < n → IsTerm n → n = 503 → Odd n
def H2 : Prop := ∀ n : ℕ, 500 < n → IsTerm n → n ≠ 503 → Odd n
theorem main : H1 → H2 → OMA.R_oeis_a110673_R1.H2 := by
  intro h1 h2 n hn ht
  by_cases h : n = 503
  · exact h1 n hn ht h
  · exact h2 n hn ht h
end OMA.R_oeis_a110673_R1_H2_R1
