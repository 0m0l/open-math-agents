import OMAReductions.R_oeis_a087676_R1_H1_R1

/-!
Reduction of `oeis-a087676.R1.H1.R1.H1`: isolate the four residue classes.

The preceding reductions first handled all residue classes with a bounded
three-adic certificate and then grouped the remaining classes by their residue
modulo nine.  This step keeps the four classes in the present block separate,
so that a certificate for one class does not have to be uniformly bounded for
all four.
-/
-- Credit: @EN1AK

namespace OMA.R_oeis_a087676_R1_H1_R1_H1_R1

open OMA.S_oeis_a087676

/-- The class `n ≡ 4 (mod 729)` (with `n = 4` excluded). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n % 729 = 4 →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The class `n ≡ 13 (mod 729)`. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n % 729 = 13 →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The class `n ≡ 40 (mod 729)`. -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n → n % 729 = 40 →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

/-- The class `n ≡ 193 (mod 729)`. -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n → n % 729 = 193 →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087676_R1_H1_R1.H1 := by
  intro h4 h13 h40 h193 n hn hmem
  have h : n % 729 = 4 ∨ n % 729 = 13 ∨ n % 729 = 40 ∨ n % 729 = 193 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases h with h | h | h | h
  · exact h4 n hn h
  · exact h13 n hn h
  · exact h40 n hn h
  · exact h193 n hn h

end OMA.R_oeis_a087676_R1_H1_R1_H1_R1
