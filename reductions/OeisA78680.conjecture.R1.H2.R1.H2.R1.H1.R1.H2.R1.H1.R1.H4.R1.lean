import OMAReductions.R_OeisA78680_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Step OeisA78680.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4 asks for a prime of the form d * 2^e + 1
(with d * 2^e at least 65536) for the five coefficients 25819, 27923, 39781, 48833 and 60541.

Each of them has a known prime with an exponent from about 112000 to 177000, and Proth's theorem with
base 3 confirms all five. A Lean check takes one modular squaring per bit of the exponent, about
790000 squarings in all, and the values written between the pieces of those loops do not fit in one
proof file. Split so that each part fits in a file of its own:
* H1: 25819 and 27923 (known primes 25819 * 2^111842 + 1 and 27923 * 2^158625 + 1).
* H2: 39781 (known prime 39781 * 2^176088 + 1).
* H3: 48833 (known prime 48833 * 2^167897 + 1).
* H4: 60541 (known prime 60541 * 2^176340 + 1).
-/

namespace OMA.R_OeisA78680_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1

/-- The coefficients 25819 and 27923. -/
def H1 : Prop :=
  ∀ d ∈ [25819, 27923], ∃ e : ℕ, 65536 ≤ d * 2 ^ e ∧ (d * 2 ^ e + 1).Prime

/-- The coefficient 39781. -/
def H2 : Prop := ∃ e : ℕ, 65536 ≤ 39781 * 2 ^ e ∧ (39781 * 2 ^ e + 1).Prime

/-- The coefficient 48833. -/
def H3 : Prop := ∃ e : ℕ, 65536 ≤ 48833 * 2 ^ e ∧ (48833 * 2 ^ e + 1).Prime

/-- The coefficient 60541. -/
def H4 : Prop := ∃ e : ℕ, 65536 ≤ 60541 * 2 ^ e ∧ (60541 * 2 ^ e + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA78680_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h39781 h48833 h60541 d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact h1 25819 (by simp)
  · exact h1 27923 (by simp)
  · exact h39781
  · exact h48833
  · exact h60541

end OMA.R_OeisA78680_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
