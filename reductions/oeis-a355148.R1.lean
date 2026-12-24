import OMAStatements.S_oeis_a355148

/-!
Use the family of Nicolas Belohoubek from A355148.
The first step constructs both decompositions, including the digit checks.
It remains to bound their total number for an unbounded set of indices.
-/

namespace OMA.R_oeis_a355148_R1

open OMA.S_oeis_a355148

/-- Two distinct pairs exist at every index starting with nine digits. -/
def H1 : Prop :=
  ∀ k : ℕ, let d := 6*k+9
           let x : ℕ := 10^d
           ∃ N : ℕ, k < N ∧ 1098900*N = 202*(x-1)*(2099*x+98800) ∧
             IsConcat d N ∧ 2 ≤ (decomps d N).card

/-- No third pair along an unbounded subsequence. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧
    let d := 6*k+9
    let x : ℕ := 10^d
    ∀ N : ℕ, 1098900*N = 202*(x-1)*(2099*x+98800) → (decomps d N).card ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355148.main := by
  intro build few finite
  obtain ⟨b,hb⟩ := finite.bddAbove
  obtain ⟨k,le,hk⟩ := few b
  obtain ⟨N,gt,eq,pal,two⟩ := build k
  exact (not_lt_of_ge (hb (a := N) ⟨6*k+9,pal,le_antisymm (hk N eq) two⟩)) (lt_of_le_of_lt le gt)

end OMA.R_oeis_a355148_R1
