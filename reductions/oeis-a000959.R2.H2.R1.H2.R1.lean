import OMAReductions.R_oeis_a000959_R2_H2_R1

open Finset OMA.S_oeis_a000959
namespace OMA.R_oeis_a000959_R2_H2_R1_H2_R1

/-- Even case of `oeis-a000959.R2.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∀ offset ∈ ({0, 2 ^ k} : Set ℕ),
    2 ^ k ≤ (Matrix.of (fun (r : Fin (2 ^ (k + 1))) (c : Fin (2 ^ k)) =>
      ((gilbreath (b 2) 1 ((r : ℕ) * 2 ^ (k + 1) + offset + (c : ℕ) + 1) / 2 : ℤ) :
        ZMod 2))).rank

/-- Odd case of `oeis-a000959.R2.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∀ offset ∈ ({0, 2 ^ k} : Set ℕ),
    2 ^ k ≤ (Matrix.of (fun (r : Fin (2 ^ (k + 1))) (c : Fin (2 ^ k)) =>
      ((gilbreath (b 2) 1 ((r : ℕ) * 2 ^ (k + 1) + offset + (c : ℕ) + 1) / 2 : ℤ) :
        ZMod 2))).rank

theorem main : H1 → H2 → OMA.R_oeis_a000959_R2_H2_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_oeis_a000959_R2_H2_R1_H2_R1
