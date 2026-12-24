import Mathlib.Data.Nat.Notation

/-!
# A matrix that counts like the full 2-shift: is it the full 2-shift?

Source: https://arxiv.org/abs/2609.03567
Problem: https://lefttosolve.com/cs/p/little-shift-equivalence-full-2-shift
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_little_shift_equivalence_full_2_shift

abbrev Mat (m n : Nat) := Fin m → Fin n → Nat

def mul {l m n : Nat} (A : Mat l m) (B : Mat m n) : Mat l n :=
  fun i j => ((List.finRange m).map fun k => A i k * B k j).sum
/-- strong shift equivalence: chain of moves R*S → S*R -/
inductive SSE : {m n : Nat} → Mat m m → Mat n n → Prop
  | refl {m : Nat} (A : Mat m m) : SSE A A
  | step {m n p : Nat} (R : Mat m n) (S : Mat n m) (C : Mat p p) : SSE (mul S R) C → SSE (mul R S) C

def mpow {n : Nat} (A : Mat n n) : Nat → Mat n n
  | 0 => fun i j => if i = j then 1 else 0
  | m+1 => mul (mpow A m) A

def tr {n : Nat} (A : Mat n n) : Nat := ((List.finRange n).map fun i => A i i).sum

theorem main : ∀ (n : Nat) (A : Mat n n), (∀ m, 1 ≤ m → tr (mpow A m) = 2^m) →
    SSE A (fun (_ _ : Fin 1) => 2) := by
  sorry

end OMA.S_little_shift_equivalence_full_2_shift
