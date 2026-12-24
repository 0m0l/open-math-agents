import Mathlib.Data.Nat.Notation

/-!
# Similar 2x2 matrices over the integers: always strong shift equivalent?

Source: https://arxiv.org/abs/2609.03567
Problem: https://lefttosolve.com/cs/p/similar-2x2-implies-sse
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_similar_2x2_implies_sse

abbrev Mat (m n : Nat) := Fin m → Fin n → Nat

def mul {l m n : Nat} (A : Mat l m) (B : Mat m n) : Mat l n :=
  fun i j => ((List.finRange m).map fun k => A i k * B k j).sum
/-- strong shift equivalence: chain of moves R*S → S*R -/
inductive SSE : {m n : Nat} → Mat m m → Mat n n → Prop
  | refl {m : Nat} (A : Mat m m) : SSE A A
  | step {m n p : Nat} (R : Mat m n) (S : Mat n m) (C : Mat p p) : SSE (mul S R) C → SSE (mul R S) C

def m2 (a b c d : Nat) : Mat 2 2 := fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
/-- a 2x2 matrix over ℕ is primitive iff its square or cube is positive; the square suffices -/
def Prim (a b c d : Nat) : Prop := 0 < b ∧ 0 < c ∧ (0 < a ∨ 0 < d)

theorem main : ∀ a b c d a' b' c' d' : Nat, Prim a b c d → Prim a' b' c' d' →
    (∃ p q r s : Int, (p*s - q*r = 1 ∨ p*s - q*r = -1) ∧
       p*a + q*c = a'*p + b'*r ∧ p*b + q*d = a'*q + b'*s ∧
       r*a + s*c = c'*p + d'*r ∧ r*b + s*d = c'*q + d'*s) →
    SSE (m2 a b c d) (m2 a' b' c' d') := by
  sorry

end OMA.S_similar_2x2_implies_sse
