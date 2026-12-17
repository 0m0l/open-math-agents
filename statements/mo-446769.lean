import Mathlib

/-!
# A Frobenius local quiver algebra on two generators with a single non-standard relation
Source: https://mathoverflow.net/questions/446769

The asker works with A_2 = K<x_1,x_2> (free algebra), J = (x_1,x_2), admissible ideals
J^m ⊆ I ⊆ J^2, and asks whether a Frobenius quotient A_2/I needs at least n = 2 non-standard
relations next to the single standard relation x_1 x_2 - q x_2 x_1 (his guess: a(2) = 2,
"an algebra K<x_1,x_2>/I with I = <x_1 x_2 - q x_2 x_1, U_1> can not be Frobenius").
Frobenius is taken as in the question: the socle of the regular module is one-dimensional.

Claim (a counterexample, over every field K of characteristic different from 2): with q = -1
and the single non-standard relation U = x_2^2 + x_1^3, the ideal
I = (x_1 x_2 - q x_2 x_1, x_2^2 + x_1^3) is admissible (I ⊆ J^2 and J^6 ⊆ I), and A_2/I has a
one-dimensional left socle and a one-dimensional right socle, both spanned by the class of x_1^5.
So a(2) = 1 < 2 and the guess a(n) = n fails for n = 2.
(J^m is the span of all words of length at least m.)
-/

namespace OMA.S_mo_446769

/-- The word `x_{l_1} x_{l_2} ... x_{l_k}` in the free algebra on two generators. -/
def word (K : Type) [Field K] (l : List (Fin 2)) : FreeAlgebra K (Fin 2) :=
  (l.map (FreeAlgebra.ι K)).prod

/-- `J^m`, the m-th power of the augmentation ideal: the span of the words of length `≥ m`. -/
def Jpow (K : Type) [Field K] (m : ℕ) : Submodule K (FreeAlgebra K (Fin 2)) :=
  Submodule.span K {a | ∃ l : List (Fin 2), m ≤ l.length ∧ a = word K l}

theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
    let x : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
    let y : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
    let I : TwoSidedIdeal (FreeAlgebra K (Fin 2)) :=
      TwoSidedIdeal.span {x * y - (-1 : K) • (y * x), y * y + x * x * x}
    (∀ a ∈ I, a ∈ Jpow K 2) ∧ (∀ a ∈ Jpow K 6, a ∈ I) ∧
    ∃ b : FreeAlgebra K (Fin 2), b ∉ I ∧
      (∀ c, (∀ j ∈ Jpow K 1, j * c ∈ I) ↔ ∃ t : K, c - t • b ∈ I) ∧
      (∀ c, (∀ j ∈ Jpow K 1, c * j ∈ I) ↔ ∃ t : K, c - t • b ∈ I) := by
  sorry

end OMA.S_mo_446769
