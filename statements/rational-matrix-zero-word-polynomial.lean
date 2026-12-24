import Mathlib

/-!
# How many factors to reach the zero matrix?

Source: https://hexagonmath.org/2612.05399
Credit: @IamSteveV

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_rational_matrix_zero_word_polynomial

/-- A `d × d` matrix with rational entries. -/
abbrev M (d : ℕ) := Fin d → Fin d → ℚ

def mul {d : ℕ} (A B : M d) : M d := fun i j => Fin.foldl d (fun s k => s + A i k * B k j) 0

def one (d : ℕ) : M d := fun i j => if i = j then 1 else 0

/-- The product `A(w₁) * A(w₂) * ⋯ * A(wₖ)` of the matrices in the finite list `A`, taken (with
repetition, in order) along the indices listed in `w`. -/
def word {d m : ℕ} (A : Fin m → M d) (w : List (Fin m)) : M d :=
  w.foldl (fun P a => mul P (A a)) (one d)

def IsZero {d : ℕ} (P : M d) : Prop := ∀ i j, P i j = 0

/-- The list `A` generates only finitely many different products: every product (along any
word, however long) equals one along some word of length at most `N`. -/
def FiniteGen {d m : ℕ} (A : Fin m → M d) : Prop :=
  ∃ N, ∀ w, ∃ v : List (Fin m), v.length ≤ N ∧ ∀ i j, word A w i j = word A v i j

/-- If a finite list of `d × d` rational matrices generates only finitely many different
products and one of these products is the zero matrix, is there a polynomial `p` (here taken
as `c * d ^ e`, which suffices to state the existence of *some* polynomial bound), the same
for all such lists and all `d`, so that some product of at most `p(d)` matrices from the list
(repetitions allowed) is zero? A proof of the negation is an equally good answer to the
underlying question. -/
theorem main : ∃ c e : ℕ, ∀ (d m : ℕ) (A : Fin m → M d), 1 ≤ d → FiniteGen A →
    (∃ w, IsZero (word A w)) → ∃ w : List (Fin m), w.length ≤ c * d ^ e ∧ IsZero (word A w) := by
  sorry

end OMA.S_rational_matrix_zero_word_polynomial

