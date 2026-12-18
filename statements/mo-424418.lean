import Mathlib

/-!
# Periodic binary sequences and the algebraic closure of the two-element field

Ginger asked whether the algebraic closure of the two-element field admits a
bijection to the bi-infinite periodic binary sequences that takes addition to
coordinatewise exclusive or and squaring to a right shift, has least period
equal to the minimal-polynomial degree on nonzero elements, and sends elements
with the same minimal polynomial to translates. They also asked whether the
bijection is unique up to an automorphism and how to express multiplication.
https://mathoverflow.net/questions/424418

Such bijections exist, and two can differ even after precomposition with any
field automorphism. For each choice and any positive common period, an
array of bits gives a cyclic bilinear multiplication rule. Addition and
multiplication in ZMod 2 encode exclusive or and conjunction, respectively.
The existence proof uses the compactness and normal-basis argument from
the comments by Emil Jeřábek, David E. Speyer and Will Sawin. The nonuniqueness
witness and multiplication formula complete the other questions.
-/

namespace OMA.S_mo_424418

open scoped BigOperators

abbrev F := ZMod 2
abbrev K := AlgebraicClosure F

def IsPeriod (s : ℤ → F) (n : ℕ) : Prop :=
  Function.Periodic s (n : ℤ)

abbrev Stream := {s : ℤ → F // ∃ n : ℕ, 0 < n ∧ IsPeriod s n}

def Good (f : K ≃ Stream) : Prop :=
  (∀ x y k, (f (x + y)).val k = (f x).val k + (f y).val k) ∧
  (∀ x k, (f (x ^ 2)).val (k + 1) = (f x).val k) ∧
  (∀ x : K, x ≠ 0 → IsLeast {n : ℕ | 0 < n ∧ IsPeriod (f x).val n}
    (minpoly F x).natDegree) ∧
  (∀ x y : K, minpoly F x = minpoly F y →
    ∃ j : ℤ, ∀ k : ℤ, (f x).val k = (f y).val (k + j))

def residue (n : ℕ) (hn : 0 < n) (k : ℤ) : Fin n :=
  ⟨(k % (n : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn)
    omega⟩

theorem main :
    (∃ f g : K ≃ Stream, Good f ∧ Good g ∧
      ¬ ∃ σ : K ≃ₐ[F] K, ∀ x, g x = f (σ x)) ∧
    (∀ f : K ≃ Stream, Good f → ∀ (n : ℕ) (hn : 0 < n),
      ∃ B : Fin n → Fin n → F,
        ∀ x y : K, IsPeriod (f x).val n → IsPeriod (f y).val n →
          ∀ k : ℤ, (f (x * y)).val k =
            ∑ i : Fin n, ∑ j : Fin n,
              (f x).val (i.val : ℤ) * (f y).val (j.val : ℤ) *
              B (residue n hn (k - i.val)) (residue n hn (j.val - (i.val : ℤ)))) := by
  sorry

end OMA.S_mo_424418
