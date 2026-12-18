import Mathlib

/-!
# Generically bounded fibers of a word map on a conjugacy class

H. A. Helfgott, MathOverflow 469174. https://mathoverflow.net/questions/469174

We take the ground field to be algebraically closed and model regular semisimplicity in
`SL n` by a squarefree characteristic polynomial. Each component of the map evaluates a
free group word in the `n + 1` input matrices. A typical output is a point in the image
where a polynomial in the output matrix entries is nonzero. We require this relative
Zariski open set to meet the image. Since the domain is a product of conjugacy classes in
`SL n`, its image is irreducible and such an open set is dense in it.
The bound counts distinct tuples. It may depend on `n` and is uniform in the field and the
class. This is the existence question, without a prescribed rate for the bound.
-/

namespace OMA.S_mo_469174

abbrev SL (n : ℕ) (K : Type*) [Field K] := Matrix.SpecialLinearGroup (Fin n) K

def wordMap {n : ℕ} {K : Type*} [Field K]
    (words : Fin n → FreeGroup (Fin (n + 1))) (x : Fin (n + 1) → SL n K) : Fin n → SL n K :=
  fun j => FreeGroup.lift x (words j)

def entries {n : ℕ} {K : Type*} [Field K] (y : Fin n → SL n K)
    (i : Fin n × Fin n × Fin n) : K :=
  (y i.1 : Matrix (Fin n) (Fin n) K) i.2.1 i.2.2

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ B : ℕ,
      ∀ (K : Type*) [Field K] [IsAlgClosed K], ∀ g : SL n K,
        Squarefree (Matrix.charpoly (g : Matrix (Fin n) (Fin n) K)) →
        ∃ (words : Fin n → FreeGroup (Fin (n + 1)))
          (P : MvPolynomial (Fin n × Fin n × Fin n) K),
          (∃ x : Fin (n + 1) → SL n K,
            (∀ i, IsConj (x i) g) ∧ MvPolynomial.eval (entries (wordMap words x)) P ≠ 0) ∧
          ∀ y : Fin n → SL n K, MvPolynomial.eval (entries y) P ≠ 0 →
            ({x : Fin (n + 1) → SL n K |
              (∀ i, IsConj (x i) g) ∧ wordMap words x = y} : Set _).encard ≤ B := by
  sorry

end OMA.S_mo_469174
