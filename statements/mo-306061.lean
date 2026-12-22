import Mathlib

/-!
# Testing whether a quiver algebra is cellular with a computer

Source: https://mathoverflow.net/questions/306061
Credit: @bufoproover

Can a program in GAP's QPA package decide whether a given finite-dimensional
quiver algebra is cellular, preferably using only linear algebra? The author
allows finite base fields in the discussion and specifies that no involution
is given. The statement uses that finite-field option. Using only linear
algebra is a preference, not a requirement for a correct test.

The input to the test is the multiplication table in a basis supplied by
QPA. A quiver algebra here is a path algebra or a quotient of a path algebra;
the ideal of relations need not be admissible. No quiver presentation is
needed in the table: every finite-dimensional unital algebra has such a
presentation, using one vertex and a loop for each basis vector.

The input list starts with the field size q, the basis size n, and the labels
of the field elements zero and one. These are followed by the field addition
table, the field multiplication table, and the coefficients of each product
of two basis vectors. Field elements and basis vectors are numbered from zero
to q - 1 and zero to n - 1, respectively. Entries are listed in lexicographic
order, with the output coordinate varying fastest in the algebra table.

Cellularity means that there exists a Graham–Lehrer cell datum. The cells
form a finite poset, numbered from zero, whose order need not be the numerical
order. Each cell has a nonempty finite index set, also numbered from zero.
There is a basis indexed by a cell and a pair of indices in that cell, and
a linear anti-involution that swaps those two indices. For every algebra
element and every fixed cell and first index, the coefficients in the
left-multiplication formula are independent of the second index, modulo
the span of the basis elements in strictly smaller cells.

A solution is one program that halts on every valid input table and returns
true exactly for cellular algebras. Its behavior on other lists is not
specified.
-/

namespace OMA.S_mo_306061

open scoped BigOperators

def Cellular (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ (l : ℕ) (ord : PartialOrder (Fin l)) (m : Fin l → ℕ),
    (∀ i, 0 < m i) ∧
    ∃ (C : Module.Basis (Σ i : Fin l, Fin (m i) × Fin (m i)) K A)
      (σ : A ≃ₐ[K] Aᵐᵒᵖ),
      Function.Involutive (fun a : A => MulOpposite.unop (σ a)) ∧
      (∀ (i : Fin l) (s t : Fin (m i)),
        MulOpposite.unop (σ (C ⟨i, (s, t)⟩)) = C ⟨i, (t, s)⟩) ∧
      (∀ (a : A) (i : Fin l) (s : Fin (m i)),
        ∃ r : Fin (m i) → K, ∀ t : Fin (m i),
          a * C ⟨i, (s, t)⟩ - (∑ u : Fin (m i), r u • C ⟨i, (u, t)⟩) ∈
            Submodule.span K
              ((fun p => C p) '' {p | @LT.lt (Fin l) ord.toPreorder.toLT p.1 i}))

noncomputable def tableInput {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {q n : ℕ} (e : K ≃ Fin q) (b : Module.Basis (Fin n) K A) : List ℕ :=
  let addTable := (List.ofFn fun i : Fin q =>
    List.ofFn fun j : Fin q => (e (e.symm i + e.symm j)).val).flatten
  let mulTable := (List.ofFn fun i : Fin q =>
    List.ofFn fun j : Fin q => (e (e.symm i * e.symm j)).val).flatten
  let constants := (List.ofFn fun i : Fin n =>
    (List.ofFn fun j : Fin n =>
      List.ofFn fun k : Fin n => (e (b.repr (b i * b j) k)).val).flatten).flatten
  [q, n, (e 0).val, (e 1).val] ++ addTable ++ mulTable ++ constants

theorem main :
    ∃ test : List ℕ → Part Bool, Partrec test ∧
      ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A]
        (q n : ℕ) (e : K ≃ Fin q) (b : Module.Basis (Fin n) K A),
        ∃ answer : Bool,
          answer ∈ test (tableInput e b) ∧ (answer = true ↔ Cellular K A) := by
  sorry

end OMA.S_mo_306061
