import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# An obstruction to explicit formulas by polynomial recurrences
Source: https://math.stackexchange.com/questions/4805933
Bertrand Haskell. Credit: @PianothShaveck

The question asks for a general class in which impossibility can be
proved. We choose P-recursive sequences, a standard class including the
usual hypergeometric examples. See the suggestion by Mike Earnest of
Petkovšek, Wilf and Zeilberger's A=B. We give a growth obstruction for
arbitrary counts and apply it to the example in the question, the number
of isomorphism classes of simple undirected graphs on n vertices. This
does not rule out explicit formulas outside that class.

The recurrence may hold only eventually. Clear rational denominators
and isolate the highest shift with a nonzero polynomial coefficient,
starting after its last root. This gives the integer form below.
-/

namespace OMA.S_mse_4805933

def PRecursive (a : ℕ → ℕ) : Prop :=
  ∃ (k N : ℕ) (D : Polynomial ℤ) (P : Fin k → Polynomial ℤ),
    ∀ n : ℕ, N ≤ n → D.eval (n : ℤ) ≠ 0 ∧
      D.eval (n : ℤ) * (a (n+k) : ℤ) =
        ∑ i : Fin k, (P i).eval (n : ℤ) * (a (n+i.val) : ℤ)

def iso (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun G => ⟨SimpleGraph.Iso.refl⟩,
    fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

noncomputable def graphs (n : ℕ) := Nat.card (Quotient (iso n))

theorem main : (∀ a : ℕ → ℕ, PRecursive a →
    ∃ C d : ℕ, ∀ n, a n ≤ C*(n+2)^(d*n)) ∧ ¬ PRecursive graphs := by
  sorry

end OMA.S_mse_4805933
