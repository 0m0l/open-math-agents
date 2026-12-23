import Mathlib.ModelTheory.Types
import Mathlib.ModelTheory.Definability

/-!
# Unstable structures with unstable countably categorical reducts

Source: https://mathoverflow.net/questions/479446 (tomasz)
Credit: @samuelkahessay

Use the single-relation formulation in the question. An order-property
formula gives such a relation, and passing to it preserves countable
categoricity. Parameters from the original structure are allowed when
defining the relation, but not in formulas of the reduct.

We express countable categoricity by the Ryll-Nardzewski characterization
for a complete theory in a countable language with infinite models, namely
finiteness of the space of complete n-types over ∅ in each finite arity.
See https://math.berkeley.edu/~scanlon/225af13lectures/ModelTheoryNotes.pdf#page=130

The criterion tests only tuples of the given structure. In each fixed
arity, for every sequence of individually satisfiable formulas in the
relation, some tuple must satisfy infinitely many of them.
-/

namespace OMA.S_mo_479446

open FirstOrder

def oneRel (r : ℕ) : Language where
  Functions _ := Empty
  Relations n := PLift (n = r)

abbrev interpret {M : Type} {r : ℕ} (R : Set (Fin r → M)) : (oneRel r).Structure M where
  funMap := fun e => Empty.elim e
  RelMap := fun h x => (x ∘ Fin.cast h.down.symm) ∈ R

def OrderPattern {M : Type} (a b : ℕ) (R : Set (Fin (a + b) → M)) : Prop :=
  ∀ k : ℕ, ∃ (x : Fin k → Fin a → M) (y : Fin k → Fin b → M),
    ∀ i j, Fin.append (x i) (y j) ∈ R ↔ i < j

def Recurrent (L : Language) (M : Type) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : ℕ → L.Formula (Fin n)),
    (∀ i, ∃ v : Fin n → M, (φ i).Realize v) →
      ∃ v : Fin n → M, Set.Infinite {i | (φ i).Realize v}

theorem main :
    ∀ (L : Language) (M : Type) [L.Structure M] [Infinite M],
    (∃ (a b : ℕ) (R : Set (Fin (a + b) → M)),
      Set.univ.Definable L R ∧ OrderPattern a b R ∧
      letI := interpret R
      ∀ n : ℕ, Finite (((oneRel (a + b)).completeTheory M).CompleteType (Fin n))) ↔
    (∃ (a b : ℕ) (R : Set (Fin (a + b) → M)),
      Set.univ.Definable L R ∧ OrderPattern a b R ∧
      letI := interpret R
      Recurrent (oneRel (a + b)) M) := by
  sorry

end OMA.S_mo_479446
