import Mathlib

/-!
# ZFC with unrestricted class comprehension has no finite basis

Source: https://mathoverflow.net/questions/437193 by Zuhair Al-Johar.
Use the reading confirmed in the comments. Class parameters are absent
from the set schemata. The full class expansion argument is due to
Emil Jeřábek in the comments. The descent is the reflection argument
of Montague, see Open Logic Project, Finite axiomatizability, Thm 1.

We formalize the countermodel criterion for failure of finite
axiomatizability. By first-order compactness it suffices to rule out
finite subtheories. A finite list of the pure set axioms consists of
sentences true in the ambient ZFSet universe. We allow ANY such list.
There is a nonempty transitive model of the list, expanded by classes
satisfying even external comprehension, which fails a pure set theorem
of ZFC, namely transitive reflection of that very list.

In detail, for any fixed finite list F, ZFC proves that if its
sentences hold then there is a nonempty transitive set satisfying F
by the Lévy reflection theorem. This is a single first-order sentence,
using relativization of the finitely many quantifiers. In a transitive
model its conclusion is precisely the existential in the last line.
This use of a ZFC theorem and the compactness criterion explain the
connection to the question. Neither a proof calculus for ZFC nor a
derivation of reflection inside that calculus is needed here.

Set variables range over the members of d. Class variables range over
all subsets of that domain. Mixed identity is equality after applying
the embedding i. Class membership E extends set membership with
proper classes unable to occur as members. All formulas with class
parameters and class quantifiers define predicates covered by the
last clause of FullClasses.
-/

namespace OMA.S_mo_437193

abbrev V := ZFSet.{0}

inductive Form : ℕ → Type where
  | eq {k} : Fin k → Fin k → Form k
  | mem {k} : Fin k → Fin k → Form k
  | neg {k} : Form k → Form k
  | and {k} : Form k → Form k → Form k
  | ex {k} : Form (k + 1) → Form k

def sat (D : Set V) : {k : ℕ} → Form k → (Fin k → V) → Prop
  | _, .eq i j, a => a i = a j
  | _, .mem i j, a => a i ∈ a j
  | _, .neg p, a => ¬ sat D p a
  | _, .and p q, a => sat D p a ∧ sat D q a
  | _, .ex p, a => ∃ x ∈ D, sat D p (Fin.cons x a)

def models (D : Set V) (F : List (Form 0)) : Prop :=
  ∀ p ∈ F, sat D p Fin.elim0

def FullClasses (d : V) : Prop :=
  ∃ (i : ↥d → Set ↥d) (E : Set ↥d → Set ↥d → Prop),
    Function.Injective i ∧
    (∀ x y : ↥d, E (i x) (i y) ↔ x.val ∈ y.val) ∧
    (∀ A, (∃ B, E A B) ↔ ∃ x, i x = A) ∧
    (∀ A B, (∀ x, E (i x) A ↔ E (i x) B) → A = B) ∧
    (∀ P : ↥d → Prop, ∃ A, ∀ x, E (i x) A ↔ P x)

theorem main : ∀ F : List (Form 0), models Set.univ F →
    ∃ d : V, d.Nonempty ∧ d.IsTransitive ∧ FullClasses d ∧ models d F ∧
      ¬ ∃ t ∈ d, t.Nonempty ∧ t.IsTransitive ∧ models t F := by
  sorry

end OMA.S_mo_437193
