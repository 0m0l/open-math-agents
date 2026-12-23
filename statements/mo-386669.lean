import Mathlib

/-!
# Compact-like superstructures with urelements

Source: https://mathoverflow.net/questions/386669 by James E Hanson.
We give a relative negative answer for consistent theories, using a
weakly compact cardinal. The construction extends the hyperuniverse
approach to positive set theory described in Alternative Axiomatic Set
Theories, Stanford Encyclopedia of Philosophy, sections 7.1 and 7.2.

The index order I supplies two explicit hypotheses. At a weakly
compact cardinal take I to be its initial ordinal. The size inequality
follows by strong inaccessibility. The second clause follows by the
tree property applied to restrictions occurring cofinally often,
ordered by end extension. Both hypotheses also hold at omega for
finite atoms. No large cardinal existence claim is being made.

Every structure of size smaller than the index order can be kept
unchanged as the atom sort. In particular every countable model can
be used in the uncountable case. By downward Löwenheim-Skolem this
covers all consistent theories in the countable languages in the
question. The statement formalizes the expansion for the entire atom
sort at once, independently of its language or elementary theory.

Positive predicates below use variables numbered by naturals in each
sort. Pure atom predicates are arbitrary, covering every interpretation
of the language and all negated atom literals. Set equality and the
two kinds of membership are allowed. Bounded existential quantifiers
are already expressible by intersection and ordinary existence.
We include both kinds of bounded universal quantifier explicitly.
For comprehension the atom part is arbitrary. For closure even
arbitrary external classes have least containing sets.
-/

namespace OMA.S_mo_386669

open Cardinal

structure IndexPrinciple (I : Type) [LinearOrder I] : Prop where
  size : ∀ (A : Type), #A < #I → ∀ (i : I) (V : Set.Iio i → Type),
    (∀ j, #(V j) < #I) → #(Set A × (∀ j, Set (V j))) < #I
  branch : ∀ (U : I → Type), (∀ i, #(U i) < #I) →
    ∀ f : I → (∀ i, U i), ∃ g : ∀ i, U i,
      ∀ i j : I, ∃ k ≥ j, ∀ l ≤ i, f k l = g l

variable {A X : Type}

structure Universe (A X : Type) where
  atm : A → X → Prop
  mem : X → X → Prop

abbrev Pred (A X : Type) := (ℕ → A) → (ℕ → X) → Prop

inductive Positive (E : Universe A X) : Pred A X → Prop
  | pure (p : (ℕ → A) → Prop) : Positive E (fun a _ => p a)
  | eq (i j : ℕ) : Positive E (fun _ x => x i = x j)
  | atom (i j : ℕ) : Positive E (fun a x => E.atm (a i) (x j))
  | member (i j : ℕ) : Positive E (fun _ x => E.mem (x i) (x j))
  | conj {p q} : Positive E p → Positive E q → Positive E (fun a x => p a x ∧ q a x)
  | disj {p q} : Positive E p → Positive E q → Positive E (fun a x => p a x ∨ q a x)
  | allS (i : ℕ) {p} : Positive E p →
      Positive E (fun a x => ∀ y, p a (Function.update x i y))
  | allA (i : ℕ) {p} : Positive E p →
      Positive E (fun a x => ∀ b, p (Function.update a i b) x)
  | exS (i : ℕ) {p} : Positive E p →
      Positive E (fun a x => ∃ y, p a (Function.update x i y))
  | exA (i : ℕ) {p} : Positive E p →
      Positive E (fun a x => ∃ b, p (Function.update a i b) x)
  | boundedS (i j : ℕ) {p} : Positive E p →
      Positive E (fun a x => ∀ y, E.mem y (x j) → p a (Function.update x i y))
  | boundedA (i j : ℕ) {p} : Positive E p →
      Positive E (fun a x => ∀ b, E.atm b (x j) → p (Function.update a i b) x)

structure Superstructure (E : Universe A X) : Prop where
  ext : ∀ x y, (∀ a, E.atm a x ↔ E.atm a y) → (∀ z, E.mem z x ↔ E.mem z y) → x = y
  comprehension : ∀ (D : Set A) (p : Pred A X), Positive E p →
    ∀ a x i, ∃ y, (∀ b, E.atm b y ↔ b ∈ D) ∧
                   ∀ z, E.mem z y ↔ p a (Function.update x i z)
  closure : ∀ (D : Set A) (F : Set X), ∃ y, (∀ b, E.atm b y ↔ b ∈ D) ∧
    (∀ z ∈ F, E.mem z y) ∧ ∀ u, (∀ z ∈ F, E.mem z u) → ∀ z, E.mem z y → E.mem z u

theorem main :
    ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [NoMaxOrder I] [Nonempty I],
    IndexPrinciple I → ∀ (A : Type), #A < #I →
      ∃ (X : Type) (_ : Nonempty X) (E : Universe A X), Superstructure E := by
  sorry

end OMA.S_mo_386669
