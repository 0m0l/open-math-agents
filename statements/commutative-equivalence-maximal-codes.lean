import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Is every finite maximal code a shuffled prefix code?

Source: https://arxiv.org/abs/2603.27656
Credit: @592pmp4wyd-dot

Words over the alphabet {a, b} are `List Bool`, with `false` for `a` and
`true` for `b`. A finite set `C` of words is a code when no word can be cut
into words of `C` in two ways: concatenations of codewords determine the
sequence of codewords uniquely (the empty sequence included, which already
excludes the empty word from any code). It is maximal when no word outside
`C` can be added while keeping it a code. A prefix code is a finite set of
words no one of which begins another. The question (Schützenberger's
commutative equivalence conjecture) is whether every finite maximal code
admits a prefix code `P` and a one-to-one map from `C` onto `P` preserving,
for each word, the number of `a`s and the number of `b`s.
-/

namespace OMA.S_commutative_equivalence_maximal_codes

/-- A finite set of words over `{a, b}` (`false` = `a`, `true` = `b`) is a
code if every concatenation of its words factors uniquely: two sequences of
codewords with the same concatenation are the same sequence. -/
def IsCode (C : Finset (List Bool)) : Prop :=
  ∀ u v : List (List Bool),
    (∀ x ∈ u, x ∈ C) → (∀ x ∈ v, x ∈ C) → u.flatten = v.flatten → u = v

/-- A code is maximal if no word can be added to it: adjoining any word not
already present destroys unique decodability. -/
def IsMaximalCode (C : Finset (List Bool)) : Prop :=
  IsCode C ∧ ∀ w : List Bool, w ∉ C → ¬ IsCode (insert w C)

/-- A prefix code: no word of `P` begins a different word of `P`. -/
def IsPrefixCode (P : Finset (List Bool)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ x <+: y

theorem main :
    ∀ C : Finset (List Bool), IsMaximalCode C →
      ∃ P : Finset (List Bool), IsPrefixCode P ∧
        ∃ e : C ≃ P, ∀ c : C,
          (e c : List Bool).count false = (c : List Bool).count false ∧
          (e c : List Bool).count true = (c : List Bool).count true := by
  sorry

end OMA.S_commutative_equivalence_maximal_codes
