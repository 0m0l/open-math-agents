import Mathlib

/-!
# Borel sets with almost equal sections

Source: https://mathoverflow.net/questions/280940
Credit: @Cameron-Lyons

We use Baire space for the reals, as usual in effective descriptive
set theory. One can transport the result along a lightface Borel
isomorphism on each coordinate. In particular, continued fractions code
the irrationals and one can absorb the rationals along a computable
array of distinct quadratic irrationals.

Lightface analytic means the projection of a recursive tree. We use
the equivalent primitive recursive test normal form. At each level n
the test sees the length-n prefixes of all coordinates and of one
Baire-space witness. It has no real parameter. The tests need not
themselves be hereditary since all levels are required to pass.
A set is lightface Δ¹₁ when it and its complement are lightface analytic.

We ask for the stronger of the two conclusions in the question.
-/

namespace OMA.S_mo_280940

open Set

abbrev R := ℕ → ℕ
abbrev L := List ℕ

def seg (x : R) (n : ℕ) : L := (List.range n).map x

def plane (p : R × R) (n : ℕ) := (seg p.1 n, seg p.2 n)

def Light {X S : Type} [Primcodable S] (read : X → ℕ → S) (A : Set X) : Prop :=
  ∃ t : ℕ × S × L → Prop, PrimrecPred t ∧
    ∀ x, x ∈ A ↔ ∃ w : R, ∀ n, t (n, read x n, seg w n)

def Delta {X S : Type} [Primcodable S] (read : X → ℕ → S) (A : Set X) : Prop :=
  Light read A ∧ Light read Aᶜ

def row (B : Set (R × R)) (x : R) : Set R := {y | (x,y) ∈ B}

def agree (s t : Set R) : Prop := ((s \ t) ∪ (t \ s)).Countable

theorem main :
    ∀ B : Set (R × R), B.Nonempty → Delta plane B →
      (∀ x z, (row B x).Nonempty → (row B z).Nonempty → agree (row B x) (row B z)) →
        ∃ X : Set R, Delta seg X ∧ ∀ x, (row B x).Nonempty → agree X (row B x) := by
  sorry

end OMA.S_mo_280940
