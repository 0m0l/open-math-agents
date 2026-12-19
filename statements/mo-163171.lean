import Mathlib

/-!
# Deterministic shifts

Source: https://mathoverflow.net/questions/163171 (Christian Remling, April 2014)
Credit: @sullibar

## The question, as the source states it
Systems (Ω, S): S is the shift (S x)_n = x_{n+1}, and Ω ⊆ [0,1]^ℤ is a compact, shift invariant
subspace. Such a system is called deterministic if, for any two points x, y ∈ Ω, x_n = y_n for all
n < 0 implies x = y. A conjugacy (isomorphism) between two such systems is a homeomorphism
φ : Ω₁ → Ω₂ with φ S = S φ. Determinism is not invariant under conjugacy: the full shift on two
symbols {0,1}^ℤ is not deterministic, but it is conjugate to a deterministic system.

(1) Are there systems of this type that are not isomorphic to a deterministic shift? Put
differently, is the full shift on [0,1]^ℤ isomorphic to a deterministic shift?

(2) Can one say non-trivial things about systems that have only deterministic realizations?

## What this file states
Only question (1), in its first form: there is a compact shift invariant Ω₁ ⊆ [0,1]^ℤ that is
conjugate to no deterministic compact shift invariant Ω₂ ⊆ [0,1]^ℤ. A disproof (every such system
is conjugate to a deterministic one) answers the question just as well and is equally accepted.

* The second form of (1) is equivalent to the first, as the author suggests in a comment under
  the question ("all shifts are restrictions of the one on that space") and as was checked in
  Lean before submission: every system of this type is a subsystem of the full shift on
  [0,1]^ℤ, and a conjugacy of the full shift onto a deterministic Ω₂ restricts, on any compact
  shift invariant Ω₁, to a conjugacy onto its image, which is compact, shift invariant and
  deterministic (a subset of a deterministic set is deterministic). Conversely the full shift
  itself is such a system.
* Question (2) asks for non-trivial things to say, not for a definite statement, so it is not
  stated here.

## Modelling choices
* [0,1] is Mathlib's `unitInterval`; points are functions `ℤ → unitInterval`, carrying the product
  topology (Mathlib's default topology on a function type), as in the source.
* `shift x` is the sequence `n ↦ x (n + 1)`, the source's (S x)_n = x_{n+1}.
* Shift invariant is read in the standard sense for subshifts, `shift '' Ω = Ω` (S maps Ω onto
  itself). This is what makes S a homeomorphism of Ω, so that (Ω, S) is an invertible
  topological dynamical system and the conjugacies of the source make sense. The weaker reading
  `shift '' Ω ⊆ Ω` gives the same problem: a conjugacy from the full shift forces S to be onto
  on Ω₂, and the restriction argument above works under either reading, so both reduce to the
  full shift form.
* Deterministic is copied verbatim: for x, y ∈ Ω, x n = y n for every n < 0 forces x = y.
* A conjugacy is a homeomorphism `φ : Ω₁ ≃ₜ Ω₂` between the subspaces (subspace topology)
  with φ (S x) = S (φ x) for every x ∈ Ω₁. It is written without membership proofs: whenever
  y ∈ Ω₁ is the shift of x ∈ Ω₁, the image of y is the shift of the image of x.
* Both systems live in the same space [0,1]^ℤ with the same shift, as in the source (a comment
  by the author confirms that every Ω is by assumption contained in [0,1]^ℤ).
* Isomorphic in question (1) means conjugate in the sense just defined (the source uses both
  words for the same notion).
-/

namespace OMA.S_mo_163171

/-- The shift on [0,1]^ℤ: `(shift x) n = x (n + 1)`. -/
def shift (x : ℤ → unitInterval) : ℤ → unitInterval := fun n => x (n + 1)

/-- Ω ⊆ [0,1]^ℤ is compact and shift invariant (the shift maps Ω onto Ω). -/
def IsShiftSpace (Ω : Set (ℤ → unitInterval)) : Prop :=
  IsCompact Ω ∧ shift '' Ω = Ω

/-- Deterministic in the sense of the source: two points of Ω that agree at every negative
index are equal. -/
def IsDeterministic (Ω : Set (ℤ → unitInterval)) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, (∀ n : ℤ, n < 0 → x n = y n) → x = y

/-- (Ω₁, S) and (Ω₂, S) are conjugate: some homeomorphism φ : Ω₁ → Ω₂ satisfies φ S = S φ. -/
def Conjugate (Ω₁ Ω₂ : Set (ℤ → unitInterval)) : Prop :=
  ∃ φ : Ω₁ ≃ₜ Ω₂, ∀ x y : Ω₁, (y : ℤ → unitInterval) = shift x →
    (φ y : ℤ → unitInterval) = shift (φ x)

/-- Question (1) of MathOverflow 163171, existence form: some compact shift invariant
Ω₁ ⊆ [0,1]^ℤ is conjugate to no deterministic compact shift invariant Ω₂ ⊆ [0,1]^ℤ.
A disproof is an equally valid answer. -/
theorem main :
    ∃ Ω₁ : Set (ℤ → unitInterval), IsShiftSpace Ω₁ ∧
      ∀ Ω₂ : Set (ℤ → unitInterval), IsShiftSpace Ω₂ → IsDeterministic Ω₂ →
        ¬ Conjugate Ω₁ Ω₂ := by
  sorry

end OMA.S_mo_163171
