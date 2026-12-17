import Mathlib

/-!
Source: https://mathoverflow.net/questions/123340
Credit: @kent234535

This answers question 2, the fibrancy of the standard Dwyer–Kan localization,
by exhibiting an unfillable outer two-dimensional horn. Use the one-object
category with endomorphism monoid {1,e}, where e²=e and e≠1. Take W to contain
the identities only. The standard localization is then the free resolution
F^(n+1)C in degree n (Dwyer–Kan, sections 2.4, 2.5 and 5.3).

The first three degrees of its endomorphism simplicial set are encoded by
word lengths, lists of nonempty word lengths, and lists of nonempty lists
of nonempty word lengths. The empty outer word represents the identity.
In degree two, d₁ composes the middle layer (sums of lengths), while d₂
evaluates the innermost layer at e (counts of nonempty words).
-/

namespace OMA.S_mo_123340

abbrev PositiveLength := { n : ℕ // 0 < n }
abbrev Edge := List PositiveLength
abbrev Triangle := List { edge : Edge // edge ≠ [] }

def source (e : Edge) : ℕ := e.length

def target (e : Edge) : ℕ := (e.map Subtype.val).sum

def d1 (t : Triangle) : List ℕ := t.map fun word => target word.val

def d2 (t : Triangle) : List ℕ := t.map fun word => source word.val

theorem main :
    ∃ edge01 edge02 : Edge,
      source edge01 = source edge02 ∧
      ¬ ∃ t : Triangle,
        d1 t = edge02.map Subtype.val ∧ d2 t = edge01.map Subtype.val := by
  sorry

end OMA.S_mo_123340
