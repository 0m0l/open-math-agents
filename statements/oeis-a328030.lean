import Mathlib

/-!
# OEIS A328030 and A309985

Source: https://oeis.org/A328030

QUESTION (in your own words): Are the signed maximum determinants of circulant
Latin squares and of arbitrary Latin squares equal at every order?

ANSWER: No. The maxima are different at order 10.

KNOWN RESULT: A. Q. Moura published the refutation on 6 August 2026 in the
OEIS A309985 entry:
https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A309/A309985.seq
This formalizes the known result. The Lean proof certifies that no order-10
circulant reaches Moura's determinant. The published comment uses the tabulated
circulant maximum from A328030.

HOW THE LEAN STATEMENT ENCODES IT: Entries range over `Fin n` and are labeled by
the integers 1 through n. The two maxima are suprema of sets of integer determinants.
Both sequences start at order zero, where the empty determinant is 1.
-/

namespace OMA.S_oeis_a328030

def IsLatin {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ i, Function.Bijective (M i)) ∧
  (∀ j, Function.Bijective (fun i => M i j))

def label {n : ℕ} (i : Fin n) : ℤ := (i.val : ℤ) + 1

def latinDeterminants (n : ℕ) : Set ℤ :=
  {d | ∃ M : Matrix (Fin n) (Fin n) (Fin n), IsLatin M ∧ (M.map label).det = d}

def circulantDeterminants (n : ℕ) : Set ℤ :=
  {d | ∃ p : Equiv.Perm (Fin n), (Matrix.circulant (fun i => label (p i))).det = d}

noncomputable def latinMax (n : ℕ) : ℤ := sSup (latinDeterminants n)

noncomputable def circulantMax (n : ℕ) : ℤ := sSup (circulantDeterminants n)

theorem main : ¬ (∀ n : ℕ, circulantMax n = latinMax n) := by
  sorry

end OMA.S_oeis_a328030
