import Mathlib

/-!
Source: https://mathoverflow.net/questions/256326

Question 3 asks whether the fundamental theorem of symmetric functions follows from the
first fundamental theorem (FFT) for GL. Over ℂ, use the one-matrix conjugation form of the
GL(n) FFT: every invariant polynomial in the entries of an n by n matrix is a polynomial
in the traces of its first n positive powers. The conclusion is that each polynomial in
n variables invariant under all variable permutations has a unique expression as a
polynomial in the elementary symmetric polynomials of degrees 1 through n.
-/

namespace OMA.S_mo_256326

open MvPolynomial

abbrev EntryPoly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

def ConjInvariant {n : ℕ} (p : EntryPoly n) : Prop :=
  ∀ (g gInv A : Matrix (Fin n) (Fin n) ℂ),
    g * gInv = 1 → gInv * g = 1 →
    eval (fun ij => (g * A * gInv) ij.1 ij.2) p = eval (fun ij => A ij.1 ij.2) p

noncomputable def genericMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (EntryPoly n) :=
  Matrix.of fun i j => X (i, j)

noncomputable def tracePower (n : ℕ) (k : Fin n) : EntryPoly n :=
  ((genericMatrix n) ^ (k.val + 1)).trace

def AdjointFFT (n : ℕ) : Prop :=
  ∀ p : EntryPoly n, ConjInvariant p →
    ∃ q : MvPolynomial (Fin n) ℂ, aeval (tracePower n) q = p

theorem main :
    ∀ n : ℕ, AdjointFFT n → Function.Bijective (esymmAlgHom (Fin n) ℂ n) := by
  sorry

end OMA.S_mo_256326
