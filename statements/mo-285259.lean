import Mathlib

/-!
# Polynomials on spaces of matrices

Source: https://mathoverflow.net/questions/285259
Asker: user91659
Credit: @evnsnclr

Given a nonzero degree-`d` homogeneous polynomial on the projective space of symmetric
matrices vanishing to order at least `m r` along each symmetric rank locus, must there
be a nonzero degree-`d` homogeneous polynomial on the projective space of all square
matrices with the same simultaneous lower bounds along the corresponding rank loci?

The first sentence describes nonzero matrices modulo scalars, so `n` is positive
and projective polynomials are represented by homogeneous forms on the affine cones.
The sentence defining the nested filtration by generic rank gives `X_r` as the
rank-at-most-`r` locus for `1 ≤ r ≤ n`. Its cone includes the origin. The identification
`Y_r = X_r ∩ ℙ^M` uses the same rank condition in symmetric coordinates, indexed by
unordered pairs with repetition. The full-space endpoint `r = n` requires `m n = 0`
for a nonzero form.

The last sentence asks for the same multiplicities on both sides. Libli's
reformulation at https://mathoverflow.net/a/285350 uses a nonzero vector in the
intersection of degree-`d` pieces of symbolic powers and writes the ambient
coordinate ring over ℂ. Accordingly, multiplicity means a lower bound on the
order at the generic point of the reduced rank locus over ℂ.

Controls. For sizes 1 through 4 and degrees 0 through 8, integer expansions
of products of leading principal minors at diagonal rank-`r` matrices
gave 788 matching order comparisons with the sum of `max(k - r, 0)` over
the minor sizes `k`. Both symmetric and unrestricted perturbations were
sampled. Enumerating the partitions of each degree into minor sizes also
gave 90 checks that the product using as many full-size minors as possible
and one remainder minor attains the maximum at every rank.
-/

namespace OMA.S_mo_285259

/-- Vanishing ideal of the affine cone over the locus of rank at most `r`. -/
noncomputable def rankIdeal {n : ℕ} {σ : Type} (matrixOf : (σ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (r : ℕ) : Ideal (MvPolynomial σ ℂ) :=
  MvPolynomial.vanishingIdeal ℂ {x | (matrixOf x).rank ≤ r}

/-- Membership in the symbolic power of the prime vanishing ideal `I`.
Multiplication by an element outside `I` implements localization at its generic point. -/
def vanishesToOrder {σ : Type} (I : Ideal (MvPolynomial σ ℂ))
    (m : ℕ) (f : MvPolynomial σ ℂ) : Prop :=
  ∃ g : MvPolynomial σ ℂ, g ∉ I ∧ g * f ∈ I ^ m

def matrixOfEntries {n : ℕ} (x : Fin n × Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => x (i, j)

def symmetricMatrixOfEntries {n : ℕ} (x : Sym2 (Fin n) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => x (Sym2.mk i j)

theorem main :
    ∀ (n d : ℕ), 0 < n → ∀ m : ℕ → ℕ,
      (∃ f : MvPolynomial (Sym2 (Fin n)) ℂ, f ≠ 0 ∧ f.IsHomogeneous d ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ n →
          vanishesToOrder (rankIdeal symmetricMatrixOfEntries r) (m r) f) →
      (∃ f : MvPolynomial (Fin n × Fin n) ℂ, f ≠ 0 ∧ f.IsHomogeneous d ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ n →
          vanishesToOrder (rankIdeal matrixOfEntries r) (m r) f) := by
  sorry

end OMA.S_mo_285259
