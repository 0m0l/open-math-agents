import Mathlib

noncomputable section

namespace OMA.S_mo_513419

open MvPolynomial

abbrev ZPoly (n : ℕ) := MvPolynomial (Fin n) ℤ
abbrev QPoly (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev Exp (n : ℕ) := Fin n →₀ ℕ
abbrev Shift (n m : ℕ) := Fin (m + 1) × Exp n

def overQ {n : ℕ} (p : ZPoly n) : QPoly n := map (Int.castRingHom ℚ) p

def row {n m : ℕ} (N : ℕ) (G : ZPoly n) (s : Shift n m) : ZPoly n :=
  C ((N : ℤ) ^ (m - s.1.val)) * monomial s.2 1 * G ^ s.1.val

/-- Integer row span of any finite selection of the standard modular shifts.
The constant modulus row is included. The selection can be, for example, all
shifts within a degree budget, with arbitrary bounds on the exponent of each variable. -/
def Lattice {n m : ℕ} (N : ℕ) (G : ZPoly n) (S : Finset (Shift n m)) :
    Submodule ℤ (ZPoly n) :=
  Submodule.span ℤ ({C ((N : ℤ) ^ m)} ∪ (row N G '' (↑S : Set (Shift n m))))

def columns {n m : ℕ} (N : ℕ) (G : ZPoly n) (S : Finset (Shift n m)) :
    Finset (Exp n) :=
  {0} ∪ S.biUnion fun s => (row N G s).support

def len {n : ℕ} (B : Fin n → ℕ) (p : ZPoly n) : ℕ :=
  p.support.sum fun a => ((coeff a p).natAbs * a.prod (fun i k => B i ^ k)) ^ 2

def Independent {n : ℕ} (G J : ZPoly n) : Prop :=
  AlgebraicIndependent ℚ ![overQ G, overQ J]

/-- Squared approximation factor. This models all possible outputs under the
length guarantee, including ties; a factor of one models exact SVP. -/
def Allowed {n : ℕ} (L : Submodule ℤ (ZPoly n)) (B : Fin n → ℕ) (k : ℝ)
    (J : ZPoly n) : Prop :=
  J ∈ L ∧ J ≠ 0 ∧ ∀ P ∈ L, P ≠ 0 → (len B J : ℝ) ≤ k * len B P

/-- Coefficient box enumerated by the classifier. Modulus and scaling are not
removed from the input: a polynomial alone does not specify a metric lattice. -/
def Box {n : ℕ} (I : Finset (Exp n)) (M : ℕ) : Set (ZPoly n) :=
  {p | p.support ⊆ I ∧ ∀ a, (coeff a p).natAbs ≤ M}

def restrictAxis {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) R →ₐ[R] Polynomial R :=
  (uniqueAlgEquiv R Unit).toAlgHom.comp
    (killCompl (f := fun _ : Unit => i) (Function.injective_of_subsingleton _))

def pairEval {A : Type*} [CommRing A] [Algebra ℚ A] (g j : A) :=
  MvPolynomial.aeval (R := ℚ) (![g, j] : Fin 2 → A)

def exampleGenerator : ZPoly 2 := C 2 * X 0 + X 1

/-- Exact finite classification: specialize to a line on which the generator
is nonconstant. For each candidate, take any nonzero bivariate relation of its
two univariate specializations and evaluate it on the original pair. A relation
can be found by rational linear algebra on successive finite lists of powers.
The two minima in the coefficient box give the exact squared approximation
threshold; strict inequality is essential. The statement also gives a basis
certificate requiring no candidate enumeration: an axis on which the generator
has positive degree and all its coefficients are multiples of a common divisor
of the modulus excludes every dependent output below the divisor's square.
Both results apply to all nonconstant generators. The final family shows why
there is no criterion on the generator alone: the same irreducible polynomial,
with leading coefficient two in the order X > Y, has a dependent nonconstant
exact shortest vector at one modulus, but at another modulus all outputs within
the stated approximation factor are independent. Arbitrarily many extra valid
shifts can be included in both instances. -/
theorem main :
    (∀ (n m N : ℕ) (G : ZPoly n) (S : Finset (Shift n m)) (B : Fin n → ℕ),
      1 ≤ N → (∀ i, 1 ≤ B i) → 0 < (overQ G).totalDegree →
      ∃ φ : QPoly n →ₐ[ℚ] Polynomial ℚ, (φ (overQ G)).natDegree ≠ 0 ∧
      ∃ rel : ZPoly n → MvPolynomial (Fin 2) ℚ,
        (∀ J, rel J ≠ 0 ∧ pairEval (φ (overQ G)) (φ (overQ J)) (rel J) = 0 ∧
          (pairEval (overQ G) (overQ J) (rel J) = 0 ↔ ¬ Independent G J)) ∧
        (Box (columns N G S) (N ^ m)).Finite ∧
        ∃ best dep : ℕ,
          let Cands := {J ∈ Box (columns N G S) (N ^ m) |
            J ∈ Lattice N G S ∧ J ≠ 0}
          0 < best ∧
          IsLeast (len B '' Cands) best ∧
          IsLeast (len B '' {J ∈ Cands | pairEval (overQ G) (overQ J) (rel J) = 0}) dep ∧
          (∃ J, len B J = best ∧ Allowed (Lattice N G S) B 1 J) ∧
          ∀ k : ℝ, 1 ≤ k →
            ((∀ J, Allowed (Lattice N G S) B k J → Independent G J) ↔
            k * (best : ℝ) < dep)) ∧
    (∀ (n m N q : ℕ) (G : ZPoly n) (S : Finset (Shift n m)) (B : Fin n → ℕ)
        (i : Fin n) (W : ZPoly n) (k : ℝ),
      0 < m → 0 < q → q ∣ N → (∀ j, 1 ≤ B j) →
      (restrictAxis (R := ℚ) i (overQ G)).natDegree ≠ 0 →
      Polynomial.C (q : ℤ) ∣ restrictAxis i G →
      W ∈ Lattice N G S → W ≠ 0 → k * len B W < (q : ℝ) ^ 2 →
      ∀ J, Allowed (Lattice N G S) B k J → Independent G J) ∧
    (Irreducible exampleGenerator ∧
      coeff (Finsupp.single 0 1) exampleGenerator = 2 ∧
      ∀ S : Finset (Shift 2 1),
        ((1, 0) : Shift 2 1) ∈ S → ((0, Finsupp.single 0 1) : Shift 2 1) ∈ S →
        (Allowed (Lattice 101 exampleGenerator S) (fun _ => 3) 1 exampleGenerator ∧
          ¬ Independent exampleGenerator exampleGenerator) ∧
        (∀ J, Allowed (Lattice 2 exampleGenerator S) ![2, 1] 2 J →
          Independent exampleGenerator J) ∧
        (Allowed (Lattice 2 exampleGenerator S) ![2, 1] 17 exampleGenerator ∧
          ¬ Independent exampleGenerator exampleGenerator)) := by
  sorry

end OMA.S_mo_513419
