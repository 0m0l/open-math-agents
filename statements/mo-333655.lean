import Mathlib

/-!
# The number of rational semisimple conjugacy class/the Arthur-Selberg trace formula

Source: https://mathoverflow.net/questions/333655
Asker: NumberTheoryQuestions28
Credit: @evnsnclr
-/

namespace OMA.S_mo_333655

open Matrix
open scoped RestrictedProduct

abbrev MatrixPolynomial (n : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (Fin n × Fin n) K

def zeroSet {n : ℕ} {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (P : Set (MatrixPolynomial n R)) : Set (GL (Fin n) K) :=
  {g | ∀ p ∈ P, MvPolynomial.eval₂ f (fun ij => g.val ij.1 ij.2) p = 0}

/-- A closed rational subgroup of a general linear group, given by equations in its entries. -/
structure RationalLinearGroup (n : ℕ) where
  equations : Set (MatrixPolynomial n ℚ)
  points (K : Type) [Field K] [Algebra ℚ K] : Subgroup (GL (Fin n) K)
  points_eq (K : Type) [Field K] [Algebra ℚ K] :
    (points K : Set (GL (Fin n) K)) = zeroSet (algebraMap ℚ K) equations

def isZariskiIrreducible {n : ℕ} {K : Type} [Field K] (X : Set (GL (Fin n) K)) : Prop :=
  ∀ P Q : Set (MatrixPolynomial n K),
    X ⊆ zeroSet (RingHom.id K) P ∪ zeroSet (RingHom.id K) Q →
    X ⊆ zeroSet (RingHom.id K) P ∨ X ⊆ zeroSet (RingHom.id K) Q

abbrev Qbar := AlgebraicClosure ℚ

def RationalLinearGroup.IsReductive {n : ℕ} (G : RationalLinearGroup n) : Prop :=
  isZariskiIrreducible (G.points Qbar : Set (GL (Fin n) Qbar)) ∧
    ∀ N : Subgroup (G.points Qbar), N.Normal →
      (∃ P : Set (MatrixPolynomial n Qbar),
        (G.points Qbar).subtype '' (N : Set (G.points Qbar)) = zeroSet (RingHom.id Qbar) P) →
      isZariskiIrreducible ((G.points Qbar).subtype '' (N : Set (G.points Qbar))) →
      (∀ g : N, IsNilpotent ((g.val.val : Matrix (Fin n) (Fin n) Qbar) - 1)) →
      N = ⊥

abbrev Prime := {p : ℕ // p.Prime}

instance (p : Prime) : Fact p.val.Prime := ⟨p.property⟩

noncomputable def integralPoints {n : ℕ} (G : RationalLinearGroup n) (p : Prime) :
    Subgroup (G.points ℚ_[p.val]) :=
  (Subgroup.map (GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p.val))) ⊤).comap
    (G.points ℚ_[p.val]).subtype

abbrev AdelicPoints {n : ℕ} (G : RationalLinearGroup n) :=
  G.points ℝ × (Πʳ p : Prime, [G.points ℚ_[p.val], integralPoints G p])

def isDiagonal {n : ℕ} {G : RationalLinearGroup n}
    (g : G.points ℚ) (a : AdelicPoints G) : Prop :=
  a.1.val = GeneralLinearGroup.map (algebraMap ℚ ℝ) g.val ∧
    ∀ p : Prime, (a.2 p).val = GeneralLinearGroup.map (algebraMap ℚ ℚ_[p.val]) g.val

def diagonalPowers {n : ℕ} {K : Type} [Field K] (e : Fin n → ℤ) (t : Kˣ) :
    GL (Fin n) K :=
  Units.map (Matrix.diagonalRingHom (Fin n) K).toMonoidHom
    (MulEquiv.piUnits.symm (fun i => t ^ e i))

def cocharacterValue {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    (b : GL (Fin n) ℚ) (e : Fin n → ℤ) (t : Kˣ) : GL (Fin n) K :=
  let bK := GeneralLinearGroup.map (algebraMap ℚ K) b
  bK * diagonalPowers e t * bK⁻¹

def isCentralCocharacter {n : ℕ} (G : RationalLinearGroup n)
    (b : GL (Fin n) ℚ) (e : Fin n → ℤ) : Prop :=
  ∀ t : Qbarˣ,
    let x := cocharacterValue b e t
    x ∈ G.points Qbar ∧ ∀ y : G.points Qbar, Commute x y.val

/-- The identity component of the real points of the maximal rational split central torus,
embedded at the real place. -/
noncomputable def splitCenterPositive {n : ℕ} (G : RationalLinearGroup n) : Subgroup (AdelicPoints G) :=
  Subgroup.closure {a | a.2 = 1 ∧
    ∃ (b : GL (Fin n) ℚ) (e : Fin n → ℤ) (t : ℝˣ),
      isCentralCocharacter G b e ∧ 0 < (t : ℝ) ∧
        a.1.val = cocharacterValue b e t}

/--
Edit (2) asks whether a subset of the adelic points of a reductive group over ℚ with compact
image modulo A_G(ℝ)⁺ meets only finitely many conjugacy classes of rational points.

The reductive group in the opening sentence is taken in the usual connected sense. Its
faithful rational matrix presentation uses equations on GL, where powers of the determinant
can clear any inverse determinant in an equation. Over the algebraic closure a connected
algebraic group is irreducible. Reductivity excludes a nontrivial connected closed normal
subgroup of unipotent elements. The adelic topology in Edit (2) is the product of the real
topology and the restricted product topology at the primes with respect to integral matrices
whose inverses are integral. The predicate isDiagonal expresses the diagonal embedding of the
rational points by comparing their coordinates at every place.

The clause in Edit (2) defining A_G and the plus sign is implemented using the central
rational cocharacters. Each has the form of a diagonal of integral powers in a rational
basis. Their images generate the maximal rational split central torus, and positive real
parameters in them generate its real identity component. The finite-place coordinates are
the identity. The compactness condition uses the quotient topology.

The revised question says rational conjugacy classes without a semisimplicity restriction.
The optional anisotropy assumption is unused, as allowed by the last sentence of the
Edit (2) block quote.

Not stated here: The original compact-set question, the stronger finiteness question about
individual rational points, and the application to the orbital-integral sum are separate
parts of the post.

Controls: For the multiplicative group, with both real signs, valuations from −2 to 2 at
2 and from −1 to 1 at 3, and valuation zero elsewhere, a reduced-fraction enumeration
agreed with the 30 signed products of powers of 2 and 3. For GL₂, with integral units at
all finite places, the quotient representatives with absolute real determinant 1 and
entries bounded by 2 gave 104 rational points. Enumerating integer matrices and testing
the bound after positive scalar normalization gave the same set.
-/
theorem main : ∀ (n : ℕ) (G : RationalLinearGroup n), G.IsReductive →
    ∀ C : Set (AdelicPoints G),
      IsCompact ((QuotientGroup.mk : AdelicPoints G → AdelicPoints G ⧸
        splitCenterPositive G) '' C) →
    (ConjClasses.mk '' {g : G.points ℚ | ∃ a ∈ C, isDiagonal g a}).Finite := by
  sorry

end OMA.S_mo_333655
