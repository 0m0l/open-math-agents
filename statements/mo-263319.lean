import Mathlib

/-!
# Schematic closure of maximal torus over a discrete valuation ring: smoothness of the special fibre

Source: https://mathoverflow.net/questions/263319
Credit: @qadmium
Conventions: Use the revised question (arbitrary maximal torus), including the weaker lifting
question. Over this strictly Henselian DVR every reductive group has a closed linear model
(Gille, arXiv:2103.07305, Theorem 1.1); append the inverse determinant to land in SL.
On geometric points, tori are the irreducible diagonalizable closed subgroups. The generic
ideal is geometrically radical. Contraction therefore uses the whole given F-scheme.
The nontrivial adjoint weights are read on the special fibre. The two endpoints of the
alpha-string through beta sum to minus the Cartan integer. Coroot evaluation identifies
the weight lattice with the integral points of the rational row space of this Cartan
matrix on all roots. The p-saturation test is Herpel, arXiv:1009.0354, Lemma 2.10(b).
-/

namespace OMA.S_mo_263319

universe u

abbrev Mat (n : ℕ) (A : Type u) := Matrix (Fin n) (Fin n) A
abbrev Coord (n : ℕ) (R : Type u) [CommRing R] := MvPolynomial (Fin n × Fin n) R

variable {n : ℕ} {R A : Type u} [CommRing R] [CommRing A] {k : Type u} [Field k]

def points (I : Ideal (Coord n R)) (f : R →+* A) : Set (Mat n A) :=
  {x | ∀ h ∈ I, MvPolynomial.eval₂ f (fun ij => x ij.1 ij.2) h = 0}

def GroupLaw (S : Set (Mat n A)) : Prop :=
  1 ∈ S ∧ (∀ x ∈ S, x.det = 1 ∧ x.adjugate ∈ S) ∧
    ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

def IrreducibleSet (S : Set (Mat n k)) : Prop :=
  ∃ P : Ideal (Coord n k), P.IsPrime ∧ S = points P (RingHom.id k)

def ReductiveFiber (G : Set (Mat n k)) : Prop :=
  IrreducibleSet G ∧
  ∀ U : Set (Mat n k), U ⊆ G → GroupLaw U → IrreducibleSet U →
    (∀ g ∈ G, ∀ x ∈ U, g * x * g.adjugate ∈ U) →
    (∀ x ∈ U, IsNilpotent (x - 1)) → ∀ x ∈ U, x = 1

def Torus (S : Set (Mat n k)) : Prop :=
  GroupLaw S ∧ IrreducibleSet S ∧
    ∃ B : Mat n k, B.det ≠ 0 ∧ ∀ t ∈ S, (B * t * B.adjugate).IsDiag

def MaxTorus (G S : Set (Mat n k)) : Prop :=
  S ⊆ G ∧ Torus S ∧ ∀ U, Torus U → S ⊆ U → U ⊆ G → U ⊆ S

def Tangent (G : Set (Mat n k)) (X : Mat n k) : Prop :=
  ∀ h : Coord n k, (∀ x ∈ G, MvPolynomial.eval (fun ij => x ij.1 ij.2) h = 0) →
    ∑ ij : Fin n × Fin n, X ij.1 ij.2 *
      MvPolynomial.eval (fun ab => (1 : Mat n k) ab.1 ab.2) (MvPolynomial.pderiv ij h) = 0

def roots (G S : Set (Mat n k)) : Set (S → kˣ) :=
  {χ | χ ≠ 1 ∧ ∃ X : Mat n k, X ≠ 0 ∧ Tangent G X ∧
    ∀ t : S, t.val * X = (χ t : k) • (X * t.val)}

def VeryGood (G : Set (Mat n k)) (p : ℕ) : Prop :=
  ∃ S : Set (Mat n k), MaxTorus G S ∧
    let Φ := roots G S
    ∃ a : Φ → Φ → ℤ,
      (∀ β α : Φ, let string := {j : ℤ | β.val * α.val ^ j ∈ insert 1 Φ}
                  ∃ l h, IsLeast string l ∧ IsGreatest string h ∧ a β α = -(l + h)) ∧
      ∀ Ψ : Set Φ, ∀ v : Φ → ℤ,
        (p : ℤ) • v ∈ Submodule.span ℤ (a '' Ψ) → v ∈ Submodule.span ℤ (a '' Ψ)

def ReductiveModel (I : Ideal (Coord n R)) [IsDomain R] [IsLocalRing R] : Prop :=
  Algebra.Smooth R (Coord n R ⧸ I) ∧
    (∀ (B : Type u) [CommRing B] (f : R →+* B), GroupLaw (points I f)) ∧
    ReductiveFiber (points I (IsLocalRing.residue R)) ∧
    ReductiveFiber (points I (algebraMap R (AlgebraicClosure (FractionRing R))))

def GenericMaximal [IsDomain R] (I : Ideal (Coord n R))
    (J : Ideal (Coord n (FractionRing R))) : Prop :=
  let K := AlgebraicClosure (FractionRing R)
  let ι := algebraMap (FractionRing R) K
  (J.map (MvPolynomial.map ι)).IsRadical ∧
    MaxTorus (points I (ι.comp (algebraMap R (FractionRing R)))) (points J ι)

theorem main :
    ∀ (R : Type u) [CommRing R] [IsDomain R], IsDiscreteValuationRing R →
    ∀ h : HenselianLocalRing R, letI := h
    ∀ [IsAlgClosed (IsLocalRing.ResidueField R)]
      (p : ℕ) [CharP (IsLocalRing.ResidueField R) p], p.Prime →
    ∀ (n : ℕ), 0 < n → ∀ I : Ideal (Coord n R), ReductiveModel I →
      VeryGood (points I (IsLocalRing.residue R)) p →
      ∀ J : Ideal (Coord n (FractionRing R)), GenericMaximal I J →
        let C := J.comap (MvPolynomial.map (algebraMap R (FractionRing R)))
        Algebra.Smooth R (Coord n R ⧸ C) ∧
          ∀ y ∈ points C (IsLocalRing.residue R),
            ∃ x ∈ points C (RingHom.id R), x.map (IsLocalRing.residue R) = y := by
  sorry

end OMA.S_mo_263319
