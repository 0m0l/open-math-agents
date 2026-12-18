import Mathlib

/-!
# Rational isotropic space stable by a real split torus

Source: https://mathoverflow.net/questions/260494 (JadeSnail, 25 January 2017)
Credit: @sobrien032

Question. "Can one find a $w$-isotropic subspace $L$ of $V$, defined over
$\mathbb{Q}$ and stabilized by a (one dimensional) real split torus of $G$ ?"

`main` states the affirmative answer for every semisimple algebraic group over
`ℚ` and every irreducible rational representation preserving a rational
symplectic form.

Conventions:
* A finite-dimensional faithful rational matrix realization presents the
  algebraic group by its complex points in `GLn n ℂ`. `DefinedOverQ` cuts
  out this subgroup by rational polynomials in the entries and the inverse
  determinant, the affine coordinates on the general linear group.
* `Semisimple` uses the complex-points criterion of connectedness and
  finiteness of all solvable normal subgroups. Analytic and Zariski
  connectedness agree for complex algebraic groups. The Zariski closure
  of a solvable normal subgroup is solvable and normal, so finiteness of all
  such subgroups is equivalent to triviality of the connected solvable
  radical.
* The representation is given in a rational basis of the finite-dimensional
  space `Fin m → ℚ`. `RationalRepresentation` requires its matrix
  coefficients to be regular functions over `ℚ`. A rational subspace is
  invariant when its scalar extension is invariant. `Stable` tests this by
  applying all rational linear forms that vanish on the subspace to images
  of its rational vectors. After extending scalars those forms still span
  the annihilator. Irreducibility quantifies over rational subspaces of a
  nonzero representation.
* The form `w` has matrix `J`. Alternation and nondegeneracy are expressed
  by skew symmetry and invertibility, and preservation is the matrix
  identity over `ℂ`. Isotropy means `w` vanishes on all pairs in `L`.
  The question specifies no dimension for `L`, so the usual definition of
  isotropic subspace includes the zero subspace.
* A one-dimensional real split torus is an algebraic copy of the
  multiplicative group over `ℝ`. In the ambient matrix group its complex
  points have the form `P diag(t ^ kᵢ) P⁻¹` for integer weights `kᵢ` in a
  real basis `P`. Injectivity on `ℂˣ` requires the parameter to give an
  embedding. Stabilization is tested on the complex points of this torus,
  which is equivalent to testing its real points by Zariski density.
  Existence of a torus is part of the conclusion.
* The request for references is bibliographic and is omitted. The source's
  spelling "sympectic" is read as symplectic.
-/

namespace OMA.S_mo_260494

abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K
abbrev GLn (n : ℕ) (K : Type*) [CommRing K] := Matrix.GeneralLinearGroup (Fin n) K

/-- Coordinates on the affine variety of invertible matrices. -/
noncomputable def glCoords {n : ℕ} (A : GLn n ℂ) : Option (Fin n × Fin n) → ℂ
  | none => (A : Mat n ℂ).det⁻¹
  | some (i, j) => (A : Mat n ℂ) i j

abbrev QPoly (n : ℕ) := MvPolynomial (Option (Fin n × Fin n)) ℚ

def DefinedOverQ {n : ℕ} (G : Subgroup (GLn n ℂ)) : Prop :=
  ∃ equations : Set (QPoly n), ∀ A : GLn n ℂ,
    A ∈ G ↔ ∀ p ∈ equations, MvPolynomial.aeval (glCoords A) p = 0

def Semisimple {n : ℕ} (G : Subgroup (GLn n ℂ)) : Prop :=
  IsConnected (Set.range fun g : G => ((g : GLn n ℂ) : Mat n ℂ)) ∧
    ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → Finite H

def RationalRepresentation {n m : ℕ} {G : Subgroup (GLn n ℂ)}
    (ρ : G →* GLn m ℂ) : Prop :=
  ∀ i j, ∃ p : QPoly n, ∀ g : G,
    (ρ g : Mat m ℂ) i j = MvPolynomial.aeval (glCoords g.val) p

def rationalVector {m : ℕ} (x : Fin m → ℚ) : Fin m → ℂ := fun i => x i

open scoped Matrix

def Stable {m : ℕ} (L : Submodule ℚ (Fin m → ℚ)) (A : Mat m ℂ) : Prop :=
  ∀ x ∈ L, ∀ f : Fin m → ℚ, (∀ y ∈ L, f ⬝ᵥ y = 0) →
    rationalVector f ⬝ᵥ (A *ᵥ rationalVector x) = 0

def IrreducibleRepresentation {n m : ℕ} {G : Subgroup (GLn n ℂ)}
    (ρ : G →* GLn m ℂ) : Prop :=
  0 < m ∧ ∀ L : Submodule ℚ (Fin m → ℚ), (∀ g : G, Stable L (ρ g)) → L = ⊥ ∨ L = ⊤

def Symplectic {n m : ℕ} {G : Subgroup (GLn n ℂ)}
    (ρ : G →* GLn m ℂ) (J : Mat m ℚ) : Prop :=
  Jᵀ = -J ∧ IsUnit J ∧ ∀ g : G,
    (ρ g : Mat m ℂ)ᵀ * J.map (algebraMap ℚ ℂ) * ρ g = J.map (algebraMap ℚ ℂ)

def Isotropic {m : ℕ} (J : Mat m ℚ) (L : Submodule ℚ (Fin m → ℚ)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ⬝ᵥ (J *ᵥ y) = 0

noncomputable def torusMatrix {n : ℕ} (P : GLn n ℝ) (k : Fin n → ℤ) (t : ℂˣ) :
    Mat n ℂ :=
  (P : Mat n ℝ).map Complex.ofReal *
    Matrix.diagonal (fun i => (t : ℂ) ^ k i) *
    ((P⁻¹ : GLn n ℝ) : Mat n ℝ).map Complex.ofReal

def SplitTorus {n : ℕ} (G : Subgroup (GLn n ℂ)) (P : GLn n ℝ) (k : Fin n → ℤ) : Prop :=
  Function.Injective (torusMatrix P k) ∧
    ∀ t : ℂˣ, ∃ g : G, ((g : GLn n ℂ) : Mat n ℂ) = torusMatrix P k t

theorem main : ∀ (n m : ℕ) (G : Subgroup (GLn n ℂ)),
    DefinedOverQ G → Semisimple G → ∀ ρ : G →* GLn m ℂ,
    RationalRepresentation ρ → IrreducibleRepresentation ρ →
    ∀ J : Mat m ℚ, Symplectic ρ J →
    ∃ (L : Submodule ℚ (Fin m → ℚ)) (P : GLn n ℝ) (k : Fin n → ℤ),
      Isotropic J L ∧ SplitTorus G P k ∧
        ∀ t : ℂˣ, ∀ g : G, ((g : GLn n ℂ) : Mat n ℂ) = torusMatrix P k t →
          Stable L (ρ g) := by
  sorry

end OMA.S_mo_260494
